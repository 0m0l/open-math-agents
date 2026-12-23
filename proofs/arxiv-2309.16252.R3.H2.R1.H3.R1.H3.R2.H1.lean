import OMAReductions.R_arxiv_2309_16252_R3_H2_R1_H3_R1_H3_R2

-- Step arxiv-2309.16252.R3.H2.R1.H3.R1.H3.R2.H1: hypothesis H1 of reduction arxiv-2309.16252.R3.H2.R1.H3.R1.H3.R2
-- Credit: @magnusbjorklof
-- Shorter proof by @jerryrelmore using a transfer argument for finite generation.
-- H1 := ∃ (A : Type) (_ : Group A), Group.FG A ∧ commutator A = ⊤ ∧     ∃ f : A →* alternatingGroup (Fin 21), Surjective f ∧     ∀ (E : Type) [Group E] [Finite E] (p : E →* alternatingGroup (Fin 21)),       Surjective p → ∃ g : A →* E, p.comp g = f

/-!
Two pairs of wings on 21 letters give perfect sources for kernels
coprime to 10 and 21 respectively. Each wing is a group of shifts
on blocks, with a cyclic action on the blocks. The two wings meet
on commuting generators whose roles are exchanged. Schur-Zassenhaus
and a fixed point on the kernel lift both wings compatibly.

Taking all conjugates makes the maps onto. The derived subgroup of
the fiber product is perfect and finitely generated. A minimal
supplement and two complementary parts of its nilpotent kernel
combine the lifting properties. All finite calculations use decide.
-/

namespace Seed
open Function Subgroup
open scoped commutatorElement
variable {X Y S : Type} [Group X] [Group Y] [Group S]
def fib (a : X →* S) (b : Y →* S) : Subgroup (X × Y) where
  carrier := {t | a t.1 = b t.2}
  one_mem' := by simp
  mul_mem' := by
    intro t u ht hu
    change a t.1 = b t.2 at ht
    change a u.1 = b u.2 at hu
    change a (t.1 * u.1) = b (t.2 * u.2)
    rw [map_mul, map_mul, ht, hu]
  inv_mem' := by
    intro t ht
    change a t.1 = b t.2 at ht
    change a t.1⁻¹ = b t.2⁻¹
    rw [map_inv, map_inv, ht]

variable (a : X →* S) (b : Y →* S)
theorem fibFG [Finite S] [Group.FG X] [Group.FG Y] : Group.FG (fib a b) := by
  let f := a.prodMap b
  have : Finite ((X × Y) ⧸ f.ker) := Finite.of_injective _ (QuotientGroup.quotientKerEquivRange f).injective
  have : (fib a b).FiniteIndex := finiteIndex_of_le (H := f.ker) (by
    intro t ht
    change (a t.1, b t.2) = ((1 : S), (1 : S)) at ht
    exact (congrArg Prod.fst ht).trans (congrArg Prod.snd ht).symm)
  infer_instance

lemma full {U V : Type} [Group U] [Group V] (f : U →* V)
    (hf : Surjective f) (hv : commutator V = ⊤) :
    Surjective (f.comp (commutator U).subtype) := by
  apply MonoidHom.range_eq_top.mp
  rw [MonoidHom.range_comp,subtype_range,map_commutator_eq,
    MonoidHom.range_eq_top.mpr hf,← _root_.commutator_def,hv]

def left := (MonoidHom.fst X Y).comp (fib a b).subtype
def right := (MonoidHom.snd X Y).comp (fib a b).subtype
lemma ls (hb : Surjective b) : Surjective (left a b) := by
  intro x
  obtain ⟨y,h⟩ := hb (a x)
  exact ⟨⟨(x,y),h.symm⟩,rfl⟩
lemma rs (ha : Surjective a) : Surjective (right a b) := by
  intro y
  obtain ⟨x,h⟩ := ha (b y)
  exact ⟨⟨(x,y),h⟩,rfl⟩

lemma derivedPerfect (ha : Surjective a) (hb : Surjective b)
    (px : commutator X = ⊤) (py : commutator Y = ⊤) :
    commutator (commutator (fib a b)) = ⊤ := by
  let P := fib a b
  let D := commutator P
  let N := (commutator D).map D.subtype
  have hn : N.Normal := by
    unfold N
    rw [map_commutator_eq,subtype_range]
    infer_instance
  have le : D ≤ N := by
    apply Subgroup.commutator_le.mpr
    intro u _ v _
    obtain ⟨i,hi⟩ := full _ (full _ (ls a b hb) px) px (left a b u)
    obtain ⟨j,hj⟩ := full _ (full _ (rs a b ha) py) py (right a b v)
    let w : P := i.val.val
    let z : P := j.val.val
    change left a b w = left a b u at hi
    change right a b z = right a b v at hj
    have eq : w⁻¹*u * (z⁻¹*v) = z⁻¹*v * (w⁻¹*u) := by
      apply Subtype.ext
      apply Prod.ext
      · change left a b (w⁻¹*u * (z⁻¹*v)) = left a b (z⁻¹*v * (w⁻¹*u))
        simp only [map_mul,map_inv,hi,inv_mul_cancel,one_mul,mul_one]
      · change right a b (w⁻¹*u * (z⁻¹*v)) = right a b (z⁻¹*v * (w⁻¹*u))
        simp only [map_mul,map_inv,hj,inv_mul_cancel,one_mul,mul_one]
    let q := QuotientGroup.mk' N
    have ww : q w = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨i.val,i.property,rfl⟩
    have zz : q z = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨j.val,j.property,rfl⟩
    have h := congrArg q eq
    simp only [map_mul,map_inv,ww,zz,inv_one,one_mul] at h
    apply (QuotientGroup.eq_one_iff _).mp
    change q ⁅u,v⁆ = 1
    rw [map_commutatorElement,commutatorElement_def,h]
    group
  apply (map_subtype_inj (H := D)).mp
  rw [← MonoidHom.range_eq_map,subtype_range]
  exact le_antisymm (by rintro _ ⟨x,_,rfl⟩; exact x.property) le

lemma derivedFG [Finite S] [Group.FG X] [Group.FG Y] (ha : Surjective a) (hb : Surjective b)
    (px : commutator X = ⊤) (py : commutator Y = ⊤) :
    Group.FG (commutator (fib a b)) := by
  classical
  let := Fintype.ofFinite S
  let P := fib a b
  have : Group.FG P := fibFG a b
  let F : P →* Abelianization P := Abelianization.of
  let r := Function.surjInv hb
  have hr : ∀ s, b (r s) = s := Function.surjInv_eq hb
  let t (u : X) (s : S) := r (a u * s) * (r s)⁻¹
  have ht (u : X) (s : S) : a u = b (t u s) := by simp [t,hr]
  let h (u : X) (s : S) : P := ⟨(u,t u s),ht u s⟩
  let f (u : X) := ∏ s, F (h u s)
  have mul (u v : X) : f (u*v) = f u * f v := by
    have hh (s : S) : h (u*v) s = h u (a v * s) * h v s := by
      apply Subtype.ext
      exact Prod.ext rfl (show t (u*v) s = t u (a v * s) * t v s by simp [t,mul_assoc])
    unfold f
    simp only [hh,map_mul,Finset.prod_mul_distrib]
    congr 1
    exact Fintype.prod_equiv (Equiv.mulLeft (a v)) _ _ (fun _ => rfl)
  have bound (u : P) : F u ^ Fintype.card S = 1 := by
    obtain ⟨z,hz⟩ := full _ (rs a b ha) py (right a b u)
    let w : P := u*z.val⁻¹
    have wy : right a b w = 1 := by
      change right a b z.val = _ at hz
      simp [w,hz]
    have wx : a w.val.1 = 1 := (show a w.val.1 = b (right a b w) from w.property).trans
      (by rw [wy,map_one])
    have eq (s : S) : h w.val.1 s = w := by
      apply Subtype.ext
      exact Prod.ext rfl (show t w.val.1 s = right a b w by simp [t,wx,wy])
    have e : f w.val.1 = 1 := Abelianization.commutator_subset_ker
      (MonoidHom.mk' f mul) (show w.val.1 ∈ commutator X by rw [px]; trivial)
    have ez : F z.val = 1 := Abelianization.commutator_subset_ker F z.property
    unfold f at e
    simp only [eq,Finset.prod_const,Finset.card_univ] at e
    simpa [w,ez] using e
  have exp (x : Abelianization P) : x ^ Fintype.card S = 1 := by
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (commutator P) x
    exact bound u
  have : Group.FG (Abelianization P) := Group.fg_of_surjective (QuotientGroup.mk'_surjective (commutator P))
  have : Finite (Abelianization P) := Nat.finite_of_card_ne_zero
    (ne_zero_of_dvd_ne_zero (pow_ne_zero _ Fintype.card_ne_zero)
      (card_dvd_exponent_pow_rank' _ exp))
  have : (commutator P).FiniteIndex := by
    rw [← Abelianization.ker_of]
    exact finiteIndex_ker F
  infer_instance
end Seed

namespace Seed
open Function Subgroup
variable {G : Type} [Group G] {l q k : ℕ}

structure Wing (l q k : ℕ) (x y t : G) : Prop where
  xp : x^l = 1
  yp : y^l = 1
  tp : t^q = 1
  xy : x*y = y*x
  xt : x*t*x⁻¹ = t^k
  ty : (t*y)^q = 1
  rot : ∀ i : Fin q, Commute y (t^i.val*y*(t^i.val)⁻¹)

lemma supDvd (U V : Subgroup G) (h : U ≤ normalizer (V : Set G)) :
    Nat.card ↥(U ⊔ V) ∣ Nat.card U * Nat.card V := by
  have := Subgroup.normal_subgroupOf_of_le_normalizer h
  have : (V.subgroupOf (U ⊔ V)).Normal := (normal_subgroupOf_iff_le_normalizer le_sup_right).mpr (sup_le h V.le_normalizer)
  have e : V.relIndex U = V.relIndex (U ⊔ V) :=
    Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalizerQuotient U V h).toEquiv
  have eq : Nat.card ↥(U ⊔ V) = V.relIndex (U ⊔ V) * Nat.card V := by
    rw [relIndex,← Nat.card_congr (subgroupOfEquivOfLe (show V ≤ U ⊔ V from le_sup_right)).toEquiv]
    exact (index_mul_card _).symm
  rw [eq,← e]
  exact Nat.mul_dvd_mul (relIndex_dvd_card _ _) dvd_rfl

def edge (x y : G) := zpowers x ⊔ zpowers y

lemma normGen [Finite G] {x : G} {K : Subgroup G} {s : Set G}
    (hs : closure s = K) (h : ∀ y ∈ s, x*y*x⁻¹ ∈ K) : x ∈ normalizer (K : Set G) := by
  apply mem_normalizer_fintype
  have le : K.map (MulAut.conj x).toMonoidHom ≤ K := by
    rw [← hs,MonoidHom.map_closure,closure_le,hs]
    rintro _ ⟨y,hy,rfl⟩
    exact h y hy
  exact fun y hy => le ⟨y,hy,rfl⟩

lemma normCyc [Finite G] {x y : G} {K : Subgroup G}
    (h : x*y*x⁻¹ ∈ K) : (zpowers y).map (MulAut.conj x).toMonoidHom ≤ K := by
  rw [map_le_iff_le_comap,zpowers_le]
  exact h

lemma edgeP [Finite G] {x y : G} (xp : x^l = 1) (yp : y^l = 1) (xy : x*y=y*x) :
    IsPGroup l (edge x y) := by
  have h : zpowers x ≤ normalizer (zpowers y : Set G) := by
    rw [zpowers_le]
    apply mem_normalizer_fintype
    intro z hz
    exact normCyc (K := zpowers y) (x := x) (y := y)
      (by rw [xy,mul_inv_cancel_right];exact mem_zpowers y) ⟨z,hz,rfl⟩
  apply IsPGroup.of_card_dvd_pow (n := 2)
  refine (supDvd _ _ h).trans ?_
  rw [Nat.card_zpowers,Nat.card_zpowers,pow_two]
  exact Nat.mul_dvd_mul (orderOf_dvd_of_pow_eq_one xp) (orderOf_dvd_of_pow_eq_one yp)

def vertex (x y t : G) := zpowers x ⊔ (zpowers t ⊔ closure (Set.range
    (fun i : ℕ => t^i*y*(t^i)⁻¹)))

lemma vertexCard [Finite G] [Fact l.Prime] {x y t : G} (w : Wing l q k x y t)
    (hq : 0 < q) {b : ℕ} (co : Nat.Coprime (l*q) b) :
    Nat.Coprime (Nat.card (vertex x y t)) b := by
  let z (i : ℕ) := t^i*y*(t^i)⁻¹
  let V := closure (Set.range z)
  have zm (i : ℕ) : z i ∈ V := subset_closure ⟨i,rfl⟩
  have cz (i : ℕ) : Commute y (z i) := by
    have h := w.rot ⟨i%q,Nat.mod_lt i hq⟩
    simpa only [z,pow_mod_orderOf,show t^(i%q) = t^i by
      conv => rhs; rw [← Nat.mod_add_div i q,pow_add,pow_mul,w.tp,one_pow,mul_one]] using h
  have ct : t ∈ normalizer (V : Set G) := by
    apply normGen (s := Set.range z) rfl
    rintro _ ⟨i,rfl⟩
    convert zm (i+1) using 1
    simp [z,pow_succ',mul_assoc]
  have cx : x ∈ normalizer (V : Set G) := by
    apply normGen (s := Set.range z) rfl
    rintro _ ⟨i,rfl⟩
    change MulAut.conj x (z i) ∈ V
    have et : MulAut.conj x t = t^k := w.xt
    have ey : MulAut.conj x y = y := by rw [MulAut.conj_apply,w.xy,mul_inv_cancel_right]
    simpa only [z,map_mul,map_inv,map_pow,et,ey,← pow_mul] using
      (show MulAut.conj x (z i) ∈ V by
        unfold z
        rw [map_mul,map_mul,map_inv,map_pow,et,ey,← pow_mul];exact zm _)
  have cy : ∀ u ∈ V, Commute y u := by
    intro u hu
    induction hu using Subgroup.closure_induction with
    | mem v hv => obtain ⟨i,rfl⟩ := hv; exact cz i
    | one => exact Commute.one_right _
    | mul _ _ _ _ ha hb => exact ha.mul_right hb
    | inv _ _ ha => exact ha.inv_right
  have czu (i : ℕ) (u : G) (hu : u ∈ V) : Commute (z i) u := by
    have h := cy _ ((mem_normalizer_iff.mp ((normalizer (V : Set G)).inv_mem
      ((normalizer (V : Set G)).pow_mem ct i)) u).mp hu)
    have d := h.map (MulAut.conj (t^i))
    simp only [MulAut.conj_apply,inv_inv,mul_assoc,mul_inv_cancel,mul_one,mul_inv_cancel_left] at d
    simpa only [z,mul_assoc] using d
  have pow (u : G) (hu : u ∈ V) : u^l = 1 := by
    induction hu using Subgroup.closure_induction with
    | mem a ha => obtain ⟨i,rfl⟩ := ha; simp [z,conj_pow,w.yp]
    | one => exact one_pow _
    | inv _ _ ha => rw [inv_pow,ha,inv_one]
    | mul a b ha hb ia ib =>
      have ab : Commute a b := by
        clear ia
        induction ha using Subgroup.closure_induction with
        | mem v hv => obtain ⟨i,rfl⟩ := hv; exact czu i b hb
        | one => exact Commute.one_left _
        | mul _ _ _ _ h j => exact h.mul_left j
        | inv _ _ h => exact h.inv_left
      rw [ab.mul_pow,ia,ib,one_mul]
  have pv : IsPGroup l V := fun u => ⟨1,by rw [pow_one]; exact Subtype.ext (pow _ u.property)⟩
  obtain ⟨r,er⟩ := IsPGroup.iff_card.mp pv
  have n : zpowers x ≤ normalizer (↑(zpowers t ⊔ V) : Set G) := by
    rw [zpowers_le]
    apply mem_normalizer_fintype
    have e : (zpowers t ⊔ V).map (MulAut.conj x).toMonoidHom ≤ zpowers t ⊔ V := by
      rw [Subgroup.map_sup]
      exact sup_le_sup (normCyc (by rw [w.xt];exact pow_mem (mem_zpowers _) _))
        (mem_normalizer_iff_map_conj_eq.mp cx).le
    exact fun u hu => e ⟨u,hu,rfl⟩
  apply Nat.Coprime.coprime_dvd_left (supDvd _ _ n)
  rw [Nat.card_zpowers]
  have cl := co.coprime_dvd_left (dvd_mul_right l q)
  refine (cl.coprime_dvd_left (orderOf_dvd_of_pow_eq_one w.xp)).mul_left ?_
  apply Nat.Coprime.coprime_dvd_left (supDvd _ _ (zpowers_le.mpr ct))
  rw [Nat.card_zpowers,er]
  exact ((co.coprime_dvd_left (dvd_mul_left q l)).coprime_dvd_left
    (orderOf_dvd_of_pow_eq_one w.tp)).mul_left (cl.pow_left _)
end Seed

namespace Seed
open Function Subgroup
variable {G E : Type} [Group G] [Group E] {l q k : ℕ}
lemma sectionOf [Finite E] [Finite G] (p : E →* G) (hp : Surjective p)
    (hc : Nat.Coprime (Nat.card p.ker) (Nat.card G)) :
    ∃ f : G →* E, ∀ x, p (f x) = x := by
  have h : Nat.Coprime (Nat.card p.ker) p.ker.index := by
    rw [index_ker,MonoidHom.range_eq_top.mpr hp,card_top]
    exact hc
  obtain ⟨L,hL⟩ := exists_right_complement'_of_coprime h
  let r := p.comp L.subtype
  have sur : Surjective r := by
    intro x
    obtain ⟨y,rfl⟩ := hp x
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup_of_normal_left.mp
      (show y ∈ p.ker ⊔ L by rw [hL.sup_eq_top];trivial)
    exact ⟨⟨b,hb⟩,by rw [map_mul,MonoidHom.mem_ker.mp ha,one_mul];rfl⟩
  have inj : Injective r := by
    apply (MonoidHom.ker_eq_bot_iff r).mp
    apply eq_bot_iff.mpr
    intro x hx
    exact Subtype.ext (show x.val ∈ (⊥ : Subgroup E) from
      hL.disjoint.le_bot (show x.val ∈ p.ker ⊓ L from ⟨hx,x.property⟩))
  let f := MulEquiv.ofBijective r ⟨inj,sur⟩
  exact ⟨L.subtype.comp f.symm.toMonoidHom,fun x => f.apply_symm_apply x⟩

lemma splitOver [Finite E] [Finite G] (p : E →* G) (hp : Surjective p)
    (V : Subgroup G) (hc : Nat.Coprime (Nat.card V) (Nat.card p.ker)) :
    ∃ f : V →* E, ∀ x, p (f x) = x.val := by
  let W := V.comap p
  let r := (p.comp W.subtype).codRestrict V (fun x => x.property)
  have hr : Surjective r := by
    intro v
    obtain ⟨x,hx⟩ := hp v.val
    exact ⟨⟨x,show p x ∈ V from hx.symm ▸ v.property⟩,Subtype.ext hx⟩
  have le : r.ker.map W.subtype ≤ p.ker := by
    rintro _ ⟨x,hx,rfl⟩
    exact congrArg Subtype.val (show r x = 1 from hx)
  have cd := card_dvd_of_le le
  rw [Nat.card_congr (equivMapOfInjective r.ker W.subtype W.subtype_injective).symm.toEquiv] at cd
  exact sectionOf r hr (hc.symm.coprime_dvd_left cd) |>.elim fun f hf =>
    ⟨W.subtype.comp f,fun x => congrArg Subtype.val (hf x)⟩

lemma agree [Finite E] (p : E →* G) {D : Type} [Group D] [Fact l.Prime]
    (d : IsPGroup l D) (co : Nat.Coprime l (Nat.card p.ker))
    (f g : D →* E) (h : ∀ x, p (f x) = p (g x)) :
    ∃ z : p.ker, ∀ x, z.val * g x * z.val⁻¹ = f x := by
  let act (x : D) (z : p.ker) : p.ker :=
    ⟨f x * z.val * (g x)⁻¹,by
      rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,MonoidHom.mem_ker.mp z.property,h]
      simp⟩
  let a : MulAction D p.ker :=
    { smul := act
      one_smul := fun z => Subtype.ext (show f 1 * z.val * (g 1)⁻¹ = z.val by simp)
      mul_smul := fun x y z => Subtype.ext (show f (x*y)*z.val*(g (x*y))⁻¹ =
        f x*(f y*z.val*(g y)⁻¹)*(g x)⁻¹ by simp [mul_assoc]) }
  obtain ⟨z,hz⟩ := d.nonempty_fixed_point_of_prime_not_dvd_card p.ker
    ((Fact.out : Nat.Prime l).coprime_iff_not_dvd.mp co)
  refine ⟨z,fun x => ?_⟩
  have e : f x * z.val * (g x)⁻¹ = z.val := congrArg Subtype.val (show act x z = z from hz x)
  exact (mul_inv_eq_iff_eq_mul.mpr (mul_inv_eq_iff_eq_mul.mp e).symm)

lemma edgeMem (x y t : G) : edge x y ≤ vertex x y t := by
  apply sup_le le_sup_left
  apply le_trans _ (le_sup_right (a := zpowers x))
  apply le_trans _ le_sup_right
  rw [zpowers_le]
  exact subset_closure ⟨0,by simp⟩

lemma liftPair [Finite E] [Finite G] [Fact l.Prime] {x y t u : G}
    (w : Wing l q k x y t) (w' : Wing l q k y x u) (hq : 0 < q)
    (p : E →* G) (hp : Surjective p) (co : Nat.Coprime (l*q) (Nat.card p.ker)) :
    ∃ (f : vertex x y t →* E) (g : vertex y x u →* E),
    (∀ i, p (f i) = i.val) ∧ (∀ i, p (g i) = i.val) ∧
    ∀ i : edge x y, f (inclusion (edgeMem x y t) i) =
      g (inclusion (show edge x y ≤ vertex y x u by rw [edge,sup_comm];exact edgeMem y x u) i) := by
  obtain ⟨f,hf⟩ := splitOver p hp _ (vertexCard w hq co)
  obtain ⟨g,hg⟩ := splitOver p hp _ (vertexCard w' hq co)
  have h : edge x y ≤ vertex y x u := by rw [edge,sup_comm];exact edgeMem y x u
  obtain ⟨z,hz⟩ := agree p (edgeP w.xp w.yp w.xy)
    (co.coprime_dvd_left (dvd_mul_right _ _))
    (f.comp (inclusion (edgeMem x y t))) (g.comp (inclusion h)) (fun i =>
    (hf _).trans (hg (inclusion h i)).symm)
  refine ⟨f,(MulAut.conj z.val).toMonoidHom.comp g,hf,fun i => ?_,fun i => (hz i).symm⟩
  change p (z.val * g i * z.val⁻¹) = _
  rw [map_mul,map_mul,map_inv,MonoidHom.mem_ker.mp z.property,hg];simp
end Seed

namespace Seed
open Function Subgroup
variable {G E : Type} [Group G] [Group E] {l q k : ℕ}

def Leg (l q k : ℕ) (x y t : G) : Prop :=
  x^l = 1 ∧ t^q = 1 ∧ x*t*x⁻¹ = t^k ∧ (t*y)^q = 1

lemma legImage {x y t : G} (w : Wing l q k x y t) (f : vertex x y t →* E)
    (hx : x ∈ vertex x y t) (hy : y ∈ vertex x y t) (ht : t ∈ vertex x y t) :
    Leg l q k (f ⟨x,hx⟩) (f ⟨y,hy⟩) (f ⟨t,ht⟩) := by
  unfold Leg
  simp only [← map_pow,← map_mul,← map_inv]
  exact ⟨(congrArg f (Subtype.ext w.xp)).trans (map_one f),
    (congrArg f (Subtype.ext w.tp)).trans (map_one f),
    congrArg f (Subtype.ext w.xt),(congrArg f (Subtype.ext w.ty)).trans (map_one f)⟩

abbrev Key := Bool × Bool
def pair (x y t u : G) : Key → G
  | (false,false) => x
  | (true,false) => y
  | (false,true) => t
  | (true,true) => u

def Laws (l q k : ℕ) (v : Key → G) : Prop :=
  ∀ i : Bool, Leg l q k (v (i,false)) (v (!i,false)) (v (i,true))

def rels (l q k : ℕ) := {r : FreeGroup Key | ∀ (G : Type) [Group G] (v : Key → G),
  Laws l q k v → FreeGroup.lift v r = 1}
abbrev Src (l q k : ℕ) := PresentedGroup (rels l q k)
instance fgSrc : Group.FG (Src l q k) :=
  Group.fg_iff.mpr ⟨_,PresentedGroup.closure_range_of _,Set.finite_range _⟩

def send (v : Key → G) (h : Laws l q k v) : Src l q k →* G :=
  PresentedGroup.toGroup (f := v) (fun _ hr => hr G v h)

lemma sendOf (v : Key → G) (h : Laws l q k v) (i : Key) :
    send v h (PresentedGroup.of i) = v i := PresentedGroup.toGroup.of _

lemma internal : Laws l q k (PresentedGroup.of (rels := rels l q k)) := by
  intro i
  unfold Leg PresentedGroup.of
  simp only [← map_mul,← map_inv,← map_pow]
  refine ⟨PresentedGroup.one_of_mem ?_,PresentedGroup.one_of_mem ?_,?_,PresentedGroup.one_of_mem ?_⟩
  · intro G _ v h
    simpa using (h i).1
  · intro G _ v h
    simpa using (h i).2.1
  · apply mul_inv_eq_one.mp
    rw [← map_inv,← map_mul]
    apply PresentedGroup.one_of_mem
    intro G _ v h
    simp only [map_mul,map_pow,map_inv,FreeGroup.lift_apply_of,(h i).2.2.1,mul_inv_cancel]
  · intro G _ v h
    simpa using (h i).2.2.2

lemma srcPerfect (co : Nat.Coprime l q) (hk : Nat.Coprime (k-1) q) (pos : 0 < k) :
    commutator (Src l q k) = ⊤ := by
  let f : Src l q k →* Abelianization (Src l q k) := Abelianization.of
  let v (i : Key) := f (PresentedGroup.of i)
  have h (i : Bool) : Leg l q k (v (i,false)) (v (!i,false)) (v (i,true)) := by
    obtain ⟨e,r,s,z⟩ := internal (l := l) (q := q) (k := k) i
    unfold Leg v
    simp only [← map_mul,← map_inv,← map_pow,e,r,s,z,map_one,true_and]
  have t (i : Bool) : v (i,true) = 1 := by
    obtain ⟨_,e,r,_⟩ := h i
    rw [mul_comm,inv_mul_cancel_left] at r
    have eq : v (i,true)^(k-1) = 1 := by
      apply mul_left_cancel (a := v (i,true))
      rw [← pow_succ',Nat.sub_add_cancel pos,mul_one]
      exact r.symm
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one
      (hk.gcd_eq_one ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one eq) (orderOf_dvd_of_pow_eq_one e) :
        orderOf (v (i,true)) ∣ 1))
  have x (i : Bool) : v (i,false) = 1 := by
    have e := (h (!i)).2.2.2
    rw [t,one_mul,Bool.not_not] at e
    have d := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (h i).1) (orderOf_dvd_of_pow_eq_one e)
    rw [co.gcd_eq_one] at d
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one d)
  apply top_unique
  intro g _
  apply PresentedGroup.generated_by
  rintro ⟨i,j⟩
  rw [← Abelianization.ker_of]
  cases j
  · exact x i
  · exact t i

def Lifts (d : ℕ) (a : G →* E) : Prop := ∀ (B : Type) [Group B] [Finite B]
    (p : B →* E), Surjective p → Nat.Coprime d (Nat.card p.ker) →
    ∃ f : G →* B, p.comp f = a

lemma build [Finite G] [Fact l.Prime] {x y t u : G}
    (w : Wing l q k x y t) (w' : Wing l q k y x u) (hq : 0 < q) (hne : x ≠ 1) :
    ∃ a : Src l q k →* G, (∃ z, a z ≠ 1) ∧ Lifts (l*q) a := by
  have base : Laws l q k (pair x y t u) := by
    rintro (_|_)
    · exact ⟨w.xp,w.tp,w.xt,w.ty⟩
    · exact ⟨w'.xp,w'.tp,w'.xt,w'.ty⟩
  refine ⟨send _ base,⟨PresentedGroup.of (false,false),by rw [sendOf];exact hne⟩,?_⟩
  intro E _ _ p hp co
  obtain ⟨f,g,hf,hg,he⟩ := liftPair w w' hq p hp co
  have xe : x ∈ edge x y := Subgroup.mem_sup_left (mem_zpowers x)
  have ye : y ∈ edge x y := Subgroup.mem_sup_right (mem_zpowers y)
  have xv := edgeMem x y t xe
  have yv := edgeMem x y t ye
  have tv : t ∈ vertex x y t := Subgroup.mem_sup_right (Subgroup.mem_sup_left (mem_zpowers t))
  have xu : x ∈ vertex y x u := edgeMem y x u (Subgroup.mem_sup_right (mem_zpowers x))
  have yu : y ∈ vertex y x u := edgeMem y x u (Subgroup.mem_sup_left (mem_zpowers y))
  have uu : u ∈ vertex y x u := Subgroup.mem_sup_right (Subgroup.mem_sup_left (mem_zpowers u))
  let v := pair (f ⟨x,xv⟩) (f ⟨y,yv⟩) (f ⟨t,tv⟩) (g ⟨u,uu⟩)
  have ee : Laws l q k v := by
    rintro (_|_)
    · exact legImage w f xv yv tv
    · have ex : f ⟨x,xv⟩ = g ⟨x,xu⟩ := he ⟨x,xe⟩
      have ey : f ⟨y,yv⟩ = g ⟨y,yu⟩ := he ⟨y,ye⟩
      change Leg l q k (f ⟨y,yv⟩) (f ⟨x,xv⟩) (g ⟨u,uu⟩)
      rw [ex,ey]
      exact legImage w' g yu xu uu
  refine ⟨send _ ee,?_⟩
  apply PresentedGroup.ext
  rintro ⟨i,j⟩
  rw [MonoidHom.comp_apply,sendOf,sendOf]
  cases i <;> cases j <;> simp [v,pair,hf,hg]
end Seed

namespace Seed
open Equiv Equiv.Perm
abbrev P21 := Equiv.Perm (Fin 21)
def x2 : P21 where
  toFun := fun i => match i.val with
    | 0 => 0
    | 1 => 1
    | 2 => 8
    | 3 => 9
    | 4 => 6
    | 5 => 7
    | 6 => 4
    | 7 => 5
    | 8 => 2
    | 9 => 3
    | 10 => 10
    | 11 => 11
    | 12 => 12
    | 13 => 13
    | 14 => 14
    | 15 => 15
    | 16 => 16
    | 17 => 17
    | 18 => 18
    | 19 => 19
    | 20 => 20
    | _ => 0
  invFun := fun i => match i.val with
    | 0 => 0
    | 1 => 1
    | 2 => 8
    | 3 => 9
    | 4 => 6
    | 5 => 7
    | 6 => 4
    | 7 => 5
    | 8 => 2
    | 9 => 3
    | 10 => 10
    | 11 => 11
    | 12 => 12
    | 13 => 13
    | 14 => 14
    | 15 => 15
    | 16 => 16
    | 17 => 17
    | 18 => 18
    | 19 => 19
    | 20 => 20
    | _ => 0
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

def y2 : P21 where
  toFun := fun i => match i.val with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 2
    | 4 => 5
    | 5 => 4
    | 6 => 7
    | 7 => 6
    | 8 => 9
    | 9 => 8
    | 10 => 10
    | 11 => 11
    | 12 => 12
    | 13 => 13
    | 14 => 14
    | 15 => 15
    | 16 => 16
    | 17 => 17
    | 18 => 18
    | 19 => 19
    | 20 => 20
    | _ => 0
  invFun := fun i => match i.val with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 2
    | 4 => 5
    | 5 => 4
    | 6 => 7
    | 7 => 6
    | 8 => 9
    | 9 => 8
    | 10 => 10
    | 11 => 11
    | 12 => 12
    | 13 => 13
    | 14 => 14
    | 15 => 15
    | 16 => 16
    | 17 => 17
    | 18 => 18
    | 19 => 19
    | 20 => 20
    | _ => 0
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

def t2 : P21 where
  toFun := fun i => match i.val with
    | 0 => 2
    | 1 => 3
    | 2 => 4
    | 3 => 5
    | 4 => 6
    | 5 => 7
    | 6 => 8
    | 7 => 9
    | 8 => 0
    | 9 => 1
    | 10 => 10
    | 11 => 11
    | 12 => 12
    | 13 => 13
    | 14 => 14
    | 15 => 15
    | 16 => 16
    | 17 => 17
    | 18 => 18
    | 19 => 19
    | 20 => 20
    | _ => 0
  invFun := fun i => match i.val with
    | 0 => 8
    | 1 => 9
    | 2 => 0
    | 3 => 1
    | 4 => 2
    | 5 => 3
    | 6 => 4
    | 7 => 5
    | 8 => 6
    | 9 => 7
    | 10 => 10
    | 11 => 11
    | 12 => 12
    | 13 => 13
    | 14 => 14
    | 15 => 15
    | 16 => 16
    | 17 => 17
    | 18 => 18
    | 19 => 19
    | 20 => 20
    | _ => 0
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

def u2 : P21 where
  toFun := fun i => match i.val with
    | 0 => 2
    | 1 => 8
    | 2 => 4
    | 3 => 0
    | 4 => 5
    | 5 => 3
    | 6 => 7
    | 7 => 9
    | 8 => 6
    | 9 => 1
    | 10 => 10
    | 11 => 11
    | 12 => 12
    | 13 => 13
    | 14 => 14
    | 15 => 15
    | 16 => 16
    | 17 => 17
    | 18 => 18
    | 19 => 19
    | 20 => 20
    | _ => 0
  invFun := fun i => match i.val with
    | 0 => 3
    | 1 => 9
    | 2 => 0
    | 3 => 5
    | 4 => 2
    | 5 => 4
    | 6 => 8
    | 7 => 6
    | 8 => 1
    | 9 => 7
    | 10 => 10
    | 11 => 11
    | 12 => 12
    | 13 => 13
    | 14 => 14
    | 15 => 15
    | 16 => 16
    | 17 => 17
    | 18 => 18
    | 19 => 19
    | 20 => 20
    | _ => 0
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

set_option maxHeartbeats 2000000 in
lemma checkx2 : Wing 2 5 4 x2 y2 t2 := by
  constructor
  · apply Equiv.Perm.ext; decide
  · apply Equiv.Perm.ext; decide
  · apply Equiv.Perm.ext; decide
  · apply Equiv.Perm.ext; decide
  · apply Equiv.Perm.ext; decide
  · apply Equiv.Perm.ext; decide
  · suffices ∀ i : Fin 5, ∀ j : Fin 21,
        (y2*(t2^i.val*y2*(t2^i.val)⁻¹)) j =
        ((t2^i.val*y2*(t2^i.val)⁻¹)*y2) j from
      fun i => Equiv.Perm.ext (this i)
    decide

set_option maxHeartbeats 2000000 in
lemma checky2 : Wing 2 5 4 y2 x2 u2 := by
  constructor
  · apply Equiv.Perm.ext; decide
  · apply Equiv.Perm.ext; decide
  · apply Equiv.Perm.ext; decide
  · apply Equiv.Perm.ext; decide
  · apply Equiv.Perm.ext; decide
  · apply Equiv.Perm.ext; decide
  · suffices ∀ i : Fin 5, ∀ j : Fin 21,
        (x2*(u2^i.val*x2*(u2^i.val)⁻¹)) j =
        ((u2^i.val*x2*(u2^i.val)⁻¹)*x2) j from
      fun i => Equiv.Perm.ext (this i)
    decide

def x3 : P21 where
  toFun := fun i => match i.val with
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | 3 => 6
    | 4 => 7
    | 5 => 8
    | 6 => 12
    | 7 => 13
    | 8 => 14
    | 9 => 18
    | 10 => 19
    | 11 => 20
    | 12 => 3
    | 13 => 4
    | 14 => 5
    | 15 => 9
    | 16 => 10
    | 17 => 11
    | 18 => 15
    | 19 => 16
    | 20 => 17
    | _ => 0
  invFun := fun i => match i.val with
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | 3 => 12
    | 4 => 13
    | 5 => 14
    | 6 => 3
    | 7 => 4
    | 8 => 5
    | 9 => 15
    | 10 => 16
    | 11 => 17
    | 12 => 6
    | 13 => 7
    | 14 => 8
    | 15 => 18
    | 16 => 19
    | 17 => 20
    | 18 => 9
    | 19 => 10
    | 20 => 11
    | _ => 0
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

def y3 : P21 where
  toFun := fun i => match i.val with
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | 3 => 4
    | 4 => 5
    | 5 => 3
    | 6 => 7
    | 7 => 8
    | 8 => 6
    | 9 => 11
    | 10 => 9
    | 11 => 10
    | 12 => 13
    | 13 => 14
    | 14 => 12
    | 15 => 17
    | 16 => 15
    | 17 => 16
    | 18 => 20
    | 19 => 18
    | 20 => 19
    | _ => 0
  invFun := fun i => match i.val with
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | 3 => 5
    | 4 => 3
    | 5 => 4
    | 6 => 8
    | 7 => 6
    | 8 => 7
    | 9 => 10
    | 10 => 11
    | 11 => 9
    | 12 => 14
    | 13 => 12
    | 14 => 13
    | 15 => 16
    | 16 => 17
    | 17 => 15
    | 18 => 19
    | 19 => 20
    | 20 => 18
    | _ => 0
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

def t3 : P21 where
  toFun := fun i => match i.val with
    | 0 => 3
    | 1 => 4
    | 2 => 5
    | 3 => 6
    | 4 => 7
    | 5 => 8
    | 6 => 9
    | 7 => 10
    | 8 => 11
    | 9 => 12
    | 10 => 13
    | 11 => 14
    | 12 => 15
    | 13 => 16
    | 14 => 17
    | 15 => 18
    | 16 => 19
    | 17 => 20
    | 18 => 0
    | 19 => 1
    | 20 => 2
    | _ => 0
  invFun := fun i => match i.val with
    | 0 => 18
    | 1 => 19
    | 2 => 20
    | 3 => 0
    | 4 => 1
    | 5 => 2
    | 6 => 3
    | 7 => 4
    | 8 => 5
    | 9 => 6
    | 10 => 7
    | 11 => 8
    | 12 => 9
    | 13 => 10
    | 14 => 11
    | 15 => 12
    | 16 => 13
    | 17 => 14
    | 18 => 15
    | 19 => 16
    | 20 => 17
    | _ => 0
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

def u3 : P21 where
  toFun := fun i => match i.val with
    | 0 => 3
    | 1 => 6
    | 2 => 12
    | 3 => 4
    | 4 => 9
    | 5 => 10
    | 6 => 7
    | 7 => 15
    | 8 => 16
    | 9 => 5
    | 10 => 11
    | 11 => 0
    | 12 => 13
    | 13 => 18
    | 14 => 19
    | 15 => 8
    | 16 => 17
    | 17 => 1
    | 18 => 14
    | 19 => 20
    | 20 => 2
    | _ => 0
  invFun := fun i => match i.val with
    | 0 => 11
    | 1 => 17
    | 2 => 20
    | 3 => 0
    | 4 => 3
    | 5 => 9
    | 6 => 1
    | 7 => 6
    | 8 => 15
    | 9 => 4
    | 10 => 5
    | 11 => 10
    | 12 => 2
    | 13 => 12
    | 14 => 18
    | 15 => 7
    | 16 => 8
    | 17 => 16
    | 18 => 13
    | 19 => 14
    | 20 => 19
    | _ => 0
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

set_option maxHeartbeats 2000000 in
lemma checkx3 : Wing 3 7 2 x3 y3 t3 := by
  constructor
  · apply Equiv.Perm.ext; decide
  · apply Equiv.Perm.ext; decide
  · apply Equiv.Perm.ext; decide
  · apply Equiv.Perm.ext; decide
  · apply Equiv.Perm.ext; decide
  · apply Equiv.Perm.ext; decide
  · suffices ∀ i : Fin 7, ∀ j : Fin 21,
        (y3*(t3^i.val*y3*(t3^i.val)⁻¹)) j =
        ((t3^i.val*y3*(t3^i.val)⁻¹)*y3) j from
      fun i => Equiv.Perm.ext (this i)
    decide

set_option maxHeartbeats 2000000 in
lemma checky3 : Wing 3 7 2 y3 x3 u3 := by
  constructor
  · apply Equiv.Perm.ext; decide
  · apply Equiv.Perm.ext; decide
  · apply Equiv.Perm.ext; decide
  · apply Equiv.Perm.ext; decide
  · apply Equiv.Perm.ext; decide
  · apply Equiv.Perm.ext; decide
  · suffices ∀ i : Fin 7, ∀ j : Fin 21,
        (x3*(u3^i.val*x3*(u3^i.val)⁻¹)) j =
        ((u3^i.val*x3*(u3^i.val)⁻¹)*x3) j from
      fun i => Equiv.Perm.ext (this i)
    decide

end Seed

namespace Seed
open Function Subgroup Monoid Equiv Equiv.Perm
variable {G S : Type} [Group G] [Group S] {l q k : ℕ}

def HasSource (S : Type) [Group S] (d : ℕ) : Prop :=
  ∃ (A : Type) (_ : Group A), Group.FG A ∧ commutator A = ⊤ ∧
    ∃ a : A →* S, Surjective a ∧ Lifts d a

lemma grow [Finite S] [IsSimpleGroup S] [Group.FG G] (pg : commutator G = ⊤)
    {d : ℕ} (a : G →* S) (nonzero : ∃ z, a z ≠ 1) (h : Lifts d a) :
    HasSource S d := by
  let F : S → Type := fun _ => G
  let e (i : S) := CoprodI.of (M := F) (i := i)
  have span : (⨆ i, (e i).range) = ⊤ := by
    rw [← CoprodI.range_eq_iSup F, CoprodI.lift_of']
    exact MonoidHom.range_eq_top.mpr surjective_id
  let maps (s : S) := (MulAut.conj s).toMonoidHom.comp a
  let A := CoprodI.lift (M := F) maps
  refine ⟨CoprodI F,inferInstance,?_,?_,A,?_,?_⟩
  · obtain ⟨s,hs,fs⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
    refine Group.fg_iff.mpr ⟨⋃ i, e i '' s, ?_, Set.finite_iUnion fun i => fs.image (e i)⟩
    apply top_unique
    rw [← span]
    refine iSup_le fun i => ?_
    change (e i : G →* _).range ≤ _
    rw [MonoidHom.range_eq_map, ← hs, MonoidHom.map_closure]
    exact closure_mono (Set.subset_iUnion (fun j => e j '' s) i)
  · apply top_unique
    rw [← span]
    refine iSup_le fun i => ?_
    change (e i : G →* _).range ≤ _
    rw [MonoidHom.range_eq_map, ← pg, map_commutator_eq, _root_.commutator_def]
    exact Subgroup.commutator_mono le_top le_top
  · obtain ⟨z,hz⟩ := nonzero
    have inc : normalClosure {a z} ≤ A.range := by
      apply (Subgroup.closure_le _).mpr
      intro v hv
      obtain ⟨x,hx,hv⟩ := Set.mem_iUnion₂.mp hv
      obtain ⟨g,hg⟩ := isConj_iff.mp (show IsConj x v from hv)
      change x = a z at hx
      subst x
      refine ⟨e g z,?_⟩
      rw [show A (e g z) = maps g z from CoprodI.lift_of maps z]
      exact hg
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (normalClosure {a z}) inferInstance with c|c
    · have hm : a z ∈ normalClosure {a z} := subset_normalClosure (Set.mem_singleton _)
      rw [c,mem_bot] at hm
      exact (hz hm).elim
    · rw [c] at inc
      exact MonoidHom.range_eq_top.mp (top_unique inc)
  · intro E _ _ p hp co
    obtain ⟨f,hf⟩ := h E p hp co
    choose r hr using hp
    let u (s : S) := (MulAut.conj (r s)).toMonoidHom.comp f
    refine ⟨CoprodI.lift (M := F) u,?_⟩
    apply CoprodI.ext_hom
    intro s
    rw [MonoidHom.comp_assoc,CoprodI.lift_comp_of]
    unfold A
    rw [CoprodI.lift_comp_of]
    refine MonoidHom.ext fun x => ?_
    change p (r s * f x * (r s)⁻¹) = s * a x * s⁻¹
    rw [map_mul,map_mul,map_inv,hr,← MonoidHom.comp_apply,hf]

abbrev Alt := alternatingGroup (Fin 21)

lemma onSub {x y t : Alt} (w : Wing l q k x.val y.val t.val) : Wing l q k x y t :=
  ⟨Subtype.ext w.xp,Subtype.ext w.yp,Subtype.ext w.tp,Subtype.ext w.xy,
   Subtype.ext w.xt,Subtype.ext w.ty,fun i => Subtype.ext (w.rot i).eq⟩

lemma permSource [Fact l.Prime] {x y t u : P21} (w : Wing l q k x y t)
    (w' : Wing l q k y x u) (hq : 0 < q) (hne : x ≠ 1)
    (co : Nat.Coprime l q) (hk : Nat.Coprime (k-1) q) (pos : 0 < k) :
    HasSource Alt (l*q) := by
  have base : Laws l q k (pair x y t u) := by
    rintro (_|_)
    · exact ⟨w.xp,w.tp,w.xt,w.ty⟩
    · exact ⟨w'.xp,w'.tp,w'.xt,w'.ty⟩
  have pf := srcPerfect co hk pos
  have alt (i : Key) : pair x y t u i ∈ Alt := by
    rw [mem_alternatingGroup,← sendOf _ base]
    exact Abelianization.commutator_subset_ker (sign.comp (send _ base))
      (show PresentedGroup.of i ∈ commutator (Src l q k) by rw [pf]; trivial)
  let X : Alt := ⟨x,alt (false,false)⟩
  let Y : Alt := ⟨y,alt (true,false)⟩
  let T : Alt := ⟨t,alt (false,true)⟩
  let U : Alt := ⟨u,alt (true,true)⟩
  have : IsSimpleGroup Alt := alternatingGroup.isSimpleGroup (by simp)
  obtain ⟨a,nz,ha⟩ := build (onSub (x := X) (y := Y) (t := T) w)
    (onSub (t := U) w') hq (fun e => hne (congrArg Subtype.val e))
  exact grow pf a nz ha

lemma ten : HasSource Alt 10 := by
  apply permSource checkx2 checky2 (by decide) _ (by decide) (by decide) (by decide)
  intro e
  exact (by decide : x2 2 ≠ (1 : P21) 2) (congrArg (fun a : P21 => a 2) e)

lemma twentyone : HasSource Alt 21 := by
  apply permSource checkx3 checky3 (by decide) _ (by decide) (by decide) (by decide)
  intro e
  exact (by decide : x3 3 ≠ (1 : P21) 3) (congrArg (fun a : P21 => a 3) e)
end Seed

namespace Seed
open Subgroup Function
variable {E S X Y : Type} [Group E] [Group S] [Group X] [Group Y]
theorem getNil [Finite E] (f : E →* S) (hf : Function.Surjective f) :
    ∃ U : Subgroup E, Function.Surjective (f.comp U.subtype) ∧ Group.IsNilpotent (f.comp U.subtype).ker := by
  classical
  let s := {H : Subgroup E | Function.Surjective (f.comp H.subtype)}
  have hs : s.Nonempty := by
    refine ⟨⊤,?_⟩
    intro y
    obtain ⟨x,hx⟩ := hf y
    exact ⟨⟨x,mem_top _⟩,hx⟩
  obtain ⟨U,hU,hm⟩ := Set.Finite.exists_minimalFor id s (Set.toFinite _) hs
  let g := f.comp U.subtype
  refine ⟨U,hU,?_⟩
  have small (M : Subgroup U) (hsur : Function.Surjective (g.comp M.subtype)) : M = ⊤ := by
    have hM : M.map U.subtype ∈ s := by
      intro y
      obtain ⟨x,hx⟩ := hsur y
      exact ⟨⟨x.val.val,⟨x.val,x.property,rfl⟩⟩,hx⟩
    have le : U ≤ M.map U.subtype := hm hM (map_subtype_le M)
    apply top_unique
    intro x _
    obtain ⟨z,hz,e⟩ := le x.property
    exact (show z = x from Subtype.ext e) ▸ hz
  have inc : g.ker ≤ frattini U := by
    simp only [frattini, Order.radical, le_iInf_iff]
    intro M hm'
    by_contra bad
    have eq : M ⊔ g.ker = ⊤ := hm'.2 _ (lt_of_le_not_ge le_sup_left (fun h => bad (le_sup_right.trans h)))
    apply hm'.1
    apply small
    intro y
    obtain ⟨x,hx⟩ := (show Function.Surjective g from hU) y
    have inc' : M ⊔ g.ker ≤ (M.map g).comap g :=
      sup_le (le_comap_map _ _) (by
        intro z hz
        change g z ∈ M.map g
        rw [show g z = 1 from hz]
        exact one_mem _)
    rw [eq] at inc'
    obtain ⟨u,hu,ee⟩ := inc' (mem_top x)
    exact ⟨⟨u,hu⟩,ee.trans hx⟩
  have := frattini_nilpotent (G := U)
  exact (Group.isNilpotent_congr (subgroupOfEquivOfLe inc)).mp (by infer_instance)

lemma killCop {G : Type} [Group G] {x : G} {m n : ℕ} (co : Nat.Coprime m n)
    (hm : x^m = 1) (hn : x^n = 1) : x = 1 := by
  have h := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hm) (orderOf_dvd_of_pow_eq_one hn)
  rw [co.gcd_eq_one] at h
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one h)

lemma torsionMul [Finite E] [Group.IsNilpotent E] {a b : ℕ}
    (co : Nat.Coprime a b) (card : Nat.card E = a*b)
    {x y : E} (hx : x^a = 1) (hy : y^a = 1) : (x*y)^a = 1 := by
  obtain ⟨e⟩ := ((Group.isNilpotent_of_finite_tfae (G := E)).out 0 4).mp (by infer_instance)
  apply e.symm.injective
  rw [map_pow,map_mul,map_one]
  funext p P
  let f := fun u : E => e.symm u p P
  have ax : (f x)^a = 1 := by
    change (e.symm x ^ a) p P = 1
    rw [← map_pow,hx,map_one]; rfl
  have ay : (f y)^a = 1 := by
    change (e.symm y ^ a) p P = 1
    rw [← map_pow,hy,map_one]; rfl
  change (f x * f y)^a = 1
  have : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  rcases Nat.coprime_or_dvd_of_prime (Fact.out : Nat.Prime p.val) a with h|h
  · obtain ⟨i,hi⟩ := P.isPGroup' (f x)
    obtain ⟨j,hj⟩ := P.isPGroup' (f y)
    rw [killCop (h.pow_left i) hi ax,killCop (h.pow_left j) hj ay,one_mul,one_pow]
  · have cb : Nat.Coprime p.val b := co.coprime_dvd_left h
    obtain ⟨i,hi⟩ := P.isPGroup' (f x * f y)
    have ht : (f x * f y)^(a*b) = 1 := by
      change (e.symm x p P * e.symm y p P) ^ (a*b) = 1
      change ((e.symm x * e.symm y) ^ (a*b)) p P = 1
      rw [← map_mul]
      rw [← map_pow,← card,pow_card_eq_one',map_one]; rfl
    exact killCop (cb.pow_left i) (by rw [← pow_mul,Nat.mul_comm,pow_mul,hi,one_pow])
      (by rw [← pow_mul,ht])

def part (K : Subgroup E) [Finite E] [Group.IsNilpotent K] (a b : ℕ)
    (co : Nat.Coprime a b) (card : Nat.card K = a*b) : Subgroup E where
  carrier := {x | x ∈ K ∧ x^a = 1}
  one_mem' := ⟨K.one_mem,one_pow a⟩
  inv_mem' := by
    intro x hx
    exact ⟨K.inv_mem hx.1,by rw [inv_pow,hx.2,inv_one]⟩
  mul_mem' := by
    intro x y hx hy
    refine ⟨K.mul_mem hx.1 hy.1,?_⟩
    exact congrArg Subtype.val (torsionMul co card (x := (⟨x,hx.1⟩ : K)) (y := ⟨y,hy.1⟩)
      (Subtype.ext hx.2) (Subtype.ext hy.2))

instance partNorm (K : Subgroup E) [K.Normal] [Finite E] [Group.IsNilpotent K] (a b : ℕ)
    (co : Nat.Coprime a b) (card : Nat.card K = a*b) : (part K a b co card).Normal where
  conj_mem := by
    intro x hx y
    exact ⟨Subgroup.Normal.conj_mem inferInstance x hx.1 y,by rw [conj_pow,hx.2]; simp⟩
lemma bez {a b : ℕ} (co : Nat.Coprime a b) (x : E) :
    (x^a)^(a.gcdA b) * (x^b)^(a.gcdB b) = x := by
  rw [← zpow_natCast x a,← zpow_natCast x b,← zpow_mul,← zpow_mul,← zpow_add,
    ← Nat.gcd_eq_gcd_ab,co.gcd_eq_one,Nat.cast_one,zpow_one]

lemma cardCo [Finite E] {n b : ℕ} (co : Nat.Coprime n b)
    (p : E →* S) (h : ∀ x, p x = 1 → x^b = 1) : Nat.Coprime n (Nat.card p.ker) := by
  apply Nat.coprime_of_dvd
  intro r hr hn hd
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' r hd
  have d := orderOf_dvd_of_pow_eq_one (show x ^ b = 1 from Subtype.ext (h x x.property))
  rw [hx] at d
  exact hr.coprime_iff_not_dvd.mp (co.coprime_dvd_left hn) d

lemma nilLift (m : X →* S) (n : Y →* S) (hm : Lifts 10 m) (hn : Lifts 21 n)
    [Finite E] (f : E →* S) (hf : Surjective f) [Group.IsNilpotent f.ker] :
    ∃ u : fib m n →* E, ∀ x, f (u x) = m x.val.1 := by
  obtain ⟨r,c,odd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.card_pos (α := f.ker)).ne' 2 (by decide)
  have cz : c ≠ 0 := fun h => odd (h ▸ dvd_zero _)
  obtain ⟨i,b,five,eq'⟩ := Nat.exists_eq_pow_mul_and_not_dvd cz 5 (by decide)
  let a := 2^r * 5^i
  have card : Nat.card f.ker = a*b := eq.trans (by rw [eq',← mul_assoc])
  have c2 := (Nat.prime_two.coprime_iff_not_dvd.mpr odd).coprime_dvd_right
    (show b ∣ c by rw [eq'];exact dvd_mul_left _ _)
  have c5 := (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr five
  have co : Nat.Coprime a b := (c2.pow_left r).mul_left (c5.pow_left i)
  have c10 : Nat.Coprime 10 b := c2.mul_left c5
  have c21 : Nat.Coprime 21 a := ((by decide : Nat.Coprime 21 2).pow_right r).mul_right
    ((by decide : Nat.Coprime 21 5).pow_right i)
  let A := part f.ker a b co card
  let B := part f.ker b a co.symm (card.trans (Nat.mul_comm _ _))
  let l := QuotientGroup.mk' A
  let t := QuotientGroup.mk' B
  let s := QuotientGroup.lift A f (by exact fun _ hx => hx.1)
  let v := QuotientGroup.lift B f (by exact fun _ hx => hx.1)
  have sl (x : E) : s (l x) = f x := rfl
  have vt (x : E) : v (t x) = f x := rfl
  have pow (x : E) (hx : f x = 1) : x^(a*b) = 1 := by
    have e : (⟨x,hx⟩ : f.ker)^Nat.card f.ker = 1 := pow_card_eq_one'
    rw [card] at e
    exact congrArg Subtype.val e
  have sa : Function.Surjective s := fun y => by
    obtain ⟨x,h⟩ := hf y
    exact ⟨l x,h⟩
  have vb : Function.Surjective v := fun y => by
    obtain ⟨x,h⟩ := hf y
    exact ⟨t x,h⟩
  have lt (x : E) (h : f x = 1) : l x ^ b = 1 := by
    rw [← map_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨f.ker.pow_mem h _,by rw [← pow_mul,Nat.mul_comm]; exact pow x h⟩
  have tt (x : E) (h : f x = 1) : t x ^ a = 1 := by
    rw [← map_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨f.ker.pow_mem h _,by rw [← pow_mul]; exact pow x h⟩
  obtain ⟨u,eu⟩ := hm _ s sa (cardCo c10 s (by
    intro z
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective A z
    exact lt x))
  obtain ⟨w,ew⟩ := hn _ v vb (cardCo c21 v (by
    intro z
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective B z
    exact tt x))
  have hu (x : X) : s (u x) = m x := DFunLike.congr_fun eu x
  have hw (y : Y) : v (w y) = n y := DFunLike.congr_fun ew y
  have inj (x y : E) (h : l x = l y) (k : t x = t y) : x = y := by
    have ha : x⁻¹*y ∈ A := QuotientGroup.eq.mp h
    have hb : x⁻¹*y ∈ B := QuotientGroup.eq.mp k
    exact inv_mul_eq_one.mp (killCop co ha.2 hb.2)
  have ex (z : fib m n) : ∃ x : E, l x = u z.val.1 ∧ t x = w z.val.2 := by
    obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective A (u z.val.1)
    obtain ⟨y,hy⟩ := QuotientGroup.mk'_surjective B (w z.val.2)
    change l x = _ at hx
    change t y = _ at hy
    have eq : f x = f y := by rw [← sl,hx,hu,← vt,hy,hw]; exact z.property
    have h : f (x⁻¹*y) = 1 := by rw [map_mul,map_inv,eq,inv_mul_cancel]
    refine ⟨x * ((x⁻¹*y)^b)^(a.gcdB b),?_,?_⟩
    · rw [map_mul,map_zpow,map_pow,lt _ h,one_zpow,mul_one,hx]
    · have h' := bez co (t (x⁻¹*y))
      rw [tt _ h,one_zpow,one_mul] at h'
      rw [map_mul,map_zpow,map_pow,h',← map_mul,mul_inv_cancel_left,hy]
  choose j hj using ex
  have mj (z z' : fib m n) : j (z*z') = j z * j z' := by
    apply inj
    · rw [(hj _).1,map_mul,(hj z).1,(hj z').1,← map_mul]; rfl
    · rw [(hj _).2,map_mul,(hj z).2,(hj z').2,← map_mul]; rfl
  refine ⟨MonoidHom.mk' j mj,fun z => ?_⟩
  change f (j z) = _
  rw [← sl,(hj z).1,hu]

theorem result :
    ∃ (A : Type) (_ : Group A), Group.FG A ∧ commutator A = ⊤ ∧
    ∃ f : A →* alternatingGroup (Fin 21), Surjective f ∧
    ∀ (E : Type) [Group E] [Finite E] (p : E →* alternatingGroup (Fin 21)),
      Surjective p → ∃ g : A →* E, p.comp g = f := by
  obtain ⟨X,gx,fx,px,m,sm,hm⟩ := ten
  obtain ⟨Y,gy,fy,py,n,sn,hn⟩ := twentyone
  let D := commutator (fib m n)
  refine ⟨D,inferInstance,derivedFG m n sm sn px py,derivedPerfect m n sm sn px py,
    m.comp ((left m n).comp D.subtype),sm.comp (full _ (ls m n sn) px),?_⟩
  intro E _ _ p hp
  obtain ⟨U,hU,hk⟩ := getNil p hp
  obtain ⟨f,hf⟩ := nilLift m n hm hn (p.comp U.subtype) hU
  exact ⟨U.subtype.comp (f.comp D.subtype),MonoidHom.ext fun x => hf x.val⟩
end Seed

theorem OMA.solution : OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R1_H3_R2.H1 := by
  exact Seed.result
