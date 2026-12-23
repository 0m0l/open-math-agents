import OMAStatements.S_mo_293921
import Mathlib

-- Problem: mo-293921
-- Upstream: https://mathoverflow.net/questions/293921
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_293921
open OMA.S_mo_293921

local instance group (A : AbGrp) : AddCommGroup A.Carrier where
  zero := A.zero
  add := A.add
  neg := A.neg
  add_assoc := A.add_assoc
  add_comm := A.add_comm
  zero_add := A.zero_add
  add_zero x := (A.add_comm x _).trans (A.zero_add x)
  neg_add_cancel := A.add_left_neg
  nsmul := OMA.S_mo_293921.nsmul A
  zsmul := OMA.S_mo_293921.zsmul A

def lin {A B : AbGrp} (f : AbHom A B) : A.Carrier →ₗ[ℤ] B.Carrier :=
  (AddMonoidHom.mk' f.toFun f.map_add).toIntLinearMap

lemma spans (A : AbGrp) (l : List A.Carrier) (x : A.Carrier) :
    x ∈ Submodule.span ℤ {a | a ∈ l} ↔ ∃ c, x = linComb A l c := by
  induction l generalizing x with
  | nil => simp [linComb, show A.zero = (0 : A.Carrier) from rfl]
  | cons a l ih =>
    rw [show {b | b ∈ a :: l} = insert a {b | b ∈ l} by ext; simp,
      Submodule.mem_span_insert]
    constructor
    · rintro ⟨n,y,hy,rfl⟩
      obtain ⟨c,rfl⟩ := (ih y).mp hy
      exact ⟨n :: c, rfl⟩
    · rintro ⟨_ | ⟨n,c⟩, rfl⟩
      · exact ⟨0,0,Submodule.zero_mem _, by rw [zero_smul, add_zero]; rfl⟩
      · exact ⟨n,_,(ih _).mpr ⟨c,rfl⟩,rfl⟩

lemma fg (A : AbGrp) : IsFinitelyGenerated A ↔ Module.Finite ℤ A.Carrier := by
  classical
  constructor
  · rintro ⟨l,h⟩
    refine ⟨l.toFinset, top_unique fun x _ => ?_⟩
    simpa using (spans A l x).mpr (h x)
  · rintro ⟨s,h⟩
    refine ⟨s.toList, fun x => (spans A _ x).mp ?_⟩
    simpa using (show x ∈ Submodule.span ℤ (s : Set A.Carrier) by rw [h]; trivial)

lemma quotFG (A B : AbGrp) (f : AbHom A B)
    (hs : ∀ b, ∃ a, f.toFun a = b) (ha : IsFinitelyGenerated A) :
    IsFinitelyGenerated B := by
  have := (fg A).mp ha
  exact (fg B).mpr (Module.Finite.of_surjective (lin f) hs)

lemma subFG (A : AbGrp) (S : AbSubgroup A) (ha : IsFinitelyGenerated A) :
    IsFinitelyGenerated S.toAbGrp := by
  have := (fg A).mp ha
  let i : AbHom S.toAbGrp A := ⟨Subtype.val, fun _ _ => rfl⟩
  exact (fg _).mpr (Module.Finite.of_injective (lin i) (fun _ _ h => Subtype.ext h))

lemma extFG (K E Q : AbGrp) (i : AbHom K E) (p : AbHom E Q)
    (he : IsShortExact i p) (hk : IsFinitelyGenerated K) (hq : IsFinitelyGenerated Q) :
    IsFinitelyGenerated E := by
  have := (fg Q).mp hq
  have eq : LinearMap.ker (lin p) = Submodule.map (lin i) ⊤ := by
    ext x
    rw [Submodule.map_top, LinearMap.mem_range]
    exact he.2.2 x
  refine (fg E).mpr ⟨Submodule.fg_of_fg_map_of_fg_inf_ker (lin p) (IsNoetherian.noetherian _) ?_⟩
  rw [top_inf_eq, eq]
  exact ((fg K).mp hk).1.map _

lemma descend (A B : AbGrp) (f : AbHom A B) (g : AbHom B A) (d : Nat)
    (_hd : 0 < d) (rel : ∀ a, g.toFun (f.toFun a) = OMA.S_mo_293921.zsmul A (.ofNat d) a)
    (hb : IsFinitelyGenerated B)
    (ht : ∀ T : AbSubgroup A, (∀ a, T.mem a ↔ OMA.S_mo_293921.zsmul A (.ofNat d) a = A.zero) →
      IsFinitelyGenerated T.toAbGrp) : IsFinitelyGenerated A := by
  let F := (lin g).comp (lin f)
  let T : AbSubgroup A := ⟨(· ∈ F.ker), F.ker.zero_mem, F.ker.add_mem, F.ker.neg_mem⟩
  have h := ht T fun a => by
    change g.toFun (f.toFun a) = A.zero ↔ _
    rw [rel]
  let i : AbHom T.toAbGrp A := ⟨Subtype.val, fun _ _ => rfl⟩
  have eq : F.ker = Submodule.map (lin i) ⊤ := by
    ext x
    exact ⟨fun hx => ⟨⟨x,hx⟩,trivial,rfl⟩, by rintro ⟨y,_,rfl⟩; exact y.property⟩
  have := (fg B).mp hb
  refine (fg A).mpr ⟨Submodule.fg_of_fg_map_of_fg_inf_ker F ?_ ?_⟩
  · unfold F; rw [Submodule.map_comp]
    apply Submodule.FG.map; exact IsNoetherian.noetherian _
  · rw [top_inf_eq, eq]
    exact ((fg _).mp h).1.map _

def dz {P : Type} : FreeAb P := ⟨fun _ => 0, [], fun _ _ => rfl⟩

def da {P : Type} (x y : FreeAb P) : FreeAb P :=
  ⟨fun p => x.coeff p + y.coeff p, x.supp ++ y.supp, by
    intro p h
    simp only [List.mem_append, not_or] at h
    rw [x.vanish p h.1, y.vanish p h.2, add_zero]⟩

def dn {P : Type} (x : FreeAb P) : FreeAb P :=
  ⟨fun p => -x.coeff p, x.supp, fun p h => by rw [x.vanish p h, neg_zero]⟩

def cls (D : DivisorSystem) := Quot.mk (LinearlyEquiv D)

lemma same (D : DivisorSystem) (x y : FreeAb D.Prime)
    (h : ∀ p, x.coeff p = y.coeff p) : cls D x = cls D y :=
  Quot.sound ⟨D.funOne, fun p => by rw [h, sub_self, D.divRat_one]⟩

lemma related (D : DivisorSystem) (x y : FreeAb D.Prime)
    (h : cls D x = cls D y) : LinearlyEquiv D x y := by
  let s : Setoid (FreeAb D.Prime) := {
    r := LinearlyEquiv D
    iseqv := {
      refl := fun _ => ⟨D.funOne, fun p => by rw [sub_self, D.divRat_one]⟩
      symm := by
        rintro a b ⟨f,hf⟩
        exact ⟨D.funInv f, fun p => by rw [D.divRat_inv, ← hf]; omega⟩
      trans := by
        rintro a b c ⟨f,hf⟩ ⟨g,hg⟩
        exact ⟨D.funMul f g, fun p => by rw [D.divRat_mul, ← hf, ← hg]; omega⟩ } }
  exact Quotient.exact (s := s) (a := x) (b := y) h

def cg (D : DivisorSystem) : AbGrp where
  Carrier := ClassGrp D
  zero := cls D dz
  add := Quot.lift₂ (fun x y => cls D (da x y))
    (by
      rintro x y z ⟨f,h⟩
      exact Quot.sound ⟨f, fun p => by rw [← h]; simp [da]⟩)
    (by
      rintro x y z ⟨f,h⟩
      exact Quot.sound ⟨f, fun p => by rw [← h]; simp [da]⟩)
  neg := Quot.lift (fun x => cls D (dn x)) (by
    rintro x y ⟨f,h⟩
    exact Quot.sound ⟨D.funInv f, fun p => by rw [D.divRat_inv, ← h]; dsimp [dn]; omega⟩)
  add_assoc := by
    rintro ⟨x⟩ ⟨y⟩ ⟨z⟩
    exact same D (da (da x y) z) (da x (da y z)) fun _ => add_assoc _ _ _
  zero_add := by
    rintro ⟨x⟩
    exact same D (da dz x) x fun _ => zero_add _
  add_comm := by
    rintro ⟨x⟩ ⟨y⟩
    exact same D (da x y) (da y x) fun _ => add_comm _ _
  add_left_neg := by
    rintro ⟨x⟩
    exact same D (da (dn x) x) dz fun _ => neg_add_cancel _

def restrictHom (D : DivisorSystem) (o : D.Prime → Bool) :
    AbHom (cg D) (cg (restrictOpen D o)) where
  toFun := Quot.lift (fun x => cls (restrictOpen D o) (pullOpen D o x)) (by
    rintro x y ⟨f,h⟩
    exact Quot.sound ⟨f, fun p => h p.val⟩)
  map_add := by
    rintro ⟨x⟩ ⟨y⟩
    exact same (restrictOpen D o) (pullOpen D o (da x y))
      (da (pullOpen D o x) (pullOpen D o y)) fun _ => rfl

lemma onto (D : DivisorSystem) (o : D.Prime → Bool) :
    Function.Surjective (restrictHom D o).toFun := by
  rintro ⟨x⟩
  let y : FreeAb D.Prime := {
    coeff := fun p => if h : o p = true then x.coeff ⟨p,h⟩ else 0
    supp := x.supp.map Subtype.val
    vanish := by
      intro p hp
      split
      · apply x.vanish
        exact fun h => hp (List.mem_map.mpr ⟨_,h,rfl⟩)
      · rfl }
  exact ⟨cls D y, same (restrictOpen D o) (pullOpen D o y) x
    fun p => dif_pos p.property⟩

lemma kernel (D : DivisorSystem) (o : D.Prime → Bool) (x : (cg D).Carrier) :
    (restrictHom D o).toFun x = (cg (restrictOpen D o)).zero ↔
      ∃ z, cls D (pushClosed D o z) = x := by
  constructor
  · induction x using Quot.ind with
    | _ d =>
      intro h
      obtain ⟨f,hf⟩ := related (restrictOpen D o) (pullOpen D o d) dz h
      let w := da d (dn (D.divRat f))
      let z : FreeAb {p // o p = false} := {
        coeff := fun p => w.coeff p.val
        supp := w.supp.filterMap fun p => if h : o p = false then some ⟨p,h⟩ else none
        vanish := by
          intro p hp
          exact w.vanish _ fun hm => hp (List.mem_filterMap.mpr ⟨_,hm,by simp [p.property]⟩) }
      refine ⟨z, Eq.symm (Quot.sound (r := LinearlyEquiv D) (a := d)
        (b := pushClosed D o z) ⟨f, ?_⟩)⟩
      intro p
      by_cases hp : o p = false
      · simp [pushClosed, hp, z, w, da, dn]
      · have ho : o p = true := by simpa using hp
        rw [show (pushClosed D o z).coeff p = 0 from dif_neg hp]
        exact hf ⟨p,ho⟩
  · rintro ⟨z,rfl⟩
    exact same (restrictOpen D o) (pullOpen D o (pushClosed D o z)) dz
      fun p => dif_neg (by simp [p.property])

lemma product (A : AbGrp) (h : Finite A.Carrier) :
    ∃ (i : AbHom A (prodAbGrp intAbGrp A)) (pr : AbHom (prodAbGrp intAbGrp A) intAbGrp),
      IsShortExact i pr ∧ IsFinitelyGenerated (prodAbGrp intAbGrp A) := by
  let i : AbHom A (prodAbGrp intAbGrp A) :=
    ⟨fun a => (0,a), fun _ _ => Prod.ext (Int.zero_add 0).symm rfl⟩
  let pr : AbHom (prodAbGrp intAbGrp A) intAbGrp := ⟨Prod.fst, fun _ _ => rfl⟩
  have he : IsShortExact i pr := by
    refine ⟨fun _ _ hxy => congrArg Prod.snd hxy, fun n => ⟨(n,A.zero),rfl⟩, ?_⟩
    rintro ⟨n,a⟩
    exact ⟨fun hn => ⟨a,Prod.ext hn.symm rfl⟩, by rintro ⟨b,hb⟩; exact congrArg Prod.fst hb.symm⟩
  refine ⟨i,pr,he,extFG _ _ _ i pr he ((fg A).mpr Module.Finite.of_finite) ?_⟩
  let j : ℤ →+ intAbGrp.Carrier := AddMonoidHom.mk' (fun n => n) (fun _ _ => rfl)
  exact (fg _).mpr (Module.Finite.of_surjective j.toIntLinearMap fun n => ⟨n,rfl⟩)

lemma rationals : ¬ IsFinitelyGenerated ratAddGrp := by
  intro h
  have := (fg _).mp h
  let j : ratAddGrp.Carrier →+ ℚ := AddMonoidHom.mk' (fun n => n) (fun _ _ => rfl)
  have : Module.Finite ℤ ℚ := Module.Finite.of_surjective j.toIntLinearMap fun n => ⟨n,rfl⟩
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (IsIntegral.of_finite ℤ (1/2 : ℚ))
  change (n : ℚ) = 1 / 2 at hn
  rw [eq_div_iff (by norm_num)] at hn
  have ht : n * 2 = 1 := by exact_mod_cast hn
  omega

abbrev NZ (p : ℕ) := {x : Fin p // x.val ≠ 0}

section
variable {p : ℕ} [Fact p.Prime]

def readU (a : NZ p) : ZMod p := a.val.val

lemma readVal (a : NZ p) : (readU a).val = a.val.val :=
  (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt a.val.isLt)

lemma readInj : Function.Injective (readU (p := p)) := by
  intro a b h
  exact Subtype.ext (Fin.ext (by rw [← readVal a, ← readVal b, h]))

lemma readNe (a : NZ p) : readU a ≠ 0 := by
  intro h
  exact a.property (by rw [← readVal a,h]; simp)

def pack (a : ZMod p) (h : a ≠ 0) : NZ p :=
  ⟨⟨a.val, ZMod.val_lt a⟩, fun e => h (ZMod.val_injective p (by rw [ZMod.val_zero]; exact e))⟩

lemma unpack (a : ZMod p) (h : a ≠ 0) : readU (pack a h) = a :=
  ZMod.natCast_zmod_val a

noncomputable def unitsG (p : ℕ) [Fact p.Prime] : AbGrp where
  Carrier := NZ p
  zero := pack 1 one_ne_zero
  add a b := pack (readU a * readU b) (mul_ne_zero (readNe a) (readNe b))
  neg a := pack (readU a)⁻¹ (inv_ne_zero (readNe a))
  add_assoc a b c := by apply readInj; simp only [unpack, mul_assoc]
  zero_add a := by apply readInj; simp only [unpack, one_mul]
  add_comm a b := by apply readInj; simp only [unpack, mul_comm]
  add_left_neg a := by apply readInj; simp only [unpack, inv_mul_cancel₀ (readNe a)]

lemma unitMul (a b : NZ p) :
    ((unitsG p).add a b : NZ p).val.val = a.val.val * b.val.val % p := by
  change (readU a * readU b).val = _
  rw [ZMod.val_mul, readVal, readVal]
end

lemma cusp (p : ℕ) (hp : 0 < p) (s t : Fin p) :
    let q := normCusp p hp s t
    onCuspidal p q.1 q.2.1 q.2.2 := by
  dsimp only [normCusp, onCuspidal]
  apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
  simp only [Nat.cast_mul, ZMod.natCast_mod]
  ring

lemma node (p : ℕ) (hp : 0 < p) (s t : Fin p) :
    let q := normNode p hp s t
    onNodal p q.1 q.2.1 q.2.2 := by
  have h : t.val * t.val % p ≤ s.val * s.val % p + p := by
    have := Nat.mod_lt (t.val * t.val) hp
    omega
  dsimp only [normNode, onNodal]
  apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
  simp only [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub h, ZMod.natCast_self]
  ring

lemma special (p : ℕ) (hp : 1 < p) (s : Fin p) (hs : s.val * s.val % p = 1) :
    normNode p (by omega) s ⟨1,hp⟩ = (⟨0,by omega⟩,⟨0,by omega⟩,⟨1,hp⟩) := by
  simp [normNode, hs, Nat.mod_eq_of_lt hp, show 1 + p - 1 = p by omega]

lemma minusSq (p : ℕ) (hp : 1 < p) : (p-1)*(p-1) % p = 1 := by
  calc
    _ = 1 % p := by
      apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
      rw [Nat.cast_mul, Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one]
      ring
    _ = 1 := Nat.mod_eq_of_lt hp

end OMA.Aux_mo_293921

open OMA.S_mo_293921 OMA.Aux_mo_293921

theorem OMA.solution : type_of% @OMA.S_mo_293921.main := by
  refine ⟨?_, ⟨quotFG, subFG, extFG, descend, ?_⟩, ⟨?_, ?_⟩, rationals⟩
  · intro D o
    exact ⟨cg D, cg (restrictOpen D o), restrictHom D o, rfl, rfl, fun _ => rfl,
      onto D o, kernel D o, quotFG _ _ _ (onto D o)⟩
  · intro K E Q A B i q f g j d he hk hq hd rel ht hs
    have ha := descend A E f g d hd rel (extFG K E Q i q he hk hq) ht
    exact ⟨ha, quotFG A B j hs ha⟩
  · intro p hp
    dsimp only
    refine ⟨?_, ?_, cusp p _, product _ (inferInstanceAs (Finite (Fin p)))⟩
    · simp [onCuspidal]
    · simp [cuspidalGradZero]
  · intro p hp h3
    have h1 : 1 < p := by omega
    have : Fact p.Prime := ⟨Nat.prime_iff.mpr ⟨by omega, by
      intro h
      have := Nat.isUnit_iff.mp h
      omega, fun {a b} => hp.2 a b⟩⟩
    dsimp only
    refine ⟨?_, ?_, node p _, special p h1 _ ?_, special p h1 _ (minusSq p h1),
      unitsG p, rfl, unitMul, product _ (inferInstanceAs (Finite (NZ p)))⟩
    · simp [onNodal]
    · simp [nodalGradZero]
    · exact Nat.mod_eq_of_lt h1
