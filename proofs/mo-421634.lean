import OMAStatements.S_mo_421634
import Mathlib

open OMA.S_mo_421634
namespace FW

local instance group (A : AbGrp) : AddCommGroup A.carrier where
  zero := A.zero
  add := A.add
  neg := A.neg
  add_assoc := A.add_assoc
  add_comm := A.add_comm
  zero_add := A.zero_add
  add_zero a := (A.add_comm _ _).trans (A.zero_add _)
  neg_add_cancel := A.add_left_neg
  nsmul := nsmul A
  nsmul_zero := by intros; rfl
  nsmul_succ := by intros; rfl
  zsmul := @zsmulRec _ ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩ (nsmul A)
  zsmul_zero' := by intros; rfl
  zsmul_succ' := by intros; rfl
  zsmul_neg' := by intros; rfl

lemma fin {X : Type} : IsFiniteType X ↔ Finite X := by
  constructor
  · rintro ⟨n,f,h⟩
    exact Finite.of_surjective f h
  · intro h
    obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin X
    exact ⟨n,e.symm,e.symm.surjective⟩

def hom {A B : AbGrp} (f : AbHom A B) : A.carrier →+ B.carrier :=
  AddMonoidHom.mk' f.toFun f.map_add

variable {p : ℕ}

def pt (p : ℕ) (a : ℤ) (k : ℕ) : (pruferGrp p).carrier :=
  Quot.mk (PruferRel p) (a,k)

lemma scale (n : ℕ) (a : ℤ) (k : ℕ) :
    n • pt p a k = pt p (n*a) k := by
  induction n with
  | zero =>
    rw [zero_smul]
    apply Quot.sound
    exact ⟨0, by simp⟩
  | succ n ih =>
    rw [succ_nsmul, ih]
    apply Quot.sound
    refine ⟨0, ?_⟩
    dsimp only [pruferAddRaw]
    simp only [Int.ofNat_eq_natCast, Nat.cast_pow, Nat.cast_mul, pow_add, Nat.cast_succ]
    ring

lemma divide (x : (pruferGrp p).carrier) : ∃ y : (pruferGrp p).carrier, p • y = x := by
  induction x using Quot.ind with | _ z =>
  refine ⟨pt p z.1 (z.2+1), ?_⟩
  rw [scale]
  apply Quot.sound
  refine ⟨0, ?_⟩
  simp only [Int.ofNat_eq_natCast, Nat.cast_pow, Nat.cast_mul, pow_succ]
  ring

lemma divNat (hp : Nat.Prime p) (n : ℕ) (hn : n ≠ 0) (x : (pruferGrp p).carrier) :
    ∃ y : (pruferGrp p).carrier, n • y = x := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases h : p ∣ n
    · obtain ⟨m,rfl⟩ := h
      obtain ⟨z,hz⟩ := divide x
      obtain ⟨y,hy⟩ := ih m (by nlinarith [hp.two_le, Nat.pos_of_ne_zero hn]) (by aesop) z
      exact ⟨y, by rw [mul_smul,hy,hz]⟩
    induction x using Quot.ind with | _ z =>
    have hc := (hp.coprime_iff_not_dvd.mpr h).symm.pow_right z.2
    have e := Nat.gcd_eq_gcd_ab n (p^z.2)
    rw [hc.gcd_eq_one] at e
    refine ⟨pt p (Nat.gcdA n (p^z.2) * z.1) z.2, ?_⟩
    rw [scale]
    apply Quot.sound
    refine ⟨-Nat.gcdB n (p^z.2) * z.1, ?_⟩
    simp only [Int.ofNat_eq_natCast, Nat.cast_pow, Nat.cast_mul, pow_add, Nat.cast_one] at *
    linear_combination -z.1 * (p:ℤ)^z.2 * e

noncomputable abbrev divInt (hp : Nat.Prime p) : DivisibleBy (pruferGrp p).carrier ℤ := by
  letI : DivisibleBy (pruferGrp p).carrier ℕ := by
    apply divisibleByOfSMulRightSurj
    intros
    solve_by_elim [divNat]
  exact AddGroup.divisibleByIntOfDivisibleByNat _

lemma ptZero (hp : Nat.Prime p) (a : ℤ) (k : ℕ) (h : pt p a k = 0) :
    ∃ q : ℤ, a = q * (p:ℤ)^k := by
  let P := fun z : ℤ × ℕ => ∃ q : ℤ, z.1 = q * (p:ℤ)^z.2
  have hn : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have compat : ∀ x y, PruferRel p x y → P x = P y := by
    rintro x y ⟨q,hq⟩
    simp only [Int.ofNat_eq_natCast, Nat.cast_pow, Nat.cast_mul, pow_add] at hq
    apply propext
    constructor
    · rintro ⟨r,hr⟩
      refine ⟨r-q, mul_right_cancel₀ (pow_ne_zero x.2 hn) ?_⟩
      rw [hr] at hq
      linear_combination -hq
    · rintro ⟨r,hr⟩
      refine ⟨r+q, mul_right_cancel₀ (pow_ne_zero y.2 hn) ?_⟩
      rw [hr] at hq
      linear_combination hq
  change Quot.lift P compat (pt p a k)
  rw [h]
  exact ⟨0, by simp⟩

lemma tors (hp : Nat.Prime p) : Finite (PTorsion p (pruferGrp p)) := by
  let f := fun i : Fin p => pt p i.val 1
  have cover : ∀ x : (pruferGrp p).carrier, p • x = 0 → ∃ i, f i = x := by
    intro x
    induction x using Quot.ind with | _ z =>
    change p • pt p z.1 z.2 = 0 → _
    rw [scale]
    intro h
    obtain ⟨q,hq⟩ := ptZero hp _ _ h
    have pos : (0:ℤ) < p := by exact_mod_cast hp.pos
    have lt := Int.emod_lt_of_pos q pos
    refine ⟨⟨(q % p).toNat, by omega⟩, ?_⟩
    apply Quot.sound
    refine ⟨-(q / p), ?_⟩
    simp only [Int.ofNat_eq_natCast, Nat.cast_pow, Nat.cast_mul, pow_add, pow_one,
      Int.toNat_of_nonneg (Int.emod_nonneg q pos.ne')]
    linear_combination -hq + (p:ℤ)^z.2 * Int.emod_add_mul_ediv q p
  choose i hi using fun x : PTorsion p (pruferGrp p) => cover x.val x.property
  exact Finite.of_injective i fun x y h => Subtype.ext ((hi x).symm.trans ((congrArg f h).trans (hi y)))

lemma factor {A B : AbGrp} [DivisibleBy B.carrier ℤ]
    (f : A.carrier →+ B.carrier) (h : ∀ x, p • x = 0 → f x = 0) :
    ∃ g : A.carrier →+ B.carrier, ∀ x, p • g x = f x := by
  let m : A.carrier →+ A.carrier := p • AddMonoidHom.id _
  let l := QuotientAddGroup.lift m.ker f (show m.ker ≤ f.ker from fun x hx => h x hx)
  obtain ⟨g,hg⟩ := (Module.Baer.of_divisible B.carrier).extension_property_addMonoidHom
    (QuotientAddGroup.kerLift m) (QuotientAddGroup.kerLift_injective m) l
  refine ⟨g, fun x => ?_⟩
  rw [← map_nsmul]
  exact DFunLike.congr_fun hg (QuotientAddGroup.mk x)

lemma evalMul (D : LambdaMod) (f : (pontryaginDual p D).carrier)
    (n : ℕ) (x : D.carrier) :
    hom (nsmul (pontryaginDual p D).toAbGrp n f) x = n • hom f x := by
  induction n with
  | zero => rw [zero_smul]; rfl
  | succ n ih =>
    rw [succ_nsmul, ← ih]
    rfl

lemma extHom {A B : AbGrp} {f g : AbHom A B} (h : ∀ x, hom f x = hom g x) : f = g := by
  cases f; cases g
  congr 1
  exact funext h

lemma dual (hp : Nat.Prime p) (D : LambdaMod) (h : IsFiniteType (PTorsion p D.toAbGrp)) :
    HasMuZero p (pontryaginDual p D) := by
  let _ := fin.mp h
  let _ := tors hp
  let _ := divInt hp
  let M := (pontryaginDual p D).toAbGrp
  let code : M.carrier → PTorsion p D.toAbGrp → PTorsion p (pruferGrp p) :=
    fun f x => ⟨hom f x.val, by
      change p • hom f x.val = 0
      rw [← map_nsmul, show p • x.val = 0 from x.property, map_zero]⟩
  apply fin.mpr
  let rep : ModPQuot p M → M.carrier := fun x => (Quot.exists_rep x).choose
  have hr (x : ModPQuot p M) : Quot.mk (ModPRel p M) (rep x) = x :=
    (Quot.exists_rep x).choose_spec
  apply Finite.of_injective (fun x => code (rep x))
  intro x y he
  obtain ⟨g,hg⟩ := factor (p := p) (hom (rep x) - hom (rep y)) (by
    intro a ha
    exact sub_eq_zero.mpr (congrArg Subtype.val (congrFun he ⟨a,ha⟩)))
  rw [← hr x, ← hr y]
  apply Quot.sound
  refine ⟨⟨g,map_add g⟩, extHom fun a => ?_⟩
  exact (hg a).symm.trans (evalMul (p := p) D ⟨g,map_add g⟩ p a).symm

lemma reverseDual (hp : Nat.Prime p) (D : LambdaMod) (h : HasMuZero p D) :
    Finite (PTorsion p (pontryaginDual p D).toAbGrp) := by
  let _ : Finite (ModPQuot p D.toAbGrp) := fin.mp h
  let _ := tors hp
  let T := PTorsion p (pontryaginDual p D).toAbGrp
  have kill (f : T) (x : D.carrier) : p • hom f.val x = 0 := by
    rw [← evalMul D, f.property]
    rfl
  let code : T → ModPQuot p D.toAbGrp → PTorsion p (pruferGrp p) := fun f =>
    Quot.lift (fun x => ⟨hom f.val x, kill f x⟩) (by
      rintro x y ⟨z,hz⟩
      apply Subtype.ext
      apply sub_eq_zero.mp
      change hom f.val x - hom f.val y = 0
      rw [← map_sub, show x - y = p • z from hz, map_nsmul, kill])
  apply Finite.of_injective code
  intro f g e
  exact Subtype.ext (extHom fun x =>
    congrArg Subtype.val (congrFun e (Quot.mk (ModPRel p D.toAbGrp) x)))

section
variable {G : OMA.S_mo_421634.FiniteGrp} {A : AbGrp} (α : GrpAction G A)

def delta : A.carrier →+ (G.carrier → A.carrier) :=
  AddMonoidHom.mk' (fun a g => α.act g a - a) (by
    intro x y
    funext g
    change α.act g (A.add x y) - (x+y) = (α.act g x - x) + (α.act g y - y)
    rw [α.act_add]
    change (α.act g x + α.act g y) - (x+y) = _
    abel)

def cls : (H1 G A α).carrier →+ ((G.carrier → A.carrier) ⧸ (delta α).range) :=
  AddMonoidHom.mk' (Quot.lift (fun c : Cocycle1 G A α => QuotientAddGroup.mk c.toFun)
    (by
      rintro x y ⟨a,ha⟩
      apply QuotientAddGroup.eq.mpr
      refine ⟨-a, ?_⟩
      rw [map_neg]
      have he : x.toFun - y.toFun = delta α a := funext ha
      rw [← he]
      abel)) (by
        intro x y
        induction x using Quot.ind with | _ c =>
        induction y using Quot.ind with | _ d =>
        rfl)

lemma adjusted (x : PTorsion p (H1 G A α))
    (hd : ∀ a : A.carrier, ∃ b : A.carrier, p • b = a) :
    ∃ (c : Cocycle1 G A α) (b : A.carrier),
      Quot.mk (CoboundaryRel G A α) c = x.val ∧ p • (c.toFun - delta α b) = 0 := by
  obtain ⟨c,hc⟩ := Quot.exists_rep (show Quot (CoboundaryRel G A α) from x.val)
  have he : QuotientAddGroup.mk (s := (delta α).range) (p • c.toFun) = 0 := by
    change (QuotientAddGroup.mk' (delta α).range) (p • c.toFun) = 0
    rw [map_nsmul]
    change p • cls α (Quot.mk (CoboundaryRel G A α) c) = 0
    rw [hc, ← map_nsmul, show p • x.val = 0 from x.property, map_zero]
  obtain ⟨a,ha⟩ := (QuotientAddGroup.eq_zero_iff _).mp he
  obtain ⟨b,hb⟩ := hd a
  exact ⟨c,b,hc, by rw [smul_sub, ← map_nsmul, hb, ha, sub_self]⟩

lemma cohom (hp : Nat.Prime p) (G : OMA.S_mo_421634.FiniteGrp) (β : GrpAction G (pruferGrp p)) :
    IsFiniteType (PTorsion p (H1 G (pruferGrp p) β)) := by
  let _ := tors hp
  let _ := fin.mp G.finite
  let T := PTorsion p (H1 G (pruferGrp p) β)
  choose c b hc hb using fun x : T => adjusted β x divide
  let code : T → G.carrier → PTorsion p (pruferGrp p) :=
    fun x g => ⟨(c x).toFun g - delta β (b x) g, congrFun (hb x) g⟩
  apply fin.mpr
  apply Finite.of_injective code
  intro x y he
  apply Subtype.ext
  rw [← hc, ← hc]
  apply Quot.sound
  refine ⟨b x - b y, fun g => ?_⟩
  have e : (c x).toFun g - delta β (b x) g = (c y).toFun g - delta β (b y) g :=
    congrArg Subtype.val (congrFun he g)
  change (c x).toFun g - (c y).toFun g = delta β (b x - b y) g
  rw [map_sub, Pi.sub_apply]
  rw [sub_eq_iff_eq_add.mp e]
  abel
end

def push {A B : AbGrp} (f : AbHom A B) (x : PTorsion p A) : PTorsion p B :=
  ⟨hom f x.val, by
    change p • hom f x.val = 0
    rw [← map_nsmul, show p • x.val = 0 from x.property, map_zero]⟩

lemma selmer (hp : Nat.Prime p) (S : GreenbergVatsalSetup p) (h : HasMuZero p S.X_F) :
    HasMuZero p (pontryaginDual p S.selmerQ) := by
  let _ := reverseDual hp S.X_F h
  let _ := fin.mp S.unitPart_ptorsion_finite
  let _ := fin.mp (cohom hp S.Delta S.C_act)
  let T := PTorsion p S.selmerF
  let f : T → _ := push S.kummerClass
  have : Nonempty T := ⟨⟨0, show p • (0 : S.selmerF.carrier) = 0 by simp⟩⟩
  let r := fun x => Function.invFun f (f x)
  have diff (x : T) : ∃ u : PTorsion p S.unitPart,
      hom S.kummerUnit u.val = x.val - (r x).val := by
    have e : hom S.kummerClass (x.val - (r x).val) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Subtype.val (Function.invFun_eq (f := f) (b := f x) ⟨x,rfl⟩).symm)
    obtain ⟨u,hu⟩ := S.kummer_exact _ e
    change hom S.kummerUnit u = _ at hu
    refine ⟨⟨u,S.kummerUnit_inj _ ?_⟩,hu⟩
    change hom S.kummerUnit (p • u) = 0
    rw [map_nsmul, hu, smul_sub, show p • x.val = 0 from x.property,
      show p • (r x).val = 0 from (r x).property, sub_self]
  choose u hu using diff
  have ft : Finite T := by
    apply Finite.of_injective (fun x => (f x, u x))
    intro x y he
    obtain ⟨e,d⟩ := Prod.mk.inj he
    have er : r x = r y := congrArg (Function.invFun f) e
    have eq := hu x
    rw [d,hu,er] at eq
    exact Subtype.ext (sub_left_inj.mp eq.symm)
  apply dual hp _ (fin.mpr _)
  apply Finite.of_injective (fun x => (push S.res x, push S.infMap x))
  intro x y he
  obtain ⟨e,d⟩ := Prod.mk.inj he
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply S.ker_res_inj
  · change hom S.res (x.val - y.val) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg Subtype.val e)
  · change hom S.infMap (x.val - y.val) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg Subtype.val d)

lemma nonzero (hp : p ≥ 2) : ¬ HasMuZero p (lambdaModP p hp) := by
  let M := (lambdaModP p hp).toAbGrp
  have mul (n : ℕ) (f : M.carrier) (i : ℕ) :
      ((nsmul M n f) i).val = (n * (f i).val) % p := by
    induction n with
    | zero => simp only [zero_mul, Nat.zero_mod]; rfl
    | succ n ih =>
      change (((nsmul M n f) i).val + (f i).val) % p = _
      rw [ih, Nat.mod_add_mod, Nat.succ_mul]
  have kill (f : M.carrier) : p • f = 0 := by
    funext i
    apply Fin.ext
    rw [show p • f = nsmul M p f from rfl, mul, Nat.mul_mod_right]
    rfl
  let back : ModPQuot p M → M.carrier := Quot.lift id (by
    rintro x y ⟨z,hz⟩
    exact sub_eq_zero.mp (hz.trans (kill z)))
  rintro ⟨n,f,hf⟩
  let d : ℕ → Fin p := fun i =>
    if h : i < n then
      if (back (f ⟨i,h⟩) i).val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
    else ⟨0,by omega⟩
  obtain ⟨i,hi⟩ := hf (Quot.mk (ModPRel p M) d)
  have e : (back (f i) i.val).val = (d i.val).val :=
    congrArg (fun x => (back x i.val).val) hi
  simp only [d, dif_pos i.isLt] at e
  split at e <;> simp_all

end FW

theorem OMA.solution : type_of% @OMA.S_mo_421634.main := by
  intro p hp
  have h : Nat.Prime p := Nat.prime_def.mpr hp
  exact ⟨FW.selmer h, FW.dual h, FW.cohom h, FW.nonzero hp.1⟩
