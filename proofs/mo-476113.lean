import OMAStatements.S_mo_476113
import Mathlib

namespace OMA.P_mo_476113
open OMA.S_mo_476113

section
variable {R : RingData} {A B : Type}

theorem add_zero' (Mo : ModStruct R A) (x : A) : Mo.add x Mo.zero = x := by
  rw [Mo.add_comm, Mo.zero_add]

theorem neg_unique (Mo : ModStruct R A) {u u' v : A} (h : Mo.add u v = Mo.zero)
    (h' : Mo.add u' v = Mo.zero) : u = u' :=
  calc u = Mo.add u Mo.zero := (add_zero' Mo u).symm
    _ = Mo.add u (Mo.add v u') := by rw [Mo.add_comm v u', h']
    _ = Mo.add (Mo.add u v) u' := (Mo.add_assoc _ _ _).symm
    _ = u' := by rw [h, Mo.zero_add]

theorem hom_neg {MA : ModStruct R A} {MB : ModStruct R B} (h : ModHom MA MB) (x : A) :
    h.toFun (MA.neg x) = MB.neg (h.toFun x) :=
  neg_unique MB (by rw [← h.map_add, MA.neg_add, h.map_zero]) (MB.neg_add _)
end

section
variable {C : Cat} {F : FiberFunctor C} (S : EtaleFiberSite C F) {R : RingData}
  (M : ModPresheaf C R)

theorem map_pair {Z X Y : C.Obj} (f : C.Hom Z X) (g : C.Hom Z Y) (w : F.obj Z) :
    F.map (S.pair f g) w = S.prodPt (F.map f w) (F.map g w) :=
  S.prodPt_uniq _ _ _ (by rw [← F.map_comp, S.pair_fst]) (by rw [← F.map_comp, S.pair_snd])

theorem res_pair_fst {Z X Y : C.Obj} (f : C.Hom Z X) (g : C.Hom Z Y) (t : M.obj X) :
    (M.res (S.pair f g)).toFun ((M.res S.fst).toFun t) = (M.res f).toFun t := by
  rw [← M.res_comp, S.pair_fst]

theorem res_pair_snd {Z X Y : C.Obj} (f : C.Hom Z X) (g : C.Hom Z Y) (t : M.obj Y) :
    (M.res (S.pair f g)).toFun ((M.res S.snd).toFun t) = (M.res g).toFun t := by
  rw [← M.res_comp, S.pair_snd]

theorem rel_refl (a : GermRep (F := F) M) : StalkRel M a a :=
  ⟨a.Y, a.y, C.id _, C.id _, F.map_id _ _, F.map_id _ _, rfl⟩

include S in
theorem rel_equiv : Equivalence (StalkRel (F := F) M) where
  refl := rel_refl M
  symm := fun ⟨Z, z, p₁, p₂, h₁, h₂, h₃⟩ => ⟨Z, z, p₂, p₁, h₂, h₁, h₃.symm⟩
  trans := fun {a b c} ⟨Z, z, p₁, p₂, h₁, h₂, h₃⟩ ⟨Z', z', q₁, q₂, k₁, k₂, k₃⟩ => by
    obtain ⟨W, w, r₁, r₂, e₁, e₂, e₃⟩ := S.pullback p₂ q₁ z z' (h₂.trans k₁.symm)
    refine ⟨W, w, C.comp r₁ p₁, C.comp r₂ q₂, ?_, ?_, ?_⟩
    · rw [F.map_comp, e₁, h₁]
    · rw [F.map_comp, e₂, k₂]
    · rw [M.res_comp, M.res_comp, h₃, k₃.symm, ← M.res_comp, ← M.res_comp, e₃]

def addRep (a b : GermRep (F := F) M) : GermRep (F := F) M :=
  ⟨S.prodObj a.Y b.Y, S.prodPt a.y b.y,
    (M.mod _).add ((M.res S.fst).toFun a.t) ((M.res S.snd).toFun b.t)⟩

theorem add_resp_left {a a' : GermRep (F := F) M} (h : StalkRel M a a') (b : GermRep (F := F) M) :
    StalkRel M (addRep S M a b) (addRep S M a' b) := by
  obtain ⟨Z, z, p₁, p₂, h₁, h₂, h₃⟩ := h
  refine ⟨S.prodObj Z b.Y, S.prodPt z b.y, S.pair (C.comp S.fst p₁) S.snd,
    S.pair (C.comp S.fst p₂) S.snd, ?_, ?_, ?_⟩
  · simp only [addRep, map_pair, F.map_comp, S.prodPt_fst, S.prodPt_snd, h₁]
  · simp only [addRep, map_pair, F.map_comp, S.prodPt_fst, S.prodPt_snd, h₂]
  · simp only [addRep, ModHom.map_add, res_pair_fst, res_pair_snd, M.res_comp, h₃]

theorem add_resp_right (a : GermRep (F := F) M) {b b' : GermRep (F := F) M} (h : StalkRel M b b') :
    StalkRel M (addRep S M a b) (addRep S M a b') := by
  obtain ⟨Z, z, p₁, p₂, h₁, h₂, h₃⟩ := h
  refine ⟨S.prodObj a.Y Z, S.prodPt a.y z, S.pair S.fst (C.comp S.snd p₁),
    S.pair S.fst (C.comp S.snd p₂), ?_, ?_, ?_⟩
  · simp only [addRep, map_pair, F.map_comp, S.prodPt_fst, S.prodPt_snd, h₁]
  · simp only [addRep, map_pair, F.map_comp, S.prodPt_fst, S.prodPt_snd, h₂]
  · simp only [addRep, ModHom.map_add, res_pair_fst, res_pair_snd, M.res_comp, h₃]

def negRep (a : GermRep (F := F) M) : GermRep (F := F) M := ⟨a.Y, a.y, (M.mod _).neg a.t⟩

theorem neg_resp {a a' : GermRep (F := F) M} (h : StalkRel M a a') :
    StalkRel M (negRep M a) (negRep M a') := by
  obtain ⟨Z, z, p₁, p₂, h₁, h₂, h₃⟩ := h
  exact ⟨Z, z, p₁, p₂, h₁, h₂, by simp only [negRep, hom_neg, h₃]⟩

def smulRep (r : R.Carrier) (a : GermRep (F := F) M) : GermRep (F := F) M :=
  ⟨a.Y, a.y, (M.mod _).smul r a.t⟩

theorem smul_resp (r : R.Carrier) {a a' : GermRep (F := F) M} (h : StalkRel M a a') :
    StalkRel M (smulRep M r a) (smulRep M r a') := by
  obtain ⟨Z, z, p₁, p₂, h₁, h₂, h₃⟩ := h
  exact ⟨Z, z, p₁, p₂, h₁, h₂, by simp only [smulRep, ModHom.map_smul, h₃]⟩

def zeroRep : GermRep (F := F) M := ⟨S.baseObj, S.basePt, (M.mod _).zero⟩

def sadd : Stalk (F := F) M → Stalk (F := F) M → Stalk (F := F) M :=
  Quot.lift₂ (fun a b => Quot.mk _ (addRep S M a b))
    (fun a _ _ h => Quot.sound (add_resp_right S M a h))
    (fun _ _ b h => Quot.sound (add_resp_left S M h b))

def sneg : Stalk (F := F) M → Stalk (F := F) M :=
  Quot.lift (fun a => Quot.mk _ (negRep M a)) (fun _ _ h => Quot.sound (neg_resp M h))

def ssmul (r : R.Carrier) : Stalk (F := F) M → Stalk (F := F) M :=
  Quot.lift (fun a => Quot.mk _ (smulRep M r a)) (fun _ _ h => Quot.sound (smul_resp M r h))


def stalkMod : ModStruct R (Stalk (F := F) M) where
  zero := Quot.mk _ (zeroRep S M)
  add := sadd S M
  neg := sneg M
  smul := ssmul M
  add_assoc x y z := by
    obtain ⟨a, rfl⟩ := Quot.exists_rep x
    obtain ⟨b, rfl⟩ := Quot.exists_rep y
    obtain ⟨c, rfl⟩ := Quot.exists_rep z
    apply Quot.sound
    refine ⟨_, (addRep S M (addRep S M a b) c).y, C.id _,
      S.pair (C.comp S.fst S.fst) (S.pair (C.comp S.fst S.snd) S.snd), ?_, ?_, ?_⟩
    · exact F.map_id _ _
    · simp only [addRep, map_pair, F.map_comp, S.prodPt_fst, S.prodPt_snd]
    · simp only [addRep, M.res_id, ModHom.map_add, res_pair_fst, res_pair_snd, M.res_comp]
      exact (M.mod _).add_assoc _ _ _
  add_comm x y := by
    obtain ⟨a, rfl⟩ := Quot.exists_rep x
    obtain ⟨b, rfl⟩ := Quot.exists_rep y
    apply Quot.sound
    refine ⟨_, (addRep S M a b).y, C.id _, S.pair S.snd S.fst, ?_, ?_, ?_⟩
    · exact F.map_id _ _
    · simp only [addRep, map_pair, S.prodPt_fst, S.prodPt_snd]
    · simp only [addRep, M.res_id, ModHom.map_add, res_pair_fst, res_pair_snd]
      exact (M.mod _).add_comm _ _
  zero_add x := by
    obtain ⟨a, rfl⟩ := Quot.exists_rep x
    apply Quot.sound
    refine ⟨_, (addRep S M (zeroRep S M) a).y, C.id _, S.snd, ?_, ?_, ?_⟩
    · exact F.map_id _ _
    · simp only [addRep, S.prodPt_snd]
    · simp only [addRep, zeroRep, M.res_id, ModHom.map_zero]
      exact (M.mod _).zero_add _
  neg_add x := by
    obtain ⟨a, rfl⟩ := Quot.exists_rep x
    apply Quot.sound
    refine ⟨S.prodObj a.Y S.baseObj, S.prodPt a.y S.basePt, S.pair S.fst S.fst, S.snd, ?_, ?_, ?_⟩
    · simp only [addRep, negRep, map_pair, S.prodPt_fst]
    · simp only [zeroRep, S.prodPt_snd]
    · simp only [addRep, negRep, zeroRep, ModHom.map_add, res_pair_fst, res_pair_snd,
        ModHom.map_zero]
      rw [← ModHom.map_add, (M.mod _).neg_add, ModHom.map_zero]
  one_smul x := by
    obtain ⟨a, rfl⟩ := Quot.exists_rep x
    show Quot.mk _ (smulRep M R.one a) = Quot.mk _ a
    simp only [smulRep, (M.mod _).one_smul]
  mul_smul r s x := by
    obtain ⟨a, rfl⟩ := Quot.exists_rep x
    show Quot.mk _ (smulRep M (R.mul r s) a) = Quot.mk _ (smulRep M r (smulRep M s a))
    simp only [smulRep, (M.mod _).mul_smul]
  smul_add r x y := by
    obtain ⟨a, rfl⟩ := Quot.exists_rep x
    obtain ⟨b, rfl⟩ := Quot.exists_rep y
    show Quot.mk _ (smulRep M r (addRep S M a b)) =
      Quot.mk _ (addRep S M (smulRep M r a) (smulRep M r b))
    simp only [smulRep, addRep, (M.mod _).smul_add, ModHom.map_smul]
  add_smul r s x := by
    obtain ⟨a, rfl⟩ := Quot.exists_rep x
    apply Quot.sound
    refine ⟨a.Y, a.y, C.id _, S.pair (C.id _) (C.id _), ?_, ?_, ?_⟩
    · exact F.map_id _ _
    · simp only [addRep, smulRep, map_pair, F.map_id]
    · simp only [addRep, smulRep, M.res_id, ModHom.map_add, res_pair_fst, res_pair_snd]
      exact (M.mod _).add_smul _ _ _
  zero_smul x := by
    obtain ⟨a, rfl⟩ := Quot.exists_rep x
    apply Quot.sound
    refine ⟨S.prodObj a.Y S.baseObj, S.prodPt a.y S.basePt, S.fst, S.snd, ?_, ?_, ?_⟩
    · simp only [smulRep, S.prodPt_fst]
    · simp only [zeroRep, S.prodPt_snd]
    · simp only [smulRep, zeroRep, (M.mod _).zero_smul, ModHom.map_zero]

def actRep (σ : Pi1 F) (a : GermRep (F := F) M) : GermRep (F := F) M :=
  ⟨a.Y, σ.app a.Y a.y, a.t⟩

theorem act_resp (σ : Pi1 F) {a a' : GermRep (F := F) M} (h : StalkRel M a a') :
    StalkRel M (actRep M σ a) (actRep M σ a') := by
  obtain ⟨Z, z, p₁, p₂, h₁, h₂, h₃⟩ := h
  exact ⟨Z, σ.app Z z, p₁, p₂,
    (show F.map p₁ (σ.app Z z) = σ.app a.Y a.y by rw [σ.naturality, h₁]),
    (show F.map p₂ (σ.app Z z) = σ.app a'.Y a'.y by rw [σ.naturality, h₂]), h₃⟩

theorem app_prodPt (σ : Pi1 F) {X Y : C.Obj} (x : F.obj X) (y : F.obj Y) :
    σ.app _ (S.prodPt x y) = S.prodPt (σ.app X x) (σ.app Y y) :=
  S.prodPt_uniq _ _ _ (by rw [σ.naturality, S.prodPt_fst])
    (by rw [σ.naturality, S.prodPt_snd])

def actHom (σ : Pi1 F) : ModHom (stalkMod S M) (stalkMod S M) where
  toFun := Quot.lift (fun a => Quot.mk _ (actRep M σ a)) (fun _ _ h => Quot.sound (act_resp M σ h))
  map_zero := by
    apply Quot.sound
    refine ⟨S.prodObj S.baseObj S.baseObj, S.prodPt (σ.app _ S.basePt) S.basePt, S.fst, S.snd,
      ?_, ?_, ?_⟩
    · simp only [actRep, zeroRep, S.prodPt_fst]
    · simp only [zeroRep, S.prodPt_snd]
    · simp only [actRep, zeroRep, ModHom.map_zero]
  map_add x y := by
    obtain ⟨a, rfl⟩ := Quot.exists_rep x
    obtain ⟨b, rfl⟩ := Quot.exists_rep y
    show Quot.mk _ (actRep M σ (addRep S M a b)) =
      Quot.mk _ (addRep S M (actRep M σ a) (actRep M σ b))
    simp only [actRep, addRep, app_prodPt]
  map_smul r x := by
    obtain ⟨a, rfl⟩ := Quot.exists_rep x
    rfl

def phiRep {N : ModPresheaf C R} (φ : ModPresheafHom M N) (a : GermRep (F := F) M) :
    GermRep (F := F) N := ⟨a.Y, a.y, (φ.app a.Y).toFun a.t⟩

theorem phi_resp {N : ModPresheaf C R} (φ : ModPresheafHom M N) {a a' : GermRep (F := F) M}
    (h : StalkRel M a a') : StalkRel N (phiRep M φ a) (phiRep M φ a') := by
  obtain ⟨Z, z, p₁, p₂, h₁, h₂, h₃⟩ := h
  exact ⟨Z, z, p₁, p₂, h₁, h₂, by simp only [phiRep, φ.naturality, h₃]⟩

def phiHom {N : ModPresheaf C R} (φ : ModPresheafHom M N) :
    ModHom (stalkMod S M) (stalkMod S N) where
  toFun := Quot.lift (fun a => Quot.mk _ (phiRep M φ a)) (fun _ _ h => Quot.sound (phi_resp M φ h))
  map_zero := by
    show Quot.mk _ (phiRep M φ (zeroRep S M)) = Quot.mk _ (zeroRep S N)
    simp only [phiRep, zeroRep, ModHom.map_zero]
  map_add x y := by
    obtain ⟨a, rfl⟩ := Quot.exists_rep x
    obtain ⟨b, rfl⟩ := Quot.exists_rep y
    show Quot.mk _ (phiRep M φ (addRep S M a b)) =
      Quot.mk _ (addRep S N (phiRep M φ a) (phiRep M φ b))
    simp only [phiRep, addRep, ModHom.map_add, φ.naturality]
  map_smul r x := by
    obtain ⟨a, rfl⟩ := Quot.exists_rep x
    show Quot.mk _ (phiRep M φ (smulRep M r a)) = Quot.mk _ (smulRep N r (phiRep M φ a))
    simp only [phiRep, smulRep, ModHom.map_smul]

end

end OMA.P_mo_476113

open OMA.P_mo_476113 OMA.S_mo_476113 in
/-- Germs are added on fiber products `Y₁ × Y₂`, using pullbacks for transitivity; the `π₁`-action
moves the point `y ↦ σ_Y(y)` and the representable stalk is evaluated by `[(Y, y, f)] ↦ F f y`. -/
theorem OMA.solution : type_of% @OMA.S_mo_476113.main := by
  intro C F S R
  refine ⟨⟨fun M => stalkMod S M, fun M σ => actHom S M σ, fun M => rel_equiv S M,
    fun M σ a => rfl, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro M x; obtain ⟨a, rfl⟩ := Quot.exists_rep x; rfl
  · intro M σ τ x; obtain ⟨a, rfl⟩ := Quot.exists_rep x; rfl
  · intro M σ x
    obtain ⟨a, rfl⟩ := Quot.exists_rep x
    constructor
    · show Quot.mk _ ⟨a.Y, σ.inv a.Y (σ.app a.Y a.y), a.t⟩ = Quot.mk _ a
      rw [σ.inv_app]
    · show Quot.mk _ ⟨a.Y, σ.app a.Y (σ.inv a.Y a.y), a.t⟩ = Quot.mk _ a
      rw [σ.app_inv]
  · intro M N φ
    refine ⟨phiHom S M φ, fun a => rfl, fun σ x => ?_⟩
    obtain ⟨a, rfl⟩ := Quot.exists_rep x
    rfl
  · intro X
    refine ⟨Quot.lift (fun a : RepGerm F X => F.map a.f a.y) ?_, fun x => Quot.mk _ ⟨X, x, C.id X⟩,
      fun σ => Quot.lift (fun a : RepGerm F X => Quot.mk _ ⟨a.Y, σ.app a.Y a.y, a.f⟩) ?_,
      fun a => rfl, fun x => F.map_id X x, ?_, fun σ a => rfl, ?_⟩
    · rintro a b ⟨Z, z, p₁, p₂, h₁, h₂, h₃⟩
      show F.map a.f a.y = F.map b.f b.y
      rw [← h₁, ← h₂, ← F.map_comp, ← F.map_comp, h₃]
    · rintro a b ⟨Z, z, p₁, p₂, h₁, h₂, h₃⟩
      apply Quot.sound
      exact ⟨Z, σ.app Z z, p₁, p₂, by rw [σ.naturality, h₁], by rw [σ.naturality, h₂], h₃⟩
    · intro q
      obtain ⟨a, rfl⟩ := Quot.exists_rep q
      apply Quot.sound
      exact ⟨a.Y, a.y, a.f, C.id _, rfl, F.map_id _ _, by rw [C.comp_id, C.id_comp]⟩
    · intro σ q
      obtain ⟨a, rfl⟩ := Quot.exists_rep q
      show F.map a.f (σ.app a.Y a.y) = σ.app X (F.map a.f a.y)
      exact σ.naturality a.f a.y
