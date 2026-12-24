import OMAStatements.S_mo_343587
import Mathlib.Data.ZMod.Defs

open OMA.S_mo_343587

namespace OMA.CenterProof

private theorem interchange {α : Type} (m n : α → α → α) (e u : α)
    (l : ∀ x, m e x = x) (r : ∀ x, m x e = x)
    (s : ∀ x, n u x = x) (t : ∀ x, n x u = x)
    (h : ∀ a b c d, n (m a b) (m c d) = m (n a c) (n b d)) :
    e = u ∧ (∀ a b, m a b = n a b) ∧
    (∀ a b c, m (m a b) c = m a (m b c)) ∧ (∀ a b, m a b = m b a) := by
  have he : e = u := by simpa only [l, r, s, t] using (h u e e u).symm
  subst u
  have hm : ∀ a b, m a b = n a b := fun a b => by
    simpa only [l, r, s, t] using (h a e e b).symm
  have eq : n = m := (funext fun a => funext (hm a)).symm
  subst n
  exact ⟨rfl, hm, fun a b c => by simpa only [l, r] using h a b e c,
    fun a b => by simpa only [l, r] using h e b a e |>.symm⟩

private def magma (a b : Fin 3) : Fin 3 :=
  if a = 0 then b else if b = 0 then a else if a = 1 then 2 else 0

private def sectionOf {C : MonCat} (b : Braiding C) : MonoidalSection C where
  hb X := ⟨b.braid X, b.braidInv X, b.braid_inv X, b.inv_braid X,
    fun f => b.nat (C.id X) f, b.hex2 X⟩
  map_comm f Z := b.nat f (C.id Z)
  tensor_hb := b.hex1

private def braidOf {C : MonCat} (s : MonoidalSection C) : Braiding C where
  braid X := (s.hb X).hom
  braidInv X := (s.hb X).inv
  braid_inv X := (s.hb X).hom_inv
  inv_braid X := (s.hb X).inv_hom
  nat {X Y U V} f g := by
    have e : C.tensorHom f g = C.comp (C.tensorHom f (C.id V)) (C.tensorHom (C.id X) g) := by
      rw [← C.tensorHom_comp, C.comp_id, C.id_comp]
    rw [e, ← C.comp_assoc, s.map_comm, C.comp_assoc, (s.hb X).nat,
      ← C.comp_assoc, ← C.tensorHom_comp, C.id_comp, C.comp_id]
  hex1 := s.tensor_hb
  hex2 X := (s.hb X).hex

variable {C : MonCat}

private theorem extend {X Y Z W : C.Obj} {a : C.Hom Y Z} {b : C.Hom X Y}
    {d : C.Hom X Z} (e : C.comp a b = d) (f : C.Hom W X) :
    C.comp a (C.comp b f) = C.comp d f := by rw [← C.comp_assoc, e]

private theorem extend3 {X Y Z W V : C.Obj} {a : C.Hom Y Z} {b : C.Hom X Y}
    {c : C.Hom W X} {d : C.Hom W Z} (e : C.comp a (C.comp b c) = d) (f : C.Hom V W) :
    C.comp a (C.comp b (C.comp c f)) = C.comp d f := by
  rw [← e, C.comp_assoc, C.comp_assoc]

private theorem cancel {X Y Z : C.Obj} {p : C.Hom Y Z} {q : C.Hom Z Y}
    (h : C.comp q p = C.id Y) {f g : C.Hom X Y} (e : C.comp p f = C.comp p g) :
    f = g := by
  simpa only [← C.comp_assoc, h, C.id_comp] using congrArg (C.comp q) e

private theorem leftTensor {X Y Z W : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.tensorHom (C.comp g f) (C.id W) =
      C.comp (C.tensorHom g (C.id W)) (C.tensorHom f (C.id W)) := by
  rw [← C.tensorHom_comp, C.id_comp]

private theorem rightTensor {X Y Z W : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.tensorHom (C.id W) (C.comp g f) =
      C.comp (C.tensorHom (C.id W) g) (C.tensorHom (C.id W) f) := by
  rw [← C.tensorHom_comp, C.id_comp]

private theorem invNat {X Y U V S T : C.Obj}
    (f : C.Hom X Y) (g : C.Hom U V) (h : C.Hom S T) :
    C.comp (C.assocInv Y V T) (C.tensorHom f (C.tensorHom g h)) =
      C.comp (C.tensorHom (C.tensorHom f g) h) (C.assocInv X U S) := by
  apply cancel (C.assoc_inv Y V T)
  rw [extend (C.inv_assoc Y V T), C.id_comp, extend (C.assoc_nat f g h),
    C.comp_assoc, C.inv_assoc, C.comp_id]

private def unitHB (C : MonCat) : HalfBraiding C C.unit where
  hom X := C.comp (C.runitInv X) (C.lunit X)
  inv X := C.comp (C.lunitInv X) (C.runit X)
  hom_inv X := by
    rw [C.comp_assoc, extend (C.inv_runit X), C.id_comp, C.lunit_inv]
  inv_hom X := by
    rw [C.comp_assoc, extend (C.inv_lunit X), C.id_comp, C.runit_inv]
  nat {X Y} f := by
    apply cancel (C.runit_inv Y)
    rw [C.comp_assoc (C.runitInv Y), extend (C.inv_runit Y), C.id_comp,
      C.lunit_nat, extend (C.runit_nat f), C.comp_assoc, extend (C.inv_runit X), C.id_comp]
  hex X Y := by
    apply cancel (C.runit_inv (C.tensor X Y))
    rw [extend (C.inv_runit _), C.id_comp, ← C.runit_tensor, C.comp_assoc,
      extend (C.inv_assoc _ _ _), C.id_comp, ← C.comp_assoc, ← rightTensor,
      extend (C.inv_runit Y), C.id_comp, extend (C.triangle X Y),
      ← C.comp_assoc, ← leftTensor, extend (C.inv_runit X), C.id_comp, C.lunit_tensor]

private theorem pent1 (C : MonCat) (W X Y Z : C.Obj) :
    C.comp (C.tensorHom (C.id W) (C.assocInv X Y Z)) (C.assoc W X (C.tensor Y Z)) =
      C.comp (C.assoc W (C.tensor X Y) Z)
        (C.comp (C.tensorHom (C.assoc W X Y) (C.id Z)) (C.assocInv (C.tensor W X) Y Z)) := by
  have e := congrArg (fun f => C.comp f (C.assocInv (C.tensor W X) Y Z)) (C.pentagon W X Y Z)
  simp only [C.comp_assoc, C.inv_assoc, C.comp_id] at e
  rw [e, ← C.comp_assoc, ← rightTensor, C.assoc_inv, C.tensorHom_id, C.id_comp]

private theorem pent2 (C : MonCat) (W X Y Z : C.Obj) :
    C.comp (C.assocInv W X (C.tensor Y Z))
        (C.comp (C.tensorHom (C.id W) (C.assoc X Y Z)) (C.assoc W (C.tensor X Y) Z)) =
      C.comp (C.assoc (C.tensor W X) Y Z) (C.tensorHom (C.assocInv W X Y) (C.id Z)) := by
  apply cancel (C.assoc_inv W X (C.tensor Y Z))
  rw [extend (C.inv_assoc _ _ _), C.id_comp, extend (C.pentagon W X Y Z)]
  simp only [C.comp_assoc, ← leftTensor, C.inv_assoc, C.tensorHom_id, C.comp_id]

private theorem pent3 (C : MonCat) (W X Y Z : C.Obj) :
    C.comp (C.tensorHom (C.assocInv W X Y) (C.id Z))
        (C.comp (C.assocInv W (C.tensor X Y) Z) (C.tensorHom (C.id W) (C.assocInv X Y Z))) =
      C.comp (C.assocInv (C.tensor W X) Y Z) (C.assocInv W X (C.tensor Y Z)) := by
  have e := congrArg (fun f => C.comp f (C.assocInv W X (C.tensor Y Z))) (pent1 C W X Y Z)
  simp only [C.comp_assoc, C.inv_assoc, C.comp_id] at e
  rw [e, extend (C.assoc_inv _ _ _), C.id_comp, ← C.comp_assoc, ← leftTensor,
    C.assoc_inv, C.tensorHom_id, C.id_comp]

private theorem swap {X Y S T : C.Obj} (f : C.Hom X Y) (g : C.Hom S T) :
    C.comp (C.tensorHom f (C.id T)) (C.tensorHom (C.id X) g) =
      C.comp (C.tensorHom (C.id Y) g) (C.tensorHom f (C.id S)) := by
  simp only [← C.tensorHom_comp, C.id_comp, C.comp_id]

variable {A B : C.Obj} (a : HalfBraiding C A) (b : HalfBraiding C B)

private def cross (Z : C.Obj) : C.Hom (C.tensor (C.tensor A B) Z) (C.tensor Z (C.tensor A B)) :=
  C.comp (C.assoc Z A B)
    (C.comp (C.tensorHom (a.hom Z) (C.id B))
      (C.comp (C.assocInv A Z B)
        (C.comp (C.tensorHom (C.id A) (b.hom Z)) (C.assoc A B Z))))

private def uncross (Z : C.Obj) : C.Hom (C.tensor Z (C.tensor A B)) (C.tensor (C.tensor A B) Z) :=
  C.comp (C.assocInv A B Z)
    (C.comp (C.tensorHom (C.id A) (b.inv Z))
      (C.comp (C.assoc A Z B)
        (C.comp (C.tensorHom (a.inv Z) (C.id B)) (C.assocInv Z A B))))

private theorem crossNat {Y Z : C.Obj} (f : C.Hom Y Z) :
    C.comp (cross a b Z) (C.tensorHom (C.id (C.tensor A B)) f) =
      C.comp (C.tensorHom f (C.id (C.tensor A B))) (cross a b Y) := by
  simp only [cross, C.comp_assoc, ← C.tensorHom_id A B]
  rw [C.assoc_nat, ← C.comp_assoc (C.tensorHom (C.id A) (b.hom Z)), ← rightTensor,
    b.nat f, rightTensor, C.comp_assoc (C.tensorHom (C.id A) (C.tensorHom f (C.id B))),
    extend (invNat (C.id A) f (C.id B))]
  simp only [C.comp_assoc]
  rw [← C.comp_assoc (C.tensorHom (a.hom Z) (C.id B)), ← leftTensor, a.nat f,
    leftTensor, C.comp_assoc (C.tensorHom (C.tensorHom f (C.id A)) (C.id B)),
    extend (C.assoc_nat f (C.id A) (C.id B)), C.comp_assoc]

set_option maxHeartbeats 800000 in
private theorem crossHex (Y Z : C.Obj) :
    cross a b (C.tensor Y Z) =
      C.comp (C.assocInv Y Z (C.tensor A B))
        (C.comp (C.tensorHom (C.id Y) (cross a b Z))
          (C.comp (C.assoc Y (C.tensor A B) Z)
            (C.comp (C.tensorHom (cross a b Y) (C.id Z)) (C.assocInv (C.tensor A B) Y Z)))) := by
  simp only [cross, a.hex Y Z, b.hex Y Z, leftTensor, rightTensor, C.comp_assoc]
  rw [pent1 C A B Y Z, extend (C.assoc_nat (C.id A) (b.hom Y) (C.id Z)).symm,
    extend3 (pent3 C A Y Z B)]
  simp only [C.comp_assoc]
  rw [extend (invNat (C.id A) (C.id Y) (b.hom Z)), C.tensorHom_id,
    C.comp_assoc (C.tensorHom (C.id (C.tensor A Y)) (b.hom Z)),
    extend3 (pent2 C A Y B Z)]
  simp only [C.comp_assoc]
  rw [extend (invNat (a.hom Y) (C.id Z) (C.id B)).symm, C.tensorHom_id,
    C.comp_assoc (C.assocInv (C.tensor Y A) Z B), extend (swap (a.hom Y) (b.hom Z)),
    C.comp_assoc (C.tensorHom (C.id (C.tensor Y A)) (b.hom Z)),
    ← C.tensorHom_id B Z, extend (C.assoc_nat (a.hom Y) (C.id B) (C.id Z)).symm]
  simp only [C.comp_assoc]
  rw [extend (pent2 C Y Z A B).symm]
  simp only [C.comp_assoc]
  rw [extend (C.assoc_nat (C.id Y) (a.hom Z) (C.id B))]
  simp only [C.comp_assoc]
  rw [extend3 (pent1 C Y A Z B).symm, ← C.tensorHom_id Y A]
  simp only [C.comp_assoc]
  rw [extend (C.assoc_nat (C.id Y) (C.id A) (b.hom Z))]
  simp only [C.comp_assoc]
  rw [extend (C.pentagon Y A B Z)]
  simp only [C.comp_assoc]

private def productHB : HalfBraiding C (C.tensor A B) where
  hom := cross a b
  inv := uncross a b
  hom_inv Z := by
    simp only [cross, uncross, C.comp_assoc]
    rw [extend (C.assoc_inv Z A B), C.id_comp,
      ← C.comp_assoc (C.tensorHom (a.inv Z) (C.id B)), ← leftTensor,
      a.hom_inv, C.tensorHom_id, C.id_comp, extend (C.inv_assoc A Z B), C.id_comp,
      ← C.comp_assoc (C.tensorHom (C.id A) (b.inv Z)), ← rightTensor,
      b.hom_inv, C.tensorHom_id, C.id_comp, C.assoc_inv]
  inv_hom Z := by
    simp only [cross, uncross, C.comp_assoc]
    rw [extend (C.inv_assoc A B Z), C.id_comp,
      ← C.comp_assoc (C.tensorHom (C.id A) (b.hom Z)), ← rightTensor,
      b.inv_hom, C.tensorHom_id, C.id_comp, extend (C.assoc_inv A Z B), C.id_comp,
      ← C.comp_assoc (C.tensorHom (a.hom Z) (C.id B)), ← leftTensor,
      a.inv_hom, C.tensorHom_id, C.id_comp, C.inv_assoc]
  nat := crossNat a b
  hex := crossHex a b

private def forward :
    CenterHom C ⟨C.tensor A B, productHB a b⟩ ⟨C.tensor B A, productHB b a⟩ where
  val := a.hom B
  comm Z := by
    have e := congrArg (fun f => C.comp (C.assoc Z B A) (C.comp f (C.assoc A B Z)))
      (a.nat (b.hom Z)).symm
    rw [a.hex B Z, a.hex Z B] at e
    simp only [C.comp_assoc, C.assoc_inv, C.comp_id, extend (C.inv_assoc Z B A), C.id_comp] at e
    simpa only [productHB, cross, C.comp_assoc] using e

private def backward :
    CenterHom C ⟨C.tensor B A, productHB b a⟩ ⟨C.tensor A B, productHB a b⟩ where
  val := a.inv B
  comm Z := by
    have e := (forward a b).comm Z
    dsimp only [forward] at e
    have h : C.comp (C.tensorHom (C.id Z) (a.inv B)) (C.tensorHom (C.id Z) (a.hom B)) =
        C.id (C.tensor Z (C.tensor A B)) := by
      rw [← rightTensor, a.hom_inv, C.tensorHom_id]
    dsimp only
    apply cancel h
    rw [extend e.symm, C.comp_assoc, ← leftTensor, a.inv_hom, C.tensorHom_id, C.comp_id,
      ← C.comp_assoc, ← rightTensor, a.inv_hom, C.tensorHom_id, C.id_comp]

private structure Arrow (X Y : ZMod 4) where
  same : X = Y
  phase : ZMod 4

private theorem phase_ext {X Y : ZMod 4} {f g : Arrow X Y} (h : f.phase = g.phase) : f = g := by
  cases f
  cases g
  cases h
  rfl

private abbrev pointed : MonCat where
  Obj := ZMod 4
  Hom := Arrow
  id _ := ⟨rfl, 0⟩
  comp g f := ⟨f.same.trans g.same, g.phase + f.phase⟩
  id_comp f := phase_ext (zero_add f.phase)
  comp_id f := phase_ext (add_zero f.phase)
  comp_assoc h g f := phase_ext (add_assoc h.phase g.phase f.phase)
  unit := 0
  tensor := (· + ·)
  tensorHom f g := ⟨congrArg₂ (· + ·) f.same g.same, f.phase + g.phase⟩
  tensorHom_id _ _ := phase_ext (zero_add _)
  tensorHom_comp g f k h := phase_ext (add_add_add_comm g.phase f.phase k.phase h.phase)
  assoc X Y Z := ⟨add_assoc X Y Z, 0⟩
  assocInv X Y Z := ⟨(add_assoc X Y Z).symm, 0⟩
  assoc_inv _ _ _ := phase_ext (zero_add _)
  inv_assoc _ _ _ := phase_ext (zero_add _)
  assoc_nat f g h := phase_ext (by simp [add_assoc])
  lunit X := ⟨zero_add X, 0⟩
  lunitInv X := ⟨(zero_add X).symm, 0⟩
  lunit_inv _ := phase_ext (zero_add _)
  inv_lunit _ := phase_ext (zero_add _)
  lunit_nat f := phase_ext (by simp)
  runit X := ⟨add_zero X, 0⟩
  runitInv X := ⟨(add_zero X).symm, 0⟩
  runit_inv _ := phase_ext (zero_add _)
  inv_runit _ := phase_ext (zero_add _)
  runit_nat f := phase_ext (by simp)
  pentagon _ _ _ _ := phase_ext (by simp)
  triangle _ _ := phase_ext (by simp)
  lunit_tensor _ _ := phase_ext (by simp)
  runit_tensor _ _ := phase_ext (by simp)

private def phases : Braiding pointed where
  braid X Y := ⟨add_comm X Y, X * Y⟩
  braidInv X Y := ⟨(add_comm X Y).symm, -(X * Y)⟩
  braid_inv X Y := phase_ext (neg_add_cancel _)
  inv_braid X Y := phase_ext (add_neg_cancel _)
  nat {X Y U V} f g := phase_ext (by
    change Y * V + (f.phase + g.phase) = g.phase + f.phase + X * U
    have e : X * U = Y * V := congrArg₂ (· * ·) f.same g.same
    rw [e, add_comm f.phase g.phase, add_comm])
  hex1 X Y Z := phase_ext (by simp [pointed, add_mul])
  hex2 X Y Z := phase_ext (by simp [pointed, mul_add, add_comm])

end OMA.CenterProof

open OMA.CenterProof

theorem OMA.solution : type_of% @OMA.S_mo_343587.main := by
  refine ⟨@interchange, ?_, ?_, ?_, ?_⟩
  · exact ⟨magma, by decide, by decide, 1, 1, 1, by decide⟩
  · intro C
    exact ⟨sectionOf, braidOf, fun _ => rfl, fun _ => rfl⟩
  · intro C
    refine ⟨⟨unitHB C, fun _ => rfl⟩, fun A B => ?_⟩
    exact ⟨productHB A.hb B.hb, productHB B.hb A.hb, forward A.hb B.hb,
      backward A.hb B.hb, rfl, rfl, A.hb.hom_inv B.obj, A.hb.inv_hom B.obj⟩
  · refine ⟨pointed, phases, 1, 1, ?_⟩
    intro e
    have h := congrArg Arrow.phase e
    exact (by decide : (1 : ZMod 4) * 1 + 1 * 1 ≠ 0) h
