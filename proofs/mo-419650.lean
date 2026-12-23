import OMAStatements.S_mo_419650
import Mathlib

open OMA.S_mo_419650

namespace OMA.P_mo_419650
variable {C : SmallCat} {F : FinSetFunctor C} (G : ProGaloisSystem C F)

def ev (i : G.I.Idx) : Equiv (AutObj C (G.P i)) (Fin (F.card (G.P i))) where
  toFun g := F.map g.hom (G.pt i)
  invFun := G.galoisAct i
  left_inv g := (G.galoisAct_unique i g _ rfl).symm
  right_inv := G.galoisAct_eval i

lemma aut_ext (i : G.I.Idx) (g h : AutObj C (G.P i))
    (he : F.map g.hom (G.pt i) = F.map h.hom (G.pt i)) : g = h :=
  (ev G i).injective he

abbrev group (i : G.I.Idx) : FinGroup where
  Carrier := AutObj C (G.P i)
  card := F.card (G.P i)
  equivFin := ev G i
  one := AutObj.refl C (G.P i)
  mul g h := h.mul g
  inv := AutObj.symm
  one_mul g := by apply aut_ext G i; simp [AutObj.mul, AutObj.refl, C.comp_id]
  mul_one g := by apply aut_ext G i; simp [AutObj.mul, AutObj.refl, C.id_comp]
  mul_assoc g h k := by apply aut_ext G i; simp [AutObj.mul, C.comp_assoc]
  inv_mul g := by apply aut_ext G i; simp [AutObj.mul, AutObj.symm, AutObj.refl, g.hom_inv]
  mul_inv g := by apply aut_ext G i; simp [AutObj.mul, AutObj.symm, AutObj.refl, g.inv_hom]

def down {i j : G.I.Idx} (h : G.I.le i j) (g : AutObj C (G.P j)) :=
  G.galoisAct i (F.map (G.trans h) (F.map g.hom (G.pt j)))

lemma down_eval {i j : G.I.Idx} (h : G.I.le i j) (g : AutObj C (G.P j)) :
    F.map (down G h g).hom (G.pt i) = F.map (G.trans h) (F.map g.hom (G.pt j)) :=
  G.galoisAct_eval _ _

lemma down_comm {i j : G.I.Idx} (h : G.I.le i j) (g : AutObj C (G.P j)) (x : Fin (F.card (G.P j))) :
    F.map (G.trans h) (F.map g.hom x) = F.map (down G h g).hom (F.map (G.trans h) x) := by
  rw [← F.map_comp, G.trans_equivariant h g, F.map_comp]
  rfl

abbrev sys : FinGroupInvSys G.I where
  grp := group G
  trans {i j} h := {
    toFun := down G h
    map_one := by
      apply aut_ext G i
      simp [group, down_eval, AutObj.refl, F.map_id, G.pt_compat]
    map_mul := by
      intro a b
      apply aut_ext G i
      change F.map (down G h (b.mul a)).hom (G.pt i) =
        F.map ((down G h b).mul (down G h a)).hom (G.pt i)
      rw [down_eval]
      simp only [AutObj.mul, F.map_comp]
      rw [down_comm G h b, down_eval]
  }
  trans_refl i g := by
    apply aut_ext G i
    change F.map (down G (G.I.le_refl i) g).hom (G.pt i) = _
    rw [down_eval, G.trans_refl, F.map_id]
  trans_comp hij hjk g := by
    apply aut_ext G _
    change F.map (down G hij (down G hjk g)).hom _ = F.map (down G (G.I.le_trans hij hjk) g).hom _
    rw [down_eval, down_eval, down_eval, ← F.map_comp, G.trans_comp]

def encode (σ : NatEnd F) : ProfiniteLimit (sys G) where
  val i := G.galoisAct i (σ.app (G.P i) (G.pt i))
  compat h := by
    apply aut_ext G _
    change F.map (down G h (G.galoisAct _ _)).hom _ = F.map (G.galoisAct _ _).hom _
    rw [down_eval, G.galoisAct_eval, G.galoisAct_eval, ← σ.nat, G.pt_compat]

def pts (p : ProfiniteLimit (sys G)) (i : G.I.Idx) :=
  F.map (p.val i : AutObj C (G.P i)).hom (G.pt i)

lemma pts_comp (p : ProfiniteLimit (sys G)) {i j : G.I.Idx} (h : G.I.le i j) :
    F.map (G.trans h) (pts G p j) = pts G p i := by
  have he : down G h (p.val j) = p.val i := p.compat h
  unfold pts
  rw [← down_eval, he]

lemma realize (p : ProfiniteLimit (sys G)) {X : C.Obj} {i j : G.I.Idx}
    (f : C.Hom (G.P i) X) (g : C.Hom (G.P j) X)
    (h : F.map f (G.pt i) = F.map g (G.pt j)) :
    F.map f (pts G p i) = F.map g (pts G p j) := by
  obtain ⟨k, hi, hj, he⟩ := G.rep_unique f g h
  rw [← pts_comp G p hi, ← pts_comp G p hj, ← F.map_comp, ← F.map_comp, he]

def decode (p : ProfiniteLimit (sys G)) : NatEnd F where
  app X x := F.map (G.repHom X x) (pts G p (G.repIdx X x))
  nat f x := by
    rw [← F.map_comp]
    apply realize G p
    rw [G.rep_eval, F.map_comp, G.rep_eval]

lemma decode_eval (p : ProfiniteLimit (sys G)) {X : C.Obj} {i : G.I.Idx}
    (f : C.Hom (G.P i) X) :
    (decode G p).app X (F.map f (G.pt i)) = F.map f (pts G p i) := by
  apply realize G p
  exact G.rep_eval _ _

lemma end_ext (a b : NatEnd F) (h : ∀ X x, a.app X x = b.app X x) : a = b := by
  cases a with
  | mk a ha =>
    cases b with
    | mk b hb =>
      have : a = b := funext fun X => funext fun x => h X x
      subst b
      rfl

lemma decode_encode (σ : NatEnd F) : decode G (encode G σ) = σ := by
  apply end_ext
  intro X x
  change F.map (G.repHom X x) (F.map (G.galoisAct _ _).hom _) = _
  rw [G.galoisAct_eval, ← σ.nat, G.rep_eval]

lemma lim_ext (p q : ProfiniteLimit (sys G)) (h : ∀ i, p.val i = q.val i) : p = q := by
  cases p with
  | mk p hp =>
    cases q with
    | mk q hq =>
      have : p = q := funext h
      subst q
      rfl

lemma encode_decode (p : ProfiniteLimit (sys G)) : encode G (decode G p) = p := by
  apply lim_ext G
  intro i
  change G.galoisAct i ((decode G p).app _ (G.pt i)) = p.val i
  symm
  apply G.galoisAct_unique
  rw [← F.map_id (G.P i) (G.pt i), decode_eval, F.map_id, F.map_id]
  rfl

lemma app_surj (G : ProGaloisSystem C F) (σ : NatEnd F) (X : C.Obj) : Function.Surjective (σ.app X) := by
  intro x
  let i := G.repIdx X x
  let f := G.repHom X x
  let g := G.galoisAct i (σ.app (G.P i) (G.pt i))
  refine ⟨F.map f (F.map g.inv (G.pt i)), ?_⟩
  rw [σ.nat, σ.nat, ← G.galoisAct_eval i (σ.app (G.P i) (G.pt i))]
  change F.map f (F.map g.inv (F.map g.hom (G.pt i))) = x
  rw [← F.map_comp g.inv g.hom, g.inv_hom, F.map_id]
  exact G.rep_eval X x

noncomputable def upgrade (G : ProGaloisSystem C F) (σ : NatEnd F) : NatAut F := by
  classical
  let e (X : C.Obj) := Equiv.ofBijective (σ.app X)
    ⟨(Finite.injective_iff_surjective).2 (app_surj G σ X), app_surj G σ X⟩
  exact {
    toEnd := σ
    invEnd := {
      app X := (e X).symm
      nat := by
        intro X Y f x
        apply (e Y).injective
        change e Y ((e Y).symm (F.map f x)) = σ.app Y (F.map f ((e X).symm x))
        rw [Equiv.apply_symm_apply, σ.nat]
        change F.map f x = F.map f (e X ((e X).symm x))
        rw [Equiv.apply_symm_apply]
    }
    left_inv X x := (e X).symm_apply_apply x
    right_inv X x := (e X).apply_symm_apply x
  }

lemma natAut_ext (a b : NatAut F) (h : a.toEnd = b.toEnd) : a = b := by
  have hi : a.invEnd = b.invEnd := by
    apply end_ext
    intro X x
    calc
      a.invEnd.app X x = a.invEnd.app X (b.toEnd.app X (b.invEnd.app X x)) := by rw [b.right_inv]
      _ = b.invEnd.app X x := by rw [← h, a.left_inv]
  cases a
  cases b
  cases h
  cases hi
  rfl

noncomputable def iso : AutProfiniteIso F (sys G) where
  equiv := {
    toFun a := encode G a.toEnd
    invFun p := upgrade G (decode G p)
    left_inv a := by
      apply natAut_ext
      exact decode_encode G _
    right_inv p := encode_decode G p
  }
  map_one := by
    apply lim_ext G
    intro i
    change G.galoisAct i (G.pt i) = AutObj.refl C (G.P i)
    symm
    apply G.galoisAct_unique
    exact F.map_id _ _
  map_mul a b := by
    apply lim_ext G
    intro i
    apply aut_ext G i
    change F.map (G.galoisAct i (a.toEnd.app _ (b.toEnd.app _ (G.pt i)))).hom _ =
      F.map ((G.galoisAct i (b.toEnd.app _ (G.pt i))).mul (G.galoisAct i (a.toEnd.app _ (G.pt i)))).hom _
    rw [G.galoisAct_eval, ← G.galoisAct_eval i (b.toEnd.app _ (G.pt i)), a.toEnd.nat]
    simp [AutObj.mul, F.map_comp, G.galoisAct_eval]

lemma factors : ActionFactorsThroughFinite F (sys G) (iso G) := by
  intro X x
  refine ⟨G.repIdx X x, fun g => F.map (G.repHom X x) (F.map g.hom (G.pt _)), ?_⟩
  intro a
  change _ = F.map (G.repHom X x) (F.map (G.galoisAct _ _).hom _)
  rw [G.galoisAct_eval, ← a.toEnd.nat, G.rep_eval]

abbrev dyIdx : DirectedIdx where
  Idx := Nat
  le := Nat.le
  le_refl := Nat.le_refl
  le_trans := Nat.le_trans
  directed i j := ⟨max i j, Nat.le_max_left .., Nat.le_max_right ..⟩

def zeroPt (i : Nat) : Fin (2^i) := ⟨0, Nat.pow_pos (by decide)⟩

def dyHom {i j : Nat} (h : j ≤ i) (c : Fin (2^j)) : dyadicGaloisCat.Hom i j := ⟨PLift.up h, c⟩

def dyAut (i : Nat) (c : Fin (2^i)) : AutObj dyadicGaloisCat i where
  hom := dyHom (Nat.le_refl _) c
  inv := dyHom (Nat.le_refl _) ⟨(2^i - c.val) % 2^i, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  hom_inv := by
    apply Prod.ext
    · rfl
    · apply Fin.ext
      change (((2^i - c.val) % 2^i) + c.val) % 2^i = 0
      rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt c.isLt), Nat.mod_self]
  inv_hom := by
    apply Prod.ext
    · rfl
    · apply Fin.ext
      change (c.val + (2^i - c.val) % 2^i) % 2^i = 0
      rw [Nat.add_mod_mod, Nat.add_sub_of_le (Nat.le_of_lt c.isLt), Nat.mod_self]

lemma dyAut_ext {D : SmallCat} {i : D.Obj} (a b : AutObj D i) (h : a.hom = b.hom) : a = b := by
  have hi : a.inv = b.inv := by
    calc
      a.inv = D.comp a.inv (D.id i) := (D.comp_id _).symm
      _ = D.comp a.inv (D.comp b.hom b.inv) := by rw [b.hom_inv]
      _ = D.comp (D.comp a.inv a.hom) b.inv := by rw [h, D.comp_assoc]
      _ = b.inv := by rw [a.inv_hom, D.id_comp]
  cases a
  cases b
  cases h
  cases hi
  rfl

def dyG : ProGaloisSystem dyadicGaloisCat dyadicFibreFunctor where
  I := dyIdx
  P := id
  trans h := dyHom h (zeroPt _)
  trans_refl _ := rfl
  trans_comp h k := by
    apply Prod.ext
    · rfl
    · apply Fin.ext
      simp [dyadicGaloisCat, dyHom, zeroPt]
  pt := zeroPt
  pt_compat h := by
    apply Fin.ext
    simp [dyadicFibreFunctor, dyHom, zeroPt]
  repIdx X _ := X
  repHom _ x := dyHom (Nat.le_refl _) x
  rep_eval (X : Nat) x := by
    apply Fin.ext
    change (0 + x.val) % 2^X = x.val
    rw [Nat.zero_add]
    exact Nat.mod_eq_of_lt x.isLt
  rep_unique {X i j : Nat} f g h := by
    refine ⟨max i j, Nat.le_max_left .., Nat.le_max_right .., ?_⟩
    apply Prod.ext
    · rfl
    · apply Fin.ext
      exact congrArg Fin.val h
  galoisAct := dyAut
  galoisAct_eval (i : Nat) y := by
    apply Fin.ext
    change (0 + y.val) % 2^i = y.val
    rw [Nat.zero_add]
    exact Nat.mod_eq_of_lt y.isLt
  galoisAct_unique (i : Nat) g y h := by
    apply dyAut_ext
    apply Prod.ext
    · rfl
    · apply Fin.ext
      have he := congrArg Fin.val h
      change (0 + g.hom.2.val) % 2^i = y.val at he
      rw [Nat.zero_add, Nat.mod_eq_of_lt (show g.hom.2.val < 2^i from g.hom.2.isLt)] at he
      exact he
  trans_equivariant {i j : Nat} h g := by
    apply Prod.ext
    · rfl
    · apply Fin.ext
      change (g.hom.2.val + 0) % 2^i = (0 + ((0 + g.hom.2.val) % 2^j + 0) % 2^i) % 2^i
      simp only [Nat.add_zero, Nat.zero_add, Nat.mod_mod]
      exact (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show i ≤ j from h))).symm

def dyShift : NatEnd dyadicFibreFunctor where
  app (n : Nat) x := ⟨(x.val + 1) % 2^n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  nat {X Y : Nat} f x := by
    apply Fin.ext
    change (((x.val + f.2.val) % 2^Y) + 1) % 2^Y = (((x.val + 1) % 2^X) + f.2.val) % 2^Y
    rw [Nat.mod_add_mod]
    have hd : 2^Y ∣ 2^X := Nat.pow_dvd_pow 2 f.1.down
    rw [Nat.add_mod ((x.val + 1) % 2^X) f.2.val, Nat.mod_mod_of_dvd _ hd, ← Nat.add_mod]
    congr 1
    omega

def ngIdx : DirectedIdx where
  Idx := Unit
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ := trivial
  directed _ _ := ⟨(), trivial, trivial⟩

def ngRep : ProRepSystem nonGaloisCat nonGaloisFibre where
  I := ngIdx
  P _ := ()
  trans _ := true
  trans_refl _ := rfl
  trans_comp _ _ := rfl
  pt _ := (1 : Fin 2)
  pt_compat _ := rfl
  repIdx _ _ := ()
  repHom _ x := x.val == 1
  rep_eval X x := by
    change (if x.val == 1 then (1 : Fin 2) else 0) = x
    change Fin 2 at x
    fin_cases x <;> rfl
  rep_unique f g h := by
    refine ⟨(), trivial, trivial, ?_⟩
    change Bool at f g
    cases f <;> cases g <;> first | rfl | (exfalso; exact (by decide : (0 : Fin 2) ≠ 1) h) | (exfalso; exact (by decide : (1 : Fin 2) ≠ 0) h)

def ngEnd : NatEnd nonGaloisFibre where
  app _ _ := (0 : Fin 2)
  nat f x := by cases f <;> rfl

lemma ng_bad : ¬ ∃ τ : NatEnd nonGaloisFibre, ∀ X x, ngEnd.app X (τ.app X x) = x := by
  rintro ⟨τ, h⟩
  have he := h () (1 : Fin 2)
  change (0 : Fin 2) = 1 at he
  contradiction

end OMA.P_mo_419650

open OMA.P_mo_419650

theorem OMA.solution : type_of% @OMA.S_mo_419650.main := by
  refine ⟨?_, ?_, ⟨⟨ngRep⟩, ⟨ngEnd, ng_bad⟩, ?_⟩⟩
  · intro C F G
    exact ⟨fun σ => ⟨(upgrade G σ).invEnd, (upgrade G σ).left_inv, (upgrade G σ).right_inv⟩,
      sys G, iso G, fun _ => rfl, factors G⟩
  · refine ⟨dyG, sys dyG, iso dyG, fun n => ⟨n, rfl⟩, upgrade dyG dyShift, ?_⟩
    intro h
    have he := congrArg (fun a : NatAut dyadicFibreFunctor => a.toEnd.app (1 : Nat) (zeroPt 1)) h
    change (1 : Fin 2) = 0 at he
    contradiction
  · exact ⟨fun G => ng_bad ⟨(upgrade G ngEnd).invEnd, (upgrade G ngEnd).right_inv⟩⟩
