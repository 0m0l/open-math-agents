import OMAStatements.S_mo_354692
import Mathlib

namespace OMA.S_mo_354692.Proof

private local instance (A : AbGrp) : AddCommGroup A.carrier where
  add := A.add
  add_assoc := A.add_assoc
  zero := A.zero
  zero_add := A.zero_add
  add_zero := A.add_zero
  neg := A.neg
  neg_add_cancel := A.add_left_neg
  add_comm := A.add_comm
  nsmul := @nsmulRec A.carrier ⟨A.zero⟩ ⟨A.add⟩
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := @zsmulRec A.carrier ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩ (@nsmulRec A.carrier ⟨A.zero⟩ ⟨A.add⟩)
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

private abbrev Space (E : CochainComplex) := ∀ n, (E.obj n).carrier

private def incl (E : CochainComplex) (n : Nat) :
    (E.obj n).carrier →+ Space E where
  toFun x j := if h : n = j then h ▸ x else 0
  map_zero' := by
    funext j
    split
    · rename_i h
      cases h
      rfl
    · rfl
  map_add' x y := by
    funext j
    change (if h : n = j then h ▸ (x + y) else 0) = _
    by_cases h : n = j
    · subst j
      simp
    · change _ = (if w : n = j then w ▸ x else 0) + (if w : n = j then w ▸ y else 0)
      simp [h]

private theorem incl_at (E : CochainComplex) (n : Nat) (x : (E.obj n).carrier) :
    incl E n x n = x := dif_pos rfl

private def lift {E F : CochainComplex} {m n : Nat} (f : AbHom (E.obj m) (F.obj n)) :
    Space E →+ Space F :=
  (incl F n).comp
    (({ toFun := f.toFun, map_add' := f.map_add, map_zero' := by
         have h : f.toFun 0 = f.toFun 0 + f.toFun 0 := by
           have hh := f.map_add (E.obj m).zero (E.obj m).zero
           rw [(E.obj m).zero_add] at hh
           exact hh
         exact left_eq_add.mp h } : (E.obj m).carrier →+ (F.obj n).carrier).comp
    { toFun := fun x => x m, map_zero' := rfl, map_add' := fun _ _ => rfl })

private theorem lift_apply {E F : CochainComplex} {m n : Nat}
    (f : AbHom (E.obj m) (F.obj n)) (x : Space E) :
    lift f x = incl F n (f.toFun (x m)) := rfl

private theorem lift_cast {E F : CochainComplex} {m n n' : Nat} (h : n = n')
    (f : AbHom (E.obj m) (F.obj n)) :
    lift (h ▸ f : AbHom (E.obj m) (F.obj n')) = lift f := by cases h; rfl

private theorem lift_comp {E F G : CochainComplex} {m n p : Nat}
    (g : AbHom (F.obj n) (G.obj p)) (f : AbHom (E.obj m) (F.obj n)) :
    lift (abComp g f) = (lift g).comp (lift f) := by
  ext x : 1
  simp only [AddMonoidHom.comp_apply, lift_apply, incl_at, abComp]

private theorem lift_zero {E F : CochainComplex} (m n : Nat) :
    lift (abZero (E.obj m) (F.obj n)) = 0 := by
  ext x : 1
  exact (incl F n).map_zero

private theorem lift_add {E F : CochainComplex} {m n : Nat}
    (f g : AbHom (E.obj m) (F.obj n)) :
    lift (abAdd f g) = lift f + lift g := by
  ext x : 1
  exact (incl F n).map_add _ _

private theorem lift_neg {E F : CochainComplex} {m n : Nat}
    (f : AbHom (E.obj m) (F.obj n)) :
    lift (abNeg f) = -lift f := by
  ext x : 1
  exact (incl F n).map_neg _

private def sgn (n : Nat) : ℤ := (-1)^n

private theorem sgn_cases (n : Nat) : sgn n = if n % 2 = 0 then 1 else -1 := by
  unfold sgn
  rw [neg_one_pow_eq_pow_mod_two]
  have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h with h | h <;> simp [h]

private theorem sgn_add (a b : Nat) : sgn (a + b) = sgn a * sgn b := pow_add _ _ _
private theorem sgn_succ (n : Nat) : sgn (n+1) = -sgn n := by simp [sgn, pow_succ]
private theorem lift_sign {E F : CochainComplex} {m n : Nat}
    (f : AbHom (E.obj m) (F.obj n)) (k : Nat) :
    lift (signHom k f) = sgn k • lift f := by
  rw [signHom, sgn_cases]
  split <;> simp [lift_neg]

private theorem faithful {E F : CochainComplex} {p : Nat} {f g : HomCochain E F p}
    (h : ∀ m, lift (f.comp m) = lift (g.comp m)) : HomCochainEq f g := by
  intro m x
  have hh := DFunLike.congr_fun (h m) (incl E m x)
  simpa only [lift_apply, incl_at] using congrFun hh (m+p)



private abbrev Maps (E F : CochainComplex) := Space E →+ Space F

private def L {E F : CochainComplex} {p : Nat} (f : HomCochain E F p) (m : Nat) :
    Maps E F := lift (f.comp m)

private def dL (E : CochainComplex) (m : Nat) : Maps E E := lift (E.d m)

private theorem L_cast {E F : CochainComplex} {p q : Nat} (h : p = q)
    (f : HomCochain E F p) (m : Nat) :
    L (h ▸ f : HomCochain E F q) m = L f m := by cases h; rfl

private theorem L_diff {E F : CochainComplex} {p : Nat} (f : HomCochain E F p) (m : Nat) :
    L (homDiff f) m = (dL F (m+p)).comp (L f m) -
      sgn p • (L f (m+1)).comp (dL E m) := by
  simp only [L, homDiff, lift_add, lift_neg, lift_sign, lift_cast, lift_comp, sub_eq_add_neg, dL]

private theorem L_comp {E F G : CochainComplex} {p q : Nat} (g : HomCochain F G q)
    (f : HomCochain E F p) (m : Nat) :
    L (homComp g f) m = (L g (m+p)).comp (L f m) := by
  simp only [L, homComp, lift_cast, lift_comp]

private theorem dL_sq (E : CochainComplex) (m : Nat) :
    (dL E (m+1)).comp (dL E m) = 0 := by
  rw [dL, dL, ← lift_comp]
  ext x : 1
  change incl E (m+2) ((E.d (m+1)).toFun ((E.d m).toFun (x m))) = _
  rw [E.d_comp_d]
  exact (incl E (m+2)).map_zero

private theorem comp_sgn {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (g : B →+ C) (f : A →+ B) (a : ℤ) : g.comp (a • f) = a • g.comp f := by
  ext x : 1
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.zsmul_apply, map_zsmul]

private theorem sgn_comp {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (g : B →+ C) (f : A →+ B) (a : ℤ) : (a • g).comp f = a • g.comp f := rfl

private theorem L_sq {E F : CochainComplex} {p : Nat} (f : HomCochain E F p) (m : Nat) :
    L (homDiff (homDiff f)) m = 0 := by
  simp only [L_diff, sgn_succ, AddMonoidHom.comp_sub, AddMonoidHom.sub_comp,
    comp_sgn, sgn_comp, AddMonoidHom.comp_assoc,
    show m + (p + 1) = m + p + 1 by omega,
    show m + 1 + p = m + p + 1 by omega,
    dL_sq, AddMonoidHom.comp_zero, smul_zero, sub_zero, neg_smul]
  rw [← AddMonoidHom.comp_assoc, dL_sq, AddMonoidHom.zero_comp]
  abel

private theorem L_leib {E F G : CochainComplex} {p q : Nat}
    (g : HomCochain F G q) (f : HomCochain E F p) (m : Nat) :
    L (homDiff (homComp g f)) m =
      L (homComp (homDiff g) f) m +
        sgn q • L (homComp g (homDiff f)) m := by
  simp only [L_diff, L_comp, AddMonoidHom.comp_sub, AddMonoidHom.sub_comp,
    comp_sgn, sgn_comp, AddMonoidHom.comp_assoc,
    sgn_add, show m + (p + q) = m + p + q by omega,
    show m + (p + 1) = m + p + 1 by omega, show m + 1 + p = m + p + 1 by omega, smul_sub]
  rw [mul_comm (sgn p) (sgn q), mul_smul]
  abel

private theorem incl_cast (F : CochainComplex) {a b : Nat} (h : a = b)
    (x : (F.obj a).carrier) : incl F b (h ▸ x) = incl F a x := by cases h; rfl

private theorem lift_input {E F : CochainComplex} {a b c : Nat} (h : a = b)
    (f : AbHom (E.obj b) (F.obj c)) (x : (E.obj a).carrier) :
    lift f (incl E a x) = incl F c (f.toFun (h ▸ x)) := by
  cases h
  simp only [lift_apply, incl_at]

private theorem sgn_cancel {A : Type*} [AddCommGroup A] (p : Nat) (x : A) :
    sgn p • (sgn p • x) = x := by
  rw [sgn_cases]
  split <;> simp

private theorem shiftLift (F : CochainComplex) (p m : Nat) (x : Space F) :
    sgn p • ((dL F (m+p)) x) = lift (signHom p (F.d (p+m))) x := by
  rw [lift_sign, ← AddMonoidHom.zsmul_apply, dL, Nat.add_comm m p]

private theorem hom_part (E F G : CochainComplex) (p q : Nat)
    (f : HomCochain E F p) (g : HomCochain F G q) :
    HomCochainEq (homDiff (homDiff f)) (homZero E F (p + 2)) ∧
    HomCochainEq (homDiff (homComp g f))
      (homAdd (homComp (p := p) (q := q + 1) (homDiff g) f)
        (homSign q (Nat.add_right_comm p 1 q ▸ homComp (p := p + 1) (q := q) g (homDiff f)))) ∧
    (∀ (H : CochainComplex) (r : Nat) (h : HomCochain G H r) (m : Nat) (x : (E.obj m).carrier),
      (((homComp (homComp h g) f).comp m).toFun x) =
      ((Nat.add_assoc p q r ▸ homComp h (homComp g f)).comp m).toFun x) ∧
    (HomCochainEq (homDiff f) (homZero E F (p + 1)) ↔
      ∀ m x, ((shiftComplex F p).d m).toFun ((Nat.add_comm m p ▸ (f.comp m).toFun x : (F.obj (p + m)).carrier)) =
        (Nat.add_comm (m + 1) p ▸ (f.comp (m + 1)).toFun ((E.d m).toFun x) : (F.obj (p + (m + 1))).carrier)) := by
  refine ⟨faithful ?_, faithful ?_, ?_, ?_⟩
  · intro m
    change L (homDiff (homDiff f)) m = _
    rw [L_sq]
    exact (lift_zero m _).symm
  · intro m
    change L (homDiff (homComp g f)) m = lift (abAdd _ (signHom _ _))
    rw [L_leib, lift_add, lift_sign]
    exact congrArg (L (homComp (homDiff g) f) m + sgn q • ·) (L_cast _ _ _).symm
  · intro H r h
    apply faithful
    intro m
    change L (homComp (homComp h g) f) m = L (Nat.add_assoc p q r ▸ homComp h (homComp g f) : HomCochain E H (p+(q+r))) m
    simp only [L_cast, L_comp, AddMonoidHom.comp_assoc, Nat.add_assoc]
  · have key (m : Nat) (x : (E.obj m).carrier) :
        ((homDiff f).comp m).toFun x = (F.obj (m+(p+1))).zero ↔
        ((shiftComplex F p).d m).toFun ((Nat.add_comm m p ▸ (f.comp m).toFun x) : (F.obj (p+m)).carrier) =
          (Nat.add_comm (m+1) p ▸ (f.comp (m+1)).toFun ((E.d m).toFun x) :
            (F.obj (p+(m+1))).carrier) := by
      let J := incl F (m+(p+1))
      change _ ↔ (signHom p (F.d (p+m))).toFun
        ((Nat.add_comm m p ▸ (f.comp m).toFun x) : (F.obj (p+m)).carrier) = _
      have inj (n : Nat) : Function.Injective (incl F n) :=
        fun _ _ h => by simpa only [incl_at] using congrFun h n
      rw [← (inj (m+(p+1))).eq_iff, ← (inj (p+(m+1))).eq_iff]
      rw [← incl_at E m x, ← lift_apply]
      change L (homDiff f) m (incl E m x) = J 0 ↔ _
      rw [L_diff, AddMonoidHom.sub_apply, J.map_zero, sub_eq_zero,
        AddMonoidHom.zsmul_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
      rw [← lift_input (Nat.add_comm m p), ← shiftLift, incl_cast]
      simp only [L, dL, lift_apply, incl_at]
      constructor
      · intro h
        rw [h, sgn_cancel]
      · intro h
        rw [← h, sgn_cancel]
    exact ⟨fun h m x => (key m x).mp (h m x), fun h m x => (key m x).mpr (h m x)⟩


private theorem simplex_mem {I : Type} (k : Nat) (σ : Fin (k+1) → I) (i : I) :
    i ∈ simplexList k σ → ∃ j, σ j = i := by
  induction k with
  | zero =>
    simp only [simplexList, List.mem_singleton]
    intro h
    exact ⟨0,h.symm⟩
  | succ k ih =>
    simp only [simplexList, List.mem_cons]
    rintro (h | h)
    · exact ⟨0,h.symm⟩
    · obtain ⟨j,hj⟩ := ih _ h
      exact ⟨j.succ,hj⟩

private theorem mem_simplex {I : Type} (k : Nat) (σ : Fin (k+1) → I) (j : Fin (k+1)) :
    σ j ∈ simplexList k σ := by
  induction k with
  | zero =>
    have : j = 0 := Fin.ext (by have := j.isLt; omega)
    subst j
    exact List.Mem.head _
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · exact List.Mem.head _
    · exact List.Mem.tail _ (ih (fun q => σ ⟨q.val+1, Nat.succ_lt_succ q.isLt⟩) j)

private theorem simplex_sub {I : Type} {V : List I} {k : Nat}
    (σ : Fin (k+1) → {i // i ∈ V}) : CoverSubset (simplexList k (fun j => (σ j).val)) V := by
  intro i h
  obtain ⟨j,hj⟩ := simplex_mem k (fun j => (σ j).val) i h
  exact hj ▸ (σ j).property

private def C {I : Type} {E F : PresheafComplex I} {V : List I} {k l : Nat}
    (f : CechHom E F k l) (σ : Fin (k+1) → {i // i ∈ V}) (m : Nat) :
    Maps (E.sec V) (F.sec V) :=
  L ((f (fun j => (σ j).val)).app V (simplex_sub σ)) m

private theorem C_faithful {I : Type} {E F : PresheafComplex I} {k l : Nat}
    {f g : CechHom E F k l}
    (h : ∀ (V : List I) (σ : Fin (k+1) → {i // i ∈ V}) m, C f σ m = C g σ m) :
    CechHomEq f g := by
  intro σ V hs
  exact faithful (h V (fun j => ⟨σ j,hs _ (mem_simplex k σ j)⟩))

private theorem C_kcast {I : Type} {E F : PresheafComplex I} {V : List I} {k k' l : Nat}
    (h : k = k') (f : CechHom E F k l) (σ : Fin (k'+1) → {i // i ∈ V}) (m : Nat) :
    C (h ▸ f : CechHom E F k' l) σ m =
      C f (fun j => σ (Fin.cast (congrArg (· + 1) h) j)) m := by cases h; rfl

private theorem C_lcast {I : Type} {E F : PresheafComplex I} {V : List I} {k l l' : Nat}
    (h : l = l') (f : CechHom E F k l) (σ : Fin (k+1) → {i // i ∈ V}) (m : Nat) :
    C (h ▸ f : CechHom E F k l') σ m = C f σ m := by cases h; rfl

private theorem C_zero {I : Type} {E F : PresheafComplex I} {V : List I} {k l : Nat}
    (σ : Fin (k+1) → {i // i ∈ V}) (m : Nat) : C (cechZero E F k l) σ m = 0 :=
  lift_zero _ _

private theorem C_add {I : Type} {E F : PresheafComplex I} {V : List I} {k l : Nat}
    (f g : CechHom E F k l) (σ : Fin (k+1) → {i // i ∈ V}) (m : Nat) :
    C (cechAdd f g) σ m = C f σ m + C g σ m := lift_add _ _

private theorem C_sign {I : Type} {E F : PresheafComplex I} {V : List I} {k l : Nat}
    (a : Nat) (f : CechHom E F k l) (σ : Fin (k+1) → {i // i ∈ V}) (m : Nat) :
    C (cechSign a f) σ m = sgn a • C f σ m := by
  unfold C cechSign localSign
  rw [sgn_cases]
  split
  · simp
  · rw [neg_zsmul, one_zsmul]
    exact lift_neg _

private theorem C_D {I : Type} {E F : PresheafComplex I} {V : List I} {k l : Nat}
    (f : CechHom E F k l) (σ : Fin (k+1) → {i // i ∈ V}) (m : Nat) :
    C (cechHomDiff f) σ m =
      (dL (F.sec V) (m+l)).comp (C f σ m) -
      sgn l • (C f σ (m+1)).comp (dL (E.sec V) m) := L_diff _ _

private theorem C_cup {I : Type} {E F G : PresheafComplex I} {V : List I}
    {k1 l1 k2 l2 : Nat} (g : CechHom F G k1 l1) (f : CechHom E F k2 l2)
    (σ : Fin (k1+k2+1) → {i // i ∈ V}) (m : Nat) :
    C (cechCup g f) σ m = sgn (l1*k2) •
      (C g (frontSimplex k1 k2 σ) (m+l2)).comp (C f (backSimplex k1 k2 σ) m) := by
  unfold C cechCup localSign
  rw [sgn_cases]
  split
  · rw [one_zsmul]
    exact L_comp _ _ m
  · rw [neg_zsmul, one_zsmul, ← L_comp]
    exact lift_neg _

private theorem C_δ {I : Type} {E F : PresheafComplex I} {V : List I} {k l : Nat}
    (f : CechHom E F k l) (σ : Fin (k+2) → {i // i ∈ V}) (m : Nat) :
    C (cechDiff f) σ m = ∑ r ∈ Finset.range (k+2), sgn r • C f (faceSimplex k r σ) m := by
  unfold C cechDiff
  suffices hh : ∀ N : Nat, L ((localFinSum N (fun r =>
      localSign r (localRes (reindexSubset (fun j => (σ j).val) (faceIdx k r)).sub
        (f (faceSimplex k r (fun j => (σ j).val)))))).app V (simplex_sub σ)) m =
      ∑ r ∈ Finset.range N, sgn r •
        L ((f (fun j => (faceSimplex k r σ j).val)).app V (simplex_sub (faceSimplex k r σ))) m
      from hh (k+2)
  intro N
  induction N with
  | zero => exact (lift_zero _ _).trans Finset.sum_empty.symm
  | succ N ih =>
    rw [localFinSum, Finset.sum_range_succ]
    change lift (abAdd _ _) = _
    rw [lift_add, ← ih]
    congr 1
    unfold localSign
    rw [sgn_cases]
    split
    · rw [one_zsmul]
      rfl
    · rw [neg_zsmul, one_zsmul]
      exact lift_neg _

private theorem C_DD {I : Type} {E F : PresheafComplex I} {V : List I} {k l : Nat}
    (f : CechHom E F k l) (σ : Fin (k+1) → {i // i ∈ V}) (m : Nat) :
    C (cechHomDiff (cechHomDiff f)) σ m = 0 := L_sq _ _

private theorem sum_comp_map {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {ι : Type*} (S : Finset ι) (g : ι → B →+ C) (f : A →+ B) :
    (∑ i ∈ S, g i).comp f = ∑ i ∈ S, (g i).comp f := by
  ext x : 1
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.finsetSum_apply]

private theorem comp_sum_map {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {ι : Type*} (S : Finset ι) (g : B →+ C) (f : ι → A →+ B) :
    g.comp (∑ i ∈ S, f i) = ∑ i ∈ S, g.comp (f i) := by
  ext x : 1
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.finsetSum_apply, map_sum]

private theorem C_comm {I : Type} {E F : PresheafComplex I} {V : List I} {k l : Nat}
    (f : CechHom E F k l) (σ : Fin (k+2) → {i // i ∈ V}) (m : Nat) :
    C (cechDiff (cechHomDiff f)) σ m = C (cechHomDiff (cechDiff f)) σ m := by
  simp only [C_δ, C_D, smul_sub, Finset.sum_sub_distrib, sum_comp_map, comp_sum_map,
    comp_sgn, sgn_comp, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [← mul_smul, ← mul_smul, mul_comm]

private theorem C_D_sign {I : Type} {E F : PresheafComplex I} {V : List I} {k l : Nat}
    (a : Nat) (f : CechHom E F k l) (σ : Fin (k+1) → {i // i ∈ V}) (m : Nat) :
    C (cechHomDiff (cechSign a f)) σ m = sgn a • C (cechHomDiff f) σ m := by
  simp only [C_D, C_sign, comp_sgn, sgn_comp, smul_sub]
  rw [← mul_smul, ← mul_smul, mul_comm]


private theorem face_val (k r : Nat) (j : Fin (k+1)) :
    (faceIdx k r j).val = if j.val < r then j.val else j.val+1 := by
  unfold faceIdx
  split <;> rfl

private theorem face_swap {I : Type} {k : Nat} (σ : Fin (k+3) → I)
    (r s : Nat) (h : r ≤ s) :
    faceSimplex k s (faceSimplex (k+1) r σ) =
      faceSimplex k r (faceSimplex (k+1) (s+1) σ) := by
  funext j
  apply congrArg σ
  apply Fin.ext
  simp only [face_val]
  split_ifs <;> omega

private def swapPair (a : Nat × Nat) : Nat × Nat :=
  if a.1 ≤ a.2 then (a.2+1,a.1) else (a.2,a.1-1)

private theorem C_δδ {I : Type} {E F : PresheafComplex I} {V : List I} {k l : Nat}
    (f : CechHom E F k l) (σ : Fin (k+3) → {i // i ∈ V}) (m : Nat) :
    C (cechDiff (cechDiff f)) σ m = 0 := by
  simp only [C_δ, Finset.smul_sum, ← mul_smul, ← sgn_add]
  let T (a : Nat × Nat) := sgn (a.1+a.2) •
    C f (faceSimplex k a.2 (faceSimplex (k+1) a.1 σ)) m
  rw [← Finset.sum_product (f := T)]
  apply Finset.sum_involution (fun a _ => swapPair a)
  · rintro ⟨r,s⟩ ha
    dsimp only [T]
    unfold swapPair
    split
    · rename_i h
      rw [face_swap σ r s h, show s+1+r = r+s+1 by omega, sgn_succ, neg_smul, add_neg_cancel]
    · rename_i h
      rw [face_swap σ s (r-1) (by omega), show r-1+1 = r by omega,
        show r+s = s+(r-1)+1 by omega, sgn_succ, neg_smul, neg_add_cancel]
  · rintro ⟨r,s⟩ ha _
    unfold swapPair
    split <;> intro he <;> have hh := congrArg Prod.fst he <;> dsimp at hh <;> omega
  · rintro ⟨r,s⟩ ha
    simp only [Finset.mem_product, Finset.mem_range] at ha ⊢
    unfold swapPair
    split <;> dsimp <;> omega
  · rintro ⟨r,s⟩ ha
    unfold swapPair
    split <;> rename_i h
    · simp [show ¬ s+1 ≤ r by omega]
    · simp [show s ≤ r-1 by omega, show r-1+1 = r by omega]

private theorem C_δ_add {I : Type} {E F : PresheafComplex I} {V : List I} {k l : Nat}
    (f g : CechHom E F k l) (σ : Fin (k+2) → {i // i ∈ V}) (m : Nat) :
    C (cechDiff (cechAdd f g)) σ m =
      C (cechDiff f) σ m + C (cechDiff g) σ m := by
  simp only [C_δ, C_add, smul_add, Finset.sum_add_distrib]

private theorem C_δ_sign {I : Type} {E F : PresheafComplex I} {V : List I} {k l : Nat}
    (a : Nat) (f : CechHom E F k l) (σ : Fin (k+2) → {i // i ∈ V}) (m : Nat) :
    C (cechDiff (cechSign a f)) σ m = sgn a • C (cechDiff f) σ m := by
  simp only [C_δ, C_sign, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [← mul_smul, ← mul_smul, mul_comm]

private theorem C_D_add {I : Type} {E F : PresheafComplex I} {V : List I} {k l : Nat}
    (f g : CechHom E F k l) (σ : Fin (k+1) → {i // i ∈ V}) (m : Nat) :
    C (cechHomDiff (cechAdd f g)) σ m =
      C (cechHomDiff f) σ m + C (cechHomDiff g) σ m := by
  simp only [C_D, C_add, AddMonoidHom.comp_add, AddMonoidHom.add_comp, smul_add]
  abel

private theorem tot_sq {I : Type} {E F : PresheafComplex I} {n : Nat}
    (x : TotCochain E F n) : TotEq (totDiff (totDiff x)) (totZero E F (n+2)) := by
  intro k l h
  apply C_faithful
  intro V σ m
  change _ = C (cechZero E F k l) σ m
  rw [C_zero]
  rcases k with _ | _ | k <;> rcases l with _ | _ | l
  all_goals try omega
  all_goals
    simp only [totDiff, C_add, C_sign, C_δ_add, C_D_add, C_δ_sign, C_D_sign,
      C_δδ, C_DD, C_comm, smul_zero, zero_add, add_zero, sgn_succ, neg_smul, show sgn 0 = 1 by rfl, one_zsmul]
  all_goals try abel


private theorem C_D_cup {I : Type} {E F G : PresheafComplex I} {V : List I}
    {k1 l1 k2 l2 : Nat} (g : CechHom F G k1 l1) (f : CechHom E F k2 l2)
    (σ : Fin (k1+k2+1) → {i // i ∈ V}) (m : Nat) :
    C (cechHomDiff (cechCup g f)) σ m =
      sgn (l1*k2) •
      ((C (cechHomDiff g) (frontSimplex k1 k2 σ) (m+l2)).comp (C f (backSimplex k1 k2 σ) m) +
        sgn l1 • (C g (frontSimplex k1 k2 σ) (m+(l2+1))).comp
          (C (cechHomDiff f) (backSimplex k1 k2 σ) m)) := by
  simp only [C_D, C_cup, comp_sgn, sgn_comp, AddMonoidHom.sub_comp, AddMonoidHom.comp_sub,
    AddMonoidHom.comp_assoc, sgn_add, smul_add, smul_sub,
    show m + (l2+l1) = m+l2+l1 by omega, show m+(l2+1) = m+l2+1 by omega,
    show m+1+l2 = m+l2+1 by omega]
  simp only [← mul_smul]
  rw [show (sgn l2 * sgn l1) * sgn (l1*k2) =
    sgn (l1*k2) * (sgn l1 * sgn l2) by ring]
  try simp only [mul_assoc, ← mul_smul]
  abel

private theorem cup_vertical {I : Type} {E F G : PresheafComplex I} {k1 l1 k2 l2 : Nat}
    (g : CechHom F G k1 l1) (f : CechHom E F k2 l2) :
    CechHomEq (cechSign (k1 + k2) (cechHomDiff (cechCup g f)))
      (cechAdd
        (cechCup (l1 := l1+1) (l2 := l2) (cechSign k1 (cechHomDiff g)) f)
        (cechSign (k1+l1) ((Nat.add_right_comm l2 1 l1) ▸ cechCup g (cechSign k2 (cechHomDiff f))))) := by
  apply C_faithful
  intro V σ m
  simp only [C_add, C_sign, C_lcast, C_D_cup, C_cup, comp_sgn, sgn_comp, smul_add, ← mul_smul,
    ← sgn_add]
  rw [show k1+k2+l1*k2 = (l1+1)*k2+k1 by ring,
    show k1+k2+(l1*k2+l1) = k1+l1+(l1*k2+k2) by omega]


private theorem front_face_left {I : Type} {a b : Nat} (σ : Fin (a+b+2) → I)
    (r : Nat) (hr : r ≤ a) :
    frontSimplex a b (faceSimplex (a+b) r σ) =
      faceSimplex a r (frontSimplex (a+1) b
        (fun j => σ (Fin.cast (by omega) j))) := by
  funext j
  apply congrArg σ
  apply Fin.ext
  simp only [face_val, Fin.val_cast]

private theorem back_face_left {I : Type} {a b : Nat} (σ : Fin (a+b+2) → I)
    (r : Nat) (hr : r ≤ a) :
    backSimplex a b (faceSimplex (a+b) r σ) =
      backSimplex (a+1) b (fun j => σ (Fin.cast (by omega) j)) := by
  funext j
  apply congrArg σ
  apply Fin.ext
  simp only [face_val, Fin.val_cast]
  split_ifs <;> omega

private theorem front_face_right {I : Type} {a b : Nat} (σ : Fin (a+b+2) → I) (r : Nat) :
    frontSimplex a b (faceSimplex (a+b) (a+1+r) σ) =
      frontSimplex a (b+1) σ := by
  funext j
  apply congrArg σ
  apply Fin.ext
  simp only [face_val]
  have := j.isLt
  split_ifs <;> omega

private theorem back_face_right {I : Type} {a b : Nat} (σ : Fin (a+b+2) → I) (r : Nat) :
    backSimplex a b (faceSimplex (a+b) (a+1+r) σ) =
      faceSimplex b (r+1) (backSimplex a (b+1) σ) := by
  funext j
  apply congrArg σ
  apply Fin.ext
  simp only [face_val]
  split_ifs <;> omega

private theorem front_overlap {I : Type} {a b : Nat} (σ : Fin (a+b+2) → I) :
    faceSimplex a (a+1) (frontSimplex (a+1) b (fun j => σ (Fin.cast (by omega) j))) =
      frontSimplex a (b+1) σ := by
  funext j
  apply congrArg σ
  apply Fin.ext
  simp only [face_val, Fin.val_cast]
  exact if_pos j.isLt

private theorem back_overlap {I : Type} {a b : Nat} (σ : Fin (a+b+2) → I) :
    backSimplex (a+1) b (fun j => σ (Fin.cast (by omega) j)) =
      faceSimplex b 0 (backSimplex a (b+1) σ) := by
  funext j
  apply congrArg σ
  apply Fin.ext
  simp only [face_val, Fin.val_cast, Nat.not_lt_zero, if_false]
  omega

private theorem cup_horiz {I : Type} {E F G : PresheafComplex I} {a u b v : Nat}
    (g : CechHom F G a u) (f : CechHom E F b v) :
    CechHomEq (cechDiff (cechCup g f))
      (cechAdd
        ((Nat.add_right_comm a 1 b) ▸ cechCup (cechDiff g) f)
        (cechSign (a+u) (cechCup (k1 := a) (k2 := b+1) g (cechDiff f)))) := by
  apply C_faithful
  intro V σ m
  simp only [C_δ, C_add, C_kcast, C_sign, C_cup, C_δ, sum_comp_map, comp_sum_map,
    Finset.smul_sum, sgn_comp, comp_sgn]
  let τ : Fin ((a+1)+b+1) → {i // i ∈ V} := fun j => σ (Fin.cast (by omega) j)
  let A (r : Nat) := sgn (u*b) • (sgn r •
    (C g (faceSimplex a r (frontSimplex (a+1) b τ)) (m+v)).comp
      (C f (backSimplex (a+1) b τ) m))
  let B (r : Nat) := sgn (a+u) • (sgn (u*(b+1)) • (sgn r •
    (C g (frontSimplex a (b+1) σ) (m+v)).comp
      (C f (faceSimplex b r (backSimplex a (b+1) σ)) m)))
  let T (r : Nat) := sgn r • (sgn (u*b) •
    (C g (frontSimplex a b (faceSimplex (a+b) r σ)) (m+v)).comp
      (C f (backSimplex a b (faceSimplex (a+b) r σ)) m))
  change (∑ r ∈ Finset.range (a+b+2), T r) =
    (∑ r ∈ Finset.range (a+2), A r) + ∑ r ∈ Finset.range (b+2), B r
  have Bform (r : Nat) :
      B r = sgn (a+r) • (sgn (u*b) •
        (C g (frontSimplex a (b+1) σ) (m+v)).comp
          (C f (faceSimplex b r (backSimplex a (b+1) σ)) m)) := by
    unfold B
    simp only [Nat.mul_succ, sgn_add, ← mul_smul]
    have h : sgn u * sgn u = 1 := by rw [sgn_cases]; split <;> decide
    congr 1
    calc
      sgn a * sgn u * (sgn (u*b) * sgn u * sgn r) =
        (sgn u * sgn u) * (sgn a * sgn r * sgn (u*b)) := by ring
      _ = _ := by rw [h, one_mul]
  have hA (r : Nat) (hr : r < a+1) : T r = A r := by
    unfold T A τ
    rw [front_face_left σ r (by omega), back_face_left σ r (by omega),
      ← mul_smul, ← mul_smul, mul_comm]
  have hB (r : Nat) : T (a+1+r) = B (r+1) := by
    unfold T
    rw [Bform, front_face_right, back_face_right, show a+1+r = a+(r+1) by omega]
  have hAB : A (a+1) = -B 0 := by
    rw [Bform]
    unfold A τ
    rw [front_overlap σ, back_overlap σ, Nat.add_zero, sgn_succ, neg_smul, smul_neg,
      ← mul_smul, ← mul_smul, mul_comm]
    rfl
  rw [show a+b+2 = (a+1)+(b+1) by omega, Finset.sum_range_add T,
    Finset.sum_range_succ A (a+1), Finset.sum_range_succ' B (b+1)]
  simp_rw [hB, hAB]
  rw [Finset.sum_congr rfl (fun r hr => hA r (Finset.mem_range.mp hr))]
  abel


private theorem cup_assoc {I : Type} {E F G H : PresheafComplex I} {a u b v c w : Nat}
    (h : CechHom G H a u) (g : CechHom F G b v) (f : CechHom E F c w) :
    CechHomEq (cechCup (cechCup h g) f)
      ((Nat.add_assoc a b c).symm ▸
        ((Nat.add_assoc w v u).symm ▸ cechCup h (cechCup g f) :
          CechHom E H (a+(b+c)) (w+(v+u)))) := by
  apply C_faithful
  intro V σ m
  let τ : Fin (a+(b+c)+1) → {i // i ∈ V} := fun j => σ (Fin.cast (by omega) j)
  have hh : frontSimplex a b (frontSimplex (a+b) c σ) = frontSimplex a (b+c) τ := by
    funext j
    apply congrArg σ
    exact Fin.ext rfl
  have hg : backSimplex a b (frontSimplex (a+b) c σ) =
      frontSimplex b c (backSimplex a (b+c) τ) := by
    funext j
    apply congrArg σ
    exact Fin.ext rfl
  have hf : backSimplex (a+b) c σ = backSimplex b c (backSimplex a (b+c) τ) := by
    funext j
    apply congrArg σ
    exact Fin.ext (Nat.add_assoc _ _ _)
  rw [C_kcast, C_lcast]
  change C (cechCup (cechCup h g) f) σ m = C (cechCup h (cechCup g f)) τ m
  simp only [C_cup, hh, hg, hf, AddMonoidHom.comp_assoc, sgn_comp, comp_sgn,
    ← mul_smul, ← sgn_add, Nat.add_assoc]
  rw [show (v+u)*c + u*b = u*(b+c) + v*c by ring]

private theorem edge_cup {I : Type} (E F G : PresheafComplex I) (l1 l2 : Nat)
    (g : LocalHom F G [] l1) (f : LocalHom E F [] l2) :
    CechHomEq (cechCup (edgeIncl g) (edgeIncl f)) (edgeIncl (localComp g f)) := by
  intro σ V hs m x
  rfl

end OMA.S_mo_354692.Proof

open OMA.S_mo_354692 OMA.S_mo_354692.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_354692.main := by
  refine ⟨hom_part, ?_, ?_, edge_cup, rfl, by decide⟩
  · intro I E F k l n f x
    refine ⟨C_faithful ?_, C_faithful ?_, C_faithful (fun _ σ m => C_comm f σ m), tot_sq x⟩
    · intro V σ m
      rw [C_δδ, C_zero]
    · intro V σ m
      rw [C_DD, C_zero]
  · intro I E F G k1 l1 k2 l2 g f
    exact ⟨cup_horiz g f, cup_vertical g f, fun H k3 l3 h => cup_assoc h g f⟩
