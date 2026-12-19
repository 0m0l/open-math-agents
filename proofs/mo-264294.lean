import OMAStatements.S_mo_264294
import Mathlib

open OMA.S_mo_264294

namespace OMA.P_mo_264294

abbrev I (n : Nat) := Fin (n+1)
abbrev J (n : Nat) := Fin (2*n+1+1)
abbrev S (n : Nat) := I n ⊕ I n

def L (i : I n) : J n := ⟨n-i.val, by omega⟩
def R (i : I n) : J n := ⟨n+1+i.val, by have := i.isLt; omega⟩
abbrev join (a : S n) : J n := a.elim L R
def cut (k : J n) : S n :=
  if h : k.val ≤ n then .inl ⟨n-k.val, by omega⟩
  else .inr ⟨k.val-(n+1), by have := k.isLt; omega⟩

@[simp] lemma cutL (i : I n) : cut (L i) = .inl i := by
  unfold cut L
  rw [dif_pos (by dsimp; omega)]
  congr 1
  apply Fin.ext
  have := i.isLt
  simp
  omega

@[simp] lemma cutR (i : I n) : cut (R i) = .inr i := by
  unfold cut R
  rw [dif_neg (by dsimp; omega)]
  congr 1
  apply Fin.ext
  simp

@[simp] lemma join_cut (i : J n) : join (cut i) = i := by
  unfold cut
  split <;> apply Fin.ext <;> simp [join, L, R] <;> omega

abbrev rel (a b : S n) : Prop := (join a).val ≤ (join b).val

@[simp] lemma relLL (a b : I n) : rel (.inl a) (.inl b) ↔ b.val ≤ a.val := by
  have := a.isLt
  have := b.isLt
  simp [rel, join, L]
  omega
@[simp] lemma relRR (a b : I n) : rel (.inr a) (.inr b) ↔ a.val ≤ b.val := by
  simp [rel, join, R]
@[simp] lemma relLR (a b : I n) : rel (.inl a) (.inr b) := by
  simp [rel, join, L, R]
  omega
@[simp] lemma relRL (a b : I n) : ¬ rel (.inr a) (.inl b) := by
  simp [rel, join, L, R]
  omega

variable {C : SmallCat} {n : Nat}

abbrev T (C : SmallCat) (n : Nat) := NerveSimplex (twArrCat C) n
abbrev F (C : SmallCat) (n : Nat) := NerveSimplex C (2*n+1)

abbrev sobj (t : T C n) (a : S n) : C.Obj :=
  a.elim (fun i => (t.obj i).src) (fun i => (t.obj i).tgt)

def smap (t : T C n) (a b : S n) (h : rel a b) : C.Hom (sobj t a) (sobj t b) :=
  match a, b with
  | .inl i, .inl j => (t.map ((relLL i j).mp h)).u
  | .inr i, .inr j => (t.map ((relRR i j).mp h)).v
  | .inl i, .inr j =>
    C.comp (C.comp (t.map (show (0 : I n).val ≤ i.val from Nat.zero_le _)).u
      (t.obj 0).mor) (t.map (show (0 : I n).val ≤ j.val from Nat.zero_le _)).v
  | .inr i, .inl j => False.elim (relRL i j h)

lemma umap (t : T C n) {i j k : I n} (h : i.val ≤ j.val) (g : j.val ≤ k.val) :
    (t.map (h.trans g)).u = C.comp (t.map g).u (t.map h).u :=
  congrArg TwHom.u (t.map_comp h g)

lemma vmap (t : T C n) {i j k : I n} (h : i.val ≤ j.val) (g : j.val ≤ k.val) :
    (t.map (h.trans g)).v = C.comp (t.map h).v (t.map g).v :=
  congrArg TwHom.v (t.map_comp h g)

lemma smap_id (t : T C n) (a : S n) : smap t a a (Nat.le_refl _) = C.id (sobj t a) := by
  cases a with
  | inl i => exact congrArg TwHom.u (t.map_id i)
  | inr i => exact congrArg TwHom.v (t.map_id i)

lemma smap_comp (t : T C n) (a b c : S n) (h : rel a b) (g : rel b c) :
    smap t a c (h.trans g) = C.comp (smap t a b h) (smap t b c g) := by
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      cases c with
      | inl k => exact umap t ((relLL j k).mp g) ((relLL i j).mp h)
      | inr k =>
        simp only [smap]
        have hh := umap t (i := 0) (j := j) (k := i) (Nat.zero_le _) ((relLL i j).mp h)
        rw [hh]
        repeat erw [C.comp_assoc]
        rfl
    | inr j =>
      cases c with
      | inl k => exact False.elim (relRL j k g)
      | inr k =>
        simp only [smap]
        have hh := vmap t (i := 0) (j := j) (k := k) (Nat.zero_le _) ((relRR j k).mp g)
        rw [hh]
        repeat erw [C.comp_assoc]
        rfl
  | inr i =>
    cases b with
    | inl j => exact False.elim (relRL i j h)
    | inr j =>
      cases c with
      | inl k => exact False.elim (relRL j k g)
      | inr k => exact vmap t ((relRR i j).mp h) ((relRR j k).mp g)

def flat (t : T C n) : F C n where
  obj i := sobj t (cut i)
  map {i j} h := smap t (cut i) (cut j) (show rel (cut i) (cut j) by simpa [rel] using h)
  map_id i := smap_id t (cut i)
  map_comp {i j k} h g := smap_comp t (cut i) (cut j) (cut k) _ _

def unflat' (f : F C n) (l r : I m → J n)
    (hl : ∀ i j, i.val ≤ j.val → (l j).val ≤ (l i).val)
    (hr : ∀ i j, i.val ≤ j.val → (r i).val ≤ (r j).val)
    (hc : ∀ i j, (l i).val ≤ (r j).val) : T C m where
  obj i := ⟨f.obj (l i), f.obj (r i), f.map (hc i i)⟩
  map {i j} h := ⟨f.map (hl i j h), f.map (hr i j h), by
    dsimp
    rw [← f.map_comp, ← f.map_comp]⟩
  map_id i := by
    dsimp [twArrCat]
    congr 1 <;> exact f.map_id _
  map_comp {i j k} h g := by
    dsimp [twArrCat]
    congr 1 <;> exact f.map_comp _ _

def unflat (f : F C n) : T C n :=
  unflat' f L R (fun i j => (relLL j i).mpr) (fun i j => (relRR i j).mpr) relLR

lemma nerve_ext {D : SmallCat} {m : Nat} {f g : NerveSimplex D m}
    (ho : f.obj = g.obj)
    (hm : ∀ (i j : Fin (m+1)) (h : i.val ≤ j.val), HEq (f.map h) (g.map h)) : f = g := by
  cases f
  cases g
  dsimp at ho hm
  subst ho
  congr 1
  funext i j h
  exact eq_of_heq (hm i j h)

lemma cross (t : T C n) {a i j : I n} (ha : a.val ≤ i.val) (hb : a.val ≤ j.val) :
    smap t (.inl i) (.inr j) (relLR i j) =
    C.comp (C.comp (t.map ha).u (t.obj a).mor) (t.map hb).v := by
  simp only [smap]
  rw [← (t.map (i := 0) (j := a) (Nat.zero_le _)).comm]
  rw [umap t (i := 0) (Nat.zero_le _) ha, vmap t (i := 0) (Nat.zero_le _) hb]
  repeat erw [C.comp_assoc]
  rfl

def unflatS (t : T C n) (l r : I m → S n)
    (hl : ∀ i j, i.val ≤ j.val → rel (l j) (l i))
    (hr : ∀ i j, i.val ≤ j.val → rel (r i) (r j))
    (hc : ∀ i j, rel (l i) (r j)) : T C m where
  obj i := ⟨sobj t (l i), sobj t (r i), smap t (l i) (r i) (hc i i)⟩
  map {i j} h := ⟨smap t (l j) (l i) (hl i j h), smap t (r i) (r j) (hr i j h), by
    dsimp
    rw [← smap_comp, ← smap_comp]⟩
  map_id i := by
    dsimp [twArrCat]
    congr 1 <;> exact smap_id t _
  map_comp {i j k} h g := by
    dsimp [twArrCat]
    congr 1 <;> exact smap_comp t _ _ _ _ _

lemma th_ext {f g f' g' : TwObj C} (hf : f = f') (hg : g = g')
    (a : TwHom f g) (b : TwHom f' g') (hu : HEq a.u b.u) (hv : HEq a.v b.v) :
    HEq a b := by
  subst f'
  subst g'
  cases a
  cases b
  cases hu
  cases hv
  rfl

lemma unflat_flat (t : T C n) : unflat (flat t) = t := by
  have e : unflat (flat t) = unflatS t (fun i => cut (L i)) (fun i => cut (R i))
      (fun i j h => by simpa using (relLL j i).mpr h)
      (fun i j h => by simpa using (relRR i j).mpr h)
      (fun i j => by simpa only [rel, join_cut, join, Sum.elim_inl, Sum.elim_inr] using relLR i j) := rfl
  rw [e]
  have e' : unflatS t (fun i => cut (L i)) (fun i => cut (R i))
      (fun i j h => by simpa using (relLL j i).mpr h)
      (fun i j h => by simpa using (relRR i j).mpr h)
      (fun i j => by simpa only [rel, join_cut, join, Sum.elim_inl, Sum.elim_inr] using relLR i j) =
    unflatS t Sum.inl Sum.inr (fun i j h => (relLL j i).mpr h)
      (fun i j h => (relRR i j).mpr h) relLR := by
    congr 1
    · funext i
      exact cutL i
    · funext i
      exact cutR i
  rw [e']
  have ho : (unflatS t Sum.inl Sum.inr (fun i j h => (relLL j i).mpr h)
      (fun i j h => (relRR i j).mpr h) relLR).obj = t.obj := by
    funext i
    have h := cross t (a := i) (i := i) (j := i) (Nat.le_refl _) (Nat.le_refl _)
    rw [t.map_id] at h
    have h' : smap t (.inl i) (.inr i) (relLR i i) = (t.obj i).mor := by
      exact h.trans (by dsimp [twArrCat]; rw [C.id_comp, C.comp_id])
    change TwObj.mk (t.obj i).src (t.obj i).tgt (smap t (.inl i) (.inr i) (relLR i i)) = t.obj i
    erw [h']
    rfl
  apply nerve_ext ho
  intro i j h
  exact th_ext (congrFun ho i) (congrFun ho j) _ _ HEq.rfl HEq.rfl

lemma sobj_unflat (f : F C n) (a : S n) : sobj (unflat f) a = f.obj (join a) := by
  cases a <;> rfl

lemma smap_unflat (f : F C n) (a b : S n) (h : rel a b) :
    HEq (smap (unflat f) a b h) (f.map h) := by
  cases a with
  | inl i =>
    cases b with
    | inl j => rfl
    | inr j =>
      apply heq_of_eq
      change C.comp (C.comp (f.map (i := L i) (j := L 0) _) (f.map (i := L 0) (j := R 0) _))
        (f.map (i := R 0) (j := R j) _) = f.map (i := L i) (j := R j) _
      erw [← f.map_comp, ← f.map_comp]
  | inr i =>
    cases b with
    | inl j => exact False.elim (relRL i j h)
    | inr j => rfl

lemma map_heq (f : F C n) {i j i' j' : J n} (hi : i = i') (hj : j = j')
    (h : i.val ≤ j.val) (h' : i'.val ≤ j'.val) :
    HEq (f.map h) (f.map h') := by subst i'; subst j'; rfl

lemma flat_unflat (f : F C n) : flat (unflat f) = f := by
  apply nerve_ext
  · funext i
    exact (sobj_unflat f (cut i)).trans (congrArg f.obj (join_cut i))
  · intro i j h
    exact (smap_unflat f (cut i) (cut j) _).trans (map_heq f (join_cut i) (join_cut j) _ h)

lemma edgeL (α : MonoMap m n) (i : I m) : (edgewiseMap α).fn (L i) = L (α.fn i) := by
  simp only [edgewiseMap, L, dif_pos (Nat.sub_le _ _)]
  have he : (⟨m - (m - i.val), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ : I m) = i := by
    apply Fin.ext
    have := i.isLt
    simp
    omega
  apply Fin.ext
  exact congrArg (fun x => n - (α.fn x).val) he

lemma edgeR (α : MonoMap m n) (i : I m) : (edgewiseMap α).fn (R i) = R (α.fn i) := by
  simp [edgewiseMap, R, show ¬ m+1+i.val ≤ m by omega]

lemma natural_unflat (α : MonoMap m n) (f : F C n) :
    unflat ((simpTwArr (nerve C)).map α f) =
      (nerve (twArrCat C)).map α (unflat f) := by
  change unflat' f (fun i => (edgewiseMap α).fn (L i))
    (fun i => (edgewiseMap α).fn (R i))
    (fun i j h => (edgewiseMap α).mono ((relLL j i).mpr h))
    (fun i j h => (edgewiseMap α).mono ((relRR i j).mpr h))
    (fun i j => (edgewiseMap α).mono (relLR i j)) =
    unflat' f (fun i => L (α.fn i)) (fun i => R (α.fn i))
      (fun i j h => (relLL (α.fn j) (α.fn i)).mpr (α.mono h))
      (fun i j h => (relRR (α.fn i) (α.fn j)).mpr (α.mono h))
      (fun i j => relLR (α.fn i) (α.fn j))
  congr 1
  · funext i
    exact edgeL α i
  · funext i
    exact edgeR α i

def iso (C : SmallCat) : SSetIso (nerve (twArrCat C)) (simpTwArr (nerve C)) where
  equiv n := ⟨flat, unflat, unflat_flat, flat_unflat⟩
  naturality α t := by
    change flat ((nerve (twArrCat C)).map α t) = (simpTwArr (nerve C)).map α (flat t)
    change T C _ at t
    have h := natural_unflat α (flat t)
    have hh : unflat (flat t) = t := unflat_flat t
    rw [hh] at h
    exact (congrArg flat h).symm.trans (flat_unflat _)

end OMA.P_mo_264294

open OMA.P_mo_264294

theorem OMA.solution : type_of% @OMA.S_mo_264294.main := by
  refine ⟨fun C => ⟨iso C⟩, ?_, ?_, ?_⟩
  · intro C hd X Y X' Y' f g
    refine ⟨⟨strictToHtpy C, fun a => ⟨a.u, a.v, ?_⟩, ?_, ?_⟩⟩
    · rw [← a.h_src, hd X' Y' a.h, (C.Map X' Y').d1_s0, a.h_tgt]
    · intro a
      cases a
      rfl
    · intro a
      have hh := hd X' Y' a.h
      rw [a.h_tgt] at hh
      cases a
      simp only [strictToHtpy] at *
      congr
      exact hh.symm
  · have no (a : StrictTwHom intervalSimpCat (X := false) (Y := true) (X' := false) (Y' := true) false true) : False := by
      exact Bool.false_ne_true a.eq_strict
    let a : HtpyTwHom intervalSimpCat (X := false) (Y := true) (X' := false) (Y' := true) false true :=
      ⟨PUnit.unit, PUnit.unit, none, rfl, rfl⟩
    exact ⟨no, ⟨a⟩, fun h => Exists.elim (h a) (fun x _ => no x)⟩
  · let f : TwObj arrowCat := ⟨false, false, PUnit.unit⟩
    let g : TwObj arrowCat := ⟨false, true, PUnit.unit⟩
    exact ⟨f, g, ⟨PUnit.unit, PUnit.unit, rfl⟩, fun h => Bool.false_ne_true (congrArg TwObj.tgt h)⟩
