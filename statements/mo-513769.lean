import Mathlib

namespace OMA.S_mo_513769

open CategoryTheory

/-- A diagram of four objects and four morphisms forming a square in a category `C`. -/
structure Square (C : Type*) [Category C] where
  tl : C
  tr : C
  bl : C
  br : C
  top : tl ⟶ tr
  left : tl ⟶ bl
  right : tr ⟶ br
  bottom : bl ⟶ br

/-- The commutative square of identity morphisms at an object `X`. -/
def Square.id {C : Type*} [Category C] (X : C) : Square C where
  tl := X
  tr := X
  bl := X
  br := X
  top := 𝟙 X
  left := 𝟙 X
  right := 𝟙 X
  bottom := 𝟙 X

/-- The image of a square under a functor `F`. -/
def Square.map {C D : Type*} [Category C] [Category D] (F : C ⥤ D) (s : Square C) : Square D where
  tl := F.obj s.tl
  tr := F.obj s.tr
  bl := F.obj s.bl
  br := F.obj s.br
  top := F.map s.top
  left := F.map s.left
  right := F.map s.right
  bottom := F.map s.bottom

/-- A realized pushout sketch: a small category equipped with a set `J` of pushout squares
containing all identity squares. -/
structure CatPo where
  obj : Type
  instCategory : SmallCategory obj
  J : Set (Square obj)
  all_isPushout : ∀ s ∈ J, IsPushout s.top s.left s.right s.bottom
  id_mem : ∀ X : obj, Square.id X ∈ J

instance (X : CatPo) : SmallCategory X.obj := X.instCategory

/-- A morphism of realized pushout sketches sends designated pushout squares to designated
pushout squares. -/
structure CatPo.Hom (X Y : CatPo) where
  functor : X.obj ⥤ Y.obj
  map_mem : ∀ s ∈ X.J, s.map functor ∈ Y.J

instance : Category.{0, 1} CatPo where
  Hom := CatPo.Hom
  id X := ⟨𝟭 X.obj, fun _ hs => hs⟩
  comp f g := ⟨f.functor ⋙ g.functor, fun s hs => g.map_mem _ (f.map_mem s hs)⟩
  id_comp f := by cases f; rfl
  comp_id f := by cases f; rfl
  assoc _ _ _ := rfl

/-- The terminal realized pushout sketch `({pt}, {id_pt})`. -/
def terminalSketch : CatPo where
  obj := Discrete PUnit.{1}
  instCategory := inferInstance
  J := {Square.id ⟨PUnit.unit⟩}
  all_isPushout := by
    rintro s rfl
    exact IsPushout.id_horiz (𝟙 _)
  id_mem := by
    rintro ⟨⟨⟩⟩
    rfl

/-- The category `Cat_*^{po}` of pointed realized pushout sketches, defined as the coslice
category `Cat^{po}_{*/}`. -/
abbrev CatPoPointed : Type 1 := Under terminalSketch

/-- The distinguished point of a pointed realized pushout sketch. -/
def CatPoPointed.pt (D : CatPoPointed) : D.right.obj :=
  D.hom.functor.obj ⟨PUnit.unit⟩

/-- Objects of Berger's wreath construction `Δ ≀ C`: a simplex `[len]` together with a
`len`-tuple of objects in `C`. -/
structure WreathObj (C : Type) where
  len : ℕ
  label : Fin len → C

/-- Morphisms in Berger's wreath construction `Δ ≀ C`: a monotone map `base : [m] → [n]`
together with morphisms `c_i ⟶ d_j` for each `i` and each `j` with `base(i) ≤ j < base(i+1)`. -/
structure WreathHom {C : Type} [SmallCategory C] (x y : WreathObj C) where
  base : Fin (x.len + 1) →o Fin (y.len + 1)
  map : ∀ (i : Fin x.len) (j : Fin y.len),
    (base i.castSucc).val ≤ j.val ∧ j.val < (base i.succ).val → (x.label i ⟶ y.label j)

/-- Helper locating the unique interval `j : Fin n` whose image under a monotone map
`ψ : Fin (n + 1) →o Fin (p + 1)` contains `k : Fin p`. -/
noncomputable def wreathSplitIdx {m n p : ℕ}
    (φ : Fin (m + 1) →o Fin (n + 1)) (ψ : Fin (n + 1) →o Fin (p + 1))
    (i : Fin m) (k : Fin p)
    (hk : (ψ (φ i.castSucc)).val ≤ k.val ∧ k.val < (ψ (φ i.succ)).val) :
    {j : Fin n // ((φ i.castSucc).val ≤ j.val ∧ j.val < (φ i.succ).val) ∧
      ((ψ j.castSucc).val ≤ k.val ∧ k.val < (ψ j.succ).val)} := by
  classical
  have hex : ∃ j : Fin n, ((φ i.castSucc).val ≤ j.val ∧ j.val < (φ i.succ).val) ∧
      ((ψ j.castSucc).val ≤ k.val ∧ k.val < (ψ j.succ).val) := by
    let S : Finset (Fin (n + 1)) := Finset.univ.filter fun r => (ψ r).val ≤ k.val
    have hmem : φ i.castSucc ∈ S := by simp [S, hk.1]
    let rmax : Fin (n + 1) := S.max' ⟨φ i.castSucc, hmem⟩
    have hrmax_mem : rmax ∈ S := Finset.max'_mem S ⟨φ i.castSucc, hmem⟩
    have hrmax_le_k : (ψ rmax).val ≤ k.val := (Finset.mem_filter.mp hrmax_mem).2
    have hlo : (φ i.castSucc).val ≤ rmax.val := Finset.le_max' S _ hmem
    have hhi : rmax.val < (φ i.succ).val := by
      by_contra hge
      have hle : φ i.succ ≤ rmax := Nat.not_lt.mp hge
      have := ψ.monotone hle
      exact Nat.not_le.mpr hk.2 (le_trans this hrmax_le_k)
    have hrlt : rmax.val < n := lt_of_lt_of_le hhi (Nat.le_of_lt_succ (φ i.succ).isLt)
    let j : Fin n := ⟨rmax.val, hrlt⟩
    refine ⟨j, ⟨hlo, hhi⟩, ⟨hrmax_le_k, ?_⟩⟩
    by_contra hnot
    have hle : (ψ j.succ).val ≤ k.val := Nat.not_lt.mp hnot
    have hmem' : j.succ ∈ S := by simp [S, hle]
    have hle_max : j.succ ≤ rmax := Finset.le_max' S _ hmem'
    have : rmax.val + 1 ≤ rmax.val := hle_max
    omega
  exact ⟨Classical.choose hex, Classical.choose_spec hex⟩

noncomputable instance (C : Type) [SmallCategory C] : SmallCategory (WreathObj C) where
  Hom := WreathHom
  id x :=
    { base := OrderHom.id
      map := fun i j h => eqToHom (congrArg x.label (Fin.ext (by
        have h1 : i.val ≤ j.val := h.1
        have h2 : j.val < i.val + 1 := h.2
        omega))) }
  comp {x y z} f g :=
    { base := g.base.comp f.base
      map := fun i k hk =>
        let j := wreathSplitIdx f.base g.base i k hk
        f.map i j.1 j.2.1 ≫ g.map j.1 k j.2.2 }
  id_comp {x y} f := by
    cases f with
    | mk base map =>
      have hmap :
          (fun (i : Fin x.len) (k : Fin y.len)
              (hk : (base i.castSucc).val ≤ k.val ∧ k.val < (base i.succ).val) =>
            let j := wreathSplitIdx OrderHom.id base i k hk
            eqToHom (congrArg x.label (Fin.ext (by
              have h1 : i.val ≤ j.1.val := j.2.1.1
              have h2 : j.1.val < i.val + 1 := j.2.1.2
              omega))) ≫ map j.1 k j.2.2) = map := by
        funext i k hk
        set j := wreathSplitIdx OrderHom.id base i k hk
        have hj : j.1 = i := Fin.ext (by
          have h1 : i.val ≤ j.1.val := j.2.1.1
          have h2 : j.1.val < i.val + 1 := j.2.1.2
          omega)
        have hpair : ∀ (a : Fin x.len) (h1 : i.val ≤ a.val ∧ a.val < i.val + 1)
            (h2 : (base a.castSucc).val ≤ k.val ∧ k.val < (base a.succ).val),
            a = i →
            eqToHom (congrArg x.label (Fin.ext (by omega : i.val = a.val))) ≫ map a k h2 =
              map i k hk := by
          rintro _ h1 h2 rfl
          simp
        exact hpair j.1 j.2.1 j.2.2 hj
      exact congrArg (WreathHom.mk base) hmap
  comp_id {x y} f := by
    cases f with
    | mk base map =>
      have hmap :
          (fun (i : Fin x.len) (k : Fin y.len)
              (hk : (base i.castSucc).val ≤ k.val ∧ k.val < (base i.succ).val) =>
            let j := wreathSplitIdx base OrderHom.id i k hk
            map i j.1 j.2.1 ≫
              eqToHom (congrArg y.label (Fin.ext (by
                have h1 : j.1.val ≤ k.val := j.2.2.1
                have h2 : k.val < j.1.val + 1 := j.2.2.2
                omega)))) = map := by
        funext i k hk
        set j := wreathSplitIdx base OrderHom.id i k hk
        have hj : j.1 = k := Fin.ext (by
          have h1 : j.1.val ≤ k.val := j.2.2.1
          have h2 : k.val < j.1.val + 1 := j.2.2.2
          omega)
        have hpair : ∀ (a : Fin y.len)
            (h1 : (base i.castSucc).val ≤ a.val ∧ a.val < (base i.succ).val)
            (h2 : a.val ≤ k.val ∧ k.val < a.val + 1),
            a = k →
            map i a h1 ≫ eqToHom (congrArg y.label (Fin.ext (by omega : a.val = k.val))) =
              map i k hk := by
          rintro _ h1 h2 rfl
          simp
        exact hpair j.1 j.2.1 j.2.2 hj
      exact congrArg (WreathHom.mk base) hmap
  assoc {w x y z} f g h := by
    cases f with
    | mk bf mf =>
    cases g with
    | mk bg mg =>
    cases h with
    | mk bh mh =>
      have hmap :
          (fun (i : Fin w.len) (l : Fin z.len)
              (hl : (bh (bg (bf i.castSucc))).val ≤ l.val ∧
                l.val < (bh (bg (bf i.succ))).val) =>
            let k := wreathSplitIdx (bg.comp bf) bh i l hl
            let j := wreathSplitIdx bf bg i k.1 k.2.1
            (mf i j.1 j.2.1 ≫ mg j.1 k.1 j.2.2) ≫ mh k.1 l k.2.2) =
          (fun (i : Fin w.len) (l : Fin z.len)
              (hl : (bh (bg (bf i.castSucc))).val ≤ l.val ∧
                l.val < (bh (bg (bf i.succ))).val) =>
            let j' := wreathSplitIdx bf (bh.comp bg) i l hl
            let k' := wreathSplitIdx bg bh j'.1 l j'.2.2
            mf i j'.1 j'.2.1 ≫ (mg j'.1 k'.1 k'.2.1 ≫ mh k'.1 l k'.2.2)) := by
        funext i l hl
        set k := wreathSplitIdx (bg.comp bf) bh i l hl
        set j := wreathSplitIdx bf bg i k.1 k.2.1
        set j' := wreathSplitIdx bf (bh.comp bg) i l hl
        set k' := wreathSplitIdx bg bh j'.1 l j'.2.2
        have hjj : j.1 = j'.1 := by
          have hbg_lo : bg j.1.castSucc ≤ k.1.castSucc := j.2.2.1
          have hbg_hi : k.1.succ ≤ bg j.1.succ := j.2.2.2
          have h1 : (bh (bg j.1.castSucc)).val ≤ l.val :=
            le_trans (bh.monotone hbg_lo) k.2.2.1
          have h2 : l.val < (bh (bg j.1.succ)).val :=
            lt_of_lt_of_le k.2.2.2 (bh.monotone hbg_hi)
          have h1' : (bh (bg j'.1.castSucc)).val ≤ l.val := j'.2.2.1
          have h2' : l.val < (bh (bg j'.1.succ)).val := j'.2.2.2
          apply Fin.ext
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have hstep : j.1.succ ≤ j'.1.castSucc := hlt
            have := (bh.comp bg).monotone hstep
            exact Nat.not_le.mpr h2 (le_trans this h1')
          · have hstep : j'.1.succ ≤ j.1.castSucc := hgt
            have := (bh.comp bg).monotone hstep
            exact Nat.not_le.mpr h2' (le_trans this h1)
        have hkk : k.1 = k'.1 := by
          have h1 : (bh k.1.castSucc).val ≤ l.val := k.2.2.1
          have h2 : l.val < (bh k.1.succ).val := k.2.2.2
          have h1' : (bh k'.1.castSucc).val ≤ l.val := k'.2.2.1
          have h2' : l.val < (bh k'.1.succ).val := k'.2.2.2
          apply Fin.ext
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have hstep : k.1.succ ≤ k'.1.castSucc := hlt
            have := bh.monotone hstep
            exact Nat.not_le.mpr h2 (le_trans this h1')
          · have hstep : k'.1.succ ≤ k.1.castSucc := hgt
            have := bh.monotone hstep
            exact Nat.not_le.mpr h2' (le_trans this h1)
        have hstep :
            ∀ (a a' : Fin x.len) (b b' : Fin y.len)
              (ha : (bf i.castSucc).val ≤ a.val ∧ a.val < (bf i.succ).val)
              (ha' : (bf i.castSucc).val ≤ a'.val ∧ a'.val < (bf i.succ).val)
              (hab : (bg a.castSucc).val ≤ b.val ∧ b.val < (bg a.succ).val)
              (hab' : (bg a'.castSucc).val ≤ b'.val ∧ b'.val < (bg a'.succ).val)
              (hb : (bh b.castSucc).val ≤ l.val ∧ l.val < (bh b.succ).val)
              (hb' : (bh b'.castSucc).val ≤ l.val ∧ l.val < (bh b'.succ).val),
              a = a' → b = b' →
              (mf i a ha ≫ mg a b hab) ≫ mh b l hb =
                mf i a' ha' ≫ (mg a' b' hab' ≫ mh b' l hb') := by
          rintro a _ b _ ha ha' hab hab' hb hb' rfl rfl
          exact Category.assoc _ _ _
        exact hstep j.1 j'.1 k.1 k'.1 j.2.1 j'.2.1 j.2.2 k'.2.1 k.2.2 k'.2.2 hjj hkk
      exact congrArg (WreathHom.mk (bh.comp (bg.comp bf))) hmap

/-- Concatenation of two label tuples for Berger's wreath product. -/
def wreathAppend {C : Type} {m n : ℕ} (c : Fin m → C) (d : Fin n → C) :
    Fin (m + n) → C :=
  fun i => if h : i.val < m then c ⟨i.val, h⟩ else d ⟨i.val - m, by omega⟩

/-- The coSegal pushout square gluing `([m+1], c)` and `([n+1], d)` over `([0], ())` in `Δ ≀ C`. -/
def wreathSegalSquare {C : Type} [SmallCategory C] (m n : ℕ)
    (c : Fin (m + 1) → C) (d : Fin (n + 1) → C) : Square (WreathObj C) where
  tl := ⟨0, Fin.elim0⟩
  tr := ⟨m + 1, c⟩
  bl := ⟨n + 1, d⟩
  br := ⟨(m + 1) + (n + 1), wreathAppend c d⟩
  top :=
    { base := ⟨fun _ => Fin.last (m + 1), fun _ _ _ => le_rfl⟩
      map := fun i => Fin.elim0 i }
  left :=
    { base := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
      map := fun i => Fin.elim0 i }
  right :=
    { base := ⟨fun x => ⟨x.val, by dsimp; omega⟩, fun _ _ h => h⟩
      map := fun i j h => eqToHom (by
        have hji : j.val = i.val := by
          have h1 : i.val ≤ j.val := h.1
          have h2 : j.val < i.val + 1 := h.2
          omega
        simp only [wreathAppend, hji, i.isLt, ↓reduceDIte]) }
  bottom :=
    { base := ⟨fun y => ⟨(m + 1) + y.val, by dsimp; omega⟩, fun _ _ h => Nat.add_le_add_left h _⟩
      map := fun i j h => eqToHom (by
        have hji : j.val = (m + 1) + i.val := by
          have h1 : (m + 1) + i.val ≤ j.val := h.1
          have h2 : j.val < (m + 1) + (i.val + 1) := h.2
          omega
        have hnot : ¬ j.val < m + 1 := by omega
        have hsub : j.val - (m + 1) = i.val := by omega
        simp only [wreathAppend, hnot, ↓reduceDIte]
        exact congrArg d (Fin.ext hsub.symm)) }

/-- Explicit colimit witness showing that `wreathSegalSquare m n c d` is a pushout in `Δ ≀ C`. -/
noncomputable def wreathSegalIsColimit {C : Type} [SmallCategory C] (m n : ℕ)
    (c : Fin (m + 1) → C) (d : Fin (n + 1) → C) :
    Limits.IsColimit (Limits.PushoutCocone.mk
      (f := (wreathSegalSquare m n c d).top) (g := (wreathSegalSquare m n c d).left)
      (wreathSegalSquare m n c d).right (wreathSegalSquare m n c d).bottom (by
        have wreathExt : ∀ {x y : WreathObj C} {f g : WreathHom x y},
            f.base = g.base →
            (∀ i j h1 h2, f.map i j h1 = g.map i j h2) → f = g := by
          intro x y f g hb hm
          cases f; cases g; dsimp at hb; subst hb; congr 1; funext i j h; exact hm i j h h
        apply wreathExt
        · ext t; change m + 1 = (m + 1) + 0; omega
        · intro i; exact Fin.elim0 i)) := by
  have wreathExt : ∀ {x y : WreathObj C} {f g : WreathHom x y},
      f.base = g.base →
      (∀ i j h1 h2, f.map i j h1 = g.map i j h2) → f = g := by
    intro x y f g hb hm
    cases f; cases g; dsimp at hb; subst hb; congr 1; funext i j h; exact hm i j h h
  have hcomm : (wreathSegalSquare m n c d).top ≫ (wreathSegalSquare m n c d).right =
      (wreathSegalSquare m n c d).left ≫ (wreathSegalSquare m n c d).bottom := by
    apply wreathExt
    · ext t; change m + 1 = (m + 1) + 0; omega
    · intro i; exact Fin.elim0 i
  let baseOf : ∀ (s : Limits.PushoutCocone (wreathSegalSquare m n c d).top
        (wreathSegalSquare m n c d).left),
      Fin ((m + 1) + (n + 1) + 1) →o Fin (s.pt.len + 1) := fun s =>
    have hmeet : s.inl.base (Fin.last (m + 1)) = s.inr.base 0 :=
      congrArg (fun f => f.base 0) s.condition
    { toFun := fun t =>
        if ht : t.val ≤ m + 1 then s.inl.base ⟨t.val, by change t.val < m + 1 + 1; omega⟩
        else s.inr.base ⟨t.val - (m + 1), by change t.val - (m + 1) < n + 1 + 1; omega⟩
      monotone' := fun t₁ t₂ ht => by
        dsimp only
        split_ifs with h1 h2 h2
        · exact s.inl.base.monotone ht
        · refine le_trans (s.inl.base.monotone
            (show (⟨t₁.val, by omega⟩ : Fin (m + 1 + 1)) ≤ Fin.last (m + 1) from h1)) ?_
          rw [hmeet]
          exact s.inr.base.monotone (Nat.zero_le _)
        · omega
        · exact s.inr.base.monotone (Nat.sub_le_sub_right ht _) }
  let descOf : ∀ (s : Limits.PushoutCocone (wreathSegalSquare m n c d).top
        (wreathSegalSquare m n c d).left),
      (wreathSegalSquare m n c d).br ⟶ s.pt := fun s =>
    have hmeet : s.inl.base (Fin.last (m + 1)) = s.inr.base 0 :=
      congrArg (fun f => f.base 0) s.condition
    { base := baseOf s
      map := fun i k hk =>
        if hi : i.val < m + 1 then
          eqToHom (by
            show wreathAppend c d i = c ⟨i.val, hi⟩
            unfold wreathAppend
            rw [dif_pos hi]) ≫
            s.inl.map ⟨i.val, hi⟩ k ⟨by
              have h1 : (baseOf s i.castSucc).val ≤ k.val := hk.1
              have hle : i.val ≤ m + 1 := Nat.le_of_lt hi
              have heval : baseOf s i.castSucc = s.inl.base (Fin.castSucc ⟨i.val, hi⟩) := by
                change (if ht : i.val ≤ m + 1 then _ else _) = _
                rw [dif_pos hle]
                rfl
              rwa [heval] at h1, by
              have h2 : k.val < (baseOf s i.succ).val := hk.2
              have hle : i.val + 1 ≤ m + 1 := hi
              have heval : baseOf s i.succ = s.inl.base (Fin.succ ⟨i.val, hi⟩) := by
                change (if ht : i.val + 1 ≤ m + 1 then _ else _) = _
                rw [dif_pos hle]
                rfl
              rwa [heval] at h2⟩
        else
          have hsub_lt : i.val - (m + 1) < n + 1 := by
            have := i.isLt
            change i.val < (m + 1) + (n + 1) at this
            omega
          eqToHom (by
            show wreathAppend c d i = d ⟨i.val - (m + 1), hsub_lt⟩
            unfold wreathAppend
            rw [dif_neg hi]) ≫
            s.inr.map ⟨i.val - (m + 1), hsub_lt⟩ k ⟨by
              have h1 : (baseOf s i.castSucc).val ≤ k.val := hk.1
              have heval : baseOf s i.castSucc =
                  s.inr.base (Fin.castSucc ⟨i.val - (m + 1), hsub_lt⟩) := by
                change (if ht : i.val ≤ m + 1 then _ else _) = _
                by_cases heq : i.val = m + 1
                · have hle : i.val ≤ m + 1 := by omega
                  rw [dif_pos hle]
                  have hlast : (⟨i.castSucc.val, by change i.val < m + 1 + 1; omega⟩ : Fin (m + 1 + 1)) =
                      Fin.last (m + 1) :=
                    Fin.ext (by simp [Fin.last, heq])
                  have hzero : (Fin.castSucc ⟨i.val - (m + 1), hsub_lt⟩ : Fin (n + 1 + 1)) = 0 :=
                    Fin.ext (by simp [heq])
                  exact (congrArg s.inl.base hlast).trans (hmeet.trans (congrArg s.inr.base hzero.symm))
                · have hgt : ¬ i.val ≤ m + 1 := by omega
                  rw [dif_neg hgt]
                  rfl
              rwa [heval] at h1, by
              have h2 : k.val < (baseOf s i.succ).val := hk.2
              have hgt : ¬ i.val + 1 ≤ m + 1 := by omega
              have heval : baseOf s i.succ =
                  s.inr.base (Fin.succ ⟨i.val - (m + 1), hsub_lt⟩) := by
                change (if ht : i.val + 1 ≤ m + 1 then _ else _) = _
                rw [dif_neg hgt]
                exact congrArg s.inr.base (Fin.ext (by simp; omega))
              rwa [heval] at h2⟩ }
  refine Limits.PushoutCocone.IsColimit.mk hcomm descOf ?_ ?_ ?_
  · intro s
    apply wreathExt
    · ext t
      have ht : t.val ≤ m + 1 := Nat.le_of_lt_succ t.isLt
      have heval : baseOf s ⟨t.val, by omega⟩ = s.inl.base t := by
        change (if h : t.val ≤ m + 1 then _ else _) = _
        rw [dif_pos ht]
      exact congrArg Fin.val heval
    · intro i k h1 h2
      dsimp only [CategoryStruct.comp]
      set j := wreathSplitIdx (wreathSegalSquare m n c d).right.base (descOf s).base i k h1
      have hi_lt : i.val < (m + 1) + (n + 1) := by
        have := i.isLt
        change i.val < m + 1 at this
        omega
      let target : Fin ((m + 1) + (n + 1)) := ⟨i.val, hi_lt⟩
      have hj : j.1 = target := Fin.ext (by
        have hlo : i.val ≤ j.1.val := j.2.1.1
        have hhi : j.1.val < i.val + 1 := j.2.1.2
        change j.1.val = i.val
        omega)
      have hgen : ∀ (a : Fin ((m + 1) + (n + 1)))
          (ha1 : i.val ≤ a.val ∧ a.val < i.val + 1)
          (ha2 : ((descOf s).base a.castSucc).val ≤ k.val ∧ k.val < ((descOf s).base a.succ).val),
          a = target →
          (wreathSegalSquare m n c d).right.map i a ha1 ≫ (descOf s).map a k ha2 =
            s.inl.map i k h2 := by
        intro a ha1 ha2 ha
        subst a
        have hi : i.val < m + 1 := i.isLt
        dsimp only [wreathSegalSquare, descOf, target]
        rw [dif_pos hi, ← Category.assoc]
        have hgen2 : ∀ (b : Fin (m + 1))
            (hb : (s.inl.base b.castSucc).val ≤ k.val ∧ k.val < (s.inl.base b.succ).val)
            (heq1 : c i = wreathAppend c d target)
            (heq2 : wreathAppend c d target = c b),
            b = i → (eqToHom heq1 ≫ eqToHom heq2) ≫ s.inl.map b k hb = s.inl.map i k h2 := by
          intro b hb heq1 heq2 hbi
          subst b
          rw [eqToHom_trans, eqToHom_refl]
          exact Category.id_comp _
        exact hgen2 ⟨i.val, hi⟩ _ _ _ (Fin.ext rfl)
      exact hgen j.1 j.2.1 j.2.2 hj
  · intro s
    have hmeet : s.inl.base (Fin.last (m + 1)) = s.inr.base 0 :=
      congrArg (fun f => f.base 0) s.condition
    apply wreathExt
    · ext t
      have ht_lt : t.val < n + 1 + 1 := t.isLt
      have heval : baseOf s ⟨(m + 1) + t.val, by omega⟩ = s.inr.base t := by
        change (if h : (m + 1) + t.val ≤ m + 1 then _ else _) = _
        by_cases ht : t.val = 0
        · have hle : (m + 1) + t.val ≤ m + 1 := by omega
          rw [dif_pos hle]
          have hlast : (⟨(⟨(m + 1) + t.val, by omega⟩ : Fin ((m + 1) + (n + 1) + 1)).val,
              by change (m + 1) + t.val < m + 1 + 1; omega⟩ : Fin (m + 1 + 1)) = Fin.last (m + 1) :=
            Fin.ext (by simp [Fin.last, ht])
          have ht0 : (0 : Fin (n + 1 + 1)) = t := Fin.ext ht.symm
          exact (congrArg s.inl.base hlast).trans (hmeet.trans (congrArg s.inr.base ht0))
        · have hgt : ¬ (m + 1) + t.val ≤ m + 1 := by omega
          rw [dif_neg hgt]
          exact congrArg s.inr.base (Fin.ext (by simp))
      exact congrArg Fin.val heval
    · intro i k h1 h2
      dsimp only [CategoryStruct.comp]
      set j := wreathSplitIdx (wreathSegalSquare m n c d).bottom.base (descOf s).base i k h1
      have hi_lt : (m + 1) + i.val < (m + 1) + (n + 1) := by
        have := i.isLt
        change i.val < n + 1 at this
        omega
      let target : Fin ((m + 1) + (n + 1)) := ⟨(m + 1) + i.val, hi_lt⟩
      have hj : j.1 = target := Fin.ext (by
        have hlo : (m + 1) + i.val ≤ j.1.val := j.2.1.1
        have hhi : j.1.val < (m + 1) + (i.val + 1) := j.2.1.2
        change j.1.val = (m + 1) + i.val
        omega)
      have hgen : ∀ (a : Fin ((m + 1) + (n + 1)))
          (ha1 : (m + 1) + i.val ≤ a.val ∧ a.val < (m + 1) + (i.val + 1))
          (ha2 : ((descOf s).base a.castSucc).val ≤ k.val ∧ k.val < ((descOf s).base a.succ).val),
          a = target →
          (wreathSegalSquare m n c d).bottom.map i a ha1 ≫ (descOf s).map a k ha2 =
            s.inr.map i k h2 := by
        intro a ha1 ha2 ha
        subst a
        dsimp only [wreathSegalSquare, descOf, target]
        have hnot : ¬ (m + 1) + i.val < m + 1 := by omega
        rw [dif_neg hnot, ← Category.assoc]
        have hsub_lt : (m + 1) + i.val - (m + 1) < n + 1 := by
          have := i.isLt; change i.val < n + 1 at this; omega
        have hsub : (⟨(m + 1) + i.val - (m + 1), hsub_lt⟩ : Fin (n + 1)) = i :=
          Fin.ext (by simp)
        have hgen2 : ∀ (b : Fin (n + 1))
            (hb : (s.inr.base b.castSucc).val ≤ k.val ∧ k.val < (s.inr.base b.succ).val)
            (heq1 : d i = wreathAppend c d target)
            (heq2 : wreathAppend c d target = d b),
            b = i → (eqToHom heq1 ≫ eqToHom heq2) ≫ s.inr.map b k hb = s.inr.map i k h2 := by
          intro b hb heq1 heq2 hbi
          subst b
          rw [eqToHom_trans, eqToHom_refl]
          exact Category.id_comp _
        exact hgen2 _ _ _ _ hsub
      exact hgen j.1 j.2.1 j.2.2 hj
  · intro s f hfl hfr
    have hbase : f.base = baseOf s := by
      ext t
      have ht_lt : t.val < (m + 1) + (n + 1) + 1 := t.isLt
      have heval : f.base t = baseOf s t := by
        change f.base t = if ht : t.val ≤ m + 1 then _ else _
        split_ifs with ht
        · exact congrArg (fun g => g.base ⟨t.val, by change t.val < m + 1 + 1; omega⟩) hfl
        · have h2 : f.base ⟨(m + 1) + (t.val - (m + 1)), by omega⟩ =
              s.inr.base ⟨t.val - (m + 1), by change t.val - (m + 1) < n + 1 + 1; omega⟩ :=
            congrArg (fun g => g.base ⟨t.val - (m + 1), by change t.val - (m + 1) < n + 1 + 1; omega⟩) hfr
          have hidx : (⟨(m + 1) + (t.val - (m + 1)), by omega⟩ :
              Fin ((m + 1) + (n + 1) + 1)) = t := Fin.ext (by simp; omega)
          exact (congrArg f.base hidx.symm).trans h2
      exact congrArg Fin.val heval
    apply wreathExt hbase
    intro i k h1 h2
    have hi_lt : i.val < (m + 1) + (n + 1) := i.isLt
    dsimp only [descOf]
    by_cases hi : i.val < m + 1
    · rw [dif_pos hi]
      have hfl_base : ((wreathSegalSquare m n c d).right ≫ f).base = s.inl.base :=
        congrArg WreathHom.base hfl
      have hk_inl : (s.inl.base (Fin.castSucc ⟨i.val, hi⟩)).val ≤ k.val ∧
          k.val < (s.inl.base (Fin.succ ⟨i.val, hi⟩)).val := by
        rw [← hfl_base]
        exact h1
      have hmeq : ((wreathSegalSquare m n c d).right ≫ f).map ⟨i.val, hi⟩ k h1 =
          s.inl.map ⟨i.val, hi⟩ k hk_inl := by
        have hgen : ∀ (g₁ g₂ : WreathHom ⟨m + 1, c⟩ s.pt) (hg : g₁ = g₂)
            (ha : (g₁.base (Fin.castSucc ⟨i.val, hi⟩)).val ≤ k.val ∧
              k.val < (g₁.base (Fin.succ ⟨i.val, hi⟩)).val)
            (hb : (g₂.base (Fin.castSucc ⟨i.val, hi⟩)).val ≤ k.val ∧
              k.val < (g₂.base (Fin.succ ⟨i.val, hi⟩)).val),
            g₁.map ⟨i.val, hi⟩ k ha = g₂.map ⟨i.val, hi⟩ k hb := by
          rintro _ _ rfl _ _; rfl
        exact hgen _ _ hfl h1 hk_inl
      rw [← hmeq]
      dsimp only [CategoryStruct.comp]
      set j := wreathSplitIdx (wreathSegalSquare m n c d).right.base f.base ⟨i.val, hi⟩ k h1
      have hj : j.1 = i := Fin.ext (by
        have hlo : i.val ≤ j.1.val := j.2.1.1
        have hhi : j.1.val < i.val + 1 := j.2.1.2
        omega)
      have hgen : ∀ (a : Fin ((m + 1) + (n + 1)))
          (ha1 : i.val ≤ a.val ∧ a.val < i.val + 1)
          (ha2 : (f.base a.castSucc).val ≤ k.val ∧ k.val < (f.base a.succ).val),
          a = i →
          f.map i k h1 = eqToHom (by show wreathAppend c d i = c ⟨i.val, hi⟩; unfold wreathAppend; rw [dif_pos hi]) ≫
            ((wreathSegalSquare m n c d).right.map ⟨i.val, hi⟩ a ha1 ≫ f.map a k ha2) := by
        intro a ha1 ha2 ha
        subst a
        change f.map i k h1 =
          (eqToHom (by show wreathAppend c d i = c ⟨i.val, hi⟩; unfold wreathAppend; rw [dif_pos hi]) ≫
            (eqToHom (by show c ⟨i.val, hi⟩ = wreathAppend c d i; unfold wreathAppend; rw [dif_pos hi]) ≫
              f.map i k ha2))
        rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
      exact hgen j.1 j.2.1 j.2.2 hj
    · rw [dif_neg hi]
      have hsub_lt : i.val - (m + 1) < n + 1 := by omega
      have hfr_base : ((wreathSegalSquare m n c d).bottom ≫ f).base = s.inr.base :=
        congrArg WreathHom.base hfr
      have hbot_eq : ((wreathSegalSquare m n c d).bottom ≫ f).base (Fin.castSucc ⟨i.val - (m + 1), hsub_lt⟩) =
            f.base i.castSucc ∧
          ((wreathSegalSquare m n c d).bottom ≫ f).base (Fin.succ ⟨i.val - (m + 1), hsub_lt⟩) =
            f.base i.succ := by
        constructor
        · exact congrArg f.base (Fin.ext (by change (m + 1) + (i.val - (m + 1)) = i.val; omega))
        · exact congrArg f.base (Fin.ext (by change (m + 1) + (i.val - (m + 1) + 1) = i.val + 1; omega))
      have hk_bot : (((wreathSegalSquare m n c d).bottom ≫ f).base (Fin.castSucc ⟨i.val - (m + 1), hsub_lt⟩)).val ≤ k.val ∧
          k.val < (((wreathSegalSquare m n c d).bottom ≫ f).base (Fin.succ ⟨i.val - (m + 1), hsub_lt⟩)).val := by
        rw [hbot_eq.1, hbot_eq.2]; exact h1
      have hk_inr : (s.inr.base (Fin.castSucc ⟨i.val - (m + 1), hsub_lt⟩)).val ≤ k.val ∧
          k.val < (s.inr.base (Fin.succ ⟨i.val - (m + 1), hsub_lt⟩)).val := by
        rw [← hfr_base]; exact hk_bot
      have hmeq : ((wreathSegalSquare m n c d).bottom ≫ f).map ⟨i.val - (m + 1), hsub_lt⟩ k hk_bot =
          s.inr.map ⟨i.val - (m + 1), hsub_lt⟩ k hk_inr := by
        have hgen : ∀ (g₁ g₂ : WreathHom ⟨n + 1, d⟩ s.pt) (hg : g₁ = g₂)
            (ha : (g₁.base (Fin.castSucc ⟨i.val - (m + 1), hsub_lt⟩)).val ≤ k.val ∧
              k.val < (g₁.base (Fin.succ ⟨i.val - (m + 1), hsub_lt⟩)).val)
            (hb : (g₂.base (Fin.castSucc ⟨i.val - (m + 1), hsub_lt⟩)).val ≤ k.val ∧
              k.val < (g₂.base (Fin.succ ⟨i.val - (m + 1), hsub_lt⟩)).val),
            g₁.map ⟨i.val - (m + 1), hsub_lt⟩ k ha = g₂.map ⟨i.val - (m + 1), hsub_lt⟩ k hb := by
          rintro _ _ rfl _ _; rfl
        exact hgen _ _ hfr hk_bot hk_inr
      rw [← hmeq]
      dsimp only [CategoryStruct.comp]
      set j := wreathSplitIdx (wreathSegalSquare m n c d).bottom.base f.base
        ⟨i.val - (m + 1), hsub_lt⟩ k hk_bot
      have hj : j.1 = i := Fin.ext (by
        have hlo : (m + 1) + (i.val - (m + 1)) ≤ j.1.val := j.2.1.1
        have hhi : j.1.val < (m + 1) + ((i.val - (m + 1)) + 1) := j.2.1.2
        omega)
      have hgen : ∀ (a : Fin ((m + 1) + (n + 1)))
          (ha1 : (m + 1) + (i.val - (m + 1)) ≤ a.val ∧
            a.val < (m + 1) + ((i.val - (m + 1)) + 1))
          (ha2 : (f.base a.castSucc).val ≤ k.val ∧ k.val < (f.base a.succ).val),
          a = i →
          f.map i k h1 = eqToHom (by show wreathAppend c d i = d ⟨i.val - (m + 1), hsub_lt⟩; unfold wreathAppend; rw [dif_neg hi]) ≫
            ((wreathSegalSquare m n c d).bottom.map ⟨i.val - (m + 1), hsub_lt⟩ a ha1 ≫ f.map a k ha2) := by
        intro a ha1 ha2 ha
        subst a
        change f.map i k h1 =
          (eqToHom (by show wreathAppend c d i = d ⟨i.val - (m + 1), hsub_lt⟩; unfold wreathAppend; rw [dif_neg hi]) ≫
            (eqToHom (by show d ⟨i.val - (m + 1), hsub_lt⟩ = wreathAppend c d i; unfold wreathAppend; rw [dif_neg hi]) ≫
              f.map i k ha2))
        rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
      exact hgen j.1 j.2.1 j.2.2 hj

/-- A levelwise pushout square in `Δ ≀ C` over `id : [n] → [n]` coming from a family of squares
in `C`. -/
def wreathLevelSquare {C : Type} [SmallCategory C] (n : ℕ) (sq : Fin n → Square C) :
    Square (WreathObj C) where
  tl := ⟨n, fun i => (sq i).tl⟩
  tr := ⟨n, fun i => (sq i).tr⟩
  bl := ⟨n, fun i => (sq i).bl⟩
  br := ⟨n, fun i => (sq i).br⟩
  top :=
    { base := OrderHom.id
      map := fun i j h =>
        (sq i).top ≫ eqToHom (congrArg (fun k => (sq k).tr) (Fin.ext (by
          have h1 : i.val ≤ j.val := h.1
          have h2 : j.val < i.val + 1 := h.2
          omega))) }
  left :=
    { base := OrderHom.id
      map := fun i j h =>
        (sq i).left ≫ eqToHom (congrArg (fun k => (sq k).bl) (Fin.ext (by
          have h1 : i.val ≤ j.val := h.1
          have h2 : j.val < i.val + 1 := h.2
          omega))) }
  right :=
    { base := OrderHom.id
      map := fun i j h =>
        (sq i).right ≫ eqToHom (congrArg (fun k => (sq k).br) (Fin.ext (by
          have h1 : i.val ≤ j.val := h.1
          have h2 : j.val < i.val + 1 := h.2
          omega))) }
  bottom :=
    { base := OrderHom.id
      map := fun i j h =>
        (sq i).bottom ≫ eqToHom (congrArg (fun k => (sq k).br) (Fin.ext (by
          have h1 : i.val ≤ j.val := h.1
          have h2 : j.val < i.val + 1 := h.2
          omega))) }

/-- Explicit colimit witness showing that `wreathLevelSquare n sq` is a pushout in `Δ ≀ C`
whenever every `sq i` is a pushout in `C`. -/
noncomputable def wreathLevelIsColimit {C : Type} [SmallCategory C] (n : ℕ)
    (sq : Fin n → Square C)
    (hpo : ∀ i : Fin n, IsPushout (sq i).top (sq i).left (sq i).right (sq i).bottom) :
    Limits.IsColimit (Limits.PushoutCocone.mk
      (f := (wreathLevelSquare n sq).top) (g := (wreathLevelSquare n sq).left)
      (wreathLevelSquare n sq).right (wreathLevelSquare n sq).bottom (by
        have wreathExt : ∀ {x y : WreathObj C} {f g : WreathHom x y},
            f.base = g.base →
            (∀ i j h1 h2, f.map i j h1 = g.map i j h2) → f = g := by
          intro x y f g hb hm
          cases f; cases g; dsimp at hb; subst hb; congr 1; funext i j h; exact hm i j h h
        apply wreathExt
        · rfl
        · intro i k hk _
          dsimp only [CategoryStruct.comp, wreathLevelSquare]
          set j := wreathSplitIdx OrderHom.id OrderHom.id i k hk
          have hj : j.1 = i := Fin.ext (by
            have h1 : i.val ≤ j.1.val := j.2.1.1
            have h2 : j.1.val < i.val + 1 := j.2.1.2
            omega)
          have hki : k = i := Fin.ext (by
            have h1 : i.val ≤ k.val := hk.1
            have h2 : k.val < i.val + 1 := hk.2
            omega)
          have hgen : ∀ (a b : Fin n) (ha1 : i.val ≤ a.val ∧ a.val < i.val + 1)
              (ha2 : a.val ≤ b.val ∧ b.val < a.val + 1), a = i → b = i →
              ((sq i).top ≫ eqToHom (congrArg (fun r => (sq r).tr) (Fin.ext (by omega : i.val = a.val)))) ≫
                ((sq a).right ≫ eqToHom (congrArg (fun r => (sq r).br) (Fin.ext (by omega : a.val = b.val)))) =
              ((sq i).left ≫ eqToHom (congrArg (fun r => (sq r).bl) (Fin.ext (by omega : i.val = a.val)))) ≫
                ((sq a).bottom ≫ eqToHom (congrArg (fun r => (sq r).br) (Fin.ext (by omega : a.val = b.val)))) := by
            intro a b _ _ ha hb
            subst a; subst b
            simpa using (hpo i).w
          exact hgen j.1 k j.2.1 j.2.2 hj hki)) := by
  have wreathExt : ∀ {x y : WreathObj C} {f g : WreathHom x y},
      f.base = g.base →
      (∀ i j h1 h2, f.map i j h1 = g.map i j h2) → f = g := by
    intro x y f g hb hm
    cases f; cases g; dsimp at hb; subst hb; congr 1; funext i j h; exact hm i j h h
  have hcomm : (wreathLevelSquare n sq).top ≫ (wreathLevelSquare n sq).right =
      (wreathLevelSquare n sq).left ≫ (wreathLevelSquare n sq).bottom := by
    apply wreathExt
    · rfl
    · intro i k hk _
      dsimp only [CategoryStruct.comp, wreathLevelSquare]
      set j := wreathSplitIdx OrderHom.id OrderHom.id i k hk
      have hj : j.1 = i := Fin.ext (by
        have h1 : i.val ≤ j.1.val := j.2.1.1
        have h2 : j.1.val < i.val + 1 := j.2.1.2
        omega)
      have hki : k = i := Fin.ext (by
        have h1 : i.val ≤ k.val := hk.1
        have h2 : k.val < i.val + 1 := hk.2
        omega)
      have hgen : ∀ (a b : Fin n) (ha1 : i.val ≤ a.val ∧ a.val < i.val + 1)
          (ha2 : a.val ≤ b.val ∧ b.val < a.val + 1), a = i → b = i →
          ((sq i).top ≫ eqToHom (congrArg (fun r => (sq r).tr) (Fin.ext (by omega : i.val = a.val)))) ≫
            ((sq a).right ≫ eqToHom (congrArg (fun r => (sq r).br) (Fin.ext (by omega : a.val = b.val)))) =
          ((sq i).left ≫ eqToHom (congrArg (fun r => (sq r).bl) (Fin.ext (by omega : i.val = a.val)))) ≫
            ((sq a).bottom ≫ eqToHom (congrArg (fun r => (sq r).br) (Fin.ext (by omega : a.val = b.val)))) := by
        intro a b _ _ ha hb
        subst a; subst b
        simpa using (hpo i).w
      exact hgen j.1 k j.2.1 j.2.2 hj hki
  let descOf : ∀ (s : Limits.PushoutCocone (wreathLevelSquare n sq).top
        (wreathLevelSquare n sq).left),
      (wreathLevelSquare n sq).br ⟶ s.pt := fun s =>
    have hbase : s.inl.base = s.inr.base := congrArg WreathHom.base s.condition
    { base := s.inl.base
      map := fun i k hk =>
        have hkinr : (s.inr.base i.castSucc).val ≤ k.val ∧ k.val < (s.inr.base i.succ).val := by
          rw [← hbase]; exact hk
        (hpo i).desc (s.inl.map i k hk) (s.inr.map i k hkinr) (by
          have hmeq : ((wreathLevelSquare n sq).top ≫ s.inl).map i k hk =
              ((wreathLevelSquare n sq).left ≫ s.inr).map i k hkinr := by
            have hgen : ∀ (g₁ g₂ : WreathHom ⟨n, fun r => (sq r).tl⟩ s.pt) (hg : g₁ = g₂)
                (ha : (g₁.base i.castSucc).val ≤ k.val ∧ k.val < (g₁.base i.succ).val)
                (hb : (g₂.base i.castSucc).val ≤ k.val ∧ k.val < (g₂.base i.succ).val),
                g₁.map i k ha = g₂.map i k hb := by
              rintro _ _ rfl _ _; rfl
            exact hgen _ _ s.condition hk hkinr
          have hl : ((wreathLevelSquare n sq).top ≫ s.inl).map i k hk =
              (sq i).top ≫ s.inl.map i k hk := by
            dsimp only [CategoryStruct.comp, wreathLevelSquare]
            set j := wreathSplitIdx OrderHom.id s.inl.base i k hk
            have hj : j.1 = i := Fin.ext (by
              have h1 : i.val ≤ j.1.val := j.2.1.1
              have h2 : j.1.val < i.val + 1 := j.2.1.2
              omega)
            have hgen : ∀ (a : Fin n) (h1 : i.val ≤ a.val ∧ a.val < i.val + 1)
                (h2 : (s.inl.base a.castSucc).val ≤ k.val ∧ k.val < (s.inl.base a.succ).val),
                a = i →
                ((sq i).top ≫ eqToHom (congrArg (fun r => (sq r).tr) (Fin.ext (by omega : i.val = a.val)))) ≫
                  s.inl.map a k h2 = (sq i).top ≫ s.inl.map i k hk := by
              rintro _ _ _ rfl; simp
            exact hgen j.1 j.2.1 j.2.2 hj
          have hr : ((wreathLevelSquare n sq).left ≫ s.inr).map i k hkinr =
              (sq i).left ≫ s.inr.map i k hkinr := by
            dsimp only [CategoryStruct.comp, wreathLevelSquare]
            set j := wreathSplitIdx OrderHom.id s.inr.base i k hkinr
            have hj : j.1 = i := Fin.ext (by
              have h1 : i.val ≤ j.1.val := j.2.1.1
              have h2 : j.1.val < i.val + 1 := j.2.1.2
              omega)
            have hgen : ∀ (a : Fin n) (h1 : i.val ≤ a.val ∧ a.val < i.val + 1)
                (h2 : (s.inr.base a.castSucc).val ≤ k.val ∧ k.val < (s.inr.base a.succ).val),
                a = i →
                ((sq i).left ≫ eqToHom (congrArg (fun r => (sq r).bl) (Fin.ext (by omega : i.val = a.val)))) ≫
                  s.inr.map a k h2 = (sq i).left ≫ s.inr.map i k hkinr := by
              rintro _ _ _ rfl; simp
            exact hgen j.1 j.2.1 j.2.2 hj
          rw [← hl, ← hr]
          exact hmeq) }
  refine Limits.PushoutCocone.IsColimit.mk hcomm descOf ?_ ?_ ?_
  · intro s
    apply wreathExt
    · rfl
    · intro i k h1 h2
      dsimp only [CategoryStruct.comp, wreathLevelSquare]
      set j := wreathSplitIdx OrderHom.id (descOf s).base i k h1
      have hj : j.1 = i := Fin.ext (by
        have hlo : i.val ≤ j.1.val := j.2.1.1
        have hhi : j.1.val < i.val + 1 := j.2.1.2
        omega)
      have hgen : ∀ (a : Fin n) (ha1 : i.val ≤ a.val ∧ a.val < i.val + 1)
          (ha2 : ((descOf s).base a.castSucc).val ≤ k.val ∧ k.val < ((descOf s).base a.succ).val),
          a = i →
          ((sq i).right ≫ eqToHom (congrArg (fun r => (sq r).br) (Fin.ext (by omega : i.val = a.val)))) ≫
            (descOf s).map a k ha2 = s.inl.map i k h2 := by
        intro a _ _ ha
        subst a
        dsimp only [descOf]
        rw [eqToHom_refl, Category.comp_id]
        exact (hpo i).inl_desc _ _ _
      exact hgen j.1 j.2.1 j.2.2 hj
  · intro s
    have hbase : s.inl.base = s.inr.base := congrArg WreathHom.base s.condition
    apply wreathExt
    · exact hbase
    · intro i k h1 h2
      dsimp only [CategoryStruct.comp, wreathLevelSquare]
      set j := wreathSplitIdx OrderHom.id (descOf s).base i k h1
      have hj : j.1 = i := Fin.ext (by
        have hlo : i.val ≤ j.1.val := j.2.1.1
        have hhi : j.1.val < i.val + 1 := j.2.1.2
        omega)
      have hgen : ∀ (a : Fin n) (ha1 : i.val ≤ a.val ∧ a.val < i.val + 1)
          (ha2 : ((descOf s).base a.castSucc).val ≤ k.val ∧ k.val < ((descOf s).base a.succ).val),
          a = i →
          ((sq i).bottom ≫ eqToHom (congrArg (fun r => (sq r).br) (Fin.ext (by omega : i.val = a.val)))) ≫
            (descOf s).map a k ha2 = s.inr.map i k h2 := by
        intro a _ _ ha
        subst a
        dsimp only [descOf]
        rw [eqToHom_refl, Category.comp_id]
        exact (hpo i).inr_desc _ _ _
      exact hgen j.1 j.2.1 j.2.2 hj
  · intro s f hfl hfr
    have hbase : s.inl.base = s.inr.base := congrArg WreathHom.base s.condition
    have hfbase : f.base = (descOf s).base := by
      have h := congrArg WreathHom.base hfl
      exact h
    apply wreathExt hfbase
    · intro i k h1 h2
      dsimp only [descOf]
      apply (hpo i).hom_ext
      · refine Eq.trans ?_ ((hpo i).inl_desc _ _ _).symm
        have hmeq : ((wreathLevelSquare n sq).right ≫ f).map i k h1 = s.inl.map i k h2 := by
          have hgen : ∀ (g₁ g₂ : WreathHom ⟨n, fun r => (sq r).tr⟩ s.pt) (hg : g₁ = g₂)
              (ha : (g₁.base i.castSucc).val ≤ k.val ∧ k.val < (g₁.base i.succ).val)
              (hb : (g₂.base i.castSucc).val ≤ k.val ∧ k.val < (g₂.base i.succ).val),
              g₁.map i k ha = g₂.map i k hb := by
            rintro _ _ rfl _ _; rfl
          exact hgen _ _ hfl h1 h2
        rw [← hmeq]
        dsimp only [CategoryStruct.comp, wreathLevelSquare]
        set j := wreathSplitIdx OrderHom.id f.base i k h1
        have hj : j.1 = i := Fin.ext (by
          have hlo : i.val ≤ j.1.val := j.2.1.1
          have hhi : j.1.val < i.val + 1 := j.2.1.2
          omega)
        have hgen : ∀ (a : Fin n) (ha1 : i.val ≤ a.val ∧ a.val < i.val + 1)
            (ha2 : (f.base a.castSucc).val ≤ k.val ∧ k.val < (f.base a.succ).val),
            a = i →
            (sq i).right ≫ f.map i k h1 =
              ((sq i).right ≫ eqToHom (congrArg (fun r => (sq r).br) (Fin.ext (by omega : i.val = a.val)))) ≫
                f.map a k ha2 := by
          rintro _ _ _ rfl
          simp only [eqToHom_refl, Category.comp_id]
        exact hgen j.1 j.2.1 j.2.2 hj
      · refine Eq.trans ?_ ((hpo i).inr_desc _ _ _).symm
        have hkinr : (s.inr.base i.castSucc).val ≤ k.val ∧ k.val < (s.inr.base i.succ).val := by
          rw [← hbase]; exact h2
        have hmeq : ((wreathLevelSquare n sq).bottom ≫ f).map i k h1 = s.inr.map i k hkinr := by
          have hgen : ∀ (g₁ g₂ : WreathHom ⟨n, fun r => (sq r).bl⟩ s.pt) (hg : g₁ = g₂)
              (ha : (g₁.base i.castSucc).val ≤ k.val ∧ k.val < (g₁.base i.succ).val)
              (hb : (g₂.base i.castSucc).val ≤ k.val ∧ k.val < (g₂.base i.succ).val),
              g₁.map i k ha = g₂.map i k hb := by
            rintro _ _ rfl _ _; rfl
          exact hgen _ _ hfr h1 hkinr
        rw [← hmeq]
        dsimp only [CategoryStruct.comp, wreathLevelSquare]
        set j := wreathSplitIdx OrderHom.id f.base i k h1
        have hj : j.1 = i := Fin.ext (by
          have hlo : i.val ≤ j.1.val := j.2.1.1
          have hhi : j.1.val < i.val + 1 := j.2.1.2
          omega)
        have hgen : ∀ (a : Fin n) (ha1 : i.val ≤ a.val ∧ a.val < i.val + 1)
            (ha2 : (f.base a.castSucc).val ≤ k.val ∧ k.val < (f.base a.succ).val),
            a = i →
            (sq i).bottom ≫ f.map i k h1 =
              ((sq i).bottom ≫ eqToHom (congrArg (fun r => (sq r).br) (Fin.ext (by omega : i.val = a.val)))) ≫
                f.map a k ha2 := by
          rintro _ _ _ rfl
          simp only [eqToHom_refl, Category.comp_id]
        exact hgen j.1 j.2.1 j.2.2 hj

/-- The realized pushout sketch `Δ ≀ X` associated to a realized pushout sketch `X`, with
designated pushout squares given by the coSegal pushouts, the levelwise `X.J`-pushouts, and
all identity squares. -/
noncomputable def deltaWreathSketch (X : CatPo) : CatPo where
  obj := WreathObj X.obj
  instCategory := inferInstance
  J := {s | (∃ m n c d, s = wreathSegalSquare m n c d) ∨
    (∃ n sq, (∀ i, sq i ∈ X.J) ∧ s = wreathLevelSquare n sq) ∨
    (∃ x, s = Square.id x)}
  all_isPushout := by
    rintro s (⟨m, n, c, d, rfl⟩ | ⟨n, sq, hsq, rfl⟩ | ⟨x, rfl⟩)
    · exact IsPushout.of_isColimit (wreathSegalIsColimit m n c d)
    · exact IsPushout.of_isColimit (wreathLevelIsColimit n sq fun i => X.all_isPushout _ (hsq i))
    · exact IsPushout.id_horiz (𝟙 x)
  id_mem := fun x => Or.inr (Or.inr ⟨x, rfl⟩)

/-- Functorial action of `Δ ≀ (-)` on underlying categories. -/
noncomputable def wreathFunctor {C D : Type} [SmallCategory C] [SmallCategory D] (F : C ⥤ D) :
    WreathObj C ⥤ WreathObj D where
  obj x := ⟨x.len, fun i => F.obj (x.label i)⟩
  map f := ⟨f.base, fun i j h => F.map (f.map i j h)⟩
  map_id x := by
    congr 1
    funext i j h
    have hij : i = j := Fin.ext (by
      have h1 : i.val ≤ j.val := h.1
      have h2 : j.val < i.val + 1 := h.2
      omega)
    subst hij
    simp [CategoryStruct.id]
  map_comp f g := by
    congr 1
    funext i k hk
    exact F.map_comp _ _

/-- The pointing `* ⟶ Δ ≀ X` picking out `([0], ())`. -/
noncomputable def deltaWreathPoint (X : CatPo) : terminalSketch ⟶ deltaWreathSketch X where
  functor :=
    { obj := fun _ => ⟨0, Fin.elim0⟩
      map := fun _ => 𝟙 _
      map_id := fun _ => rfl
      map_comp := fun _ _ => (Category.comp_id _).symm }
  map_mem := by
    rintro s rfl
    exact Or.inr (Or.inr ⟨⟨0, Fin.elim0⟩, rfl⟩)

/-- Berger's wreath construction as a functor `Δ ≀ (-) : Cat^{po} ⥤ Cat_*^{po}` pointed at `[0]`. -/
noncomputable def deltaWreath : CatPo ⥤ CatPoPointed where
  obj X := Under.mk (deltaWreathPoint X)
  map {X Y} F :=
    Under.homMk
      { functor := wreathFunctor F.functor
        map_mem := by
          rintro s (⟨m, n, c, d, rfl⟩ | ⟨n, sq, hsq, rfl⟩ | ⟨x, rfl⟩)
          · left
            refine ⟨m, n, fun i => F.functor.obj (c i), fun j => F.functor.obj (d j), ?_⟩
            have happ : (fun i => F.functor.obj (wreathAppend c d i)) =
                wreathAppend (fun i => F.functor.obj (c i)) (fun j => F.functor.obj (d j)) := by
              funext i
              dsimp only [wreathAppend]
              split_ifs <;> rfl
            have h0 : (fun i => F.functor.obj (Fin.elim0 i)) = Fin.elim0 := by
              funext i; exact Fin.elim0 i
            unfold Square.map wreathSegalSquare wreathFunctor
            dsimp only
            have hgen :
                ∀ (z0 : Fin 0 → Y.obj) (hz0 : z0 = Fin.elim0)
                  (f g : Fin ((m + 1) + (n + 1)) → Y.obj) (hfg : f = g)
                  (mt1 : ∀ (i : Fin 0) (j : Fin (m + 1)),
                    (Fin.last (m + 1)).val ≤ j.val ∧ j.val < (Fin.last (m + 1)).val →
                      (z0 i ⟶ F.functor.obj (c j)))
                  (ml1 : ∀ (i : Fin 0) (j : Fin (n + 1)),
                    (0 : Fin (n + 1 + 1)).val ≤ j.val ∧ j.val < (0 : Fin (n + 1 + 1)).val →
                      (z0 i ⟶ F.functor.obj (d j)))
                  (mr1 : ∀ (i : Fin (m + 1)) (j : Fin ((m + 1) + (n + 1))),
                    i.val ≤ j.val ∧ j.val < i.val + 1 → (F.functor.obj (c i) ⟶ f j))
                  (mr2 : ∀ (i : Fin (m + 1)) (j : Fin ((m + 1) + (n + 1))),
                    i.val ≤ j.val ∧ j.val < i.val + 1 → (F.functor.obj (c i) ⟶ g j))
                  (mb1 : ∀ (i : Fin (n + 1)) (j : Fin ((m + 1) + (n + 1))),
                    (m + 1) + i.val ≤ j.val ∧ j.val < (m + 1) + (i.val + 1) →
                      (F.functor.obj (d i) ⟶ f j))
                  (mb2 : ∀ (i : Fin (n + 1)) (j : Fin ((m + 1) + (n + 1))),
                    (m + 1) + i.val ≤ j.val ∧ j.val < (m + 1) + (i.val + 1) →
                      (F.functor.obj (d i) ⟶ g j)),
                  (∀ i j h, mr1 i j h ≫ eqToHom (congrFun hfg j) = mr2 i j h) →
                  (∀ i j h, mb1 i j h ≫ eqToHom (congrFun hfg j) = mb2 i j h) →
                  Square.mk
                    (⟨0, z0⟩ : WreathObj Y.obj)
                    ⟨m + 1, fun i => F.functor.obj (c i)⟩
                    ⟨n + 1, fun j => F.functor.obj (d j)⟩
                    ⟨(m + 1) + (n + 1), f⟩
                    (WreathHom.mk ⟨fun _ => Fin.last (m + 1), fun _ _ _ => le_rfl⟩ mt1)
                    (WreathHom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩ ml1)
                    (WreathHom.mk ⟨fun t => ⟨t.val, by dsimp; omega⟩, fun _ _ h => h⟩ mr1)
                    (WreathHom.mk ⟨fun t => ⟨(m + 1) + t.val, by dsimp; omega⟩, fun _ _ h => Nat.add_le_add_left h _⟩ mb1) =
                  Square.mk
                    (⟨0, Fin.elim0⟩ : WreathObj Y.obj)
                    ⟨m + 1, fun i => F.functor.obj (c i)⟩
                    ⟨n + 1, fun j => F.functor.obj (d j)⟩
                    ⟨(m + 1) + (n + 1), g⟩
                    (WreathHom.mk ⟨fun _ => Fin.last (m + 1), fun _ _ _ => le_rfl⟩ (fun i => Fin.elim0 i))
                    (WreathHom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩ (fun i => Fin.elim0 i))
                    (WreathHom.mk ⟨fun t => ⟨t.val, by dsimp; omega⟩, fun _ _ h => h⟩ mr2)
                    (WreathHom.mk ⟨fun t => ⟨(m + 1) + t.val, by dsimp; omega⟩, fun _ _ h => Nat.add_le_add_left h _⟩ mb2) := by
              rintro _ rfl f _ rfl mt1 ml1 mr1 mr2 mb1 mb2 hmr hmb
              congr 1
              · congr 1; funext i; exact Fin.elim0 i
              · congr 1; funext i; exact Fin.elim0 i
              · congr 1; funext i j h; simpa using hmr i j h
              · congr 1; funext i j h; simpa using hmb i j h
            refine hgen _ h0 _ _ happ _ _ _ _ _ _ ?_ ?_
            · intro i j h
              rw [eqToHom_map, eqToHom_trans]
            · intro i j h
              rw [eqToHom_map, eqToHom_trans]
          · right; left
            refine ⟨n, fun i => (sq i).map F.functor, fun i => F.map_mem _ (hsq i), ?_⟩
            unfold Square.map wreathLevelSquare wreathFunctor
            dsimp only
            congr 1 <;>
            · congr 1
              funext i j h
              simp [Functor.map_comp, eqToHom_map]
          · right; right
            refine ⟨(wreathFunctor F.functor).obj x, ?_⟩
            unfold Square.map Square.id
            simp only [CategoryTheory.Functor.map_id]
            rfl }
      (by
        change (⟨(deltaWreathPoint X).functor ⋙ wreathFunctor F.functor, _⟩ :
          CatPo.Hom terminalSketch (deltaWreathSketch Y)) = deltaWreathPoint Y
        congr 1
        apply CategoryTheory.Functor.ext
        · rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩ u
          have wreathExt : ∀ {x y : WreathObj Y.obj} {f g : WreathHom x y},
              f.base = g.base →
              (∀ i j h1 h2, f.map i j h1 = g.map i j h2) → f = g := by
            intro x y f g hb hm
            cases f; cases g; dsimp at hb; subst hb; congr 1; funext i j h; exact hm i j h h
          apply wreathExt
          · apply OrderHom.ext; funext t; exact Subsingleton.elim (α := Fin 1) _ _
          · intro i; exact Fin.elim0 i
        · intro _
          change WreathObj.mk 0 (fun i => F.functor.obj (Fin.elim0 i)) = WreathObj.mk 0 Fin.elim0
          congr 1
          funext i
          exact Fin.elim0 i)
  map_id X := by
    apply Under.UnderMorphism.ext
    dsimp [Under.homMk]
    congr 1
  map_comp F G := by
    apply Under.UnderMorphism.ext
    dsimp [Under.homMk]
    congr 1

/-- The coSegal pushout square `[m+1] ⊔_{[0]} [n+1] = [m+n+2]` in `SimplexCategory`. -/
def segalSquare (m n : ℕ) : Square SimplexCategory where
  tl := SimplexCategory.mk 0
  tr := SimplexCategory.mk (m + 1)
  bl := SimplexCategory.mk (n + 1)
  br := SimplexCategory.mk ((m + 1) + (n + 1))
  top := SimplexCategory.Hom.mk ⟨fun _ => Fin.last (m + 1), fun _ _ _ => le_rfl⟩
  left := SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  right := SimplexCategory.Hom.mk ⟨fun x => ⟨x.val, by dsimp; omega⟩, fun _ _ h => h⟩
  bottom := SimplexCategory.Hom.mk ⟨fun y => ⟨(m + 1) + y.val, by dsimp; omega⟩,
    fun _ _ h => Nat.add_le_add_left h _⟩

/-- A cocategory object in a pointed realized pushout sketch `D` whose co-object part at `[0]`
is fixed at the distinguished point `D.pt`. -/
structure CoCatObj (D : CatPoPointed) where
  functor : SimplexCategory ⥤ D.right.obj
  obj_zero : functor.obj (SimplexCategory.mk 0) = D.pt
  segal : ∀ m n : ℕ, (segalSquare m n).map functor ∈ D.right.J

/-- A morphism of cocategory objects in `D` whose component at `[0]` is the identity on `D.pt`. -/
structure CoCatHom {D : CatPoPointed} (X Y : CoCatObj D) where
  natTrans : X.functor ⟶ Y.functor
  app_zero : natTrans.app (SimplexCategory.mk 0) = eqToHom (X.obj_zero.trans Y.obj_zero.symm)

instance (D : CatPoPointed) : SmallCategory (CoCatObj D) where
  Hom := CoCatHom
  id X := ⟨𝟙 X.functor, by simp⟩
  comp f g := ⟨f.natTrans ≫ g.natTrans, by
    simp [f.app_zero, g.app_zero]⟩
  id_comp f := by cases f; congr 1; exact Category.id_comp _
  comp_id f := by cases f; congr 1; exact Category.comp_id _
  assoc f g h := by congr 1; exact Category.assoc _ _ _

/-- Evaluation of a square of cocategory objects at a simplex `k : SimplexCategory`. -/
def CoCatObj.evalSquare {D : CatPoPointed} (k : SimplexCategory)
    (s : Square (CoCatObj D)) : Square D.right.obj where
  tl := s.tl.functor.obj k
  tr := s.tr.functor.obj k
  bl := s.bl.functor.obj k
  br := s.br.functor.obj k
  top := s.top.natTrans.app k
  left := s.left.natTrans.app k
  right := s.right.natTrans.app k
  bottom := s.bottom.natTrans.app k

/-- The realized pushout sketch `coCat_*(D)` of cocategory objects in `D` pointed at `D.pt`,
with levelwise designated pushout squares. -/
noncomputable def coCatStarSketch (D : CatPoPointed) : CatPo where
  obj := CoCatObj D
  instCategory := inferInstance
  J := {s | ∀ k : SimplexCategory, CoCatObj.evalSquare k s ∈ D.right.J}
  all_isPushout := by
    have coCatExt : ∀ {X Y : CoCatObj D} {f g : CoCatHom X Y},
        (∀ k, f.natTrans.app k = g.natTrans.app k) → f = g := by
      intro X Y f g h
      cases f; cases g; congr 1; ext k; exact h k
    intro s hs
    have hpo : ∀ k : SimplexCategory,
        IsPushout (s.top.natTrans.app k) (s.left.natTrans.app k)
          (s.right.natTrans.app k) (s.bottom.natTrans.app k) :=
      fun k => D.right.all_isPushout _ (hs k)
    have hcomm : s.top ≫ s.right = s.left ≫ s.bottom :=
      coCatExt fun k => (hpo k).w
    let descOf : ∀ (c : Limits.PushoutCocone s.top s.left), s.br ⟶ c.pt := fun c =>
      { natTrans :=
          { app := fun k => (hpo k).desc (c.inl.natTrans.app k) (c.inr.natTrans.app k)
              (show s.top.natTrans.app k ≫ c.inl.natTrans.app k =
                s.left.natTrans.app k ≫ c.inr.natTrans.app k from
                congrArg (fun f => f.natTrans.app k) c.condition)
            naturality := fun k₁ k₂ u => by
              apply (hpo k₁).hom_ext
              · rw [← Category.assoc, ← s.right.natTrans.naturality u, Category.assoc,
                  IsPushout.inl_desc, ← Category.assoc, IsPushout.inl_desc,
                  c.inl.natTrans.naturality u]
              · rw [← Category.assoc, ← s.bottom.natTrans.naturality u, Category.assoc,
                  IsPushout.inr_desc, ← Category.assoc, IsPushout.inr_desc,
                  c.inr.natTrans.naturality u] }
        app_zero := by
          apply (hpo (SimplexCategory.mk 0)).hom_ext
          · rw [IsPushout.inl_desc, c.inl.app_zero, s.right.app_zero, eqToHom_trans]
          · rw [IsPushout.inr_desc, c.inr.app_zero, s.bottom.app_zero, eqToHom_trans] }
    refine IsPushout.of_isColimit (c := Limits.PushoutCocone.mk s.right s.bottom hcomm) ?_
    refine Limits.PushoutCocone.IsColimit.mk hcomm descOf
      (fun c => coCatExt fun k => (hpo k).inl_desc _ _ _)
      (fun c => coCatExt fun k => (hpo k).inr_desc _ _ _)
      (fun c f hfl hfr => coCatExt fun k => by
        apply (hpo k).hom_ext
        · rw [IsPushout.inl_desc]
          exact congrArg (fun g => g.natTrans.app k) hfl
        · rw [IsPushout.inr_desc]
          exact congrArg (fun g => g.natTrans.app k) hfr)
  id_mem := fun X k => D.right.id_mem (X.functor.obj k)

/-- Action of `coCat_*(-)` on morphisms of pointed realized pushout sketches. -/
noncomputable def coCatStarMap {D E : CatPoPointed} (F : D ⟶ E) :
    coCatStarSketch D ⟶ coCatStarSketch E where
  functor :=
    { obj := fun X =>
        { functor := X.functor ⋙ F.right.functor
          obj_zero := (congrArg F.right.functor.obj X.obj_zero).trans
            (congrArg (fun g => g.functor.obj ⟨PUnit.unit⟩) F.w)
          segal := fun m n => F.right.map_mem _ (X.segal m n) }
      map := fun α =>
        { natTrans := Functor.whiskerRight α.natTrans F.right.functor
          app_zero := by
            dsimp only [Functor.whiskerRight_app]
            rw [α.app_zero, eqToHom_map] }
      map_id := fun X => by
        have coCatExt : ∀ {A B : CoCatObj E} {f g : CoCatHom A B},
            (∀ k, f.natTrans.app k = g.natTrans.app k) → f = g := by
          intro A B f g h
          cases f; cases g; congr 1; ext k; exact h k
        exact coCatExt fun k => F.right.functor.map_id _
      map_comp := fun α β => by
        have coCatExt : ∀ {A B : CoCatObj E} {f g : CoCatHom A B},
            (∀ k, f.natTrans.app k = g.natTrans.app k) → f = g := by
          intro A B f g h
          cases f; cases g; congr 1; ext k; exact h k
        exact coCatExt fun k => F.right.functor.map_comp _ _ }
  map_mem := fun s hs k => F.right.map_mem _ (hs k)

/-- The functor `coCat_*(-) : Cat_*^{po} ⥤ Cat^{po}` sending a pointed realized pushout sketch
to its realized pushout sketch of cocategory objects pointed at the distinguished object. -/
noncomputable def coCatStar : CatPoPointed ⥤ CatPo where
  obj D := coCatStarSketch D
  map F := coCatStarMap F
  map_id D := by
    have hEq : ∀ {A B : CatPo} {f g : CatPo.Hom A B}, f.functor = g.functor → f = g := by
      intro _ _ f g h; cases f; cases g; dsimp at h; subst h; rfl
    apply hEq
    refine CategoryTheory.Functor.ext (h_obj := fun _ => rfl) fun A B α => ?_
    change (coCatStarMap (𝟙 D)).functor.map α = 𝟙 _ ≫ α ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    have coCatExt : ∀ {P Q : CoCatObj D} {f g : CoCatHom P Q},
        (∀ k, f.natTrans.app k = g.natTrans.app k) → f = g := by
      intro P Q f g h
      cases f; cases g; congr 1; ext k; exact h k
    exact coCatExt fun _ => rfl
  map_comp {X Y Z} F G := by
    have hEq : ∀ {A B : CatPo} {f g : CatPo.Hom A B}, f.functor = g.functor → f = g := by
      intro _ _ f g h; cases f; cases g; dsimp at h; subst h; rfl
    apply hEq
    refine CategoryTheory.Functor.ext (h_obj := fun _ => rfl) fun A B α => ?_
    change (coCatStarMap (F ≫ G)).functor.map α =
      𝟙 _ ≫ (coCatStarMap F ≫ coCatStarMap G).functor.map α ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    have coCatExt : ∀ {P Q : CoCatObj Z} {f g : CoCatHom P Q},
        (∀ k, f.natTrans.app k = g.natTrans.app k) → f = g := by
      intro P Q f g h
      cases f; cases g; congr 1; ext k; exact h k
    exact coCatExt fun _ => rfl

/-- MathOverflow 513769: Is Berger's wreath construction `Δ ≀ (-) : Cat^{po} ⥤ Cat_*^{po}`
left adjoint to taking cocategory objects `coCat_*(-) : Cat_*^{po} ⥤ Cat^{po}`? -/
theorem main : Nonempty (deltaWreath ⊣ coCatStar) := by
  sorry

end OMA.S_mo_513769
