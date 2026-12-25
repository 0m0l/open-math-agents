import OMAStatements.S_mo_468629

open OMA.S_mo_468629

namespace OMA.P_mo_468629

-- General helpers

theorem map_trans (C : SmallCat) (F : DirDiag C) {i j k : F.I.Idx} (hij : F.I.le i j)
    (hjk : F.I.le j k) (hik : F.I.le i k) :
    F.map hik = C.comp (F.map hjk) (F.map hij) := F.map_comp hij hjk

theorem push (C : SmallCat) (F : DirDiag C) {W : C.Obj} {i j k : F.I.Idx} (hij : F.I.le i j)
    (hjk : F.I.le j k) (hik : F.I.le i k) (x : C.Hom W (F.obj i)) :
    C.comp (F.map hik) x = C.comp (F.map hjk) (C.comp (F.map hij) x) := by
  rw [map_trans C F hij hjk hik, C.comp_assoc]

theorem cocone_push (C : SmallCat) (F : DirDiag C) (c : Cocone C F) {W : C.Obj}
    {i j : F.I.Idx} (h : F.I.le i j) (x : C.Hom W (F.obj i)) :
    C.comp (c.ι j) (C.comp (F.map h) x) = C.comp (c.ι i) x := by
  rw [C.comp_assoc, c.comm]

-- Part 1

theorem toRight_inj {C D : SmallCat} (adj : Adjunction C D) {X : C.Obj} {Y : D.Obj}
    {f g : D.Hom (adj.L.obj X) Y} (h : adj.toRight f = adj.toRight g) : f = g := by
  have := congrArg adj.toLeft h
  rwa [adj.left_inv, adj.left_inv] at this

theorem toLeft_nat {C D : SmallCat} (adj : Adjunction C D) {X : C.Obj} {Y Z : D.Obj}
    (g : C.Hom X (adj.R.obj Y)) (k : D.Hom Y Z) :
    adj.toLeft (C.comp (adj.R.map k) g) = D.comp k (adj.toLeft g) := by
  apply toRight_inj adj
  rw [adj.right_inv, adj.nat_right, adj.right_inv]

theorem part1 (C D : SmallCat) (adj : Adjunction C D) (hR : PreservesFilteredColimits adj.R)
    (X : C.Obj) (hX : IsCompact C X) : IsCompact D (adj.L.obj X) := by
  intro F c hc
  have hXc := hX (mapDirDiag adj.R F) (mapCocone adj.R F c) (hR F c hc)
  refine ⟨fun f => ?_, fun i j g1 g2 h => ?_⟩
  · obtain ⟨i, g, hg⟩ := hXc.1 (adj.toRight f)
    have hg' : C.comp (adj.R.map (c.ι i)) g = adj.toRight f := hg
    exact ⟨i, adj.toLeft g,
      (toLeft_nat adj g (c.ι i)).symm.trans ((congrArg adj.toLeft hg').trans (adj.left_inv f))⟩
  · have h' : C.comp ((mapCocone adj.R F c).ι i) (adj.toRight g1) =
        C.comp ((mapCocone adj.R F c).ι j) (adj.toRight g2) := by
      show C.comp (adj.R.map (c.ι i)) (adj.toRight g1) = C.comp (adj.R.map (c.ι j)) (adj.toRight g2)
      rw [← adj.nat_right, ← adj.nat_right, h]
    obtain ⟨k, hi, hj, e⟩ := hXc.2 i j _ _ h'
    refine ⟨k, hi, hj, toRight_inj adj ?_⟩
    have e' : C.comp (adj.R.map (F.map hi)) (adj.toRight g1) =
        C.comp (adj.R.map (F.map hj)) (adj.toRight g2) := e
    rw [adj.nat_right, adj.nat_right, e']

-- Part 2

theorem initial_compact (C : SmallCat) (I : C.Obj) (hI : IsInitial C I) : IsCompact C I := by
  intro F c _
  refine ⟨fun f => ?_, fun i j g1 g2 _ => ?_⟩
  · obtain ⟨g, -⟩ := hI (F.obj F.I.base)
    obtain ⟨u, hu⟩ := hI c.apex
    exact ⟨F.I.base, g, by rw [hu f, hu (C.comp (c.ι F.I.base) g)]⟩
  · obtain ⟨k, hi, hj⟩ := F.I.directed i j
    obtain ⟨u, hu⟩ := hI (F.obj k)
    exact ⟨k, hi, hj, by rw [hu (C.comp (F.map hi) g1), hu (C.comp (F.map hj) g2)]⟩

theorem coprod_compact (C : SmallCat) (A B S : C.Obj) (hA : IsCompact C A) (hB : IsCompact C B)
    (hS : IsBinaryCoproduct C A B S) : IsCompact C S := by
  obtain ⟨inl, inr, hS⟩ := hS
  intro F c hc
  refine ⟨fun f => ?_, fun i j g1 g2 h => ?_⟩
  · obtain ⟨i, ga, hga⟩ := (hA F c hc).1 (C.comp f inl)
    obtain ⟨j, gb, hgb⟩ := (hB F c hc).1 (C.comp f inr)
    obtain ⟨k, hik, hjk⟩ := F.I.directed i j
    obtain ⟨g, ⟨g1, g2⟩, -⟩ := hS (F.obj k) (C.comp (F.map hik) ga) (C.comp (F.map hjk) gb)
    obtain ⟨u, -, hu⟩ := hS c.apex (C.comp f inl) (C.comp f inr)
    refine ⟨k, g, ?_⟩
    rw [hu f rfl rfl, hu (C.comp (c.ι k) g)]
    · rw [← C.comp_assoc, g1, cocone_push, hga]
    · rw [← C.comp_assoc, g2, cocone_push, hgb]
  · have e1 : C.comp (c.ι i) (C.comp g1 inl) = C.comp (c.ι j) (C.comp g2 inl) := by
      rw [C.comp_assoc, h, ← C.comp_assoc]
    have e2 : C.comp (c.ι i) (C.comp g1 inr) = C.comp (c.ι j) (C.comp g2 inr) := by
      rw [C.comp_assoc, h, ← C.comp_assoc]
    obtain ⟨k1, hi1, hj1, f1⟩ := (hA F c hc).2 i j _ _ e1
    obtain ⟨k2, hi2, hj2, f2⟩ := (hB F c hc).2 i j _ _ e2
    obtain ⟨k, hk1, hk2⟩ := F.I.directed k1 k2
    have hi : F.I.le i k := F.I.le_trans hi1 hk1
    have hj : F.I.le j k := F.I.le_trans hj1 hk1
    obtain ⟨u, -, hu⟩ := hS (F.obj k) (C.comp (C.comp (F.map hi) g1) inl)
      (C.comp (C.comp (F.map hi) g1) inr)
    refine ⟨k, hi, hj, ?_⟩
    rw [hu (C.comp (F.map hi) g1) rfl rfl, hu (C.comp (F.map hj) g2)]
    · rw [← C.comp_assoc, ← C.comp_assoc, push C F hj1 hk1 hj, push C F hi1 hk1 hi, f1]
    · rw [← C.comp_assoc, ← C.comp_assoc, push C F hj2 hk2 hj, push C F hi2 hk2 hi, f2]

theorem coeq_compact (C : SmallCat) (A B Q : C.Obj) (u v : C.Hom A B) (hA : IsCompact C A)
    (hB : IsCompact C B) (hQ : IsCoequalizer C A B Q u v) : IsCompact C Q := by
  obtain ⟨π, hπ, hQ⟩ := hQ
  intro F c hc
  refine ⟨fun f => ?_, fun i j g1 g2 h => ?_⟩
  · obtain ⟨i, gB, hgB⟩ := (hB F c hc).1 (C.comp f π)
    have e : C.comp (c.ι i) (C.comp gB u) = C.comp (c.ι i) (C.comp gB v) := by
      rw [C.comp_assoc, hgB, C.comp_assoc, hgB, ← C.comp_assoc, hπ, C.comp_assoc]
    obtain ⟨k, hi, hi', e'⟩ := (hA F c hc).2 i i _ _ e
    have e'' : C.comp (C.comp (F.map hi) gB) u = C.comp (C.comp (F.map hi) gB) v := by
      rw [← C.comp_assoc, ← C.comp_assoc]; exact e'
    obtain ⟨g, hg, -⟩ := hQ (F.obj k) (C.comp (F.map hi) gB) e''
    have hfπ : C.comp (C.comp f π) u = C.comp (C.comp f π) v := by
      rw [← C.comp_assoc, ← C.comp_assoc, hπ]
    obtain ⟨w, -, hw⟩ := hQ c.apex (C.comp f π) hfπ
    refine ⟨k, g, ?_⟩
    rw [hw f rfl, hw (C.comp (c.ι k) g)]
    rw [← C.comp_assoc, hg, cocone_push, hgB]
  · have e1 : C.comp (c.ι i) (C.comp g1 π) = C.comp (c.ι j) (C.comp g2 π) := by
      rw [C.comp_assoc, h, ← C.comp_assoc]
    obtain ⟨k, hi, hj, f1⟩ := (hB F c hc).2 i j _ _ e1
    have hcq : C.comp (C.comp (C.comp (F.map hi) g1) π) u =
        C.comp (C.comp (C.comp (F.map hi) g1) π) v := by
      simp only [← C.comp_assoc, hπ]
    obtain ⟨w, -, hw⟩ := hQ (F.obj k) _ hcq
    refine ⟨k, hi, hj, ?_⟩
    rw [hw (C.comp (F.map hi) g1) rfl, hw (C.comp (F.map hj) g2)]
    rw [← C.comp_assoc, ← C.comp_assoc, f1]

theorem pushout_compact (C : SmallCat) (A B K P : C.Obj) (f : C.Hom K A) (g : C.Hom K B)
    (hA : IsCompact C A) (hB : IsCompact C B) (hK : IsCompact C K)
    (hP : IsPushout C A B K P f g) : IsCompact C P := by
  obtain ⟨iA, iB, hcomm, hP⟩ := hP
  intro F c hc
  refine ⟨fun fP => ?_, fun i j g1 g2 h => ?_⟩
  · obtain ⟨i, gA, hgA⟩ := (hA F c hc).1 (C.comp fP iA)
    obtain ⟨j, gB, hgB⟩ := (hB F c hc).1 (C.comp fP iB)
    obtain ⟨k1, hik, hjk⟩ := F.I.directed i j
    have e : C.comp (c.ι k1) (C.comp (C.comp (F.map hik) gA) f) =
        C.comp (c.ι k1) (C.comp (C.comp (F.map hjk) gB) g) := by
      rw [C.comp_assoc, cocone_push, hgA, C.comp_assoc, cocone_push, hgB, ← C.comp_assoc,
        hcomm, C.comp_assoc]
    obtain ⟨k, h1, h1', e'⟩ := (hK F c hc).2 k1 k1 _ _ e
    have e'' : C.comp (C.comp (F.map h1) (C.comp (F.map hik) gA)) f =
        C.comp (C.comp (F.map h1) (C.comp (F.map hjk) gB)) g := by
      simp only [← C.comp_assoc] at e' ⊢; exact e'
    obtain ⟨w, ⟨w1, w2⟩, -⟩ := hP (F.obj k) _ _ e''
    have hfP : C.comp (C.comp fP iA) f = C.comp (C.comp fP iB) g := by
      rw [← C.comp_assoc, ← C.comp_assoc, hcomm]
    obtain ⟨u, -, hu⟩ := hP c.apex _ _ hfP
    refine ⟨k, w, ?_⟩
    rw [hu fP rfl rfl, hu (C.comp (c.ι k) w)]
    · rw [← C.comp_assoc, w1, cocone_push, cocone_push, hgA]
    · rw [← C.comp_assoc, w2, cocone_push, cocone_push, hgB]
  · have e1 : C.comp (c.ι i) (C.comp g1 iA) = C.comp (c.ι j) (C.comp g2 iA) := by
      rw [C.comp_assoc, h, ← C.comp_assoc]
    have e2 : C.comp (c.ι i) (C.comp g1 iB) = C.comp (c.ι j) (C.comp g2 iB) := by
      rw [C.comp_assoc, h, ← C.comp_assoc]
    obtain ⟨k1, hi1, hj1, f1⟩ := (hA F c hc).2 i j _ _ e1
    obtain ⟨k2, hi2, hj2, f2⟩ := (hB F c hc).2 i j _ _ e2
    obtain ⟨k, hk1, hk2⟩ := F.I.directed k1 k2
    have hi : F.I.le i k := F.I.le_trans hi1 hk1
    have hj : F.I.le j k := F.I.le_trans hj1 hk1
    have hcq : C.comp (C.comp (C.comp (F.map hi) g1) iA) f =
        C.comp (C.comp (C.comp (F.map hi) g1) iB) g := by
      simp only [← C.comp_assoc, hcomm]
    obtain ⟨u, -, hu⟩ := hP (F.obj k) _ _ hcq
    refine ⟨k, hi, hj, ?_⟩
    rw [hu (C.comp (F.map hi) g1) rfl rfl, hu (C.comp (F.map hj) g2)]
    · rw [← C.comp_assoc, ← C.comp_assoc, push C F hj1 hk1 hj, push C F hi1 hk1 hi, f1]
    · rw [← C.comp_assoc, ← C.comp_assoc, push C F hj2 hk2 hj, push C F hi2 hk2 hi, f2]

theorem retract_compact (C : SmallCat) (X Y : C.Obj) (hY : IsCompact C Y)
    (hXY : IsRetract C X Y) : IsCompact C X := by
  obtain ⟨s, r, hrs⟩ := hXY
  intro F c hc
  refine ⟨fun f => ?_, fun i j g1 g2 h => ?_⟩
  · obtain ⟨i, g, hg⟩ := (hY F c hc).1 (C.comp f r)
    refine ⟨i, C.comp g s, ?_⟩
    rw [C.comp_assoc, hg, ← C.comp_assoc, hrs, C.comp_id]
  · have e : C.comp (c.ι i) (C.comp g1 r) = C.comp (c.ι j) (C.comp g2 r) := by
      rw [C.comp_assoc, h, ← C.comp_assoc]
    obtain ⟨k, hi, hj, e'⟩ := (hY F c hc).2 i j _ _ e
    refine ⟨k, hi, hj, ?_⟩
    have : C.comp (C.comp (F.map hi) (C.comp g1 r)) s =
        C.comp (C.comp (F.map hj) (C.comp g2 r)) s := by rw [e']
    simpa only [← C.comp_assoc, hrs, C.comp_id] using this

-- Part 3

theorem closure_compact {C D : SmallCat} (adj : Adjunction C D) (S : C.Obj → Prop)
    (hR : PreservesFilteredColimits adj.R) (hS : ∀ G : C.Obj, S G → IsCompact C G)
    (X : D.Obj) (hX : FinColimClosure D (ImagePred adj.L S) X) : IsCompact D X := by
  induction hX with
  | of_gen h =>
    obtain ⟨G, hG, rfl⟩ := h
    exact part1 C D adj hR G (hS G hG)
  | initial h => exact initial_compact D _ h
  | coprod _ _ h ihA ihB => exact coprod_compact D _ _ _ ihA ihB h
  | coeq _ _ h ihA ihB => exact coeq_compact D _ _ _ _ _ ihA ihB h
  | pushout _ _ _ h ihA ihB ihK => exact pushout_compact D _ _ _ _ _ _ ihA ihB ihK h

theorem part3 (C D : SmallCat) (adj : Adjunction C D) (S : C.Obj → Prop)
    (hR : PreservesFilteredColimits adj.R) (hS : ∀ G : C.Obj, S G → IsCompact C G)
    (hgen : GeneratedByFilteredColimits D (FinColimClosure D (ImagePred adj.L S)))
    (X : D.Obj) :
    IsCompact D X ↔ IsRetractOfClass D (FinColimClosure D (ImagePred adj.L S)) X := by
  constructor
  · intro hX
    obtain ⟨F, c, hP, hX', hc⟩ := hgen X
    subst hX'
    obtain ⟨i, g, hg⟩ := (hX F c hc).1 (D.id c.apex)
    exact ⟨F.obj i, hP i, g, c.ι i, hg⟩
  · rintro ⟨Y, hY, hXY⟩
    exact retract_compact D X Y (closure_compact adj S hR hS Y hY) hXY

-- Part 4: setCat side

theorem monhom_ext {M N : MonoidData} {f g : MonHom M N} (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

section SetSide

variable (G : DirDiag setCat)

def propCo : Cocone setCat G where
  apex := Prop
  ι := fun _ _ => True
  comm := fun _ => rfl

theorem set_surj (c : Cocone setCat G) (hc : IsColimit setCat G c) (x : c.apex) :
    ∃ i a, c.ι i a = x := by
  obtain ⟨m, -, hm⟩ := hc (propCo G)
  have e1 := hm (fun y => ∃ i a, c.ι i a = y)
    (fun i => funext fun a => propext ⟨fun _ => trivial, fun _ => ⟨i, a, rfl⟩⟩)
  have e2 := hm (fun _ => True) (fun _ => rfl)
  exact of_eq_true (congrFun (e1.trans e2.symm) x)

def SRel (p q : Σ i, G.obj i) : Prop :=
  ∃ k, ∃ (hi : G.I.le p.1 k) (hj : G.I.le q.1 k), G.map hi p.2 = G.map hj q.2

theorem smap_comp {i j k : G.I.Idx} (hij : G.I.le i j) (hjk : G.I.le j k) (x : G.obj i) :
    G.map hjk (G.map hij x) = G.map (G.I.le_trans hij hjk) x :=
  (congrFun (G.map_comp hij hjk) x).symm

theorem smap_id {i : G.I.Idx} (h : G.I.le i i) (x : G.obj i) : G.map h x = x :=
  congrFun (G.map_id i) x

theorem SRel_equiv : Equivalence (SRel G) where
  refl p := ⟨p.1, G.I.le_refl _, G.I.le_refl _, rfl⟩
  symm := fun ⟨k, hi, hj, e⟩ => ⟨k, hj, hi, e.symm⟩
  trans := by
    rintro ⟨pi, pa⟩ ⟨qi, qa⟩ ⟨ri, ra⟩ ⟨k1, (h1 : G.I.le pi k1), (h2 : G.I.le qi k1),
      (e1 : G.map h1 pa = G.map h2 qa)⟩ ⟨k2, (h3 : G.I.le qi k2), (h4 : G.I.le ri k2),
      (e2 : G.map h3 qa = G.map h4 ra)⟩
    obtain ⟨k, hk1, hk2⟩ := G.I.directed k1 k2
    refine ⟨k, G.I.le_trans h1 hk1, G.I.le_trans h4 hk2, ?_⟩
    show G.map (G.I.le_trans h1 hk1) pa = G.map (G.I.le_trans h4 hk2) ra
    rw [← smap_comp G h1 hk1, e1, smap_comp G h2 hk1, ← smap_comp G h4 hk2, ← e2,
      smap_comp G h3 hk2]

def SS : Setoid (Σ i, G.obj i) := ⟨SRel G, SRel_equiv G⟩

abbrev SQ : Type := Quotient (SS G)

def sqCo : Cocone setCat G where
  apex := SQ G
  ι := fun i a => Quotient.mk (SS G) ⟨i, a⟩
  comm := fun {_ j} h => funext fun a =>
    Quotient.sound (show SRel G ⟨j, G.map h a⟩ ⟨_, a⟩ from
      ⟨j, G.I.le_refl j, h, smap_id G _ _⟩)

theorem set_eq (c : Cocone setCat G) (hc : IsColimit setCat G c) {i j : G.I.Idx}
    (a : G.obj i) (b : G.obj j) (h : c.ι i a = c.ι j b) : SRel G ⟨i, a⟩ ⟨j, b⟩ := by
  obtain ⟨m, hm, -⟩ := hc (sqCo G)
  have hmi : ∀ i (a : G.obj i), m (c.ι i a) = Quotient.mk (SS G) ⟨i, a⟩ :=
    fun i a => congrFun (hm i) a
  have : Quotient.mk (SS G) ⟨i, a⟩ = Quotient.mk (SS G) ⟨j, b⟩ := by
    rw [← hmi i a, ← hmi j b, h]
  exact Quotient.exact this

end SetSide

theorem punit_compact : IsCompact setCat PUnit := by
  intro F c hc
  refine ⟨fun f => ?_, fun i j g1 g2 h => ?_⟩
  · obtain ⟨i, a, ha⟩ := set_surj F c hc (f PUnit.unit)
    exact ⟨i, fun _ => a, funext fun u => by cases u; exact ha⟩
  · obtain ⟨k, hi, hj, e⟩ := set_eq F c hc (g1 PUnit.unit) (g2 PUnit.unit) (congrFun h PUnit.unit)
    exact ⟨k, hi, hj, funext fun u => by cases u; exact e⟩

def NatI : DirectedPoset where
  Idx := Nat
  le := fun a b => a ≤ b
  le_refl := Nat.le_refl
  le_trans := Nat.le_trans
  base := 0
  directed := fun i j => ⟨i + j, Nat.le_add_right i j, Nat.le_add_left j i⟩

def NatDiag : DirDiag setCat where
  I := NatI
  obj := fun n => Fin n
  map := fun {_ j} h => fun x => (Fin.mk (Fin.val x) (Nat.lt_of_lt_of_le (Fin.isLt x) h) : Fin j)
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def NatCo : Cocone setCat NatDiag where
  apex := Nat
  ι := fun i (x : Fin i) => Fin.val x
  comm := fun _ => rfl

theorem natColim : IsColimit setCat NatDiag NatCo := by
  intro d
  refine ⟨fun (x : Nat) => d.ι (x + 1) (Fin.mk x (Nat.lt_succ_self x)), fun i => ?_,
    fun m' hm' => ?_⟩
  · funext a
    exact (congrFun (d.comm (i := Nat.succ (Fin.val (a : Fin i))) (j := i)
      (Nat.succ_le_of_lt (Fin.isLt (a : Fin i))))
      (Fin.mk (Fin.val (a : Fin i)) (Nat.lt_succ_self _))).symm
  · funext x
    exact congrFun (hm' (Nat.succ x)) (Fin.mk x (Nat.lt_succ_self x))

theorem nat_not_compact : ¬ IsCompact setCat Nat := by
  intro h
  obtain ⟨i, g, hg⟩ := (h NatDiag NatCo natColim).1 (fun x : Nat => x)
  have h1 : Fin.val (g i : Fin i) = i := congrFun hg i
  have h2 := Fin.isLt (g i : Fin i)
  rw [h1] at h2
  exact Nat.lt_irrefl _ h2

-- Part 4: monCat side

section MonSide

variable (F : DirDiag monCat)

abbrev Ob (i : F.I.Idx) : MonoidData := F.obj i
abbrev Mp {i j : F.I.Idx} (h : F.I.le i j) : MonHom (Ob F i) (Ob F j) := F.map h

theorem mmap_comp {i j k : F.I.Idx} (hij : F.I.le i j) (hjk : F.I.le j k)
    (x : (Ob F i).Carrier) :
    (Mp F hjk).toFun ((Mp F hij).toFun x) = (Mp F (F.I.le_trans hij hjk)).toFun x :=
  (congrFun (congrArg MonHom.toFun (F.map_comp hij hjk)) x).symm

theorem mmap_id {i : F.I.Idx} (h : F.I.le i i) (x : (Ob F i).Carrier) :
    (Mp F h).toFun x = x :=
  congrFun (congrArg MonHom.toFun (F.map_id i)) x

theorem mmap_one {i j : F.I.Idx} (h : F.I.le i j) :
    (Mp F h).toFun (Ob F i).one = (Ob F j).one := (Mp F h).map_one

theorem mmap_mul {i j : F.I.Idx} (h : F.I.le i j) (a b : (Ob F i).Carrier) :
    (Mp F h).toFun ((Ob F i).mul a b) = (Ob F j).mul ((Mp F h).toFun a) ((Mp F h).toFun b) :=
  (Mp F h).map_mul a b

def MRel (p q : Σ i, (Ob F i).Carrier) : Prop :=
  ∃ k, ∃ (hi : F.I.le p.1 k) (hj : F.I.le q.1 k), (Mp F hi).toFun p.2 = (Mp F hj).toFun q.2

theorem MRel_equiv : Equivalence (MRel F) where
  refl p := ⟨p.1, F.I.le_refl _, F.I.le_refl _, rfl⟩
  symm := fun ⟨k, hi, hj, e⟩ => ⟨k, hj, hi, e.symm⟩
  trans := by
    rintro ⟨pi, pa⟩ ⟨qi, qa⟩ ⟨ri, ra⟩ ⟨k1, (h1 : F.I.le pi k1), (h2 : F.I.le qi k1),
      (e1 : (Mp F h1).toFun pa = (Mp F h2).toFun qa)⟩ ⟨k2, (h3 : F.I.le qi k2),
      (h4 : F.I.le ri k2), (e2 : (Mp F h3).toFun qa = (Mp F h4).toFun ra)⟩
    obtain ⟨k, hk1, hk2⟩ := F.I.directed k1 k2
    refine ⟨k, F.I.le_trans h1 hk1, F.I.le_trans h4 hk2, ?_⟩
    show (Mp F (F.I.le_trans h1 hk1)).toFun pa = (Mp F (F.I.le_trans h4 hk2)).toFun ra
    rw [← mmap_comp F h1 hk1, e1, mmap_comp F h2 hk1, ← mmap_comp F h4 hk2, ← e2,
      mmap_comp F h3 hk2]

def MS : Setoid (Σ i, (Ob F i).Carrier) := ⟨MRel F, MRel_equiv F⟩

abbrev MQ : Type := Quotient (MS F)

def mk (i : F.I.Idx) (a : (Ob F i).Carrier) : MQ F := Quotient.mk (MS F) ⟨i, a⟩

theorem mk_push {i k : F.I.Idx} (h : F.I.le i k) (a : (Ob F i).Carrier) :
    mk F i a = mk F k ((Mp F h).toFun a) :=
  Quotient.sound (show MRel F ⟨i, a⟩ ⟨k, (Mp F h).toFun a⟩ from
    ⟨k, h, F.I.le_refl k, (mmap_id F _ _).symm⟩)

theorem mk_eq {i j : F.I.Idx} {a : (Ob F i).Carrier} {b : (Ob F j).Carrier}
    (h : mk F i a = mk F j b) : MRel F ⟨i, a⟩ ⟨j, b⟩ := Quotient.exact h

noncomputable def mulRaw (p q : Σ i, (Ob F i).Carrier) : MQ F :=
  mk F (Classical.choose (F.I.directed p.1 q.1))
    ((Ob F _).mul ((Mp F (Classical.choose_spec (F.I.directed p.1 q.1)).1).toFun p.2)
      ((Mp F (Classical.choose_spec (F.I.directed p.1 q.1)).2).toFun q.2))

theorem mulRaw_at {i j : F.I.Idx} (a : (Ob F i).Carrier) (b : (Ob F j).Carrier) (N : F.I.Idx)
    (hi : F.I.le i N) (hj : F.I.le j N) :
    mulRaw F ⟨i, a⟩ ⟨j, b⟩ = mk F N ((Ob F N).mul ((Mp F hi).toFun a) ((Mp F hj).toFun b)) := by
  obtain ⟨hk1, hk2⟩ := Classical.choose_spec (F.I.directed i j)
  obtain ⟨M, hkM, hNM⟩ := F.I.directed (Classical.choose (F.I.directed i j)) N
  show mk F _ ((Ob F _).mul ((Mp F hk1).toFun a) ((Mp F hk2).toFun b)) = _
  rw [mk_push F hkM, mk_push F hNM, mmap_mul, mmap_mul, mmap_comp, mmap_comp, mmap_comp,
    mmap_comp]

theorem mulRaw_wd (p₁ q₁ p₂ q₂ : Σ i, (Ob F i).Carrier) (hp : MRel F p₁ p₂)
    (hq : MRel F q₁ q₂) : mulRaw F p₁ q₁ = mulRaw F p₂ q₂ := by
  obtain ⟨i, a⟩ := p₁
  obtain ⟨j, b⟩ := q₁
  obtain ⟨i', a'⟩ := p₂
  obtain ⟨j', b'⟩ := q₂
  obtain ⟨k1, (h1 : F.I.le i k1), (h2 : F.I.le i' k1),
    (e1 : (Mp F h1).toFun a = (Mp F h2).toFun a')⟩ := hp
  obtain ⟨k2, (h3 : F.I.le j k2), (h4 : F.I.le j' k2),
    (e2 : (Mp F h3).toFun b = (Mp F h4).toFun b')⟩ := hq
  obtain ⟨N, hN1, hN2⟩ := F.I.directed k1 k2
  rw [mulRaw_at F a b N (F.I.le_trans h1 hN1) (F.I.le_trans h3 hN2),
    mulRaw_at F a' b' N (F.I.le_trans h2 hN1) (F.I.le_trans h4 hN2),
    ← mmap_comp F h1 hN1, ← mmap_comp F h3 hN2, ← mmap_comp F h2 hN1, ← mmap_comp F h4 hN2,
    e1, e2]

noncomputable def qmul : MQ F → MQ F → MQ F :=
  Quotient.lift₂ (mulRaw F) (fun p₁ q₁ p₂ q₂ hp hq => mulRaw_wd F p₁ q₁ p₂ q₂ hp hq)

noncomputable def QMon : MonoidData where
  Carrier := MQ F
  one := mk F F.I.base (Ob F F.I.base).one
  mul := qmul F
  one_mul := by
    intro x
    refine Quotient.inductionOn x ?_
    rintro ⟨i, a⟩
    obtain ⟨N, h1, h2⟩ := F.I.directed F.I.base i
    show mulRaw F ⟨F.I.base, (Ob F F.I.base).one⟩ ⟨i, a⟩ = mk F i a
    rw [mulRaw_at F _ a N h1 h2, mk_push F h2 a, mmap_one, (Ob F N).one_mul]
  mul_one := by
    intro x
    refine Quotient.inductionOn x ?_
    rintro ⟨i, a⟩
    obtain ⟨N, h1, h2⟩ := F.I.directed i F.I.base
    show mulRaw F ⟨i, a⟩ ⟨F.I.base, (Ob F F.I.base).one⟩ = mk F i a
    rw [mulRaw_at F a _ N h1 h2, mk_push F h1 a, mmap_one, (Ob F N).mul_one]
  mul_assoc := by
    intro x y z
    refine Quotient.inductionOn₃ x y z ?_
    rintro ⟨i, a⟩ ⟨j, b⟩ ⟨l, c⟩
    obtain ⟨k, hik, hjk⟩ := F.I.directed i j
    obtain ⟨N, hkN, hlN⟩ := F.I.directed k l
    have hiN := F.I.le_trans hik hkN
    have hjN := F.I.le_trans hjk hkN
    show qmul F (mulRaw F ⟨i, a⟩ ⟨j, b⟩) (mk F l c) = qmul F (mk F i a) (mulRaw F ⟨j, b⟩ ⟨l, c⟩)
    rw [mulRaw_at F a b N hiN hjN, mulRaw_at F b c N hjN hlN]
    show mulRaw F ⟨N, _⟩ ⟨l, c⟩ = mulRaw F ⟨i, a⟩ ⟨N, _⟩
    rw [mulRaw_at F _ c N (F.I.le_refl N) hlN, mulRaw_at F a _ N hiN (F.I.le_refl N), mmap_id,
      mmap_id, (Ob F N).mul_assoc]

noncomputable def QCo : Cocone monCat F where
  apex := QMon F
  ι := fun i => @MonHom.mk (Ob F i) (QMon F) (fun a => mk F i a)
    (by
      show mk F i (Ob F i).one = mk F F.I.base (Ob F F.I.base).one
      obtain ⟨k, h1, h2⟩ := F.I.directed i F.I.base
      rw [mk_push F h1 (Ob F i).one, mk_push F h2 (Ob F F.I.base).one, mmap_one, mmap_one])
    (by
      intro a b
      show mk F i ((Ob F i).mul a b) = mulRaw F ⟨i, a⟩ ⟨i, b⟩
      rw [mulRaw_at F a b i (F.I.le_refl i) (F.I.le_refl i), mmap_id, mmap_id])
  comm := fun {i j} h => by
    apply monhom_ext
    funext a
    exact (mk_push F h a).symm

abbrev Ap (c : Cocone monCat F) : MonoidData := c.apex
abbrev Ci (c : Cocone monCat F) (i : F.I.Idx) : MonHom (Ob F i) (Ap F c) := c.ι i

theorem cocone_apply (c : Cocone monCat F) {i j : F.I.Idx} (h : F.I.le i j)
    (a : (Ob F i).Carrier) : (Ci F c j).toFun ((Mp F h).toFun a) = (Ci F c i).toFun a :=
  congrFun (congrArg MonHom.toFun (c.comm h)) a

theorem hm_apply (c : Cocone monCat F) (m : MonHom (Ap F c) (QMon F))
    (hm : ∀ i, monCat.comp m (c.ι i) = (QCo F).ι i) (i : F.I.Idx) (a : (Ob F i).Carrier) :
    m.toFun ((Ci F c i).toFun a) = mk F i a :=
  congrFun (congrArg MonHom.toFun (hm i)) a

theorem mon_eq (c : Cocone monCat F) (hc : IsColimit monCat F c) {i j : F.I.Idx}
    (a : (Ob F i).Carrier) (b : (Ob F j).Carrier)
    (h : (Ci F c i).toFun a = (Ci F c j).toFun b) : MRel F ⟨i, a⟩ ⟨j, b⟩ := by
  obtain ⟨m, hm, -⟩ := hc (QCo F)
  apply mk_eq F
  rw [← hm_apply F c m hm i a, ← hm_apply F c m hm j b, h]

noncomputable def nFun (c : Cocone monCat F) : MQ F → (Ap F c).Carrier :=
  Quotient.lift (fun p => (Ci F c p.1).toFun p.2) (by
    rintro ⟨i, a⟩ ⟨j, b⟩ ⟨k, (hi : F.I.le i k), (hj : F.I.le j k),
      (e : (Mp F hi).toFun a = (Mp F hj).toFun b)⟩
    show (Ci F c i).toFun a = (Ci F c j).toFun b
    rw [← cocone_apply F c hi a, e, cocone_apply])

noncomputable def nHom (c : Cocone monCat F) : MonHom (QMon F) (Ap F c) where
  toFun := nFun F c
  map_one := (Ci F c F.I.base).map_one
  map_mul := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    rintro ⟨i, a⟩ ⟨j, b⟩
    obtain ⟨k, hi, hj⟩ := F.I.directed i j
    show nFun F c (mulRaw F ⟨i, a⟩ ⟨j, b⟩) = (Ap F c).mul ((Ci F c i).toFun a) ((Ci F c j).toFun b)
    rw [mulRaw_at F a b k hi hj]
    show (Ci F c k).toFun ((Ob F k).mul _ _) = _
    rw [(Ci F c k).map_mul, cocone_apply, cocone_apply]

theorem mon_surj (c : Cocone monCat F) (hc : IsColimit monCat F c) (x : (Ap F c).Carrier) :
    ∃ i a, (Ci F c i).toFun a = x := by
  obtain ⟨m, hm, -⟩ := hc (QCo F)
  obtain ⟨w, -, hw⟩ := hc c
  have h1 : monCat.comp (nHom F c) m = w := hw _ (fun i => by
    apply monhom_ext
    funext a
    show nFun F c (MonHom.toFun (M := Ap F c) (N := QMon F) m ((Ci F c i).toFun a)) = _
    rw [hm_apply F c m hm i a]
    rfl)
  have h2 : monCat.id c.apex = w := hw _ (fun _ => monCat.id_comp _)
  have key : nFun F c (MonHom.toFun (M := Ap F c) (N := QMon F) m x) = x :=
    congrFun (congrArg MonHom.toFun (h1.trans h2.symm)) x
  obtain ⟨p, hp⟩ := Quotient.exists_rep (MonHom.toFun (M := Ap F c) (N := QMon F) m x : MQ F)
  refine ⟨p.1, p.2, ?_⟩
  rw [← key, ← hp]
  rfl

end MonSide

theorem forget_preserves : PreservesFilteredColimits freeMonAdj.R := by
  intro F c hc d
  have surj := mon_surj F c hc
  have ci : ∀ {i j : F.I.Idx} (h : F.I.le i j) (a : (Ob F i).Carrier),
      d.ι j ((Mp F h).toFun a) = d.ι i a := fun h a => congrFun (d.comm h) a
  have key : ∀ (i j : F.I.Idx) (a : (Ob F i).Carrier) (b : (Ob F j).Carrier),
      (Ci F c i).toFun a = (Ci F c j).toFun b → d.ι i a = d.ι j b := by
    intro i j a b h
    obtain ⟨k, (hi : F.I.le i k), (hj : F.I.le j k),
      (e : (Mp F hi).toFun a = (Mp F hj).toFun b)⟩ := mon_eq F c hc a b h
    rw [← ci hi a, ← ci hj b, e]
  refine ⟨fun x => d.ι (Classical.choose (surj x))
    (Classical.choose (Classical.choose_spec (surj x))), fun i => ?_, fun m' hm' => ?_⟩
  · funext a
    exact key _ _ _ _ (Classical.choose_spec (Classical.choose_spec (surj ((Ci F c i).toFun a))))
  · funext x
    obtain ⟨i, a, rfl⟩ := surj x
    have h1 : m' ((Ci F c i).toFun a) = d.ι i a := congrFun (hm' i) a
    rw [h1]
    exact (key _ _ _ _
      (Classical.choose_spec (Classical.choose_spec (surj ((Ci F c i).toFun a))))).symm

-- Part 4: `List Nat` is not compact

def LDiag : DirDiag monCat := mapDirDiag freeMonAdj.L NatDiag
def LCo : Cocone monCat LDiag := mapCocone freeMonAdj.L NatDiag NatCo

def gD (d : Cocone monCat LDiag) : Nat → MonoidData.Carrier d.apex :=
  fun x => MonHom.toFun (d.ι (x + 1)) ([Fin.mk x (Nat.lt_succ_self x)] : List (Fin (x + 1)))

theorem lc_aux (d : Cocone monCat LDiag) (i : Nat) (l : List (Fin i)) :
    listEval (gD d) (List.map Fin.val l) = MonHom.toFun (d.ι i) l := by
  induction l with
  | nil => exact (MonHom.map_one (d.ι i)).symm
  | cons a t ih =>
    have key : gD d (Fin.val a) = MonHom.toFun (d.ι i) ([a] : List (Fin i)) :=
      (congrFun (congrArg MonHom.toFun (d.comm (i := Nat.succ (Fin.val a)) (j := i) (Nat.succ_le_of_lt a.isLt)))
        ([Fin.mk (Fin.val a) (Nat.lt_succ_self _)] : List (Fin (Fin.val a + 1)))).symm
    have hm := MonHom.map_mul (d.ι i) ([a] : List (Fin i)) t
    rw [← key, ← ih] at hm
    exact hm.symm

theorem lu_aux (d : Cocone monCat LDiag) (m' : MonHom (freeMonObj Nat) d.apex)
    (hm' : ∀ i, monCat.comp m' (LCo.ι i) = d.ι i) (l : List Nat) :
    MonHom.toFun m' l = listEval (gD d) l := by
  induction l with
  | nil => exact MonHom.map_one m'
  | cons x t ih =>
    have kx : MonHom.toFun m' ([x] : List Nat) = gD d x :=
      congrFun (congrArg MonHom.toFun (hm' (x + 1)))
        ([Fin.mk x (Nat.lt_succ_self x)] : List (Fin (x + 1)))
    have hm := MonHom.map_mul m' ([x] : List Nat) t
    rw [kx, ih] at hm
    exact hm

theorem lColim : IsColimit monCat LDiag LCo := by
  intro d
  refine ⟨@Adjunction.toLeft _ _ freeMonAdj Nat d.apex (gD d), fun i => ?_, fun m' hm' => ?_⟩
  · apply monhom_ext
    funext l
    exact lc_aux d i l
  · apply monhom_ext
    funext l
    exact lu_aux d m' hm' l

theorem map_val_ne (n : Nat) : ∀ l : List (Fin n), List.map Fin.val l ≠ [n]
  | [] => fun h => by simp at h
  | a :: t => fun h => by
    injection h with h1 h2
    have := a.isLt
    rw [h1] at this
    exact Nat.lt_irrefl n this

theorem listnat_not_compact : ¬ IsCompact monCat (freeMonAdj.L.obj Nat) := by
  intro h
  obtain ⟨i, g, hg⟩ := (h LDiag LCo lColim).1 (monCat.id _)
  have key : List.map Fin.val (MonHom.toFun g ([i] : List Nat) : List (Fin i)) = [i] :=
    congrFun (congrArg MonHom.toFun hg) ([i] : List Nat)
  exact map_val_ne i _ key

end OMA.P_mo_468629

open OMA.P_mo_468629

theorem OMA.solution : type_of% @OMA.S_mo_468629.main :=
  ⟨fun C D adj hR X hX => part1 C D adj hR X hX,
   fun C => ⟨fun I hI => initial_compact C I hI,
     fun A B S hA hB hS => coprod_compact C A B S hA hB hS,
     fun A B Q u v hA hB hQ => coeq_compact C A B Q u v hA hB hQ,
     fun A B K P f g hA hB hK hP => pushout_compact C A B K P f g hA hB hK hP,
     fun X Y hY hXY => retract_compact C X Y hY hXY⟩,
   fun C D adj S hR hS hgen X => part3 C D adj S hR hS hgen X,
   forget_preserves, punit_compact,
   part1 setCat monCat freeMonAdj forget_preserves PUnit punit_compact,
   nat_not_compact, listnat_not_compact⟩
