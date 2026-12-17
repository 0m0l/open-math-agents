import OMAStatements.S_mo_501360
import Mathlib
-- Credit: @pankajarm

namespace OMA.X210w2F
open OMA.S_mo_501360

def SepE {C : SiteData} {F G : PSh C} (f : PShHom F G) : Prop :=
  ∀ (T : C.Obj) (x y : F.sec T), f.app x = f.app y →
    ∃ (S : C.Obj) (p : C.Hom S T), C.IsClosedImm p ∧ ∃ (l : F.sec S),
      (l = F.res p x ∧ l = F.res p y) ∧
      ∀ (U : C.Obj) (u : C.Hom U T) (z : F.sec U), (z = F.res u x ∧ z = F.res u y) →
        ∃ (a : C.Hom U S), (C.comp a p = u ∧ F.res a l = z) ∧
          ∀ a' : C.Hom U S, C.comp a' p = u → F.res a' l = z → a' = a

theorem diag_eq_iff {C : SiteData} {F G : PSh C} (f : PShHom F G) {U T : C.Obj}
    (z : F.sec U) (u : C.Hom U T) (s : (fiberProd f f).sec T) :
    (diagonal f).app z = (fiberProd f f).res u s ↔ z = F.res u s.1.1 ∧ z = F.res u s.1.2 := by
  constructor
  · intro h
    have h' := congrArg Subtype.val h
    exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
  · rintro ⟨h1, h2⟩
    apply Subtype.ext
    exact Prod.ext h1 h2

theorem sep_iff {C : SiteData} {F G : PSh C} (f : PShHom F G) : IsSeparated f ↔ SepE f := by
  constructor
  · intro h T x y hxy
    obtain ⟨S, p, hp, l, hl, hu⟩ := h T ⟨(x, y), hxy⟩
    refine ⟨S, p, hp, l, (diag_eq_iff f l p _).1 hl, ?_⟩
    intro U u z hz
    exact hu U u z ((diag_eq_iff f z u _).2 hz)
  · intro h T s
    obtain ⟨S, p, hp, l, hl, hu⟩ := h T s.1.1 s.1.2 s.2
    refine ⟨S, p, hp, l, (diag_eq_iff f l p _).2 hl, ?_⟩
    intro U u z hz
    exact hu U u z ((diag_eq_iff f z u _).1 hz)

theorem transfer {C : SiteData} {F G G' : PSh C} (f : PShHom F G) (f' : PShHom F G')
    (hincl : ∀ (T : C.Obj) (x y : F.sec T), f.app x = f.app y → f'.app x = f'.app y)
    (h : IsSeparated f') : IsSeparated f := by
  rw [sep_iff] at h ⊢
  intro T x y hxy
  exact h T x y (hincl T x y hxy)

def idHom {C : SiteData} (F : PSh C) : PShHom F F where
  app s := s
  nat _ _ := rfl

def trivCover {C : SiteData} (F : PSh C) : OpenCover F where
  Idx := Unit
  U _ := F
  map _ := idHom F
  rep_open _ := by
    intro T s
    refine ⟨T, C.id T, C.open_id T, s, (F.res_id s).symm, ?_⟩
    intro U u x hx
    refine ⟨u, ⟨C.comp_id u, ?_⟩, ?_⟩
    · exact hx.symm
    · intro a' ha' _
      rw [← ha', C.comp_id]
  covers T s := ⟨Unit, fun _ => ⟨T, C.id T⟩, C.cover_id T, fun _ => ⟨(), s, (F.res_id s).symm⟩⟩

def bcMap {C : SiteData} {V F G G' : PSh C} (j : PShHom V F) (f : PShHom F G)
    (g : PShHom G' G) : PShHom (fiberProd (pshComp j f) g) (fiberProd f g) where
  app q := ⟨(j.app q.1.1, q.1.2), q.2⟩
  nat u q := by
    apply Subtype.ext
    exact Prod.ext (j.nat u q.1.1) rfl

theorem rep_bc {C : SiteData} {V F G G' : PSh C} (j : PShHom V F) (f : PShHom F G)
    (g : PShHom G' G) (hj : RepIn (@C.IsOpenImm) j) : RepIn (@C.IsOpenImm) (bcMap j f g) := by
  intro T s
  obtain ⟨S, p, hp, l, hl, hu⟩ := hj T s.1.1
  have hl' : (pshComp j f).app l = g.app (G'.res p s.1.2) := by
    show f.app (j.app l) = g.app (G'.res p s.1.2)
    rw [hl, f.nat, s.2, g.nat]
  refine ⟨S, p, hp, ⟨(l, G'.res p s.1.2), hl'⟩, ?_, ?_⟩
  · apply Subtype.ext
    exact Prod.ext hl rfl
  · intro U u x hx
    have hx' := congrArg Subtype.val hx
    have hx1 : j.app x.1.1 = F.res u s.1.1 := congrArg Prod.fst hx'
    have hx2 : x.1.2 = G'.res u s.1.2 := congrArg Prod.snd hx'
    obtain ⟨a, ⟨ha1, ha2⟩, hau⟩ := hu U u x.1.1 hx1
    refine ⟨a, ⟨ha1, ?_⟩, ?_⟩
    · apply Subtype.ext
      apply Prod.ext ha2
      show G'.res a (G'.res p s.1.2) = x.1.2
      rw [← G'.res_comp, ha1, hx2]
    · intro a' h1 h2
      exact hau a' h1 (congrArg (fun q => q.1.1) h2)

theorem sep_bc {C : SiteData} {F G G' : PSh C} (f : PShHom F G) (g : PShHom G' G)
    (hf : IsSeparated f) : IsSeparated (fiberProdSnd f g) := by
  rw [sep_iff] at hf ⊢
  intro T q1 q2 hq
  change q1.1.2 = q2.1.2 at hq
  have hf12 : f.app q1.1.1 = f.app q2.1.1 := by rw [q1.2, q2.2, hq]
  obtain ⟨S, p, hp, l, ⟨hl1, hl2⟩, hu⟩ := hf T q1.1.1 q2.1.1 hf12
  have hl' : f.app l = g.app (G'.res p q1.1.2) := by
    rw [hl1, f.nat, q1.2, g.nat]
  refine ⟨S, p, hp, ⟨(l, G'.res p q1.1.2), hl'⟩, ⟨?_, ?_⟩, ?_⟩
  · apply Subtype.ext; exact Prod.ext hl1 rfl
  · apply Subtype.ext; exact Prod.ext hl2 (congrArg (G'.res p) hq)
  · rintro U u z ⟨hz1, hz2⟩
    have e1 : z.1.1 = F.res u q1.1.1 := congrArg (fun q => q.1.1) hz1
    have e2 : z.1.1 = F.res u q2.1.1 := congrArg (fun q => q.1.1) hz2
    have e3 : z.1.2 = G'.res u q1.1.2 := congrArg (fun q => q.1.2) hz1
    obtain ⟨a, ⟨ha1, ha2⟩, hau⟩ := hu U u z.1.1 ⟨e1, e2⟩
    refine ⟨a, ⟨ha1, ?_⟩, ?_⟩
    · apply Subtype.ext
      apply Prod.ext ha2
      show G'.res a (G'.res p q1.1.2) = z.1.2
      rw [← G'.res_comp, ha1, e3]
    · intro a' h1 h2
      exact hau a' h1 (congrArg (fun q => q.1.1) h2)

theorem sep_comp {C : SiteData} {F G H : PSh C} (f : PShHom F G) (g : PShHom G H)
    (hf : IsSeparated f) (hg : IsSeparated g) : IsSeparated (pshComp f g) := by
  rw [sep_iff] at hf hg ⊢
  intro T x y hxy
  obtain ⟨S1, p1, hp1, l1, ⟨hl1, hl1'⟩, hu1⟩ := hg T (f.app x) (f.app y) hxy
  have hxy1 : f.app (F.res p1 x) = f.app (F.res p1 y) := by
    rw [f.nat, f.nat, ← hl1, ← hl1']
  obtain ⟨S2, p2, hp2, l2, ⟨hl2, hl2'⟩, hu2⟩ := hf S1 (F.res p1 x) (F.res p1 y) hxy1
  have hfl2 : f.app l2 = G.res p2 l1 := by rw [hl2, f.nat, f.nat, hl1]
  refine ⟨S2, C.comp p2 p1, C.closed_comp hp2 hp1, l2, ⟨?_, ?_⟩, ?_⟩
  · rw [F.res_comp]; exact hl2
  · rw [F.res_comp]; exact hl2'
  · rintro U u z ⟨hz1, hz2⟩
    obtain ⟨a1, ⟨ha1, ha1'⟩, hau1⟩ := hu1 U u (f.app z) ⟨by rw [hz1, f.nat], by rw [hz2, f.nat]⟩
    obtain ⟨a2, ⟨ha2, ha2'⟩, hau2⟩ := hu2 U a1 z
      ⟨by rw [← F.res_comp, ha1, hz1], by rw [← F.res_comp, ha1, hz2]⟩
    refine ⟨a2, ⟨?_, ha2'⟩, ?_⟩
    · rw [← C.comp_assoc, ha2, ha1]
    · intro a' h1 h2
      have e : C.comp a' p2 = a1 := by
        apply hau1
        · rw [C.comp_assoc]; exact h1
        · rw [G.res_comp, ← hfl2, ← f.nat, h2]
      exact hau2 a' e h2

theorem part1 : (∀ (C : SiteData) (F G H : PSh C) (f : PShHom F G) (g : PShHom G H),
      IsSeparated (pshComp f g) → IsSeparated f) :=
  fun _ _ _ _ f g h => transfer f (pshComp f g) (fun _ _ _ hxy => congrArg g.app hxy) h

theorem part2 : (∀ (C : SiteData) (F G : PSh C) (f : PShHom F G),
      IsSeparated (toTerminal F) → IsSeparated f) :=
  fun _ F _ f h => transfer f (toTerminal F) (fun _ _ _ _ => rfl) h

theorem part3 : (∀ (C : SiteData) (F G : PSh C) (f : PShHom F G),
      (∃ cov : OpenCover F, ∀ i : cov.Idx, IsSeparated (toTerminal (cov.U i))) →
      IsLocallySeparated f) := by
  rintro C F G f ⟨cov, h⟩
  exact ⟨cov, fun i => part2 C _ _ _ (h i)⟩

theorem part4 : (∀ (C : SiteData) (F G : PSh C) (f : PShHom F G),
      IsSeparated f → IsLocallySeparated f) := by
  intro C F G f h
  exact ⟨trivCover F, fun _ => transfer _ f (fun _ _ _ hxy => hxy) h⟩

theorem part6 : (∀ (C : SiteData) (F G G' : PSh C) (f : PShHom F G) (g : PShHom G' G),
      IsLocallySeparated f → IsLocallySeparated (fiberProdSnd f g)) := by
  rintro C F G G' f g ⟨cov, h⟩
  refine ⟨{ Idx := cov.Idx
            U := fun i => fiberProd (pshComp (cov.map i) f) g
            map := fun i => bcMap (cov.map i) f g
            rep_open := fun i => rep_bc (cov.map i) f g (cov.rep_open i)
            covers := ?_ }, ?_⟩
  · intro T s
    obtain ⟨ι, cv, hcv, hw⟩ := cov.covers T s.1.1
    refine ⟨ι, cv, hcv, fun α => ?_⟩
    obtain ⟨i, w, hw'⟩ := hw α
    have hw2 : (pshComp (cov.map i) f).app w = g.app (G'.res (cv α).2 s.1.2) := by
      show f.app ((cov.map i).app w) = _
      rw [hw', f.nat, s.2, g.nat]
    refine ⟨i, ⟨(w, G'.res (cv α).2 s.1.2), hw2⟩, ?_⟩
    apply Subtype.ext
    exact Prod.ext hw' rfl
  · intro i
    exact transfer _ (fiberProdSnd (pshComp (cov.map i) f) g) (fun _ _ _ hxy => hxy)
      (sep_bc _ g (h i))

theorem part8 : (∀ (C : SiteData) (F G H : PSh C) (f : PShHom F G) (g : PShHom G H),
      IsLocallySeparated (pshComp f g) → IsLocallySeparated f) := by
  rintro C F G H f g ⟨cov, h⟩
  exact ⟨cov, fun i => transfer _ (pshComp (cov.map i) (pshComp f g))
    (fun _ _ _ hxy => congrArg g.app hxy) (h i)⟩

def degSite : SiteData where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  IsOpenImm _ := True
  IsClosedImm _ := False
  open_id _ := trivial
  closed_comp h _ := h
  IsCover _ := True
  cover_id _ := trivial

def constL : PSh degSite where
  sec _ := Unit
  res _ _ := ()
  res_id _ := rfl
  res_comp _ _ _ := rfl

def emptyCover : OpenCover constL where
  Idx := Empty
  U _ := constL
  map _ := idHom constL
  rep_open i := i.elim
  covers _ _ := ⟨Empty, fun e => e.elim, trivial, fun e => e.elim⟩

theorem part9 : (∃ (C : SiteData) (L : PSh C),
      IsLocallySeparated (toTerminal L) ∧ ¬ IsSeparated (toTerminal L)) := by
  refine ⟨degSite, constL, ⟨emptyCover, fun i => i.elim⟩, ?_⟩
  intro h
  rw [sep_iff] at h
  obtain ⟨S, p, hp, _⟩ := h () () () rfl
  exact hp

end OMA.X210w2F

theorem OMA.solution : type_of% @OMA.S_mo_501360.main :=
  ⟨OMA.X210w2F.part1, OMA.X210w2F.part2, OMA.X210w2F.part3, OMA.X210w2F.part4,
    fun _ _ _ _ f g h => OMA.X210w2F.sep_bc f g h, OMA.X210w2F.part6,
    fun _ _ _ _ f g hf hg => OMA.X210w2F.sep_comp f g hf hg, OMA.X210w2F.part8,
    OMA.X210w2F.part9⟩
