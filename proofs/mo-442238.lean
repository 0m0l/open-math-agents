import OMAStatements.S_mo_442238
import Mathlib.Logic.Relation

open OMA.S_mo_442238

namespace OMA.P_mo_442238

def Ref {A B : SmallCat} (u : Functor A B) (X : PSh A) (b : B.Obj)
    (e₁ e₂ : CoendElem u X b) : Prop :=
  ∃ (a : A.Obj) (α : B.Hom b (u.obj a)) (h₁ : A.Hom a e₁.obj) (h₂ : A.Hom a e₂.obj),
    B.comp α (u.map h₁) = e₁.mor ∧ B.comp α (u.map h₂) = e₂.mor ∧
    X.map h₁ e₁.val = X.map h₂ e₂.val

theorem mk_eq_of_ref {A B : SmallCat} (u : Functor A B) (X : PSh A) (b : B.Obj) :
    ∀ (e₁ e₂ : CoendElem u X b), Ref u X b e₁ e₂ →
      Quot.mk (CoendRel u X b) e₁ = Quot.mk (CoendRel u X b) e₂ := by
  rintro ⟨o₁, x₁, β₁⟩ ⟨o₂, x₂, β₂⟩ ⟨a, α, h₁, h₂, m₁, m₂, v⟩
  dsimp only at m₁ m₂ v h₁ h₂
  subst m₁ m₂
  have s1 := Quot.sound (CoendRel.step (u := u) (X := X) (b := b) h₁ x₁ α)
  have s2 := Quot.sound (CoendRel.step (u := u) (X := X) (b := b) h₂ x₂ α)
  rw [s1, s2, v]

theorem ref_refl {A B : SmallCat} (u : Functor A B) (X : PSh A) (b : B.Obj)
    (e : CoendElem u X b) : Ref u X b e e :=
  ⟨e.obj, e.mor, A.id _, A.id _, by rw [u.map_id, B.comp_id], by rw [u.map_id, B.comp_id], rfl⟩

theorem ref_symm {A B : SmallCat} (u : Functor A B) (X : PSh A) (b : B.Obj)
    (e₁ e₂ : CoendElem u X b) : Ref u X b e₁ e₂ → Ref u X b e₂ e₁ :=
  fun ⟨a, α, h₁, h₂, m₁, m₂, v⟩ => ⟨a, α, h₂, h₁, m₂, m₁, v.symm⟩

theorem ref_trans {A B : SmallCat} (u : Functor A B) (X : PSh A) (b : B.Obj)
    (hc : CofilteredComma u b)
    (e₁ e₂ e₃ : CoendElem u X b) : Ref u X b e₁ e₂ → Ref u X b e₂ e₃ → Ref u X b e₁ e₃ := by
  rintro ⟨a, α, h₁, h₂, m₁, m₂, v⟩ ⟨a', α', k₂, k₃, n₂, n₃, w⟩
  obtain ⟨a'', α'', p, p', hp, hp'⟩ := hc.2.1 a a' α α'
  have heq : B.comp α'' (u.map (A.comp p h₂)) = B.comp α'' (u.map (A.comp p' k₂)) := by
    rw [u.map_comp, u.map_comp, ← B.assoc, ← B.assoc, hp, hp', m₂, n₂]
  obtain ⟨a₀, α₀, h, hh, hα⟩ := hc.2.2 a'' e₂.obj α'' _ _ heq
  refine ⟨a₀, α₀, A.comp h (A.comp p h₁), A.comp h (A.comp p' k₃), ?_, ?_, ?_⟩
  · rw [u.map_comp, u.map_comp, ← B.assoc, ← B.assoc, hα, hp, m₁]
  · rw [u.map_comp, u.map_comp, ← B.assoc, ← B.assoc, hα, hp', n₃]
  · have hh' := congrArg (fun g => X.map g e₂.val) hh
    simp only [X.map_comp] at hh' ⊢
    rw [v, ← w]
    exact hh'

theorem ref_of_eq {A B : SmallCat} (u : Functor A B) (X : PSh A) (b : B.Obj)
    (hc : CofilteredComma u b) {e₁ e₂ : CoendElem u X b}
    (h : Quot.mk (CoendRel u X b) e₁ = Quot.mk (CoendRel u X b) e₂) : Ref u X b e₁ e₂ := by
  have hg := Quot.eqvGen_exact h
  clear h
  induction hg with
  | rel p q r =>
    cases r with
    | step g x α =>
      exact ⟨_, α, g, A.id _, rfl, by rw [u.map_id, B.comp_id], by rw [X.map_id]⟩
  | refl p => exact ref_refl u X b p
  | symm p q _ ih => exact ref_symm u X b p q ih
  | trans p q r _ _ ih1 ih2 => exact ref_trans u X b hc p q r ih1 ih2

theorem cof_term {A B : SmallCat} (u : Functor A B) (hc : ∀ b, CofilteredComma u b) :
    PreservesTerminal u := by
  intro b
  obtain ⟨a, ⟨α⟩⟩ := (hc b).1
  refine ⟨⟨Quot.mk _ ⟨a, PUnit.unit, α⟩⟩, ?_⟩
  intro q₁ q₂
  induction q₁ using Quot.ind
  induction q₂ using Quot.ind
  rename_i e₁ e₂
  obtain ⟨a₃, α₃, g₁, g₂, h₁, h₂⟩ := (hc b).2.1 e₁.obj e₂.obj e₁.mor e₂.mor
  exact mk_eq_of_ref u _ b e₁ e₂ ⟨a₃, α₃, g₁, g₂, h₁, h₂, rfl⟩

theorem cof_mono {A B : SmallCat} (u : Functor A B) (hc : ∀ b, CofilteredComma u b) :
    PreservesMonos u := by
  intro X Y m hm b q₁ q₂ h
  induction q₁ using Quot.ind
  induction q₂ using Quot.ind
  rename_i e₁ e₂
  obtain ⟨a, α, h₁, h₂, m₁, m₂, v⟩ := ref_of_eq u Y b (hc b)
    (e₁ := ⟨e₁.obj, m.app e₁.obj e₁.val, e₁.mor⟩) (e₂ := ⟨e₂.obj, m.app e₂.obj e₂.val, e₂.mor⟩) h
  dsimp only at m₁ m₂ v
  apply mk_eq_of_ref
  refine ⟨a, α, h₁, h₂, m₁, m₂, hm _ _ _ ?_⟩
  rw [m.naturality, m.naturality]
  exact v

theorem cof_pb {A B : SmallCat} (u : Functor A B) (hc : ∀ b, CofilteredComma u b) :
    PreservesPullbacks u := by
  intro X Y Z f k b
  constructor
  · intro q₁ q₂ h
    induction q₁ using Quot.ind
    induction q₂ using Quot.ind
    rename_i e₁ e₂
    have h1 := congrArg (fun p => p.val.1) h
    have h2 := congrArg (fun p => p.val.2) h
    obtain ⟨a, α, h₁, h₂, m₁, m₂, v⟩ := ref_of_eq u X b (hc b)
      (e₁ := ⟨e₁.obj, e₁.val.val.1, e₁.mor⟩) (e₂ := ⟨e₂.obj, e₂.val.val.1, e₂.mor⟩) h1
    obtain ⟨a', α', k₁, k₂, n₁, n₂, w⟩ := ref_of_eq u Y b (hc b)
      (e₁ := ⟨e₁.obj, e₁.val.val.2, e₁.mor⟩) (e₂ := ⟨e₂.obj, e₂.val.val.2, e₂.mor⟩) h2
    dsimp only at m₁ m₂ v n₁ n₂ w h₁ h₂ k₁ k₂
    obtain ⟨a'', α'', t, t', ht, ht'⟩ := (hc b).2.1 a a' α α'
    have heq1 : B.comp α'' (u.map (A.comp t h₁)) = B.comp α'' (u.map (A.comp t' k₁)) := by
      rw [u.map_comp, u.map_comp, ← B.assoc, ← B.assoc, ht, ht', m₁, n₁]
    obtain ⟨c, γ, r, hr, hγ⟩ := (hc b).2.2 a'' e₁.obj α'' _ _ heq1
    have heq2 : B.comp γ (u.map (A.comp r (A.comp t h₂))) =
        B.comp γ (u.map (A.comp r (A.comp t' k₂))) := by
      simp only [u.map_comp, ← B.assoc]
      rw [hγ, ht, ht', m₂, n₂]
    obtain ⟨d, δ, s, hs, hδ⟩ := (hc b).2.2 c e₂.obj γ _ _ heq2
    apply mk_eq_of_ref
    refine ⟨d, δ, A.comp s (A.comp r (A.comp t h₁)), A.comp s (A.comp r (A.comp t h₂)),
      ?_, ?_, ?_⟩
    · simp only [u.map_comp, ← B.assoc]
      rw [hδ, hγ, ht, m₁]
    · simp only [u.map_comp, ← B.assoc]
      rw [hδ, hγ, ht, m₂]
    · apply Subtype.ext
      apply Prod.ext
      · show X.map _ e₁.val.val.1 = X.map _ e₂.val.val.1
        simp only [X.map_comp]
        rw [v]
      · show Y.map _ e₁.val.val.2 = Y.map _ e₂.val.val.2
        rw [hr, hs]
        simp only [Y.map_comp]
        rw [w]
  · rintro ⟨⟨q₁, q₂⟩, hq⟩
    induction q₁ using Quot.ind
    induction q₂ using Quot.ind
    rename_i e₁ e₂
    obtain ⟨a, α, h₁, h₂, m₁, m₂, v⟩ := ref_of_eq u Z b (hc b)
      (e₁ := ⟨e₁.obj, f.app _ e₁.val, e₁.mor⟩) (e₂ := ⟨e₂.obj, k.app _ e₂.val, e₂.mor⟩) hq
    dsimp only at m₁ m₂ v h₁ h₂
    refine ⟨Quot.mk _ ⟨a, ⟨(X.map h₁ e₁.val, Y.map h₂ e₂.val),
      by rw [f.naturality, k.naturality]; exact v⟩, α⟩, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · show Quot.mk _ ⟨a, X.map h₁ e₁.val, α⟩ = Quot.mk (CoendRel u X b) e₁
      have s := Quot.sound (CoendRel.step (u := u) (X := X) (b := b) h₁ e₁.val α)
      rw [m₁] at s
      exact s.symm
    · show Quot.mk _ ⟨a, Y.map h₂ e₂.val, α⟩ = Quot.mk (CoendRel u Y b) e₂
      have s := Quot.sound (CoendRel.step (u := u) (X := Y) (b := b) h₂ e₂.val α)
      rw [m₂] at s
      exact s.symm

def rep (A : SmallCat) (a : A.Obj) : PSh A where
  obj c := A.Hom c a
  map g p := A.comp g p
  map_id _ p := A.id_comp p
  map_comp f g p := A.assoc f g p

def ev {A B : SmallCat} (u : Functor A B) (a : A.Obj) (b : B.Obj) :
    lanObj u (rep A a) b → B.Hom b (u.obj a) :=
  Quot.lift (fun e => B.comp e.mor (u.map e.val)) (by
    intro e₁ e₂ h
    cases h with
    | step g x α =>
      exact (B.assoc _ _ _).trans (congrArg (B.comp α) (u.map_comp g x).symm))

theorem norm_rep {A B : SmallCat} (u : Functor A B) (a : A.Obj) (b : B.Obj)
    (e : CoendElem u (rep A a) b) :
    Quot.mk (CoendRel u (rep A a) b) e =
      Quot.mk (CoendRel u (rep A a) b) ⟨a, A.id a, B.comp e.mor (u.map e.val)⟩ := by
  have s := Quot.sound (CoendRel.step (u := u) (X := rep A a) (b := b) e.val (A.id a) e.mor)
  have hc : (rep A a).map e.val (A.id a) = e.val := A.comp_id e.val
  rw [hc] at s
  exact s.symm

theorem ev_inj {A B : SmallCat} (u : Functor A B) (a : A.Obj) (b : B.Obj)
    (q₁ q₂ : lanObj u (rep A a) b) (h : ev u a b q₁ = ev u a b q₂) : q₁ = q₂ := by
  induction q₁ using Quot.ind
  induction q₂ using Quot.ind
  rename_i e₁ e₂
  have h' : B.comp e₁.mor (u.map e₁.val) = B.comp e₂.mor (u.map e₂.val) := h
  rw [norm_rep u a b e₁, norm_rep u a b e₂, h']

def toT {A : SmallCat} (X : PSh A) : PShHom X (termPSh A) where
  app _ _ := PUnit.unit
  naturality _ _ := rfl

def pairM {A : SmallCat} {a₁ a₂ : A.Obj} (g₁ g₂ : A.Hom a₁ a₂) :
    PShHom (rep A a₁) (pullbackPSh (toT (rep A a₂)) (toT (rep A a₂))) where
  app _ p := ⟨(A.comp p g₁, A.comp p g₂), rfl⟩
  naturality g v := by
    apply Subtype.ext
    apply Prod.ext
    · exact A.assoc _ _ _
    · exact A.assoc _ _ _

def diagM {A : SmallCat} (a₂ : A.Obj) :
    PShHom (rep A a₂) (pullbackPSh (toT (rep A a₂)) (toT (rep A a₂))) where
  app _ r := ⟨(r, r), rfl⟩
  naturality _ _ := rfl

theorem hard {A B : SmallCat} (u : Functor A B) (ht : PreservesTerminal u)
    (hp : PreservesPullbacks u) (b : B.Obj) : CofilteredComma u b := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨⟨q⟩, _⟩ := ht b
    induction q using Quot.ind
    rename_i e
    exact ⟨e.obj, ⟨e.mor⟩⟩
  · intro a₁ a₂ α₁ α₂
    obtain ⟨q, hq⟩ := (hp (rep A a₁) (rep A a₂) (termPSh A) (toT _) (toT _) b).2
      ⟨(Quot.mk _ ⟨a₁, A.id a₁, α₁⟩, Quot.mk _ ⟨a₂, A.id a₂, α₂⟩), (ht b).2 _ _⟩
    induction q using Quot.ind
    rename_i e
    have h1 := congrArg (fun p => ev u a₁ b p.val.1) hq
    have h2 := congrArg (fun p => ev u a₂ b p.val.2) hq
    change B.comp e.mor (u.map e.val.val.1) = B.comp α₁ (u.map (A.id a₁)) at h1
    change B.comp e.mor (u.map e.val.val.2) = B.comp α₂ (u.map (A.id a₂)) at h2
    rw [u.map_id, B.comp_id] at h1 h2
    exact ⟨e.obj, e.mor, e.val.val.1, e.val.val.2, h1, h2⟩
  · intro a₁ a₂ α₁ g₁ g₂ hg
    have key : (lanMap u (pairM g₁ g₂)).app b (Quot.mk _ ⟨a₁, A.id a₁, α₁⟩) =
        (lanMap u (diagM a₂)).app b (Quot.mk _ ⟨a₂, A.id a₂, B.comp α₁ (u.map g₁)⟩) := by
      apply (hp (rep A a₂) (rep A a₂) (termPSh A) (toT _) (toT _) b).1
      apply Subtype.ext
      apply Prod.ext
      · apply ev_inj u a₂ b
        show B.comp α₁ (u.map (A.comp (A.id a₁) g₁)) =
          B.comp (B.comp α₁ (u.map g₁)) (u.map (A.id a₂))
        rw [A.id_comp, u.map_id, B.comp_id]
      · apply ev_inj u a₂ b
        show B.comp α₁ (u.map (A.comp (A.id a₁) g₂)) =
          B.comp (B.comp α₁ (u.map g₁)) (u.map (A.id a₂))
        rw [A.id_comp, u.map_id, B.comp_id, hg]
    obtain ⟨q, hq⟩ := (hp (rep A a₁) (rep A a₂) _ (pairM g₁ g₂) (diagM a₂) b).2
      ⟨(Quot.mk _ ⟨a₁, A.id a₁, α₁⟩, Quot.mk _ ⟨a₂, A.id a₂, B.comp α₁ (u.map g₁)⟩), key⟩
    induction q using Quot.ind
    rename_i e
    have h1 := congrArg (fun p => ev u a₁ b p.val.1) hq
    change B.comp e.mor (u.map e.val.val.1) = B.comp α₁ (u.map (A.id a₁)) at h1
    rw [u.map_id, B.comp_id] at h1
    have hv := e.val.property
    have c1 := congrArg (fun p => p.val.1) hv
    have c2 := congrArg (fun p => p.val.2) hv
    change A.comp e.val.val.1 g₁ = e.val.val.2 at c1
    change A.comp e.val.val.1 g₂ = e.val.val.2 at c2
    exact ⟨e.obj, e.mor, e.val.val.1, c1.trans c2.symm, h1⟩

theorem fl_cof {A B : SmallCat} (hA : HasFiniteLimits A) (u : Functor A B)
    (h : PreservesFiniteLimits hA u) (b : B.Obj) : CofilteredComma u b := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨⟨hA.term, (h1 b).1⟩, ?_, ?_⟩
  · intro a₁ a₂ α₁ α₂
    obtain ⟨β, hβ1, hβ2⟩ := h2 b a₁ a₂ α₁ α₂
    exact ⟨_, β, hA.fst a₁ a₂, hA.snd a₁ a₂, hβ1, hβ2⟩
  · intro a₁ a₂ α₁ g₁ g₂ hg
    obtain ⟨β, hβ⟩ := h3 b a₁ a₂ g₁ g₂ α₁ hg
    exact ⟨_, β, hA.eqMor g₁ g₂, hA.eqCond g₁ g₂, hβ⟩

def constS {A : SmallCat} (X : PSh A) : SimpPSh A where
  level _ := X
  smap _ := pshId X
  smap_id _ _ _ := rfl
  smap_comp _ _ _ _ := rfl

def constSH {A : SmallCat} {X Y : PSh A} (f : PShHom X Y) : SimpPShHom (constS X) (constS Y) where
  lvl _ := f
  comm _ _ _ := rfl

theorem simp_term_iff {A B : SmallCat} (u : Functor A B) :
    PreservesSimpTerminal u ↔ PreservesTerminal u :=
  ⟨fun h b => h 0 b, fun h _ b => h b⟩

theorem simp_pb_iff {A B : SmallCat} (u : Functor A B) :
    PreservesSimpPullbacks u ↔ PreservesPullbacks u :=
  ⟨fun h X Y Z f k b => h (constS X) (constS Y) (constS Z) (constSH f) (constSH k) 0 b,
   fun h _ _ _ _ _ _ b => h _ _ _ _ _ b⟩

theorem simp_mono {A B : SmallCat} (u : Functor A B) (h : PreservesMonos u) :
    PreservesSimpMonos u :=
  fun _ _ m hm n => h _ _ (m.lvl n) (hm n)

theorem pb_mono {C D : SmallCat} (F : Functor C D) (hF : PreservesCatPullbacks F) :
    PreservesCatMonos F := by
  intro x y m hm w f g hfg
  have hpb : IsCatPullback (C.id x) (C.id x) m m := by
    refine ⟨rfl, ?_⟩
    intro w' h₁ h₂ he
    have h12 : h₁ = h₂ := hm h₁ h₂ he
    subst h12
    exact ⟨h₁, C.comp_id _, C.comp_id _, fun v hv _ => by rw [C.comp_id] at hv; exact hv⟩
  obtain ⟨_, hu⟩ := hF _ _ _ _ hpb
  obtain ⟨t, ht1, ht2, _⟩ := hu f g hfg
  rw [F.map_id, D.comp_id] at ht1 ht2
  exact ht1.symm.trans ht2

theorem bij_transport (M : BousfieldAdjunctionData) {x y : M.C.Obj} (s : M.C.Hom x y)
    (z : M.D.Obj) :
    IsBijective (fun h : M.C.Hom y (M.R.obj z) => M.C.comp s h) ↔
    IsBijective (fun h : M.D.Hom (M.L.obj y) z => M.D.comp (M.L.map s) h) := by
  constructor
  · rintro ⟨hi, hs⟩
    refine ⟨fun h₁ h₂ he => ?_, fun k => ?_⟩
    · have e1 := congrArg M.adjTo he
      simp only [M.nat_left] at e1
      have e2 := hi _ _ e1
      rw [← M.left_inv h₁, ← M.left_inv h₂, e2]
    · obtain ⟨h, hh⟩ := hs (M.adjTo k)
      have hh' : M.C.comp s h = M.adjTo k := hh
      refine ⟨M.adjFrom h, ?_⟩
      show M.D.comp (M.L.map s) (M.adjFrom h) = k
      rw [← M.left_inv (M.D.comp (M.L.map s) (M.adjFrom h)), M.nat_left, M.right_inv, hh',
        M.left_inv]
  · rintro ⟨hi, hs⟩
    refine ⟨fun h₁ h₂ he => ?_, fun k => ?_⟩
    · have he' : M.C.comp s h₁ = M.C.comp s h₂ := he
      have e1 : M.D.comp (M.L.map s) (M.adjFrom h₁) = M.D.comp (M.L.map s) (M.adjFrom h₂) := by
        rw [← M.left_inv (M.D.comp (M.L.map s) (M.adjFrom h₁)),
          ← M.left_inv (M.D.comp (M.L.map s) (M.adjFrom h₂)), M.nat_left, M.nat_left,
          M.right_inv, M.right_inv, he']
      have e2 := hi _ _ e1
      rw [← M.right_inv h₁, ← M.right_inv h₂, e2]
    · obtain ⟨h, hh⟩ := hs (M.adjFrom k)
      have hh' : M.D.comp (M.L.map s) h = M.adjFrom k := hh
      refine ⟨M.adjTo h, ?_⟩
      show M.C.comp s (M.adjTo h) = k
      rw [← M.nat_left, hh', M.right_inv]

theorem bous_b (M : BousfieldAdjunctionData) :
    (∀ {x y : M.C.Obj} (s : M.C.Hom x y),
        M.S₁ s → IsLocalEquiv (@M.S₂) (M.L.map s)) ↔
      (∀ z : M.D.Obj, IsLocalObj (@M.S₂) z → IsLocalObj (@M.S₁) (M.R.obj z)) := by
  constructor
  · intro H z hz x y s hs
    exact (bij_transport M s z).2 (H s hs z hz)
  · intro H x y s hs z hz
    exact (bij_transport M s z).1 (H z hz s hs)

theorem bous (M : BousfieldAdjunctionData) :
    ((∀ {x y : M.C.Obj} (f : M.C.Hom x y),
            IsLocalEquiv (@M.S₁) f → IsLocalEquiv (@M.S₂) (M.L.map f)) ↔
          (∀ {x y : M.C.Obj} (s : M.C.Hom x y),
            M.S₁ s → IsLocalEquiv (@M.S₂) (M.L.map s))) ∧
        ((∀ {x y : M.C.Obj} (s : M.C.Hom x y),
            M.S₁ s → IsLocalEquiv (@M.S₂) (M.L.map s)) ↔
          (∀ z : M.D.Obj, IsLocalObj (@M.S₂) z → IsLocalObj (@M.S₁) (M.R.obj z))) := by
  refine ⟨⟨?_, ?_⟩, bous_b M⟩
  · intro H x y s hs
    apply H
    intro z hz
    exact hz s hs
  · intro H x y f hf z hz
    have hR : IsLocalObj (@M.S₁) (M.R.obj z) := (bous_b M).1 H z hz
    exact (bij_transport M f z).1 (hf _ hR)

theorem wa_hom_eq {x y : Bool} (f g : walkArrowCat.Hom x y) : f = g := by
  have h : ∀ (p : Prop) (a c : PLift p), a = c := fun _ a c => by cases a; cases c; rfl
  exact h _ f g

def waFL : HasFiniteLimits walkArrowCat where
  term := true
  toTerm x := (PLift.up (Or.inr rfl) : PLift (x = false ∨ true = true))
  toTerm_uniq _ _ := wa_hom_eq _ _
  prod x y := x && y
  fst x y := (PLift.up (by cases x <;> cases y <;> first | exact Or.inl rfl | exact Or.inr rfl) :
    PLift ((x && y) = false ∨ x = true))
  snd x y := (PLift.up (by cases x <;> cases y <;> first | exact Or.inl rfl | exact Or.inr rfl) :
    PLift ((x && y) = false ∨ y = true))
  pair {w x y} f g := (PLift.up (by
      have hf : w = false ∨ x = true := PLift.down f
      have hg : w = false ∨ y = true := PLift.down g
      rcases hf with hf | hf
      · exact Or.inl hf
      rcases hg with hg | hg
      · exact Or.inl hg
      subst hf
      subst hg
      exact Or.inr rfl) :
    PLift (w = false ∨ (x && y) = true))
  pair_fst _ _ := wa_hom_eq _ _
  pair_snd _ _ := wa_hom_eq _ _
  pair_uniq _ := wa_hom_eq _ _
  eqObj {x _} _ _ := x
  eqMor {x _} _ _ := walkArrowCat.id x
  eqCond _ _ := wa_hom_eq _ _
  eqLift h _ := h
  eqLift_fac _ _ := wa_hom_eq _ _
  eqLift_uniq _ _ _ _ := wa_hom_eq _ _

theorem wa_pfl : PreservesFiniteLimits waFL walkArrowToTerm :=
  ⟨fun _ => ⟨⟨PUnit.unit⟩, fun _ _ => rfl⟩, fun _ _ _ _ _ => ⟨PUnit.unit, rfl, rfl⟩,
    fun _ _ _ _ _ _ _ => ⟨PUnit.unit, rfl⟩⟩

theorem disc_not_cof : ¬ CofilteredComma discTwoToTerm PUnit.unit := by
  rintro ⟨_, h2, _⟩
  obtain ⟨a₃, _, g₁, g₂, _⟩ := h2 false true PUnit.unit PUnit.unit
  have e1 : a₃ = false := PLift.down g₁
  have e2 : a₃ = true := PLift.down g₂
  rw [e1] at e2
  exact Bool.false_ne_true e2

def discObj : lanObj discTwoToTerm (termPSh discTwoCat) PUnit.unit → Bool :=
  Quot.lift (fun e => e.obj) (by
    intro e₁ e₂ h
    cases h with
    | step g x α => exact (PLift.down g).symm)

theorem disc_not_term : ¬ PreservesTerminal discTwoToTerm := by
  intro h
  have := congrArg discObj ((h PUnit.unit).2
    (Quot.mk (CoendRel discTwoToTerm (termPSh discTwoCat) PUnit.unit)
      ⟨false, PUnit.unit, PUnit.unit⟩)
    (Quot.mk (CoendRel discTwoToTerm (termPSh discTwoCat) PUnit.unit)
      ⟨true, PUnit.unit, PUnit.unit⟩))
  exact Bool.false_ne_true this

end OMA.P_mo_442238

open OMA.P_mo_442238

theorem OMA.solution : type_of% @OMA.S_mo_442238.main := by
  refine ⟨fun A B u => ⟨⟨fun ⟨ht, hp⟩ b => hard u ht hp b,
      fun hc => ⟨cof_term u hc, cof_pb u hc⟩⟩, cof_mono u⟩, ?_, ?_, ?_⟩
  · intro A B hA u h
    have hc := fl_cof hA u h
    exact ⟨hc, cof_term u hc, cof_pb u hc, cof_mono u hc⟩
  · refine ⟨fun A B u => ⟨?_, ?_⟩, fun C D F => pb_mono F, fun M => bous M⟩
    · rw [simp_term_iff, simp_pb_iff]
      exact ⟨fun ⟨ht, hp⟩ b => hard u ht hp b, fun hc => ⟨cof_term u hc, cof_pb u hc⟩⟩
    · intro hc
      exact simp_mono u (cof_mono u hc)
  · have hc := fl_cof waFL walkArrowToTerm wa_pfl
    refine ⟨⟨waFL, wa_pfl, (simp_term_iff _).2 (cof_term _ hc), (simp_pb_iff _).2 (cof_pb _ hc),
      simp_mono _ (cof_mono _ hc)⟩, disc_not_cof, disc_not_term,
      fun h => disc_not_term ((simp_term_iff _).1 h)⟩
