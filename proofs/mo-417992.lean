import OMAStatements.S_mo_417992
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_417992

theorem pshHom_ext' {C : SmallCat} {F G : Presheaf C} {f g : PShHom F G}
    (h : f.app = g.app) : f = g := by
  cases f; cases g; dsimp only at h; subst h; rfl

theorem dd_ext' {C : SmallCat} {F : Presheaf C} {X : C.Obj} {K : PreHypercover C X}
    {d e : DescentDatum F K} (h : d.mor = e.mor) : d = e := by
  cases d; cases e; dsimp only at h; subst h; rfl

theorem mf_ext' {C : SmallCat} {F : Presheaf C} {X : C.Obj} {R : Sieve C X}
    {s t : MatchingFamily F R}
    (h : ∀ (U : C.Obj) (f : C.Hom U X) (hf : R.mem U f), s.sec f hf = t.sec f hf) : s = t := by
  cases s with
  | mk s1 c1 =>
    cases t with
    | mk s2 c2 =>
      have e : @s1 = @s2 := funext fun U => funext fun f => funext fun hf => h U f hf
      subst e; rfl

theorem sieve_ext' {C : SmallCat} {X : C.Obj} {R S : Sieve C X} (h : R.mem = S.mem) : R = S := by
  cases R; cases S; dsimp only at h; subst h; rfl

theorem covers_mono' {C : SmallCat} (J : GrothendieckTopology C) {X : C.Obj} {R S : Sieve C X}
    (hR : J.Covers X R) (hsub : ∀ U f, R.mem U f → S.mem U f) : J.Covers X S := by
  refine J.trans_mem R S hR ?_
  intro Y f hf
  have e : pullbackSieve S f = maxSieve C Y :=
    sieve_ext' (funext fun U => funext fun g =>
      propext ⟨fun _ => trivial, fun _ => hsub _ _ (R.down_closed f g hf)⟩)
  rw [e]; exact J.max_mem Y

theorem hyper_inj' {C : SmallCat} (J : GrothendieckTopology C) (F : Presheaf C) {X : C.Obj}
    (K : PreHypercover C X) (hF : IsSheaf J F) (h0 : J.Covers X (imageSieve0 K)) :
    Function.Injective (hyperRes F K) := by
  intro α β h
  apply (hF X (imageSieve0 K) h0).1
  apply mf_ext'
  rintro U f ⟨y, rfl⟩
  exact congrArg (fun d => d.mor.app U y) h

theorem part1 : ∀ (C : SmallCat) (X : C.Obj) (R : Sieve C X),
      IsPullback (sieveIncl R) (sieveIncl R) (sieveFst R) (sieveSnd R) ∧
      pshComp (sieveDiag R) (sieveFst R) = pshId (sieveToPSh R) ∧
      pshComp (sieveFst R) (sieveDiag R) = pshId (sieveFiberProd R) := by
  intro C X R
  refine ⟨⟨pshHom_ext' (funext fun U => funext fun p => p.2), ?_⟩, rfl, ?_⟩
  · intro Q q1 q2 hq
    have hq' : ∀ U x, (q1.app U x).1 = (q2.app U x).1 := fun U x =>
      congrFun (congrFun (congrArg PShHom.app hq) U) x
    let u : PShHom Q (sieveFiberProd R) :=
      { app := fun U x => ⟨(q1.app U x, q2.app U x), hq' U x⟩
        naturality := fun f x => Subtype.ext (Prod.ext (q1.naturality f x) (q2.naturality f x)) }
    refine ⟨u, ⟨rfl, rfl⟩, ?_⟩
    intro v hv1 hv2
    apply pshHom_ext'
    funext U x
    exact Subtype.ext (Prod.ext (congrFun (congrFun (congrArg PShHom.app hv1) U) x)
      (congrFun (congrFun (congrArg PShHom.app hv2) U) x))
  · apply pshHom_ext'
    funext U p
    exact Subtype.ext (Prod.ext rfl (Subtype.ext p.2))

theorem part3 : ∀ (C : SmallCat) (J : GrothendieckTopology C) (F : Presheaf C) (X : C.Obj)
      (K : PreHypercover C X),
      IsSheaf J F → IsSieveHypercover J K →
      Function.Injective (hyperRes F K) ∧
      Function.Bijective (forgetRefinement F K) ∧
      (Function.Bijective (hyperRes F K) ↔ Function.Bijective (hyperRes F (cechNerve K))) := by
  intro C J F X K hF hK
  have hfr : Function.Bijective (forgetRefinement F K) := by
    refine ⟨fun d e h => by have h' := congrArg DescentDatum.mor h; exact dd_ext' h', ?_⟩
    intro d
    refine ⟨⟨d.mor, ?_⟩, dd_ext' rfl⟩
    intro U z
    apply (hF U (pullbackSieve1 K z.1.1 z.1.2) (hK.2 U _ _ z.2)).1
    apply mf_ext'
    rintro V h ⟨w, h0, h1⟩
    show F.map h (d.mor.app U z.1.1) = F.map h (d.mor.app U z.1.2)
    rw [← d.mor.naturality, ← d.mor.naturality, ← h0, ← h1, d.cocycle]
  refine ⟨hyper_inj' J F K hF hK.1, hfr, ?_⟩
  have e : hyperRes F K = forgetRefinement F K ∘ hyperRes F (cechNerve K) :=
    funext fun α => dd_ext' rfl
  rw [e]
  exact Function.Bijective.of_comp_iff' hfr _

theorem part4 : ∀ (C : SmallCat) (J : GrothendieckTopology C) (F : Presheaf C) (X : C.Obj)
      (R : Sieve C X) (D1 : Presheaf C) (d0 d1 : PShHom D1 (sieveToPSh R))
      (heq : ∀ (U : C.Obj) (z : D1.val U), (d0.app U z).1 = (d1.app U z).1),
      let K : PreHypercover C X := ⟨sieveToPSh R, sieveIncl R, D1, d0, d1, heq⟩
      IsSheaf J F → IsSieveHypercover J K →
      Function.Bijective (hyperRes F K) := by
  intro C J F X R D1 d0 d1 heq K hF hK
  refine ⟨hyper_inj' J F K hF hK.1, ?_⟩
  intro d
  have hR : J.Covers X R := covers_mono' J hK.1 (by rintro U f ⟨y, rfl⟩; exact y.2)
  let s : MatchingFamily F R :=
    { sec := fun {U} f hf => d.mor.app U ⟨f, hf⟩
      compat := fun f g hf => (d.mor.naturality g ⟨f, hf⟩).symm }
  obtain ⟨α, hα⟩ := (hF X R hR).2 s
  refine ⟨α, dd_ext' (pshHom_ext' ?_)⟩
  funext U y
  exact congrArg (fun m => m.sec y.1 y.2) hα

theorem part5 : ∀ (C : SmallCat) (J : GrothendieckTopology C) (X : C.Obj) (R : MapFamily C X),
      IsLocalCoverFamily J R → IsSieveHypercover J (herrHypercover R) := by
  intro C J X R hR
  refine ⟨covers_mono' J hR.1 ?_, ?_⟩
  · rintro U f ⟨T, u, g, hu, hgu⟩
    exact ⟨⟨T, u, g, hu⟩, hgu⟩
  · rintro U ⟨T0, u0, g0, hu0⟩ ⟨T1, u1, g1, hu1⟩ hE
    have hE' : C.comp g0 u0 = C.comp g1 u1 := hE
    refine covers_mono' J (hR.2 T0 U u0 g0 hu0) ?_
    rintro V h ⟨W, h', k, hR', hkh⟩
    refine ⟨⟨W, ⟨T0, u0, C.comp h' g0, hu0⟩, ⟨T1, u1, C.comp h' g1, hu1⟩, k, ?_, ?_⟩, ?_, ?_⟩
    · show C.comp (C.comp h' g0) u0 = C.comp (C.comp h' g1) u1
      rw [C.comp_assoc, C.comp_assoc, hE']
    · show R W (C.comp (C.comp h' g0) u0)
      rw [C.comp_assoc]; exact hR'
    · show (⟨T0, u0, C.comp k (C.comp h' g0), hu0⟩ : HerrK0Elem R V) = ⟨T0, u0, C.comp h g0, hu0⟩
      rw [← C.comp_assoc, hkh]
    · show (⟨T1, u1, C.comp k (C.comp h' g1), hu1⟩ : HerrK0Elem R V) = ⟨T1, u1, C.comp h g1, hu1⟩
      rw [← C.comp_assoc, hkh]

def ptO : Bool → Open2
  | false => .left
  | true => .right

theorem ptO_eq : ∀ (b c : Bool), (ptO b).contains c → c = b
  | false, _, hc => hc
  | true, _, hc => hc

theorem ptO_mem : ∀ b : Bool, (ptO b).contains b
  | false => rfl
  | true => rfl

def ptHom (b : Bool) (U : Open2) (hb : U.contains b) : Open2Cat.Hom (ptO b) U :=
  ⟨fun c hc => (ptO_eq b c hc) ▸ hb⟩

theorem ptO_cov : ∀ (b : Bool) (f : Open2Cat.Hom (ptO b) Open2.full), herrCoverFull (ptO b) f
  | false, _ => Or.inl rfl
  | true, _ => Or.inr rfl

theorem tgt_eq : ∀ (T : Open2) (c : Bool), (T = Open2.left ∨ T = Open2.right) →
    T.contains c → T = ptO c := by
  intro T c hT hc
  rcases hT with rfl | rfl
  · have : c = false := hc
    subst this; rfl
  · have : c = true := hc
    subst this; rfl

def yPt (b : Bool) : HerrK0Elem herrCoverFull (ptO b) :=
  ⟨ptO b, ⟨fun _ _ => trivial⟩, Open2Cat.id (ptO b), ptO_cov b _⟩

def bv : (U : Open2) → Open2 → badPresheaf.val U
  | .empty, _ => ()
  | .left, T => decide (T = Open2.left)
  | .right, T => decide (T = Open2.left)
  | .full, T => decide (T = Open2.left)

theorem bv_nat : ∀ (U V : Open2) (f : Open2Cat.Hom U V) (T : Open2),
    bv U T = badPresheaf.map f (bv V T) := by
  intro U V f T
  cases U <;> cases V
  all_goals first
    | rfl
    | exact absurd (f.down false rfl : False) id
    | exact absurd (f.down true rfl : False) id
    | exact absurd (f.down false trivial : False) id
    | exact absurd (f.down false rfl : false = true) Bool.false_ne_true
    | exact absurd (f.down true rfl : true = false) (fun hh => Bool.false_ne_true hh.symm)
    | exact absurd (f.down true trivial : true = false) (fun hh => Bool.false_ne_true hh.symm)
    | exact absurd (f.down false trivial : false = true) Bool.false_ne_true

theorem herr_tgt (W : Open2) (hW : W = Open2.left ∨ W = Open2.right)
    (y : HerrK0Elem herrCoverFull W) : y.target = W := by
  obtain ⟨T, u, g, hT⟩ := y
  show T = W
  rcases hW with rfl | rfl
  · exact tgt_eq T false hT (g.down false rfl)
  · exact tgt_eq T true hT (g.down true rfl)

def badDD : DescentDatum badPresheaf (herrHypercover herrCoverFull) where
  mor :=
    { app := fun U y => bv U y.target
      naturality := fun f y => bv_nat _ _ f y.target }
  cocycle := fun U z => by
    show bv U z.left0.target = bv U z.right0.target
    rw [herr_tgt z.mid z.mid_in_R z.left0, herr_tgt z.mid z.mid_in_R z.right0]

def nonFullSieve : Sieve Open2Cat Open2.full where
  mem U _ := U ≠ Open2.full
  down_closed {U V} f g hU := by
    intro hV
    subst hV
    apply hU
    have h1 : U.contains false := g.down false trivial
    have h2 : U.contains true := g.down true trivial
    cases U
    · exact absurd h1 id
    · exact absurd h2 (fun hh => Bool.false_ne_true hh.symm)
    · exact absurd h1 Bool.false_ne_true
    · rfl

theorem bv_self_nat : ∀ (U V : Open2) (g : Open2Cat.Hom V U), U ≠ Open2.full →
    badPresheaf.map g (bv U U) = bv V V := by
  intro U V g hU
  cases U <;> cases V
  all_goals first
    | rfl
    | exact absurd rfl hU
    | exact absurd (g.down false rfl : False) id
    | exact absurd (g.down true rfl : False) id
    | exact absurd (g.down false trivial : False) id
    | exact absurd (g.down false rfl : false = true) Bool.false_ne_true
    | exact absurd (g.down true rfl : true = false) (fun hh => Bool.false_ne_true hh.symm)
    | exact absurd (g.down true trivial : true = false) (fun hh => Bool.false_ne_true hh.symm)
    | exact absurd (g.down false trivial : false = true) Bool.false_ne_true

def badMF : MatchingFamily badPresheaf nonFullSieve where
  sec := fun {U} _ _ => bv U U
  compat := fun {U V} _ g hf => bv_self_nat U V g hf

end OMA.S_mo_417992

open OMA.S_mo_417992 in
theorem OMA.solution : type_of% @OMA.S_mo_417992.main := by
  refine ⟨part1, ?_, part3, part4, part5, ?_⟩
  · intro C J X R D1 hR hsub
    exact ⟨fun h => J.trans_mem R D1 hR (fun f hf => h _ f hf), fun hD U f _ => J.pullback_mem D1 f hD⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have := h Open2.left Open2.empty ⟨fun _ _ => trivial⟩ ⟨fun _ hb => hb.elim⟩ (Or.inl rfl)
    rcases this with h1 | h1 <;> exact Open2.noConfusion h1
  · refine ⟨?_, ?_⟩
    · intro b _
      exact ⟨ptO b, ⟨fun _ _ => trivial⟩, ptO_mem b,
        ⟨ptO b, ⟨fun _ _ => trivial⟩, Open2Cat.id _, ptO_cov b _, rfl⟩⟩
    · intro T S u g hu b hb
      exact ⟨ptO b, ptHom b S hb, ptO_mem b,
        ⟨ptO b, ptHom b S hb, Open2Cat.id _, ptO_cov b _, rfl⟩⟩
  · intro X R hR
    refine ⟨?_, ?_⟩
    · intro α β h
      funext b hb
      obtain ⟨U, f, hUb, hf⟩ := hR b hb
      have := congrArg (fun m => m.sec f hf) h
      exact congrFun (congrFun this b) hUb
    · intro s
      have memι : ∀ (b : Bool) (hb : X.contains b), R.mem (ptO b) (ptHom b X hb) := by
        intro b hb
        obtain ⟨U, f, hUb, hf⟩ := hR b hb
        exact R.down_closed f (ptHom b U hUb) hf
      refine ⟨fun b hb => s.sec (ptHom b X hb) (memι b hb) b (ptO_mem b), ?_⟩
      apply mf_ext'
      intro U f hf
      funext b hb
      exact (congrFun (congrFun (s.compat f (ptHom b U hb) hf) b) (ptO_mem b)).symm
  · refine ⟨?_, ?_⟩
    · intro α β h
      funext b hb
      have := congrArg (fun d => d.mor.app (ptO b) (yPt b)) h
      exact congrFun (congrFun this b) (ptO_mem b)
    · intro d
      refine ⟨fun b _ => d.mor.app (ptO b) (yPt b) b (ptO_mem b), dd_ext' (pshHom_ext' ?_)⟩
      funext U y
      funext c hc
      obtain ⟨T, u, g, hT⟩ := y
      obtain rfl : T = ptO c := tgt_eq T c hT (g.down c hc)
      exact congrFun (congrFun (d.mor.naturality (ptHom c U hc) ⟨ptO c, u, g, hT⟩) c) (ptO_mem c)
  · rintro ⟨-, hs⟩
    obtain ⟨α, hα⟩ := hs badDD
    have h1 : α = true :=
      congrArg (fun d => d.mor.app Open2.left (yPt false)) hα
    have h2 : α = false :=
      congrArg (fun d => d.mor.app Open2.right (yPt true)) hα
    rw [h1] at h2
    exact (fun hh => Bool.false_ne_true hh.symm) h2
  · intro hS
    have hc : open2Top.Covers Open2.full nonFullSieve := by
      intro b _
      exact ⟨ptO b, ⟨fun _ _ => trivial⟩, ptO_mem b, by cases b <;> exact Open2.noConfusion⟩
    obtain ⟨α, hα⟩ := (hS Open2.full nonFullSieve hc).2 badMF
    have h1 : α = true :=
      congrArg (fun m => m.sec (U := Open2.left) ⟨fun _ _ => trivial⟩ Open2.noConfusion) hα
    have h2 : α = false :=
      congrArg (fun m => m.sec (U := Open2.right) ⟨fun _ _ => trivial⟩ Open2.noConfusion) hα
    rw [h1] at h2
    exact (fun hh => Bool.false_ne_true hh.symm) h2
  · rintro ⟨h1, -⟩
    obtain ⟨U, f, hUb, T, u, g, hT, -⟩ := h1 true trivial
    have hT' : T = Open2.left := hT
    subst hT'
    exact (fun hh => Bool.false_ne_true hh.symm) (g.down true hUb)
  · intro hinj
    have key := hinj (a₁ := fun _ _ => 0) (a₂ := fun b _ => cond b 1 0) (by
      apply dd_ext'
      apply pshHom_ext'
      funext U y
      funext c hc
      obtain ⟨T, u, g, hT⟩ := y
      have hT' : T = Open2.left := hT
      subst hT'
      have hc' : c = false := g.down c hc
      subst hc'
      rfl)
    have := congrFun (congrFun key true) trivial
    exact absurd this (by decide)
