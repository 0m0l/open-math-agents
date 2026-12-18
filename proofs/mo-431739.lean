import OMAStatements.S_mo_431739
import Mathlib
-- Credit: @pankajarm

namespace OMA.X431

open OMA.S_mo_431739

section
variable {P : FinPresentation}

theorem prCongrL (u : Word P.numGen) {w₁ w₂ : Word P.numGen} (h : PresRel P w₁ w₂) :
    PresRel P (u ++ w₁) (u ++ w₂) := by
  induction h with
  | refl w => exact PresRel.refl _
  | symm _ ih => exact PresRel.symm ih
  | trans _ _ ih₁ ih₂ => exact PresRel.trans ih₁ ih₂
  | cancel a b g s =>
    simpa [List.append_assoc] using PresRel.cancel (u ++ a) b g s
  | rel a b r hr =>
    simpa [List.append_assoc] using PresRel.rel (u ++ a) b r hr

theorem prCongrR {w₁ w₂ : Word P.numGen} (v : Word P.numGen) (h : PresRel P w₁ w₂) :
    PresRel P (w₁ ++ v) (w₂ ++ v) := by
  induction h with
  | refl w => exact PresRel.refl _
  | symm _ ih => exact PresRel.symm ih
  | trans _ _ ih₁ ih₂ => exact PresRel.trans ih₁ ih₂
  | cancel a b g s =>
    simpa [List.append_assoc] using PresRel.cancel a (b ++ v) g s
  | rel a b r hr =>
    simpa [List.append_assoc] using PresRel.rel a (b ++ v) r hr

theorem prOfEqv {a b : Word P.numGen} (h : Relation.EqvGen (PresRel P) a b) : PresRel P a b := by
  induction h with
  | rel x y h => exact h
  | refl x => exact PresRel.refl x
  | symm x y _ ih => exact PresRel.symm ih
  | trans x y z _ _ ih1 ih2 => exact PresRel.trans ih1 ih2

theorem prOfMk {a b : Word P.numGen}
    (h : (Quot.mk (PresRel P) a : PresentedGroup P) = Quot.mk (PresRel P) b) : PresRel P a b :=
  prOfEqv (Quot.eqvGen_exact h)

theorem mkMul (a b : Word P.numGen) :
    (Quot.mk (PresRel P) a : PresentedGroup P) * Quot.mk (PresRel P) b =
      Quot.mk (PresRel P) (a ++ b) := rfl

theorem mkOne : (1 : PresentedGroup P) = Quot.mk (PresRel P) [] := rfl

theorem mkInv (a : Word P.numGen) :
    (Quot.mk (PresRel P) a : PresentedGroup P)⁻¹ = Quot.mk (PresRel P) (invWord a) := rfl

theorem trivRel {r : Word P.numGen} (h : PresRel P r []) (w₁ w₂ : Word P.numGen) :
    PresRel P (w₁ ++ r ++ w₂) (w₁ ++ w₂) := by
  have := prCongrR w₂ (prCongrL w₁ h)
  simpa using this

end

theorem transfer (P : FinPresentation) (ss : List (Word P.numGen))
    (h1 : ∀ r ∈ P.relators, PresRel ⟨P.numGen, ss⟩ r []) {a b : Word P.numGen} (h : PresRel P a b) :
    PresRel ⟨P.numGen, ss⟩ a b := by
  induction h with
  | refl w => exact PresRel.refl _
  | symm _ ih => exact PresRel.symm ih
  | trans _ _ ih₁ ih₂ => exact PresRel.trans ih₁ ih₂
  | cancel a b g s => exact PresRel.cancel (P := ⟨P.numGen, ss⟩) a b g s
  | rel a b r hr => exact trivRel (h1 r hr) a b

theorem isoRel (P : FinPresentation) (ss : List (Word P.numGen))
    (h1 : ∀ r ∈ P.relators, PresRel ⟨P.numGen, ss⟩ r []) (h2 : ∀ r ∈ ss, PresRel P r []) :
    ∃ e : PresentedGroup P →* PresentedGroup ⟨P.numGen, ss⟩, Function.Bijective e := by
  refine ⟨{ toFun := Quot.lift (fun w => Quot.mk _ w) (fun a b h => Quot.sound (transfer P ss h1 h))
            map_one' := rfl
            map_mul' := ?_ }, ?_, ?_⟩
  · intro x y
    induction x using Quot.ind
    induction y using Quot.ind
    rfl
  · intro x y h
    induction x using Quot.ind
    induction y using Quot.ind
    exact Quot.sound (transfer ⟨P.numGen, ss⟩ P.relators h2 (prOfMk h))
  · intro y
    induction y using Quot.ind with
    | _ w => exact ⟨Quot.mk _ w, rfl⟩

theorem relSelf {P : FinPresentation} {r : Word P.numGen} (hr : r ∈ P.relators) :
    PresRel P r [] := by
  have := PresRel.rel (P := P) [] [] r hr
  simpa using this

theorem part2 (P : FinPresentation) (m : Nat) :
      (∃ e : PresentedGroup P →* PresentedGroup (wedgeS2 P m), Function.Bijective e) ∧
      eulerChar (presComplex (wedgeS2 P m)) = eulerChar (presComplex P) + (m : Int) := by
  refine ⟨isoRel P (List.replicate m [] ++ P.relators) (fun r hr => ?_)
    (fun r hr => ?_), ?_⟩
  · exact relSelf (P := ⟨P.numGen, List.replicate m [] ++ P.relators⟩)
      (List.mem_append_right _ hr)
  · rcases List.mem_append.1 hr with h | h
    · rw [(List.mem_replicate.1 h).2]; exact PresRel.refl _
    · exact relSelf h
  · simp only [eulerChar, presComplex, wedgeS2, List.length_map, List.length_append,
      List.length_replicate]
    push_cast; ring

theorem part4 (P : FinPresentation) (r : Word P.numGen)
    (hr : Quot.mk (PresRel P) r = (1 : PresentedGroup P)) :
      let P' : FinPresentation := ⟨P.numGen, r :: P.relators⟩
      (∃ e : PresentedGroup P →* PresentedGroup P', Function.Bijective e) ∧
      eulerChar (presComplex P') = eulerChar (presComplex P) + 1 := by
  intro P'
  refine ⟨isoRel P (r :: P.relators) (fun r' hr' => ?_) (fun r' hr' => ?_), ?_⟩
  · exact relSelf (P := ⟨P.numGen, r :: P.relators⟩) (List.mem_cons_of_mem _ hr')
  · rcases List.mem_cons.1 hr' with h | h
    · rw [h]; exact prOfMk hr
    · exact relSelf h
  · simp only [P', eulerChar, presComplex, List.length_map, List.length_cons]
    push_cast; ring

theorem fin1 (P : FinPresentation) (u v : Fin (presComplex P).numVert) : u = v := by
  apply Fin.ext
  have h1 : u.val < 1 := u.isLt
  have h2 : v.val < 1 := v.isLt
  omega

theorem allPath (P : FinPresentation) (p : List (Fin P.numGen × Bool))
    (u v : Fin (presComplex P).numVert) :
    IsPath (presComplex P).src (presComplex P).tgt u v p := by
  induction p generalizing u with
  | nil => exact fin1 P _ _
  | cons s rest ih => exact ⟨fin1 P _ _, ih _⟩

theorem toPathRel (P : FinPresentation) {a b : Word (wedgeS2 P 1).numGen}
    (h : PresRel (wedgeS2 P 1) a b) :
    PathRel (presComplex P) ⟨0, Nat.zero_lt_one⟩ ⟨a, allPath P a _ _⟩ ⟨b, allPath P b _ _⟩ := by
  induction h with
  | refl w => exact PathRel.refl _
  | symm _ ih => exact PathRel.symm ih
  | trans _ _ ih₁ ih₂ => exact PathRel.trans ih₁ ih₂
  | cancel a b g s =>
    exact PathRel.cancel (Y := presComplex P) (v₀ := ⟨0, Nat.zero_lt_one⟩) a b g s _ _
  | rel a b r hr =>
    rcases List.mem_append.1 hr with h | h
    · rw [List.eq_of_mem_replicate h]
      have key : ∀ l l' : List (Fin P.numGen × Bool), l = l' →
          PathRel (presComplex P) ⟨0, Nat.zero_lt_one⟩ ⟨l, allPath P l _ _⟩ ⟨l', allPath P l' _ _⟩ := by
        intro l l' e; subst e; exact PathRel.refl _
      exact key _ _ (congrArg (· ++ b) (List.append_nil a))
    · exact PathRel.cell (Y := presComplex P) (v₀ := ⟨0, Nat.zero_lt_one⟩) a b
        (⟨0, Nat.zero_lt_one⟩, r) (List.mem_map_of_mem h) _ _

theorem fromPathRel (P : FinPresentation) {p q : ClosedPath (presComplex P) ⟨0, Nat.zero_lt_one⟩}
    (h : PathRel (presComplex P) ⟨0, Nat.zero_lt_one⟩ p q) :
    PresRel (wedgeS2 P 1) p.1 q.1 := by
  induction h with
  | refl w => exact PresRel.refl _
  | symm _ ih => exact PresRel.symm ih
  | trans _ _ ih₁ ih₂ => exact PresRel.trans ih₁ ih₂
  | cancel a b g s _ _ => exact PresRel.cancel (P := wedgeS2 P 1) a b g s
  | cell a b c hc _ _ =>
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc
    exact PresRel.rel (P := wedgeS2 P 1) a b r (List.mem_append_right _ hr)

theorem fromEqv (P : FinPresentation) {p q : ClosedPath (presComplex P) ⟨0, Nat.zero_lt_one⟩}
    (h : Relation.EqvGen (PathRel (presComplex P) ⟨0, Nat.zero_lt_one⟩) p q) :
    PresRel (wedgeS2 P 1) p.1 q.1 := by
  induction h with
  | rel x y h => exact fromPathRel P h
  | refl x => exact PresRel.refl _
  | symm x y _ ih => exact PresRel.symm ih
  | trans x y z _ _ ih1 ih2 => exact PresRel.trans ih1 ih2

def toPathMap (P : FinPresentation) :
    PresentedGroup (wedgeS2 P 1) → PathGroup (presComplex P) ⟨0, Nat.zero_lt_one⟩ :=
  Quot.lift (fun w => Quot.mk _ ⟨w, allPath P w _ _⟩) (fun _ _ h => Quot.sound (toPathRel P h))

theorem part3 (P : FinPresentation) :
      (∃ e : PresentedGroup (wedgeS2 P 1) →* PathGroup (presComplex P) ⟨0, Nat.zero_lt_one⟩,
        Function.Bijective e) ∧
      ∀ m : Nat,
        eulerChar (presComplex (wedgeS2 (wedgeS2 P 1) m)) ≠ eulerChar (presComplex P) := by
  refine ⟨⟨{ toFun := toPathMap P
             map_one' := rfl
             map_mul' := ?_ }, ?_, ?_⟩, fun m => ?_⟩
  · intro x y
    induction x using Quot.ind
    induction y using Quot.ind
    rfl
  · intro x y h
    induction x using Quot.ind
    induction y using Quot.ind
    exact Quot.sound (fromEqv P (Quot.eqvGen_exact h))
  · intro y
    induction y using Quot.ind with
    | _ p => exact ⟨Quot.mk _ p.1, rfl⟩
  · simp only [eulerChar, presComplex, wedgeS2, List.length_map, List.length_append,
      List.length_replicate]
    push_cast
    omega

section addGen
variable (P : FinPresentation) (w : Word P.numGen)

def inclS (s : Fin P.numGen × Bool) : Fin (addGenWithDef P w).numGen × Bool :=
  (⟨s.1.val, by show s.1.val < P.numGen + 1; have := s.1.isLt; omega⟩, s.2)

def topG : Fin (addGenWithDef P w).numGen := ⟨P.numGen, by show P.numGen < P.numGen + 1; omega⟩

def retS (s : Fin (addGenWithDef P w).numGen × Bool) : Word P.numGen :=
  if h : s.1.val < P.numGen then [(⟨s.1.val, h⟩, s.2)] else (if s.2 then w else invWord w)

theorem retIncl (v : Word P.numGen) : (v.map (inclS P w)).flatMap (retS P w) = v := by
  induction v with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.map_cons, List.flatMap_cons, ih]
    simp [retS, inclS]

theorem invMap (v : Word P.numGen) :
    invWord (v.map (inclS P w)) = (invWord v).map (inclS P w) := by
  simp [invWord, inclS, List.map_reverse]

theorem ctxOne {Q : FinPresentation} (A X D : Word Q.numGen)
    (h : (Quot.mk (PresRel Q) X : PresentedGroup Q) = 1) :
    (Quot.mk (PresRel Q) (A ++ X ++ D) : PresentedGroup Q) = Quot.mk (PresRel Q) (A ++ D) := by
  rw [← mkMul, ← mkMul, h, mul_one, mkMul]

theorem retWd {a b : Word (addGenWithDef P w).numGen} (h : PresRel (addGenWithDef P w) a b) :
    (Quot.mk (PresRel P) (a.flatMap (retS P w)) : PresentedGroup P) =
      Quot.mk (PresRel P) (b.flatMap (retS P w)) := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cancel a b g s =>
    have e : (a ++ [(g, s), (g, !s)] ++ b).flatMap (retS P w) = a.flatMap (retS P w) ++
        (retS P w (g, s) ++ retS P w (g, !s)) ++ b.flatMap (retS P w) := by simp
    rw [e, List.flatMap_append]
    apply ctxOne
    unfold retS
    by_cases hg : g.val < P.numGen
    · simp only [hg, dite_true]
      apply Quot.sound
      have := PresRel.cancel (P := P) [] [] ⟨g.val, hg⟩ s
      simpa using this
    · simp only [hg, dite_false]
      cases s
      · simp only [Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
        rw [← mkMul, ← mkInv, inv_mul_cancel]
      · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
        rw [← mkMul, ← mkInv, mul_inv_cancel]
  | rel a b r hr =>
    simp only [List.flatMap_append]
    apply ctxOne
    rcases List.mem_cons.1 hr with h | h
    · subst h
      show (Quot.mk _ (([(topG P w, true)] ++
        (invWord w).map (inclS P w)).flatMap (retS P w)) : PresentedGroup P) = 1
      have e1 : retS P w (topG P w, true) = w := by simp [retS, topG]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, e1,
        retIncl]
      rw [← mkMul, ← mkInv, mul_inv_cancel]
    · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 h
      show (Quot.mk _ ((r0.map (inclS P w)).flatMap (retS P w)) : PresentedGroup P) = 1
      rw [retIncl]
      exact (Quot.sound (relSelf hr0)).trans mkOne.symm

theorem inclWd {a b : Word P.numGen} (h : PresRel P a b) :
    PresRel (addGenWithDef P w) (a.map (inclS P w)) (b.map (inclS P w)) := by
  induction h with
  | refl _ => exact PresRel.refl _
  | symm _ ih => exact PresRel.symm ih
  | trans _ _ ih₁ ih₂ => exact PresRel.trans ih₁ ih₂
  | cancel a b g s =>
    simp only [List.map_append, List.map_cons, List.map_nil]
    exact PresRel.cancel (P := addGenWithDef P w) _ _ _ s
  | rel a b r hr =>
    simp only [List.map_append]
    exact PresRel.rel (P := addGenWithDef P w) _ _ _
      (List.mem_cons_of_mem _ (List.mem_map_of_mem hr))

theorem keyGen :
    (Quot.mk (PresRel (addGenWithDef P w)) [(topG P w, true)] :
      PresentedGroup (addGenWithDef P w)) =
      Quot.mk (PresRel (addGenWithDef P w)) (w.map (inclS P w)) := by
  have h1 : (Quot.mk (PresRel (addGenWithDef P w)) [(topG P w, true)] :
      PresentedGroup (addGenWithDef P w)) *
      (Quot.mk (PresRel (addGenWithDef P w)) (w.map (inclS P w)))⁻¹ = 1 := by
    rw [mkInv, mkMul, invMap, mkOne]
    exact Quot.sound (relSelf (P := addGenWithDef P w) List.mem_cons_self)
  exact mul_inv_eq_one.1 h1

theorem inclRet (v : Word (addGenWithDef P w).numGen) :
    (Quot.mk (PresRel (addGenWithDef P w)) (((v.flatMap (retS P w))).map (inclS P w)) :
      PresentedGroup (addGenWithDef P w)) = Quot.mk (PresRel (addGenWithDef P w)) v := by
  induction v with
  | nil => rfl
  | cons s rest ih =>
    rw [List.flatMap_cons, List.map_append, ← mkMul, ih, show s :: rest = [s] ++ rest from rfl,
      ← mkMul]
    congr 1
    unfold retS
    by_cases hg : s.1.val < P.numGen
    · simp only [hg, dite_true, List.map_cons, List.map_nil, inclS]
    · simp only [hg, dite_false]
      have hs : s.1 = topG P w := by
        apply Fin.ext
        have : s.1.val < P.numGen + 1 := s.1.isLt
        simp only [topG]; omega
      obtain ⟨g, b⟩ := s
      simp only at hs
      subst hs
      cases b
      · simp only [Bool.false_eq_true, ite_false]
        rw [← invMap, ← mkInv, ← keyGen, mkInv]
        rfl
      · simp only [ite_true]
        rw [← keyGen]

def inclMap : PresentedGroup P → PresentedGroup (addGenWithDef P w) :=
  Quot.lift (fun v => Quot.mk _ (v.map (inclS P w))) (fun _ _ h => Quot.sound (inclWd P w h))

theorem part5 :
      (∃ e : PresentedGroup P →* PresentedGroup (addGenWithDef P w), Function.Bijective e) ∧
      eulerChar (presComplex (addGenWithDef P w)) = eulerChar (presComplex P) := by
  refine ⟨⟨{ toFun := inclMap P w
             map_one' := rfl
             map_mul' := ?_ }, ?_, ?_⟩, ?_⟩
  · intro x y
    induction x using Quot.ind
    induction y using Quot.ind
    show Quot.mk _ (List.map _ (_ ++ _)) = _
    rw [List.map_append]; rfl
  · intro x y h
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    have := retWd P w (prOfMk h)
    rwa [retIncl, retIncl] at this
  · intro y
    induction y using Quot.ind with
    | _ v => exact ⟨Quot.mk _ (v.flatMap (retS P w)), inclRet P w v⟩
  · simp only [eulerChar, presComplex, addGenWithDef, List.length_map, List.length_cons]
    push_cast; ring

end addGen

end OMA.X431

namespace OMA.X431

open OMA.S_mo_431739

section paths
variable {nv ne : Nat} (src tgt : Fin ne → Fin nv)

theorem pApp {u v w : Fin nv} {p q : List (Fin ne × Bool)} (hp : IsPath src tgt u v p)
    (hq : IsPath src tgt v w q) : IsPath src tgt u w (p ++ q) := by
  induction p generalizing u with
  | nil => cases hp; exact hq
  | cons s rest ih => exact ⟨hp.1, ih hp.2⟩

theorem srcInv (s : Fin ne × Bool) : stepSrc src tgt (s.1, !s.2) = stepTgt src tgt s := by
  obtain ⟨e, b⟩ := s; cases b <;> rfl

theorem tgtInv (s : Fin ne × Bool) : stepTgt src tgt (s.1, !s.2) = stepSrc src tgt s := by
  obtain ⟨e, b⟩ := s; cases b <;> rfl

theorem pOne (s : Fin ne × Bool) : IsPath src tgt (stepSrc src tgt s) (stepTgt src tgt s) [s] :=
  ⟨rfl, rfl⟩

theorem pInv {u v : Fin nv} {p : List (Fin ne × Bool)} (hp : IsPath src tgt u v p) :
    IsPath src tgt v u (invWord p) := by
  induction p generalizing u with
  | nil => cases hp; rfl
  | cons s rest ih =>
    have h1 := ih hp.2
    have h2 : IsPath src tgt (stepTgt src tgt s) u [(s.1, !s.2)] := by
      have := pOne src tgt (s.1, !s.2)
      rwa [srcInv, tgtInv, hp.1] at this
    have := pApp src tgt h1 h2
    simpa [invWord] using this

theorem invInv (p : List (Fin ne × Bool)) : invWord (invWord p) = p := by
  simp [invWord, List.map_reverse, List.map_map, Function.comp_def]

theorem invCons (s : Fin ne × Bool) (p : List (Fin ne × Bool)) :
    invWord (s :: p) = invWord p ++ [(s.1, !s.2)] := by
  simp [invWord]

theorem invApp (p q : List (Fin ne × Bool)) : invWord (p ++ q) = invWord q ++ invWord p := by
  simp [invWord]

end paths

section tree
variable (Y : FinCW2) (v₀ : Fin Y.numVert) (T : SpanningTree Y v₀)

def gam (v : Fin Y.numVert) : List (Fin Y.numEdge × Bool) :=
  if h : v = v₀ then [] else gam (stepSrc Y.src Y.tgt (T.parentEdge v h)) ++ [T.parentEdge v h]
termination_by T.depth v
decreasing_by exact T.parentEdge_depth v h

theorem gamRoot : gam Y v₀ T v₀ = [] := by
  rw [gam, dif_pos rfl]

theorem gamStep (v : Fin Y.numVert) (h : v ≠ v₀) :
    gam Y v₀ T v = gam Y v₀ T (stepSrc Y.src Y.tgt (T.parentEdge v h)) ++ [T.parentEdge v h] := by
  rw [gam, dif_neg h]

def IsTree (e : Fin Y.numEdge) : Prop := ∃ x, ∃ hx : x ≠ v₀, (T.parentEdge x hx).1 = e

theorem gamProps : ∀ d, ∀ v, T.depth v = d →
    IsPath Y.src Y.tgt v₀ v (gam Y v₀ T v) ∧ ∀ s ∈ gam Y v₀ T v, IsTree Y v₀ T s.1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro v hd
    by_cases h : v = v₀
    · subst h; rw [gamRoot]; exact ⟨rfl, by simp⟩
    · rw [gamStep Y v₀ T v h]
      have hlt := T.parentEdge_depth v h
      obtain ⟨h1, h2⟩ := ih _ (hd ▸ hlt) _ rfl
      refine ⟨pApp _ _ h1 ⟨rfl, T.parentEdge_tgt v h⟩, fun s hs => ?_⟩
      rcases List.mem_append.1 hs with hs | hs
      · exact h2 s hs
      · rw [List.mem_singleton] at hs
        subst hs
        exact ⟨v, h, rfl⟩

theorem gamPath (v : Fin Y.numVert) : IsPath Y.src Y.tgt v₀ v (gam Y v₀ T v) :=
  (gamProps Y v₀ T _ v rfl).1

theorem gamTree (v : Fin Y.numVert) : ∀ s ∈ gam Y v₀ T v, IsTree Y v₀ T s.1 :=
  (gamProps Y v₀ T _ v rfl).2

def cls (l : List (Fin Y.numEdge × Bool)) (h : IsPath Y.src Y.tgt v₀ v₀ l) : PathGroup Y v₀ :=
  Quot.mk _ ⟨l, h⟩

theorem clsEq {l l' : List (Fin Y.numEdge × Bool)} (e : l = l') (h : IsPath Y.src Y.tgt v₀ v₀ l)
    (h' : IsPath Y.src Y.tgt v₀ v₀ l') : cls Y v₀ l h = cls Y v₀ l' h' := by
  subst e; rfl

theorem clsCancel (a b : List (Fin Y.numEdge × Bool)) (t : Fin Y.numEdge × Bool) (h1 h2) :
    cls Y v₀ (a ++ [t, (t.1, !t.2)] ++ b) h1 = cls Y v₀ (a ++ b) h2 :=
  Quot.sound (PathRel.cancel a b t.1 t.2 h1 h2)

theorem insInv (q : List (Fin Y.numEdge × Bool)) : ∀ {x y : Fin Y.numVert}
    (a b : List (Fin Y.numEdge × Bool)) (ha : IsPath Y.src Y.tgt v₀ x a)
    (hb : IsPath Y.src Y.tgt x v₀ b) (hq : IsPath Y.src Y.tgt y x q) (h1 h2),
    cls Y v₀ (a ++ invWord q ++ q ++ b) h1 = cls Y v₀ (a ++ b) h2 := by
  induction q with
  | nil => intro x y a b _ _ _ h1 h2; exact clsEq Y v₀ (by simp [invWord]) _ _
  | cons s q' ih =>
    intro x y a b ha hb hq h1 h2
    have hq' := hq.2
    have hm : IsPath Y.src Y.tgt v₀ v₀ (a ++ invWord q' ++ q' ++ b) :=
      pApp _ _ (pApp _ _ (pApp _ _ ha (pInv _ _ hq')) hq') hb
    have e1 : a ++ invWord (s :: q') ++ (s :: q') ++ b =
        (a ++ invWord q') ++ [(s.1, !s.2), ((s.1, !s.2).1, !(s.1, !s.2).2)] ++ (q' ++ b) := by
      simp [invCons]
    rw [clsEq Y v₀ e1 h1 (e1 ▸ h1), clsCancel Y v₀ _ _ _ _ (by simpa using hm)]
    rw [clsEq Y v₀ (by simp) _ hm]
    exact ih a b ha hb hq' hm h2

theorem collapse (u : Fin Y.numVert) (t : Fin Y.numEdge × Bool) (a X : List (Fin Y.numEdge × Bool))
    (ha : IsPath Y.src Y.tgt v₀ v₀ a) (hX : IsPath Y.src Y.tgt v₀ v₀ X) (h1 h2) :
    cls Y v₀ ((a ++ gam Y v₀ T u) ++ [t, (t.1, !t.2)] ++ (invWord (gam Y v₀ T u) ++ X)) h1 =
      cls Y v₀ (a ++ X) h2 := by
  have hg := gamPath Y v₀ T u
  have h3 : IsPath Y.src Y.tgt v₀ v₀ ((a ++ gam Y v₀ T u) ++ (invWord (gam Y v₀ T u) ++ X)) :=
    pApp _ _ (pApp _ _ ha hg) (pApp _ _ (pInv _ _ hg) hX)
  rw [clsCancel Y v₀ _ _ t h1 h3]
  have e : (a ++ gam Y v₀ T u) ++ (invWord (gam Y v₀ T u) ++ X) =
      a ++ invWord (invWord (gam Y v₀ T u)) ++ invWord (gam Y v₀ T u) ++ X := by
    simp [invInv]
  rw [clsEq Y v₀ e h3 (e ▸ h3)]
  exact insInv Y v₀ _ a X ha hX (pInv _ _ hg) _ h2

theorem treeStep (s : Fin Y.numEdge × Bool) (hs : IsTree Y v₀ T s.1)
    (a X : List (Fin Y.numEdge × Bool))
    (ha : IsPath Y.src Y.tgt v₀ v₀ a) (hX : IsPath Y.src Y.tgt v₀ v₀ X) (h1 h2) :
    cls Y v₀ (a ++ gam Y v₀ T (stepSrc Y.src Y.tgt s) ++ [s] ++
      invWord (gam Y v₀ T (stepTgt Y.src Y.tgt s)) ++ X) h1 = cls Y v₀ (a ++ X) h2 := by
  obtain ⟨x, hx, he⟩ := hs
  by_cases hb : (T.parentEdge x hx).2 = s.2
  · have hse : s = T.parentEdge x hx := Prod.ext he.symm hb.symm
    subst hse
    have hT := T.parentEdge_tgt x hx
    have hgx := gamStep Y v₀ T x hx
    have e : a ++ gam Y v₀ T (stepSrc Y.src Y.tgt (T.parentEdge x hx)) ++ [T.parentEdge x hx] ++
        invWord (gam Y v₀ T (stepTgt Y.src Y.tgt (T.parentEdge x hx))) ++ X =
        (a ++ gam Y v₀ T (stepSrc Y.src Y.tgt (T.parentEdge x hx))) ++
          [T.parentEdge x hx, ((T.parentEdge x hx).1, !(T.parentEdge x hx).2)] ++
          (invWord (gam Y v₀ T (stepSrc Y.src Y.tgt (T.parentEdge x hx))) ++ X) := by
      rw [hT, hgx, invApp]; simp [invWord]
    rw [clsEq Y v₀ e h1 (e ▸ h1)]
    exact collapse Y v₀ T _ _ a X ha hX _ h2
  · have hse : s = ((T.parentEdge x hx).1, !(T.parentEdge x hx).2) := by
      refine Prod.ext he.symm ?_
      show s.2 = !(T.parentEdge x hx).2
      cases h : s.2 <;> cases h' : (T.parentEdge x hx).2 <;> simp_all
    subst hse
    have hT := T.parentEdge_tgt x hx
    have hgx := gamStep Y v₀ T x hx
    rw [srcInv, tgtInv] at h1
    have e : a ++ gam Y v₀ T (stepTgt Y.src Y.tgt (T.parentEdge x hx)) ++
        [((T.parentEdge x hx).1, !(T.parentEdge x hx).2)] ++
        invWord (gam Y v₀ T (stepSrc Y.src Y.tgt (T.parentEdge x hx))) ++ X =
        (a ++ gam Y v₀ T (stepSrc Y.src Y.tgt (T.parentEdge x hx))) ++
          [T.parentEdge x hx, ((T.parentEdge x hx).1, !(T.parentEdge x hx).2)] ++
          (invWord (gam Y v₀ T (stepSrc Y.src Y.tgt (T.parentEdge x hx))) ++ X) := by
      rw [hT, hgx]; simp
    have e0 : a ++ gam Y v₀ T (stepSrc Y.src Y.tgt ((T.parentEdge x hx).1, !(T.parentEdge x hx).2)) ++
        [((T.parentEdge x hx).1, !(T.parentEdge x hx).2)] ++
        invWord (gam Y v₀ T (stepTgt Y.src Y.tgt ((T.parentEdge x hx).1, !(T.parentEdge x hx).2))) ++ X =
        a ++ gam Y v₀ T (stepTgt Y.src Y.tgt (T.parentEdge x hx)) ++
        [((T.parentEdge x hx).1, !(T.parentEdge x hx).2)] ++
        invWord (gam Y v₀ T (stepSrc Y.src Y.tgt (T.parentEdge x hx))) ++ X := by
      rw [srcInv, tgtInv]
    rw [clsEq Y v₀ e0 _ h1, clsEq Y v₀ e h1 (e ▸ h1)]
    exact collapse Y v₀ T _ _ a X ha hX _ h2

open Classical in
noncomputable def kk : Nat := Fintype.card {e : Fin Y.numEdge // ¬ IsTree Y v₀ T e}

open Classical in
noncomputable def nu : {e : Fin Y.numEdge // ¬ IsTree Y v₀ T e} ≃ Fin (kk Y v₀ T) :=
  Fintype.equivFin _

open Classical in
noncomputable def delS (s : Fin Y.numEdge × Bool) : List (Fin (kk Y v₀ T) × Bool) :=
  if h : IsTree Y v₀ T s.1 then [] else [(nu Y v₀ T ⟨s.1, h⟩, s.2)]

noncomputable def del (l : List (Fin Y.numEdge × Bool)) : List (Fin (kk Y v₀ T) × Bool) :=
  l.flatMap (delS Y v₀ T)

theorem delSTree (s : Fin Y.numEdge × Bool) (h : IsTree Y v₀ T s.1) : delS Y v₀ T s = [] := by
  unfold delS; rw [dif_pos h]

theorem delSNon (s : Fin Y.numEdge × Bool) (h : ¬ IsTree Y v₀ T s.1) :
    delS Y v₀ T s = [(nu Y v₀ T ⟨s.1, h⟩, s.2)] := by
  unfold delS; rw [dif_neg h]

theorem delApp (p q : List (Fin Y.numEdge × Bool)) :
    del Y v₀ T (p ++ q) = del Y v₀ T p ++ del Y v₀ T q := List.flatMap_append

theorem delNil (l : List (Fin Y.numEdge × Bool)) (h : ∀ s ∈ l, IsTree Y v₀ T s.1) :
    del Y v₀ T l = [] := by
  induction l with
  | nil => rfl
  | cons s rest ih =>
    show delS Y v₀ T s ++ del Y v₀ T rest = []
    rw [delSTree Y v₀ T s (h s List.mem_cons_self), ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]
    rfl

theorem invTree (l : List (Fin Y.numEdge × Bool)) (h : ∀ s ∈ l, IsTree Y v₀ T s.1) :
    ∀ s ∈ invWord l, IsTree Y v₀ T s.1 := by
  intro s hs
  simp only [invWord, List.mem_map, List.mem_reverse] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  exact h t ht

noncomputable def gl (x : Fin (kk Y v₀ T) × Bool) : List (Fin Y.numEdge × Bool) :=
  gam Y v₀ T (stepSrc Y.src Y.tgt (((nu Y v₀ T).symm x.1).1, x.2)) ++
    [(((nu Y v₀ T).symm x.1).1, x.2)] ++
    invWord (gam Y v₀ T (stepTgt Y.src Y.tgt (((nu Y v₀ T).symm x.1).1, x.2)))

noncomputable def gw (w : List (Fin (kk Y v₀ T) × Bool)) : List (Fin Y.numEdge × Bool) :=
  w.flatMap (gl Y v₀ T)

theorem glPath (x : Fin (kk Y v₀ T) × Bool) : IsPath Y.src Y.tgt v₀ v₀ (gl Y v₀ T x) :=
  pApp _ _ (pApp _ _ (gamPath Y v₀ T _) (pOne _ _ _)) (pInv _ _ (gamPath Y v₀ T _))

theorem gwPath (w : List (Fin (kk Y v₀ T) × Bool)) : IsPath Y.src Y.tgt v₀ v₀ (gw Y v₀ T w) := by
  induction w with
  | nil => rfl
  | cons x rest ih => exact pApp _ _ (glPath Y v₀ T x) ih

theorem gwApp (p q : List (Fin (kk Y v₀ T) × Bool)) :
    gw Y v₀ T (p ++ q) = gw Y v₀ T p ++ gw Y v₀ T q := List.flatMap_append

theorem delGl (x : Fin (kk Y v₀ T) × Bool) : del Y v₀ T (gl Y v₀ T x) = [x] := by
  unfold gl
  rw [delApp, delApp, delNil Y v₀ T _ (gamTree Y v₀ T _),
    delNil Y v₀ T _ (invTree Y v₀ T _ (gamTree Y v₀ T _))]
  show [] ++ (delS Y v₀ T _ ++ []) ++ [] = [x]
  rw [delSNon Y v₀ T _ ((nu Y v₀ T).symm x.1).2]
  simp

theorem delGw (w : List (Fin (kk Y v₀ T) × Bool)) : del Y v₀ T (gw Y v₀ T w) = w := by
  induction w with
  | nil => rfl
  | cons x rest ih =>
    show del Y v₀ T (gl Y v₀ T x ++ gw Y v₀ T rest) = x :: rest
    rw [delApp, delGl, ih]; rfl

theorem tele (p : List (Fin Y.numEdge × Bool)) : ∀ {u v : Fin Y.numVert}
    (hp : IsPath Y.src Y.tgt u v p) (a b : List (Fin Y.numEdge × Bool))
    (ha : IsPath Y.src Y.tgt v₀ v₀ a) (hb : IsPath Y.src Y.tgt v₀ v₀ b) (h1 h2),
    cls Y v₀ (a ++ gam Y v₀ T u ++ p ++ invWord (gam Y v₀ T v) ++ b) h1 =
      cls Y v₀ (a ++ gw Y v₀ T (del Y v₀ T p) ++ b) h2 := by
  induction p with
  | nil =>
    intro u v hp a b ha hb h1 h2
    cases hp
    have e : a ++ gam Y v₀ T u ++ [] ++ invWord (gam Y v₀ T u) ++ b =
        a ++ invWord (invWord (gam Y v₀ T u)) ++ invWord (gam Y v₀ T u) ++ b := by simp [invInv]
    have h3 : IsPath Y.src Y.tgt v₀ v₀ (a ++ b) := pApp _ _ ha hb
    rw [clsEq Y v₀ e h1 (e ▸ h1), insInv Y v₀ _ a b ha hb (pInv _ _ (gamPath Y v₀ T u)) _ h3]
    exact clsEq Y v₀ (by simp [del, gw]) _ _
  | cons s rest ih =>
    intro u v hp a b ha hb h1 h2
    obtain ⟨rfl, hrest⟩ := hp
    have gS := gamPath Y v₀ T (stepSrc Y.src Y.tgt s)
    have gT := gamPath Y v₀ T (stepTgt Y.src Y.tgt s)
    have gV := gamPath Y v₀ T v
    have hb' : IsPath Y.src Y.tgt (stepTgt Y.src Y.tgt s) v₀ (rest ++ invWord (gam Y v₀ T v) ++ b) :=
      pApp _ _ (pApp _ _ hrest (pInv _ _ gV)) hb
    have ha' : IsPath Y.src Y.tgt v₀ (stepTgt Y.src Y.tgt s) (a ++ gam Y v₀ T (stepSrc Y.src Y.tgt s) ++ [s]) :=
      pApp _ _ (pApp _ _ ha gS) (pOne _ _ s)
    have e1 : a ++ gam Y v₀ T (stepSrc Y.src Y.tgt s) ++ s :: rest ++ invWord (gam Y v₀ T v) ++ b =
        (a ++ gam Y v₀ T (stepSrc Y.src Y.tgt s) ++ [s]) ++ (rest ++ invWord (gam Y v₀ T v) ++ b) := by
      simp
    have h3 := pApp _ _ ha' hb'
    have h4 : IsPath Y.src Y.tgt v₀ v₀ ((a ++ gam Y v₀ T (stepSrc Y.src Y.tgt s) ++ [s]) ++
        invWord (gam Y v₀ T (stepTgt Y.src Y.tgt s)) ++ gam Y v₀ T (stepTgt Y.src Y.tgt s) ++
        (rest ++ invWord (gam Y v₀ T v) ++ b)) :=
      pApp _ _ (pApp _ _ (pApp _ _ ha' (pInv _ _ gT)) gT) hb'
    rw [clsEq Y v₀ e1 h1 h3, ← insInv Y v₀ _ _ _ ha' hb' gT h4 h3]
    by_cases ht : IsTree Y v₀ T s.1
    · have hX : IsPath Y.src Y.tgt v₀ v₀
          (gam Y v₀ T (stepTgt Y.src Y.tgt s) ++ rest ++ invWord (gam Y v₀ T v) ++ b) :=
        pApp _ _ (pApp _ _ (pApp _ _ gT hrest) (pInv _ _ gV)) hb
      have e2 : (a ++ gam Y v₀ T (stepSrc Y.src Y.tgt s) ++ [s]) ++
          invWord (gam Y v₀ T (stepTgt Y.src Y.tgt s)) ++ gam Y v₀ T (stepTgt Y.src Y.tgt s) ++
          (rest ++ invWord (gam Y v₀ T v) ++ b) =
          a ++ gam Y v₀ T (stepSrc Y.src Y.tgt s) ++ [s] ++
          invWord (gam Y v₀ T (stepTgt Y.src Y.tgt s)) ++
          (gam Y v₀ T (stepTgt Y.src Y.tgt s) ++ rest ++ invWord (gam Y v₀ T v) ++ b) := by simp
      have h5 := pApp _ _ ha hX
      rw [clsEq Y v₀ e2 h4 (e2 ▸ h4), treeStep Y v₀ T s ht a _ ha hX _ h5]
      have e3 : a ++ (gam Y v₀ T (stepTgt Y.src Y.tgt s) ++ rest ++ invWord (gam Y v₀ T v) ++ b) =
          a ++ gam Y v₀ T (stepTgt Y.src Y.tgt s) ++ rest ++ invWord (gam Y v₀ T v) ++ b := by simp
      rw [clsEq Y v₀ e3 h5 (e3 ▸ h5), ih hrest a b ha hb _ (pApp _ _ (pApp _ _ ha (gwPath _ _ _ _)) hb)]
      have e4 : del Y v₀ T (s :: rest) = del Y v₀ T rest := by
        show delS Y v₀ T s ++ del Y v₀ T rest = _
        rw [delSTree Y v₀ T s ht]; rfl
      exact clsEq Y v₀ (by rw [e4]) _ _
    · have hgl : gl Y v₀ T (nu Y v₀ T ⟨s.1, ht⟩, s.2) = gam Y v₀ T (stepSrc Y.src Y.tgt s) ++ [s] ++
          invWord (gam Y v₀ T (stepTgt Y.src Y.tgt s)) := by
        unfold gl
        simp only [Equiv.symm_apply_apply]
      have ha2 : IsPath Y.src Y.tgt v₀ v₀ (a ++ gl Y v₀ T (nu Y v₀ T ⟨s.1, ht⟩, s.2)) :=
        pApp _ _ ha (glPath _ _ _ _)
      have e2 : (a ++ gam Y v₀ T (stepSrc Y.src Y.tgt s) ++ [s]) ++
          invWord (gam Y v₀ T (stepTgt Y.src Y.tgt s)) ++ gam Y v₀ T (stepTgt Y.src Y.tgt s) ++
          (rest ++ invWord (gam Y v₀ T v) ++ b) =
          (a ++ gl Y v₀ T (nu Y v₀ T ⟨s.1, ht⟩, s.2)) ++ gam Y v₀ T (stepTgt Y.src Y.tgt s) ++ rest ++
          invWord (gam Y v₀ T v) ++ b := by rw [hgl]; simp
      rw [clsEq Y v₀ e2 h4 (e2 ▸ h4),
        ih hrest _ b ha2 hb _ (pApp _ _ (pApp _ _ ha2 (gwPath _ _ _ _)) hb)]
      have e4 : del Y v₀ T (s :: rest) = (nu Y v₀ T ⟨s.1, ht⟩, s.2) :: del Y v₀ T rest := by
        show delS Y v₀ T s ++ del Y v₀ T rest = _
        rw [delSNon Y v₀ T s ht]; rfl
      refine clsEq Y v₀ ?_ _ _
      rw [e4]
      show _ = a ++ (gl Y v₀ T _ ++ gw Y v₀ T _) ++ b
      simp

theorem teleClosed (p : ClosedPath Y v₀) :
    (Quot.mk _ p : PathGroup Y v₀) = cls Y v₀ (gw Y v₀ T (del Y v₀ T p.1)) (gwPath _ _ _ _) := by
  have e1 : [] ++ gam Y v₀ T v₀ ++ p.1 ++ invWord (gam Y v₀ T v₀) ++ [] = p.1 := by
    rw [gamRoot]; simp [invWord]
  have e2 : [] ++ gw Y v₀ T (del Y v₀ T p.1) ++ [] = gw Y v₀ T (del Y v₀ T p.1) := by simp
  have h := tele Y v₀ T p.1 p.2 [] [] rfl rfl (e1.symm ▸ p.2) (e2.symm ▸ gwPath Y v₀ T _)
  rw [clsEq Y v₀ e1 _ p.2, clsEq Y v₀ e2 _ (gwPath Y v₀ T _)] at h
  exact h

noncomputable abbrev presOf : FinPresentation := ⟨kk Y v₀ T, Y.cells2.map (fun c => del Y v₀ T c.2)⟩

theorem wd {w w' : Word (presOf Y v₀ T).numGen} (h : PresRel (presOf Y v₀ T) w w') :
    cls Y v₀ (gw Y v₀ T w) (gwPath Y v₀ T w) = cls Y v₀ (gw Y v₀ T w') (gwPath Y v₀ T w') := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cancel w1 w2 j b =>
    let s : Fin Y.numEdge × Bool := (((nu Y v₀ T).symm j).1, b)
    have hp : IsPath Y.src Y.tgt (stepSrc Y.src Y.tgt s) (stepSrc Y.src Y.tgt s) [s, (s.1, !s.2)] :=
      ⟨rfl, srcInv _ _ s, tgtInv _ _ s⟩
    have hd : del Y v₀ T [s, (s.1, !s.2)] = [(j, b), (j, !b)] := by
      show delS Y v₀ T s ++ (delS Y v₀ T (s.1, !s.2) ++ []) = _
      rw [delSNon Y v₀ T s ((nu Y v₀ T).symm j).2, delSNon Y v₀ T (s.1, !s.2) ((nu Y v₀ T).symm j).2]
      simp [s]
    have ha := gwPath Y v₀ T w1
    have hb := gwPath Y v₀ T w2
    have h3 : IsPath Y.src Y.tgt v₀ v₀ (gw Y v₀ T w1 ++ gam Y v₀ T (stepSrc Y.src Y.tgt s) ++
        [s, (s.1, !s.2)] ++ invWord (gam Y v₀ T (stepSrc Y.src Y.tgt s)) ++ gw Y v₀ T w2) :=
      pApp _ _ (pApp _ _ (pApp _ _ (pApp _ _ ha (gamPath _ _ _ _)) hp) (pInv _ _ (gamPath _ _ _ _))) hb
    have t := tele Y v₀ T _ hp _ _ ha hb h3
      (pApp _ _ (pApp _ _ ha (gwPath _ _ _ _)) hb)
    rw [hd] at t
    have e1 : gw Y v₀ T (w1 ++ [(j, b), (j, !b)] ++ w2) =
        gw Y v₀ T w1 ++ gw Y v₀ T [(j, b), (j, !b)] ++ gw Y v₀ T w2 := by simp [gw]
    rw [clsEq Y v₀ e1 _ (e1 ▸ gwPath Y v₀ T _), ← t]
    have e2 : gw Y v₀ T w1 ++ gam Y v₀ T (stepSrc Y.src Y.tgt s) ++
        [s, (s.1, !s.2)] ++ invWord (gam Y v₀ T (stepSrc Y.src Y.tgt s)) ++ gw Y v₀ T w2 =
        (gw Y v₀ T w1 ++ gam Y v₀ T (stepSrc Y.src Y.tgt s)) ++ [s, (s.1, !s.2)] ++
        (invWord (gam Y v₀ T (stepSrc Y.src Y.tgt s)) ++ gw Y v₀ T w2) := by simp
    have h4 := pApp _ _ ha hb
    rw [clsEq Y v₀ e2 h3 (e2 ▸ h3), collapse Y v₀ T _ s _ _ ha hb _ h4]
    exact clsEq Y v₀ (by simp [gw]) _ _
  | rel w1 w2 r hr =>
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hr
    have hp := Y.cells2_valid c hc
    have ha := gwPath Y v₀ T w1
    have hb := gwPath Y v₀ T w2
    have gC := gamPath Y v₀ T c.1
    have h3 : IsPath Y.src Y.tgt v₀ v₀ (gw Y v₀ T w1 ++ gam Y v₀ T c.1 ++ c.2 ++
        invWord (gam Y v₀ T c.1) ++ gw Y v₀ T w2) :=
      pApp _ _ (pApp _ _ (pApp _ _ (pApp _ _ ha gC) hp) (pInv _ _ gC)) hb
    have t := tele Y v₀ T _ hp _ _ ha hb h3 (pApp _ _ (pApp _ _ ha (gwPath _ _ _ _)) hb)
    have e1 : gw Y v₀ T (w1 ++ del Y v₀ T c.2 ++ w2) =
        gw Y v₀ T w1 ++ gw Y v₀ T (del Y v₀ T c.2) ++ gw Y v₀ T w2 := by simp [gw]
    rw [clsEq Y v₀ e1 _ (e1 ▸ gwPath Y v₀ T _), ← t]
    have e2 : gw Y v₀ T w1 ++ gam Y v₀ T c.1 ++ c.2 ++ invWord (gam Y v₀ T c.1) ++ gw Y v₀ T w2 =
        (gw Y v₀ T w1 ++ gam Y v₀ T c.1) ++ c.2 ++ (invWord (gam Y v₀ T c.1) ++ gw Y v₀ T w2) := by
      simp
    have h5 : IsPath Y.src Y.tgt v₀ v₀
        ((gw Y v₀ T w1 ++ gam Y v₀ T c.1) ++ (invWord (gam Y v₀ T c.1) ++ gw Y v₀ T w2)) :=
      pApp _ _ (pApp _ _ ha gC) (pApp _ _ (pInv _ _ gC) hb)
    rw [clsEq Y v₀ e2 h3 (e2 ▸ h3)]
    rw [show cls Y v₀ _ (e2 ▸ h3) = cls Y v₀ _ h5 from Quot.sound (PathRel.cell _ _ c hc _ h5)]
    have e3 : (gw Y v₀ T w1 ++ gam Y v₀ T c.1) ++ (invWord (gam Y v₀ T c.1) ++ gw Y v₀ T w2) =
        gw Y v₀ T w1 ++ invWord (invWord (gam Y v₀ T c.1)) ++ invWord (gam Y v₀ T c.1) ++
          gw Y v₀ T w2 := by simp [invInv]
    rw [clsEq Y v₀ e3 h5 (e3 ▸ h5), insInv Y v₀ _ _ _ ha hb (pInv _ _ gC) _ (pApp _ _ ha hb)]
    exact clsEq Y v₀ (by simp [gw]) _ _

theorem delWd {p q : ClosedPath Y v₀} (h : PathRel Y v₀ p q) :
    PresRel (presOf Y v₀ T) (del Y v₀ T p.1) (del Y v₀ T q.1) := by
  induction h with
  | refl _ => exact PresRel.refl _
  | symm _ ih => exact PresRel.symm ih
  | trans _ _ ih₁ ih₂ => exact PresRel.trans ih₁ ih₂
  | cancel p1 p2 e b _ _ =>
    show PresRel (presOf Y v₀ T) (del Y v₀ T (p1 ++ [(e, b), (e, !b)] ++ p2)) (del Y v₀ T (p1 ++ p2))
    rw [delApp, delApp, delApp]
    by_cases ht : IsTree Y v₀ T e
    · have : del Y v₀ T [(e, b), (e, !b)] = [] := delNil Y v₀ T _ (by simp [ht])
      rw [this, List.append_nil]
      exact PresRel.refl _
    · have : del Y v₀ T [(e, b), (e, !b)] = [(nu Y v₀ T ⟨e, ht⟩, b), (nu Y v₀ T ⟨e, ht⟩, !b)] := by
        show delS Y v₀ T (e, b) ++ (delS Y v₀ T (e, !b) ++ []) = _
        rw [delSNon Y v₀ T (e, b) ht, delSNon Y v₀ T (e, !b) ht]; rfl
      rw [this]
      exact PresRel.cancel _ _ _ _
  | cell p1 p2 c hc _ _ =>
    show PresRel (presOf Y v₀ T) (del Y v₀ T (p1 ++ c.2 ++ p2)) (del Y v₀ T (p1 ++ p2))
    rw [delApp, delApp, delApp]
    exact PresRel.rel _ _ _ (List.mem_map_of_mem hc)

noncomputable def delMap : PathGroup Y v₀ → PresentedGroup (presOf Y v₀ T) :=
  Quot.lift (fun p => Quot.mk _ (del Y v₀ T p.1)) (fun _ _ h => Quot.sound (delWd Y v₀ T h))

theorem countEdges : kk Y v₀ T + (Y.numVert - 1) = Y.numEdge := by
  classical
  have h1 : kk Y v₀ T = Y.numEdge - Fintype.card {e : Fin Y.numEdge // IsTree Y v₀ T e} := by
    unfold kk
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
  have h2 : Fintype.card {e : Fin Y.numEdge // IsTree Y v₀ T e} =
      Fintype.card {v : Fin Y.numVert // v ≠ v₀} := by
    symm
    apply Fintype.card_of_bijective (f := fun v => ⟨(T.parentEdge v.1 v.2).1, v.1, v.2, rfl⟩)
    refine ⟨fun v w h => ?_, fun e => ?_⟩
    · have he : (T.parentEdge v.1 v.2).1 = (T.parentEdge w.1 w.2).1 := congrArg Subtype.val h
      apply Subtype.ext
      by_cases hb : (T.parentEdge v.1 v.2).2 = (T.parentEdge w.1 w.2).2
      · have := Prod.ext he hb
        rw [← T.parentEdge_tgt v.1 v.2, ← T.parentEdge_tgt w.1 w.2, this]
      · exfalso
        have hb' : (T.parentEdge w.1 w.2) = ((T.parentEdge v.1 v.2).1, !(T.parentEdge v.1 v.2).2) := by
          refine Prod.ext he.symm ?_
          show (T.parentEdge w.1 w.2).2 = !(T.parentEdge v.1 v.2).2
          cases h1 : (T.parentEdge w.1 w.2).2 <;> cases h2 : (T.parentEdge v.1 v.2).2 <;> simp_all
        have d1 := T.parentEdge_depth v.1 v.2
        have d2 := T.parentEdge_depth w.1 w.2
        have t1 := T.parentEdge_tgt v.1 v.2
        have t2 := T.parentEdge_tgt w.1 w.2
        rw [hb', srcInv, t1] at d2
        rw [hb', tgtInv] at t2
        rw [t2] at d1
        omega
    · obtain ⟨e, x, hx, rfl⟩ := e
      exact ⟨⟨x, hx⟩, rfl⟩
  have h3 : Fintype.card {v : Fin Y.numVert // v ≠ v₀} = Y.numVert - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  have h4 : Fintype.card {e : Fin Y.numEdge // IsTree Y v₀ T e} ≤ Y.numEdge := by
    have := Fintype.card_subtype_le (fun e : Fin Y.numEdge => IsTree Y v₀ T e)
    rwa [Fintype.card_fin] at this
  omega

end tree

theorem part1 (Y : FinCW2) (v₀ : Fin Y.numVert) (T : SpanningTree Y v₀) :
      ∃ P : FinPresentation,
        (∃ e : PathGroup Y v₀ →* PresentedGroup P, Function.Bijective e) ∧
        eulerChar (presComplex P) = eulerChar Y ∧
        P.numGen + (Y.numVert - 1) = Y.numEdge ∧
        P.relators.length = Y.cells2.length := by
  have hc := countEdges Y v₀ T
  have hV : 0 < Y.numVert := Fin.pos v₀
  refine ⟨presOf Y v₀ T, ?_, ?_, hc, by simp⟩
  swap
  · simp only [eulerChar, presComplex, presOf, List.length_map]
    omega
  letI : Group (PresentedGroup (presOf Y v₀ T)) := instGroupPresentedGroup _
  refine ⟨{ toFun := delMap Y v₀ T, map_one' := rfl, map_mul' := ?_ }, ?_, ?_⟩
  · intro x y
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    show Quot.mk _ (del Y v₀ T (p.1 ++ q.1)) = Quot.mk _ (del Y v₀ T p.1 ++ del Y v₀ T q.1)
    rw [delApp]
  · intro x y h
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    have h1 := wd Y v₀ T (prOfMk h)
    rw [teleClosed Y v₀ T p, teleClosed Y v₀ T q]
    exact h1
  · intro y
    induction y using Quot.ind with | _ w =>
    refine ⟨cls Y v₀ (gw Y v₀ T w) (gwPath Y v₀ T w), ?_⟩
    show Quot.mk _ (del Y v₀ T (gw Y v₀ T w)) = _
    rw [delGw]

end OMA.X431

theorem OMA.solution : type_of% @OMA.S_mo_431739.main :=
  ⟨OMA.X431.part1, OMA.X431.part2, OMA.X431.part3, OMA.X431.part4, OMA.X431.part5⟩
