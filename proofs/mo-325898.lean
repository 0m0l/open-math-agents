import OMAStatements.S_mo_325898
import Mathlib.Algebra.Group.Basic

namespace W24G
open OMA.S_mo_325898

section Gen
variable {A : Type} [DecidableEq A] (ι : A → A)

def gC (a : A) : List A → List A
  | [] => [a]
  | b :: rest => if b = ι a then rest else a :: b :: rest

def gR : List A → List A
  | [] => []
  | a :: rest => gC ι a (gR rest)

def gRed : List A → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => b ≠ ι a ∧ gRed (b :: rest)

def gRev (w : List A) : List A := (w.map ι).reverse

theorem gC_red (a : A) (l : List A) (h : gRed ι l) : gRed ι (gC ι a l) := by
  cases l with
  | nil => trivial
  | cons b rest =>
    simp only [gC]
    split
    · cases rest with
      | nil => trivial
      | cons _ _ => exact h.2
    · exact ⟨‹_›, h⟩

theorem gR_red (l : List A) : gRed ι (gR ι l) := by
  induction l with
  | nil => trivial
  | cons a rest ih => exact gC_red ι a _ ih

theorem gR_of_red : ∀ (l : List A), gRed ι l → gR ι l = l
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: tl, h => by
    have h2 : gR ι (b :: tl) = b :: tl := gR_of_red (b :: tl) h.2
    show gC ι a (gR ι (b :: tl)) = a :: b :: tl
    rw [h2]
    simp only [gC]
    rw [if_neg h.1]

theorem gR_idem (l : List A) : gR ι (gR ι l) = gR ι l := gR_of_red ι _ (gR_red ι l)

variable {ι}
variable (hι : ∀ a, ι (ι a) = a)
include hι

theorem gR_cancel (u v : List A) (a : A) : gR ι (u ++ a :: ι a :: v) = gR ι (u ++ v) := by
  induction u with
  | nil =>
    simp only [List.nil_append]
    show gC ι a (gC ι (ι a) (gR ι v)) = gR ι v
    have hred := gR_red ι v
    generalize gR ι v = r at hred ⊢
    cases r with
    | nil => simp [gC]
    | cons c tl =>
      by_cases hc : c = a
      · subst hc
        have e1 : gC ι (ι c) (c :: tl) = tl := by simp [gC, hι]
        rw [e1]
        cases tl with
        | nil => rfl
        | cons d tl2 =>
          have hd : d ≠ ι c := hred.1
          simp [gC, hd]
      · have e1 : gC ι (ι a) (c :: tl) = ι a :: c :: tl := by simp [gC, hι, hc]
        rw [e1]
        simp [gC]
  | cons b u ih =>
    simp only [List.cons_append]
    show gC ι b (gR ι (u ++ a :: ι a :: v)) = gC ι b (gR ι (u ++ v))
    rw [ih]

theorem gR_append_right (u v : List A) : gR ι (u ++ v) = gR ι (u ++ gR ι v) := by
  induction u with
  | nil => exact (gR_idem ι v).symm
  | cons a u ih =>
    show gC ι a (gR ι (u ++ v)) = gC ι a (gR ι (u ++ gR ι v))
    rw [ih]

theorem gR_cons_gC (a : A) (w v : List A) : gR ι (a :: (w ++ v)) = gR ι (gC ι a w ++ v) := by
  cases w with
  | nil => rfl
  | cons b rest =>
    by_cases hb : b = ι a
    · subst hb
      have e : gC ι a (ι a :: rest) = rest := by simp [gC]
      rw [e]
      exact gR_cancel hι [] (rest ++ v) a
    · have e : gC ι a (b :: rest) = a :: b :: rest := by simp [gC, hb]
      rw [e]; rfl

theorem gR_append_left (u v : List A) : gR ι (u ++ v) = gR ι (gR ι u ++ v) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    show gC ι a (gR ι (u ++ v)) = gR ι (gC ι a (gR ι u) ++ v)
    rw [ih, ← gR_cons_gC hι]
    rfl

theorem gR_append_both (u v : List A) : gR ι (u ++ v) = gR ι (gR ι u ++ gR ι v) := by
  rw [gR_append_left hι, gR_append_right hι]

theorem gRev_cons (a : A) (w : List A) : gRev ι (a :: w) = gRev ι w ++ [ι a] := by
  simp [gRev]

theorem gR_rev (w : List A) : gR ι (gRev ι (gR ι w)) = gR ι (gRev ι w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have key : ∀ r : List A, gR ι (gRev ι (gC ι a r)) = gR ι (gRev ι (a :: r)) := by
      intro r
      cases r with
      | nil => rfl
      | cons b rest =>
        by_cases hb : b = ι a
        · subst hb
          have e : gC ι a (ι a :: rest) = rest := by simp [gC]
          rw [e, gRev_cons hι, gRev_cons hι, hι, List.append_assoc]
          have := gR_cancel hι (gRev ι rest) [] a
          simp only [List.append_nil] at this
          rw [← this]; rfl
        · have e : gC ι a (b :: rest) = a :: b :: rest := by simp [gC, hb]
          rw [e]
    show gR ι (gRev ι (gC ι a (gR ι w))) = gR ι (gRev ι (a :: w))
    rw [key, gRev_cons hι, gRev_cons hι, gR_append_left hι, ih, ← gR_append_left hι]

end Gen


section Paths
variable {G : DualGraph}

theorem oe_rev_rev (e : OrientedEdge G) : e.rev.rev = e := by
  cases e with
  | mk _ f => cases f <;> rfl

theorem oe_rev_start (e : OrientedEdge G) : e.rev.start = e.finish := by
  cases e with
  | mk _ f => cases f <;> rfl

theorem oe_rev_finish (e : OrientedEdge G) : e.rev.finish = e.start := by
  cases e with
  | mk _ f => cases f <;> rfl

theorem cR_eq (e : OrientedEdge G) (l : List (OrientedEdge G)) :
    consReduce e l = gC OrientedEdge.rev e l := by
  cases l <;> rfl

theorem rP_eq (l : List (OrientedEdge G)) : reducePath l = gR OrientedEdge.rev l := by
  induction l with
  | nil => rfl
  | cons e rest ih => simp only [reducePath, gR, ih, cR_eq]

theorem isRed_iff : ∀ l : List (OrientedEdge G), IsReduced l ↔ gRed OrientedEdge.rev l
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | a :: b :: rest => by
    simp only [IsReduced, gRed]
    rw [isRed_iff (b :: rest)]

theorem revPath_eq (p : List (OrientedEdge G)) : revPath p = gRev OrientedEdge.rev p := rfl

theorem revPath_append (p q : List (OrientedEdge G)) :
    revPath (p ++ q) = revPath q ++ revPath p := by
  simp [revPath]

theorem revPath_cons (e : OrientedEdge G) (p : List (OrientedEdge G)) :
    revPath (e :: p) = revPath p ++ [e.rev] := by
  simp [revPath]

theorem revPath_revPath (p : List (OrientedEdge G)) : revPath (revPath p) = p := by
  induction p with
  | nil => rfl
  | cons e p ih => rw [revPath_cons, revPath_append, ih]; simp [revPath, oe_rev_rev]

theorem walk_append {u w v : Fin G.numV} {p q : List (OrientedEdge G)}
    (hp : IsWalk G u w p) (hq : IsWalk G w v q) : IsWalk G u v (p ++ q) := by
  induction p generalizing u with
  | nil => cases hp; exact hq
  | cons e rest ih => exact ⟨hp.1, ih hp.2⟩

theorem walk_rev {u v : Fin G.numV} {p : List (OrientedEdge G)} (hp : IsWalk G u v p) :
    IsWalk G v u (revPath p) := by
  induction p generalizing u with
  | nil => cases hp; rfl
  | cons e rest ih =>
    rw [revPath_cons]
    refine walk_append (ih hp.2) ⟨oe_rev_start e, ?_⟩
    show e.rev.finish = u
    rw [oe_rev_finish]; exact hp.1

theorem phL {a₁ a₂ : List (OrientedEdge G)} (b : List (OrientedEdge G))
    (h : PathHomotopic G a₁ a₂) : PathHomotopic G (a₁ ++ b) (a₂ ++ b) := by
  induction h with
  | rel hxy =>
    cases hxy with
    | cancel p q e =>
      have h1 : (p ++ e :: e.rev :: q) ++ b = p ++ e :: e.rev :: (q ++ b) := by
        simp [List.append_assoc]
      rw [h1, List.append_assoc]
      exact PathHomotopic.rel (.cancel p (q ++ b) e)
  | refl _ => exact PathHomotopic.refl _
  | symm _ ih => exact PathHomotopic.symm ih
  | trans _ _ ih1 ih2 => exact PathHomotopic.trans ih1 ih2

theorem phR (a : List (OrientedEdge G)) {b₁ b₂ : List (OrientedEdge G)}
    (h : PathHomotopic G b₁ b₂) : PathHomotopic G (a ++ b₁) (a ++ b₂) := by
  induction h with
  | rel hxy =>
    cases hxy with
    | cancel p q e =>
      have h1 : a ++ (p ++ e :: e.rev :: q) = (a ++ p) ++ e :: e.rev :: q := by
        simp [List.append_assoc]
      rw [h1, ← List.append_assoc]
      exact PathHomotopic.rel (.cancel (a ++ p) q e)
  | refl _ => exact PathHomotopic.refl _
  | symm _ ih => exact PathHomotopic.symm ih
  | trans _ _ ih1 ih2 => exact PathHomotopic.trans ih1 ih2

theorem ph_cancel (p q : List (OrientedEdge G)) (e : OrientedEdge G) :
    PathHomotopic G (p ++ e :: e.rev :: q) (p ++ q) :=
  PathHomotopic.rel (.cancel p q e)

theorem ph_self_rev (p : List (OrientedEdge G)) : PathHomotopic G (p ++ revPath p) [] := by
  induction p with
  | nil => exact PathHomotopic.refl _
  | cons e p ih =>
    rw [revPath_cons]
    have h1 : (e :: p) ++ (revPath p ++ [e.rev]) = [e] ++ ((p ++ revPath p) ++ [e.rev]) := by
      simp [List.append_assoc]
    rw [h1]
    refine PathHomotopic.trans (phR [e] (phL [e.rev] ih)) ?_
    exact ph_cancel [] [] e

theorem ph_rev_self (p : List (OrientedEdge G)) : PathHomotopic G (revPath p ++ p) [] := by
  have := ph_self_rev (revPath p)
  rwa [revPath_revPath] at this

theorem ph_red (p : List (OrientedEdge G)) : PathHomotopic G (reducePath p) p := by
  induction p with
  | nil => exact PathHomotopic.refl _
  | cons e rest ih =>
    show PathHomotopic G (consReduce e (reducePath rest)) (e :: rest)
    have key : ∀ r : List (OrientedEdge G), PathHomotopic G (consReduce e r) (e :: r) := by
      intro r
      cases r with
      | nil => exact PathHomotopic.refl _
      | cons c tl =>
        by_cases hc : c = e.rev
        · subst hc
          have : consReduce e (e.rev :: tl) = tl := by simp [consReduce]
          rw [this]
          exact PathHomotopic.symm (ph_cancel [] tl e)
        · have : consReduce e (c :: tl) = e :: c :: tl := by simp [consReduce, hc]
          rw [this]
          exact PathHomotopic.refl _
    exact PathHomotopic.trans (key _) (phR [e] ih)

theorem ph_append {a₁ a₂ b₁ b₂ : List (OrientedEdge G)} (ha : PathHomotopic G a₁ a₂)
    (hb : PathHomotopic G b₁ b₂) : PathHomotopic G (a₁ ++ b₁) (a₂ ++ b₂) :=
  PathHomotopic.trans (phL b₁ ha) (phR a₂ hb)

theorem rP_append_right (u v : List (OrientedEdge G)) :
    reducePath (u ++ v) = reducePath (u ++ reducePath v) := by
  simp only [rP_eq]; exact gR_append_right oe_rev_rev u v

theorem rP_of_red (l : List (OrientedEdge G)) (h : IsReduced l) : reducePath l = l := by
  rw [rP_eq]; exact gR_of_red _ l ((isRed_iff l).1 h)

theorem pmk_eq {v₀ : Fin G.numV} {a b : Loop G v₀} (h : PathHomotopic G a.path b.path) :
    (Quot.mk _ a : Pi1 G v₀) = Quot.mk _ b := Quot.sound h

theorem pi1Group (v₀ : Fin G.numV) :
    IsGroup (Pi1 G v₀) (Pi1.one G v₀) (Pi1.mul G v₀) (Pi1.inv G v₀) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    induction x using Quot.ind with | _ a => ?_
    induction y using Quot.ind with | _ b => ?_
    induction z using Quot.ind with | _ c => ?_
    apply pmk_eq
    show PathHomotopic G ((a.path ++ b.path) ++ c.path) (a.path ++ (b.path ++ c.path))
    rw [List.append_assoc]; exact PathHomotopic.refl _
  · intro x
    induction x using Quot.ind with | _ a => ?_
    apply pmk_eq
    exact PathHomotopic.refl _
  · intro x
    induction x using Quot.ind with | _ a => ?_
    apply pmk_eq
    show PathHomotopic G (a.path ++ []) a.path
    rw [List.append_nil]; exact PathHomotopic.refl _
  · intro x
    induction x using Quot.ind with | _ a => ?_
    apply pmk_eq
    exact ph_rev_self a.path
  · intro x
    induction x using Quot.ind with | _ a => ?_
    apply pmk_eq
    exact ph_self_rev a.path

end Paths

section Deform

theorem deformPart (R : Type) [CommRing R] (d : Nat) (G : DualGraph) :
    (∀ p : StratumSpace R d G, deformRetract d G 0 p = p) ∧
      (∀ p : StratumSpace R d G,
        deformRetract d G 1 p = embedGraph d G (retractToGraph d G p)) ∧
      (∀ (s : R) (g : DualGraphSpace R G),
        deformRetract d G s (embedGraph d G g) = embedGraph d G g) ∧
      (∀ g : DualGraphSpace R G,
        retractToGraph d G (embedGraph d G g) = g) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p
    induction p using Quot.ind with | _ a => ?_
    cases a with
    | cellD v x =>
      show Quot.mk _ (RawStratumPoint.cellD v (fun i => (1 - 0) * x i)) = _
      simp only [sub_zero, one_mul]
    | cellCodim1 e t y =>
      show Quot.mk _ (RawStratumPoint.cellCodim1 e t (fun i => (1 - 0) * y i)) = _
      simp only [sub_zero, one_mul]
  · intro p
    induction p using Quot.ind with | _ a => ?_
    cases a with
    | cellD v x =>
      show Quot.mk _ (RawStratumPoint.cellD v (fun i => (1 - 1) * x i)) = _
      simp only [sub_self, zero_mul]; rfl
    | cellCodim1 e t y =>
      show Quot.mk _ (RawStratumPoint.cellCodim1 e t (fun i => (1 - 1) * y i)) = _
      simp only [sub_self, zero_mul]; rfl
  · intro s g
    induction g using Quot.ind with | _ a => ?_
    cases a with
    | vertex v =>
      show Quot.mk _ (RawStratumPoint.cellD v (fun i => (1 - s) * (fun _ => (0 : R)) i)) = _
      simp only [mul_zero]; rfl
    | edgePt e t =>
      show Quot.mk _ (RawStratumPoint.cellCodim1 e t
        (fun i => (1 - s) * (fun _ => (0 : R)) i)) = _
      simp only [mul_zero]; rfl
  · intro g
    induction g using Quot.ind with | _ a => ?_
    cases a <;> rfl

end Deform


section Words
variable {S : Type} [DecidableEq S]

theorem sg_inv_inv (g : SignedGen S) : g.inv.inv = g := by
  cases g with
  | mk _ p => cases p <;> rfl

theorem cRW_eq (a : SignedGen S) (l : List (SignedGen S)) :
    consReduceWord a l = gC SignedGen.inv a l := by
  cases l <;> rfl

theorem rW_eq (l : List (SignedGen S)) : reduceWord l = gR SignedGen.inv l := by
  induction l with
  | nil => rfl
  | cons e rest ih => simp only [reduceWord, gR, ih, cRW_eq]

theorem isRedW_iff : ∀ l : List (SignedGen S), IsReducedWord l ↔ gRed SignedGen.inv l
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | a :: b :: rest => by
    simp only [IsReducedWord, gRed]
    rw [isRedW_iff (b :: rest)]

theorem fg_ext {x y : FreeGroup S} (h : x.word = y.word) : x = y := by
  cases x; cases y; cases h; rfl

theorem rW_of_red (l : List (SignedGen S)) (h : IsReducedWord l) : reduceWord l = l := by
  rw [rW_eq]; exact gR_of_red _ l ((isRedW_iff l).1 h)

theorem mkRed_of_red (x : FreeGroup S) : FreeGroup.mkReduced x.word = x :=
  fg_ext (rW_of_red x.word x.reduced)

theorem mkRed_eq_iff (u v : List (SignedGen S)) (h : reduceWord u = reduceWord v) :
    FreeGroup.mkReduced u = FreeGroup.mkReduced v := fg_ext h

section UP
variable {H : Type} (eH : H) (mulH : H → H → H) (invH : H → H)
  (hG : IsGroup H eH mulH invH)

def genH (f : S → H) (g : SignedGen S) : H := if g.pos then f g.gen else invH (f g.gen)

def evalW (f : S → H) : List (SignedGen S) → H
  | [] => eH
  | g :: rest => mulH (genH invH f g) (evalW f rest)

include hG

theorem grp_inv_unique {a b : H} (h : mulH b a = eH) : b = invH a := by
  obtain ⟨hassoc, hone, hmulone, hinvmul, hmulinv⟩ := hG
  calc b = mulH b eH := (hmulone b).symm
    _ = mulH b (mulH a (invH a)) := by rw [hmulinv]
    _ = mulH (mulH b a) (invH a) := (hassoc _ _ _).symm
    _ = invH a := by rw [h, hone]

theorem grp_inv_inv (a : H) : invH (invH a) = a :=
  (grp_inv_unique eH mulH invH hG (hG.2.2.2.2 a)).symm

theorem grp_inv_mul (a b : H) : invH (mulH a b) = mulH (invH b) (invH a) := by
  obtain ⟨hassoc, hone, hmulone, hinvmul, hmulinv⟩ := hG
  symm
  apply grp_inv_unique eH mulH invH ⟨hassoc, hone, hmulone, hinvmul, hmulinv⟩
  rw [hassoc, ← hassoc (invH a) a b, hinvmul, hone, hinvmul]

theorem evalW_append (f : S → H) (u v : List (SignedGen S)) :
    evalW eH mulH invH f (u ++ v) = mulH (evalW eH mulH invH f u) (evalW eH mulH invH f v) := by
  induction u with
  | nil => exact (hG.2.1 _).symm
  | cons a u ih =>
    show mulH (genH invH f a) (evalW eH mulH invH f (u ++ v)) = _
    rw [ih]; exact (hG.1 _ _ _).symm

theorem genH_inv (f : S → H) (g : SignedGen S) : genH invH f g.inv = invH (genH invH f g) := by
  cases g with
  | mk s p =>
    cases p
    · show f s = invH (invH (f s))
      rw [grp_inv_inv eH mulH invH hG]
    · rfl

theorem evalW_cancel (f : S → H) (g : SignedGen S) (v : List (SignedGen S)) :
    evalW eH mulH invH f (g :: g.inv :: v) = evalW eH mulH invH f v := by
  show mulH (genH invH f g) (mulH (genH invH f g.inv) (evalW eH mulH invH f v)) = _
  rw [← hG.1, genH_inv eH mulH invH hG, hG.2.2.2.2, hG.2.1]

theorem evalW_red (f : S → H) (w : List (SignedGen S)) :
    evalW eH mulH invH f (reduceWord w) = evalW eH mulH invH f w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    show evalW eH mulH invH f (consReduceWord a (reduceWord w)) = _
    have key : ∀ r, evalW eH mulH invH f (consReduceWord a r) = evalW eH mulH invH f (a :: r) := by
      intro r
      cases r with
      | nil => rfl
      | cons b rest =>
        by_cases hb : b = a.inv
        · subst hb
          have : consReduceWord a (a.inv :: rest) = rest := by simp [consReduceWord]
          rw [this, evalW_cancel eH mulH invH hG]
        · have : consReduceWord a (b :: rest) = a :: b :: rest := by simp [consReduceWord, hb]
          rw [this]
    rw [key]
    show mulH (genH invH f a) (evalW eH mulH invH f (reduceWord w)) = _
    rw [ih]; rfl

theorem evalW_rev (f : S → H) (w : List (SignedGen S)) :
    evalW eH mulH invH f (revWord w) = invH (evalW eH mulH invH f w) := by
  induction w with
  | nil =>
    show eH = invH eH
    apply grp_inv_unique eH mulH invH hG
    exact hG.2.1 eH
  | cons a w ih =>
    have e : revWord (a :: w) = revWord w ++ [a.inv] := by simp [revWord]
    rw [e, evalW_append eH mulH invH hG, ih]
    show mulH (invH (evalW eH mulH invH f w)) (mulH (genH invH f a.inv) eH) =
      invH (mulH (genH invH f a) (evalW eH mulH invH f w))
    rw [hG.2.2.1, genH_inv eH mulH invH hG, grp_inv_mul eH mulH invH hG]

theorem univProp (f : S → H) :
    ∃ ext : FreeGroup S → H,
      (IsGroupHom FreeGroup.one FreeGroup.mul FreeGroup.inv eH mulH invH ext ∧
        ∀ s, ext (FreeGroup.of s) = f s) ∧
      ∀ ext' : FreeGroup S → H,
        (IsGroupHom FreeGroup.one FreeGroup.mul FreeGroup.inv eH mulH invH ext' ∧
          ∀ s, ext' (FreeGroup.of s) = f s) →
        ext' = ext := by
  refine ⟨fun x => evalW eH mulH invH f x.word, ⟨⟨rfl, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro x y
    show evalW eH mulH invH f (reduceWord (x.word ++ y.word)) = _
    rw [evalW_red eH mulH invH hG, evalW_append eH mulH invH hG]
  · intro x
    show evalW eH mulH invH f (reduceWord (revWord x.word)) = _
    rw [evalW_red eH mulH invH hG, evalW_rev eH mulH invH hG]
  · intro s
    show mulH (f s) eH = f s
    exact hG.2.2.1 _
  · rintro ext' ⟨⟨h1, hmul, hinv⟩, hgen⟩
    funext x
    obtain ⟨w, hw⟩ := x
    show ext' ⟨w, hw⟩ = evalW eH mulH invH f w
    induction w with
    | nil => exact h1
    | cons a rest ih =>
      have hrest : IsReducedWord rest := by
        cases rest with
        | nil => trivial
        | cons _ _ => exact hw.2
      have hgA : ext' (if a.pos then FreeGroup.of a.gen else FreeGroup.inv (FreeGroup.of a.gen))
          = genH invH f a := by
        cases a with
        | mk s p =>
          cases p
          · show ext' (FreeGroup.inv (FreeGroup.of s)) = invH (f s)
            rw [hinv, hgen]
          · exact hgen s
      have hw' : (⟨a :: rest, hw⟩ : FreeGroup S) = FreeGroup.mul
          (if a.pos then FreeGroup.of a.gen else FreeGroup.inv (FreeGroup.of a.gen)) ⟨rest, hrest⟩ := by
        apply fg_ext
        show a :: rest = reduceWord ((if a.pos then FreeGroup.of a.gen else
          FreeGroup.inv (FreeGroup.of a.gen)).word ++ rest)
        have : (if a.pos then FreeGroup.of a.gen else FreeGroup.inv (FreeGroup.of a.gen)).word
            = [a] := by
          cases a with
          | mk s p => cases p <;> rfl
        rw [this, List.singleton_append, rW_of_red _ hw]
      rw [hw', hmul, hgA, ih hrest]
      rfl

end UP
end Words


section Tree

def updB {α : Type} [DecidableEq α] (T : α → Bool) (e : α) : α → Bool :=
  fun x => if x = e then true else T x

theorem countP_eq_of {α : Type} (p q : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, p x = q x) → l.countP p = l.countP q
  | [], _ => rfl
  | a :: l, h => by
    rw [List.countP_cons, List.countP_cons,
      countP_eq_of p q l (fun x hx => h x (List.mem_cons_of_mem a hx)), h a (by simp)]

theorem countP_updB {α : Type} [DecidableEq α] (T : α → Bool) (e : α) (hT : T e = false) :
    ∀ l : List α, l.Nodup → e ∈ l → l.countP (updB T e) = l.countP T + 1
  | [], _, h => absurd h (by simp)
  | a :: l, hnd, hmem => by
    rw [List.countP_cons, List.countP_cons]
    by_cases hae : a = e
    · subst hae
      have hnot : a ∉ l := (List.nodup_cons.1 hnd).1
      have : l.countP (updB T a) = l.countP T := by
        apply countP_eq_of
        intro x hx
        have : x ≠ a := fun h => hnot (h ▸ hx)
        simp [updB, this]
      rw [this]; simp [updB, hT]
    · have hmem' : e ∈ l := by
        rcases List.mem_cons.1 hmem with h | h
        · exact absurd h.symm hae
        · exact h
      rw [countP_updB T e hT l (List.nodup_cons.1 hnd).2 hmem']
      simp [updB, hae]; omega

theorem countTrue_updB (n : ℕ) (T : Fin n → Bool) (e : Fin n) (hT : T e = false) :
    countTrue n (updB T e) = countTrue n T + 1 :=
  countP_updB T e hT _ (List.nodup_finRange n) (List.mem_finRange e)

theorem countTrue_false (n : ℕ) : countTrue n (fun _ => false) = 0 := by
  simp [countTrue]

theorem countTrue_le_all (n : ℕ) (S : Fin n → Bool) (h : countTrue n S = n) :
    ∀ v, S v = true := by
  intro v
  have h2 : (List.finRange n).countP S = (List.finRange n).length := by
    rw [List.length_finRange]; exact h
  exact List.countP_eq_length.1 h2 v (List.mem_finRange v)

theorem countTrue_add_false : ∀ (l : List α) (p : α → Bool),
    l.countP p + l.countP (fun i => !p i) = l.length
  | [], _ => rfl
  | a :: l, p => by
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    have := countTrue_add_false l p
    cases p a <;> simp <;> omega

variable {G : DualGraph}

theorem oe_ends (e : OrientedEdge G) :
    (e.start = G.src e.edge ∧ e.finish = G.tgt e.edge) ∨
      (e.start = G.tgt e.edge ∧ e.finish = G.src e.edge) := by
  cases e with
  | mk ed f => cases f <;> simp [OrientedEdge.start, OrientedEdge.finish]

def TDW (G : DualGraph) (v₀ : Fin G.numV) (S : Fin G.numV → Bool) : Prop :=
  ∃ (T : Fin G.numE → Bool) (t : Fin G.numV → List (OrientedEdge G)),
    countTrue G.numE T + 1 = countTrue G.numV S ∧
    S v₀ = true ∧ t v₀ = [] ∧
    (∀ v, S v = true → IsWalk G v₀ v (t v)) ∧
    (∀ v, S v = true → ∀ e ∈ t v, T e.edge = true) ∧
    (∀ e, T e = true → S (G.src e) = true ∧ S (G.tgt e) = true) ∧
    (∀ e : OrientedEdge G, T e.edge = true →
      (t e.finish = t e.start ++ [e] ∨ t e.start = t e.finish ++ [e.rev]))

theorem crossW (S : Fin G.numV → Bool) {w : Fin G.numV} (hw : S w = false) :
    ∀ (p : List (OrientedEdge G)) (u : Fin G.numV), IsWalk G u w p → S u = true →
      ∃ e : OrientedEdge G, S e.start = true ∧ S e.finish = false
  | [], u, hp, hu => by
    have : u = w := hp
    subst this; rw [hu] at hw; exact absurd hw (by simp)
  | e :: rest, u, hp, hu => by
    by_cases hf : S e.finish = true
    · exact crossW S hw rest e.finish hp.2 hf
    · refine ⟨e, ?_, ?_⟩
      · rw [hp.1]; exact hu
      · simpa using hf

theorem td_init (v₀ : Fin G.numV) : TDW G v₀ (updB (fun _ => false) v₀) := by
  refine ⟨fun _ => false, fun _ => [], ?_, by simp [updB], rfl, ?_, ?_, ?_, ?_⟩
  · rw [countTrue_updB _ _ _ rfl, countTrue_false, countTrue_false]
  · intro v hv
    have : v = v₀ := by
      by_contra h; simp [updB, h] at hv
    subst this; rfl
  · intro v _ e he; simp at he
  · intro e he; simp at he
  · intro e he; simp at he

theorem td_step (v₀ : Fin G.numV) (hconn : G.Connected) (S : Fin G.numV → Bool)
    (hS : TDW G v₀ S) (w : Fin G.numV) (hw : S w = false) :
    ∃ S', TDW G v₀ S' ∧ countTrue G.numV S' = countTrue G.numV S + 1 := by
  obtain ⟨T, t, hc, hv0, ht0, hwalk, htree, hedge, hcoh⟩ := hS
  obtain ⟨p, hp⟩ := hconn v₀ w
  obtain ⟨e, hs, hf⟩ := crossW S hw p v₀ hp hv0
  have hTe : T e.edge = false := by
    cases hT : T e.edge
    · rfl
    · exfalso
      have := hedge _ hT
      rcases oe_ends e with ⟨_, h2⟩ | ⟨_, h2⟩
      · rw [← h2] at this; rw [this.2] at hf; exact absurd hf (by simp)
      · rw [← h2] at this; rw [this.1] at hf; exact absurd hf (by simp)
  have hfs : e.finish ≠ e.start := by
    intro h; rw [h, hs] at hf; exact absurd hf (by simp)
  have hfv : e.finish ≠ v₀ := by
    intro h; rw [h, hv0] at hf; exact absurd hf (by simp)
  have hSne : ∀ v, S v = true → v ≠ e.finish := by
    intro v hv h; rw [h, hf] at hv; exact absurd hv (by simp)
  let t' : Fin G.numV → List (OrientedEdge G) :=
    fun v => if v = e.finish then t e.start ++ [e] else t v
  have ht'f : t' e.finish = t e.start ++ [e] := by simp [t']
  have ht'o : ∀ v, v ≠ e.finish → t' v = t v := by intro v hv; simp [t', hv]
  refine ⟨updB S e.finish, ⟨updB T e.edge, t', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    countTrue_updB _ _ _ hf⟩
  · rw [countTrue_updB _ _ _ hTe, countTrue_updB _ _ _ hf, hc]
  · simp [updB, hv0]
  · rw [ht'o _ (Ne.symm hfv), ht0]
  · intro v hv
    by_cases hve : v = e.finish
    · subst hve; rw [ht'f]
      exact walk_append (hwalk _ hs) ⟨rfl, rfl⟩
    · rw [ht'o _ hve]
      have : S v = true := by simpa [updB, hve] using hv
      exact hwalk v this
  · intro v hv e' he'
    by_cases hve : v = e.finish
    · subst hve; rw [ht'f] at he'
      rcases List.mem_append.1 he' with h | h
      · have := htree _ hs e' h; simp [updB, this]
      · simp at h; subst h; simp [updB]
    · rw [ht'o _ hve] at he'
      have : S v = true := by simpa [updB, hve] using hv
      have := htree v this e' he'; simp [updB, this]
  · intro e' he'
    by_cases hee : e' = e.edge
    · subst hee
      rcases oe_ends e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; simp [updB, hs]
      · rw [← h1, ← h2]; simp [updB, hs]
    · have : T e' = true := by simpa [updB, hee] using he'
      have := hedge e' this
      simp [updB, this.1, this.2]
  · intro e' he'
    by_cases hee : e'.edge = e.edge
    · have hcase : e' = e ∨ e' = e.rev := by
        cases e with
        | mk ed f =>
          cases e' with
          | mk ed' f' =>
            simp only at hee; subst hee
            cases f <;> cases f' <;> simp [OrientedEdge.rev]
      rcases hcase with h | h
      · subst h; left; rw [ht'f, ht'o _ (Ne.symm hfs)]
      · subst h; right
        rw [oe_rev_start, oe_rev_finish, ht'f, ht'o _ (Ne.symm hfs), oe_rev_rev]
    · have hT' : T e'.edge = true := by simpa [updB, hee] using he'
      have hends := hedge _ hT'
      have h1 : S e'.start = true := by
        rcases oe_ends e' with ⟨a, _⟩ | ⟨a, _⟩ <;> rw [a]
        · exact hends.1
        · exact hends.2
      have h2 : S e'.finish = true := by
        rcases oe_ends e' with ⟨_, b⟩ | ⟨_, b⟩ <;> rw [b]
        · exact hends.2
        · exact hends.1
      rw [ht'o _ (hSne _ h1), ht'o _ (hSne _ h2)]
      exact hcoh e' hT'

theorem td_all (v₀ : Fin G.numV) (hconn : G.Connected) :
    ∀ m, m < G.numV → ∃ S, TDW G v₀ S ∧ countTrue G.numV S = m + 1
  | 0, _ => ⟨_, td_init v₀, by rw [countTrue_updB _ _ _ rfl, countTrue_false]⟩
  | m + 1, hm => by
    obtain ⟨S, hS, hc⟩ := td_all v₀ hconn m (by omega)
    have : ∃ w, S w = false := by
      by_contra hall
      have hall' : ∀ w, S w = true := by
        intro w
        cases h : S w
        · exact absurd ⟨w, h⟩ hall
        · rfl
      have : countTrue G.numV S = G.numV := by
        unfold countTrue
        rw [List.countP_eq_length.2 (fun a _ => hall' a), List.length_finRange]
      omega
    obtain ⟨w, hw⟩ := this
    obtain ⟨S', hS', hc'⟩ := td_step v₀ hconn S hS w hw
    exact ⟨S', hS', by omega⟩

theorem spanning (v₀ : Fin G.numV) (hconn : G.Connected) :
    ∃ (T : Fin G.numE → Bool) (t : Fin G.numV → List (OrientedEdge G)),
      countTrue G.numE T + 1 = G.numV ∧ t v₀ = [] ∧
      (∀ v, IsWalk G v₀ v (t v)) ∧
      (∀ v, ∀ e ∈ t v, T e.edge = true) ∧
      (∀ e : OrientedEdge G, T e.edge = true →
        (t e.finish = t e.start ++ [e] ∨ t e.start = t e.finish ++ [e.rev])) := by
  have hpos : 0 < G.numV := Nat.lt_of_le_of_lt (Nat.zero_le _) v₀.isLt
  obtain ⟨S, ⟨T, t, hc, _, ht0, hwalk, htree, _, hcoh⟩, hcS⟩ := td_all v₀ hconn (G.numV - 1) (by omega)
  have hall := countTrue_le_all G.numV S (by omega)
  exact ⟨T, t, by omega, ht0, fun v => hwalk v (hall v), fun v => htree v (hall v), hcoh⟩

end Tree


section Iso
variable {G : DualGraph} (T : Fin G.numE → Bool)

def wordOf : List (OrientedEdge G) → List (SignedGen (NonTreeEdge G T))
  | [] => []
  | e :: rest => (if h : T e.edge = false then [⟨⟨e.edge, h⟩, e.forward⟩] else []) ++ wordOf rest

theorem wordOf_append (p q : List (OrientedEdge G)) :
    wordOf T (p ++ q) = wordOf T p ++ wordOf T q := by
  induction p with
  | nil => rfl
  | cons e p ih => simp only [List.cons_append, wordOf, ih, List.append_assoc]

theorem wordOf_rev (p : List (OrientedEdge G)) : wordOf T (revPath p) = revWord (wordOf T p) := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    rw [revPath_cons, wordOf_append, ih]
    simp only [wordOf]
    by_cases h : T e.edge = false
    · have h' : T e.rev.edge = false := h
      rw [dif_pos h, dif_pos h']
      simp [revWord, SignedGen.inv, OrientedEdge.rev]
    · have h' : ¬ T e.rev.edge = false := h
      rw [dif_neg h, dif_neg h']
      simp [revWord]

theorem wordOf_tree (p : List (OrientedEdge G)) (h : ∀ e ∈ p, T e.edge = true) :
    wordOf T p = [] := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    simp only [wordOf]
    have he : ¬ T e.edge = false := by rw [h e (by simp)]; simp
    rw [dif_neg he, ih (fun x hx => h x (by simp [hx]))]
    rfl

def toOE (g : SignedGen (NonTreeEdge G T)) : OrientedEdge G := ⟨g.gen.val, g.pos⟩

variable (t : Fin G.numV → List (OrientedEdge G))

def loopE (e : OrientedEdge G) : List (OrientedEdge G) :=
  t e.start ++ [e] ++ revPath (t e.finish)

def psiP : List (SignedGen (NonTreeEdge G T)) → List (OrientedEdge G)
  | [] => []
  | g :: rest => loopE t (toOE T g) ++ psiP rest

theorem psiP_append (u v : List (SignedGen (NonTreeEdge G T))) :
    psiP T t (u ++ v) = psiP T t u ++ psiP T t v := by
  induction u with
  | nil => rfl
  | cons g u ih => simp only [List.cons_append, psiP, ih, List.append_assoc]

theorem loopE_walk {v₀ : Fin G.numV} (ht : ∀ v, IsWalk G v₀ v (t v)) (e : OrientedEdge G) :
    IsWalk G v₀ v₀ (loopE t e) :=
  walk_append (walk_append (ht e.start) ⟨rfl, rfl⟩) (walk_rev (ht e.finish))

theorem psiP_walk {v₀ : Fin G.numV} (ht : ∀ v, IsWalk G v₀ v (t v))
    (w : List (SignedGen (NonTreeEdge G T))) : IsWalk G v₀ v₀ (psiP T t w) := by
  induction w with
  | nil => rfl
  | cons g w ih => exact walk_append (loopE_walk t ht _) ih

theorem loopE_rev (e : OrientedEdge G) : loopE t e.rev = revPath (loopE t e) := by
  simp only [loopE, revPath_append, revPath_revPath, oe_rev_start, oe_rev_finish,
    List.append_assoc]
  simp [revPath]

theorem loopE_cancel (e : OrientedEdge G) (r : List (OrientedEdge G)) :
    PathHomotopic G (loopE t e ++ (loopE t e.rev ++ r)) r := by
  rw [loopE_rev]
  have := ph_self_rev (loopE t e)
  rw [← List.append_assoc]
  exact phL r this

theorem toOE_inv (g : SignedGen (NonTreeEdge G T)) : toOE T g.inv = (toOE T g).rev := rfl

theorem psiP_red (w : List (SignedGen (NonTreeEdge G T))) :
    PathHomotopic G (psiP T t (reduceWord w)) (psiP T t w) := by
  induction w with
  | nil => exact PathHomotopic.refl _
  | cons a w ih =>
    show PathHomotopic G (psiP T t (consReduceWord a (reduceWord w))) _
    have key : ∀ r, PathHomotopic G (psiP T t (consReduceWord a r)) (psiP T t (a :: r)) := by
      intro r
      cases r with
      | nil => exact PathHomotopic.refl _
      | cons b rest =>
        by_cases hb : b = a.inv
        · subst hb
          have : consReduceWord a (a.inv :: rest) = rest := by simp [consReduceWord]
          rw [this]
          show PathHomotopic G (psiP T t rest)
            (loopE t (toOE T a) ++ (loopE t (toOE T a.inv) ++ psiP T t rest))
          rw [toOE_inv]
          exact PathHomotopic.symm (loopE_cancel t _ _)
        · have : consReduceWord a (b :: rest) = a :: b :: rest := by simp [consReduceWord, hb]
          rw [this]; exact PathHomotopic.refl _
    exact PathHomotopic.trans (key _) (phR (loopE t (toOE T a)) ih)

theorem psiP_rev (w : List (SignedGen (NonTreeEdge G T))) :
    psiP T t (revWord w) = revPath (psiP T t w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have e : revWord (a :: w) = revWord w ++ [a.inv] := by simp [revWord]
    rw [e, psiP_append, ih]
    show revPath (psiP T t w) ++ (loopE t (toOE T a.inv) ++ []) =
      revPath (loopE t (toOE T a) ++ psiP T t w)
    rw [revPath_append, List.append_nil, toOE_inv, loopE_rev]

theorem wordOf_psiP (htree : ∀ v, ∀ e ∈ t v, T e.edge = true)
    (w : List (SignedGen (NonTreeEdge G T))) : wordOf T (psiP T t w) = w := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    simp only [psiP, loopE, wordOf_append, ih, wordOf_rev, wordOf_tree T _ (htree _)]
    have hg : T (toOE T g).edge = false := g.gen.property
    simp only [wordOf, dif_pos hg]
    rfl

theorem tele (hcoh : ∀ e : OrientedEdge G, T e.edge = true →
      (t e.finish = t e.start ++ [e] ∨ t e.start = t e.finish ++ [e.rev])) :
    ∀ (p : List (OrientedEdge G)) (u v : Fin G.numV), IsWalk G u v p →
      PathHomotopic G (psiP T t (wordOf T p)) (t u ++ p ++ revPath (t v))
  | [], u, v, hp => by
    have : u = v := hp
    subst this
    simp only [List.append_nil]
    exact PathHomotopic.symm (ph_self_rev _)
  | e :: rest, u, v, hp => by
    have ih := tele hcoh rest e.finish v hp.2
    have hs : e.start = u := hp.1
    rw [wordOf.eq_2, psiP_append]
    by_cases h : T e.edge = false
    · rw [dif_pos h]
      have hoe : toOE T ⟨⟨e.edge, h⟩, e.forward⟩ = e := rfl
      show PathHomotopic G (loopE t (toOE T ⟨⟨e.edge, h⟩, e.forward⟩) ++ [] ++
        psiP T t (wordOf T rest)) _
      rw [hoe, List.append_nil]
      refine PathHomotopic.trans (phR _ ih) ?_
      simp only [loopE, hs, List.append_assoc]
      refine phR (t u) (phR [e] ?_)
      rw [← List.append_assoc, ← List.append_assoc]
      have := phL (rest ++ revPath (t v)) (ph_rev_self (t e.finish))
      simp only [List.nil_append, List.append_assoc] at this ⊢
      exact this
    · rw [dif_neg h]
      have hT : T e.edge = true := by
        cases hh : T e.edge
        · exact absurd hh h
        · rfl
      simp only [psiP, List.nil_append]
      refine PathHomotopic.trans ih ?_
      rcases hcoh e hT with h1 | h1
      · rw [h1, hs]; simp only [List.append_assoc, List.singleton_append, List.cons_append]
        exact PathHomotopic.refl _
      · rw [← hs, h1]
        simp only [List.append_assoc, List.singleton_append, List.cons_append]
        have := ph_cancel (t e.finish) (rest ++ revPath (t v)) e.rev
        rw [oe_rev_rev] at this
        exact PathHomotopic.symm this

end Iso


section Main2
variable {G : DualGraph}

theorem phiWD (T : Fin G.numE → Bool) {a b : List (OrientedEdge G)} (h : PathHomotopic G a b) :
    reduceWord (wordOf T a) = reduceWord (wordOf T b) := by
  induction h with
  | rel hxy =>
    cases hxy with
    | cancel p q e =>
      rw [wordOf_append, wordOf_append]
      simp only [wordOf]
      by_cases h : T e.edge = false
      · have h' : T e.rev.edge = false := h
        rw [dif_pos h, dif_pos h']
        simp only [rW_eq, List.singleton_append, List.cons_append, List.nil_append]
        exact gR_cancel sg_inv_inv (wordOf T p) (wordOf T q) ⟨⟨e.edge, h⟩, e.forward⟩
      · have h' : ¬ T e.rev.edge = false := h
        rw [dif_neg h, dif_neg h']
        simp
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

def phiW (T : Fin G.numE → Bool) (v₀ : Fin G.numV) : Pi1 G v₀ → FreeGroup (NonTreeEdge G T) :=
  Quot.lift (fun a => FreeGroup.mkReduced (wordOf T a.path)) (fun _ _ h => fg_ext (phiWD T h))

def psiW (T : Fin G.numE → Bool) (t : Fin G.numV → List (OrientedEdge G)) (v₀ : Fin G.numV)
    (ht : ∀ v, IsWalk G v₀ v (t v)) : FreeGroup (NonTreeEdge G T) → Pi1 G v₀ :=
  fun x => Quot.mk _ ⟨psiP T t x.word, psiP_walk T t ht x.word⟩

theorem isoW (T : Fin G.numE → Bool) (t : Fin G.numV → List (OrientedEdge G))
    (v₀ : Fin G.numV) (ht0 : t v₀ = []) (ht : ∀ v, IsWalk G v₀ v (t v))
    (htree : ∀ v, ∀ e ∈ t v, T e.edge = true)
    (hcoh : ∀ e : OrientedEdge G, T e.edge = true →
      (t e.finish = t e.start ++ [e] ∨ t e.start = t e.finish ++ [e.rev])) :
    IsGroupIso (Pi1.one G v₀) (Pi1.mul G v₀) (Pi1.inv G v₀)
      FreeGroup.one FreeGroup.mul FreeGroup.inv (phiW T v₀) (psiW T t v₀ ht) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fg_ext rfl
  · intro x y
    induction x using Quot.ind with | _ a => ?_
    induction y using Quot.ind with | _ b => ?_
    apply fg_ext
    show reduceWord (wordOf T (a.path ++ b.path)) =
      reduceWord (reduceWord (wordOf T a.path) ++ reduceWord (wordOf T b.path))
    rw [wordOf_append]; simp only [rW_eq]
    exact gR_append_both (sg_inv_inv (S := NonTreeEdge G T)) _ _
  · intro x
    induction x using Quot.ind with | _ a => ?_
    apply fg_ext
    show reduceWord (wordOf T (revPath a.path)) =
      reduceWord (revWord (reduceWord (wordOf T a.path)))
    rw [wordOf_rev]; simp only [rW_eq]
    exact (gR_rev (sg_inv_inv (S := NonTreeEdge G T)) _).symm
  · rfl
  · intro x y
    apply pmk_eq
    show PathHomotopic G (psiP T t (reduceWord (x.word ++ y.word)))
      (psiP T t x.word ++ psiP T t y.word)
    rw [← psiP_append]; exact psiP_red T t _
  · intro x
    apply pmk_eq
    show PathHomotopic G (psiP T t (reduceWord (revWord x.word))) (revPath (psiP T t x.word))
    rw [← psiP_rev]; exact psiP_red T t _
  · intro x
    induction x using Quot.ind with | _ a => ?_
    apply pmk_eq
    show PathHomotopic G (psiP T t (reduceWord (wordOf T a.path))) a.path
    refine PathHomotopic.trans (psiP_red T t _) ?_
    have := tele T t hcoh a.path v₀ v₀ a.isWalk
    rw [ht0] at this
    simpa [revPath] using this
  · intro x
    apply fg_ext
    show reduceWord (wordOf T (psiP T t x.word)) = x.word
    rw [wordOf_psiP T t htree, rW_of_red _ x.reduced]

end Main2

section Cover
variable {G : DualGraph} (v₀ : Fin G.numV)

theorem uv_ext {x y : UnivCoverVert G v₀} (h1 : x.endpoint = y.endpoint)
    (h2 : x.path = y.path) : x = y := by
  cases x; cases y; simp only at h1 h2; subst h1; subst h2; rfl

theorem cancel_right {a p : List (OrientedEdge G)}
    (h : PathHomotopic G (a ++ p) p) : PathHomotopic G a [] := by
  have h1 : PathHomotopic G a ((a ++ p) ++ revPath p) := by
    rw [List.append_assoc]
    have := phR a (ph_self_rev p)
    rw [List.append_nil] at this
    exact PathHomotopic.symm this
  exact PathHomotopic.trans h1 (PathHomotopic.trans (phL _ h) (ph_self_rev p))

theorem cancel_left {p w : List (OrientedEdge G)}
    (h : PathHomotopic G (p ++ w) p) : PathHomotopic G w [] := by
  have h1 : PathHomotopic G w (revPath p ++ (p ++ w)) := by
    rw [← List.append_assoc]
    have := phL w (ph_rev_self p)
    exact PathHomotopic.symm this
  exact PathHomotopic.trans h1 (PathHomotopic.trans (phR _ h) (ph_rev_self p))

theorem coverPart :
    (∀ x : UnivCoverVert G v₀,
        liftWalk G v₀ (univRoot G v₀) x.path x.isWalk = x) ∧
      (∀ (x : UnivCoverVert G v₀) (w : List (OrientedEdge G))
        (hw : IsWalk G x.endpoint x.endpoint w),
        liftWalk G v₀ x w hw = x → PathHomotopic G w []) ∧
      (∀ x : UnivCoverVert G v₀,
        iterateContract G v₀ x.path.length x = univRoot G v₀) ∧
      (contractStep G v₀ (univRoot G v₀) = univRoot G v₀) ∧
      (∀ (g : Pi1 G v₀) (x : UnivCoverVert G v₀),
        (deckAction G v₀ g x).endpoint = x.endpoint) ∧
      (∀ x : UnivCoverVert G v₀, deckAction G v₀ (Pi1.one G v₀) x = x) ∧
      (∀ (g h : Pi1 G v₀) (x : UnivCoverVert G v₀),
        deckAction G v₀ (Pi1.mul G v₀ g h) x =
          deckAction G v₀ g (deckAction G v₀ h x)) ∧
      (∀ (g : Pi1 G v₀) (x : UnivCoverVert G v₀),
        deckAction G v₀ g x = x → g = Pi1.one G v₀) ∧
      (∀ x : UnivCoverVert G v₀, x.endpoint = v₀ →
        ∃ g : Pi1 G v₀,
          deckAction G v₀ g (univRoot G v₀) = x ∧
          ∀ g' : Pi1 G v₀, deckAction G v₀ g' (univRoot G v₀) = x → g' = g) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    refine uv_ext v₀ rfl ?_
    show reducePath ([] ++ x.path) = x.path
    rw [List.nil_append, rP_of_red _ x.isReduced]
  · intro x w hw h
    have hp : reducePath (x.path ++ w) = x.path := congrArg UnivCoverVert.path h
    have h1 : PathHomotopic G (x.path ++ w) x.path := by
      have := ph_red (x.path ++ w)
      rw [hp] at this
      exact PathHomotopic.symm this
    exact cancel_left h1
  · have key : ∀ n (x : UnivCoverVert G v₀), x.path.length = n →
        iterateContract G v₀ n x = univRoot G v₀ := by
      intro n
      induction n with
      | zero =>
        intro x hx
        have hnil : x.path = [] := List.eq_nil_of_length_eq_zero hx
        obtain ⟨ep, p, iw, ir⟩ := x
        simp only at hnil
        subst hnil
        have : v₀ = ep := iw
        subst this
        rfl
      | succ n ih =>
        intro x hx
        show iterateContract G v₀ n (contractStep G v₀ x) = univRoot G v₀
        apply ih
        show x.path.dropLast.length = n
        rw [List.length_dropLast, hx]; rfl
    intro x
    exact key _ x rfl
  · rfl
  · intro g x
    induction g using Quot.ind with | _ a => ?_
    rfl
  · intro x
    refine uv_ext v₀ rfl ?_
    show reducePath ([] ++ x.path) = x.path
    rw [List.nil_append, rP_of_red _ x.isReduced]
  · intro g h x
    induction g using Quot.ind with | _ a => ?_
    induction h using Quot.ind with | _ b => ?_
    refine uv_ext v₀ rfl ?_
    show reducePath ((a.path ++ b.path) ++ x.path) = reducePath (a.path ++ reducePath (b.path ++ x.path))
    rw [List.append_assoc, rP_append_right]
  · intro g x h
    induction g using Quot.ind with | _ a => ?_
    have hp : reducePath (a.path ++ x.path) = x.path := congrArg UnivCoverVert.path h
    have h1 : PathHomotopic G (a.path ++ x.path) x.path := by
      have := ph_red (a.path ++ x.path)
      rw [hp] at this
      exact PathHomotopic.symm this
    exact pmk_eq (cancel_right h1)
  · intro x hx
    have hw : IsWalk G v₀ v₀ x.path := by
      have := x.isWalk; rw [hx] at this; exact this
    refine ⟨Quot.mk _ ⟨x.path, hw⟩, ?_, ?_⟩
    · apply uv_ext v₀ hx.symm
      show reducePath (x.path ++ []) = x.path
      rw [List.append_nil, rP_of_red _ x.isReduced]
    · intro g' hg'
      induction g' using Quot.ind with | _ a => ?_
      have hp : reducePath (a.path ++ []) = x.path := congrArg UnivCoverVert.path hg'
      rw [List.append_nil] at hp
      apply pmk_eq
      show PathHomotopic G a.path x.path
      rw [← hp]
      exact PathHomotopic.symm (ph_red _)

end Cover

end W24G

theorem OMA.solution : type_of% @OMA.S_mo_325898.main := by
  refine ⟨fun R _ d G => W24G.deformPart R d G, fun G v₀ hconn => ⟨W24G.pi1Group v₀, ?_, W24G.coverPart v₀⟩⟩
  obtain ⟨T, t, hcount, ht0, hwalk, htree, hcoh⟩ := W24G.spanning v₀ hconn
  refine ⟨T, hcount, ?_, W24G.phiW T v₀, W24G.psiW T t v₀ hwalk,
    W24G.isoW T t v₀ ht0 hwalk htree hcoh, ?_⟩
  · have h := W24G.countTrue_add_false (List.finRange G.numE) T
    rw [List.length_finRange] at h
    unfold OMA.S_mo_325898.countFalse
    unfold OMA.S_mo_325898.countTrue at hcount
    omega
  · intro H eH mulH invH hG f
    exact W24G.univProp eH mulH invH hG f
