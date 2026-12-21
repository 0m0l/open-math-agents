import OMAStatements.S_mo_156150
import Mathlib

-- Problem: mo-156150
-- Upstream: https://mathoverflow.net/questions/156150
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_156150
open OMA.S_mo_156150

variable (G : Grp) {n : ℕ} (r : Fin n → G.Carrier)

lemma app (u v : Word n) :
    evalWord G r (u ++ v) = G.mul (evalWord G r u) (evalWord G r v) := by
  induction u with
  | nil => simp [evalWord, G.one_mul]
  | cons p u ih =>
    obtain ⟨i,b⟩ := p
    cases b <;> simp [evalWord, ih, G.mul_assoc]

lemma uniq {x y : G.Carrier} (h : G.mul x y = G.one) : y = G.inv x := by
  calc
    y = G.mul (G.mul (G.inv x) x) y := by rw [G.mul_left_inv, G.one_mul]
    _ = _ := by rw [G.mul_assoc, h, G.mul_one]

lemma rev (u : Word n) : evalWord G r (invertWord u) = G.inv (evalWord G r u) := by
  apply uniq
  induction u with
  | nil => simp [evalWord, invertWord, G.one_mul]
  | cons p u ih =>
    obtain ⟨i,b⟩ := p
    cases b <;> simp only [invertWord, app, evalWord, Bool.not_false, Bool.not_true,
      G.mul_one] <;> rw [G.mul_assoc, ← G.mul_assoc (evalWord G r u), ih, G.one_mul]
    · exact G.mul_left_inv _
    · exact G.mul_right_inv _

def sat (b : BandRel n) :=
  G.mul (G.mul (evalWord G r b.conj) (r b.src)) (G.inv (evalWord G r b.conj)) = r b.dst

lemma satInv (b : BandRel n) : sat G r (invertBand b) ↔ sat G r b := by
  simp only [sat, invertBand, rev, uniq G (G.mul_left_inv (evalWord G r b.conj)) |>.symm]
  constructor <;> intro h <;> rw [← h] <;>
    simp only [G.mul_assoc, G.mul_left_inv, G.mul_right_inv, G.mul_one] <;>
    rw [← G.mul_assoc] <;> simp [G.mul_right_inv, G.mul_left_inv, G.one_mul]

lemma satSlide (b : BandRel n) :
    sat G r {b with conj := b.conj ++ [(b.src,true)]} ↔ sat G r b := by
  have h (x y : G.Carrier) : G.inv (G.mul x y) = G.mul (G.inv y) (G.inv x) := by
    symm
    apply uniq
    rw [G.mul_assoc, ← G.mul_assoc y, G.mul_right_inv, G.one_mul, G.mul_right_inv]
  simp only [sat, app, evalWord, G.mul_one, h]
  rw [G.mul_assoc (G.mul _ _), ← G.mul_assoc (r b.src), G.mul_right_inv, G.one_mul]

def liftB (b : BandRel n) : BandRel (n+1) :=
  ⟨b.src.castSucc,b.dst.castSucc,b.conj.map (fun p => (p.1.castSucc,p.2))⟩

lemma liftW (s : Fin (n+1) → G.Carrier) (w : Word n) :
    evalWord G s (w.map (fun p => (p.1.castSucc,p.2))) =
      evalWord G (fun i : Fin n => s i.castSucc) w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨i,b⟩ := p
    cases b <;> simp [evalWord, ih]

variable (P : RibbonPres) (a : Fin (P.numDisks+1)) (w : Word (P.numDisks+1))

def valNew (s : Fin (P.numDisks+1) → G.Carrier) :=
  G.mul (G.mul (evalWord G s w) (s a)) (G.inv (evalWord G s w))

lemma stabRep (s : Fin (P.numDisks+2) → G.Carrier) :
    IsRibbonRep (stabilize P a w) G s ↔
      valNew G P a w (fun i => s i.castSucc) = s (Fin.last _) ∧
      IsRibbonRep P G (fun i => s i.castSucc) := by
  change (∀ b ∈ (⟨a.castSucc, Fin.last _, w.map (fun p => (p.1.castSucc,p.2))⟩ :: P.bands.map liftB), sat G s b) ↔ _
  rw [List.forall_mem_cons, List.forall_mem_map]
  simp only [sat, liftB, liftW, valNew, IsRibbonRep]

abbrev R (X : RibbonPres) (H : Grp) := {s // IsRibbonRep X H s}

def extendRep : R P G ≃ R (stabilize P a w) G where
  toFun x := ⟨Fin.lastCases (n := P.numDisks+1) (motive := fun _ => G.Carrier) (valNew G P a w x.val) x.val, by
    apply (stabRep G P a w _).mpr
    have he (v : G.Carrier) : (fun i : Fin (P.numDisks+1) => Fin.lastCases (motive := fun _ => G.Carrier) v x.val i.castSucc) = x.val := funext fun _ => Fin.lastCases_castSucc _
    rw [he, Fin.lastCases_last]
    exact ⟨rfl, x.property⟩⟩
  invFun y := ⟨fun i => y.val i.castSucc, ((stabRep G P a w _).mp y.property).2⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    simp only [Fin.lastCases_castSucc]
  right_inv y := by
    apply Subtype.ext
    funext i
    change Fin (P.numDisks+2) at i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.lastCases_last]
      exact ((stabRep G P a w _).mp y.property).1
    · simp only [Fin.lastCases_castSucc]

lemma equivRep {X Y : RibbonPres} (e : StableEquiv X Y) : Nonempty (R X G ≃ R Y G) := by
  induction e with
  | refl => exact ⟨Equiv.refl _⟩
  | symm _ ih => exact ⟨ih.some.symm⟩
  | trans _ _ ih jh => exact ⟨ih.some.trans jh.some⟩
  | stab X i u => exact ⟨extendRep G X i u⟩
  | invBand X l t b h | swapBands X l t b c h | selfSlide X l t b h =>
    refine ⟨Equiv.subtypeEquivRight (fun s => ?_)⟩
    change (∀ d ∈ X.bands, sat G s d) ↔ ∀ d ∈ _, sat G s d
    rw [h]
    simp only [List.forall_mem_append, List.forall_mem_cons, satInv, satSlide]
    <;> tauto

def clean (b : BandRel n) : Prop :=
  (b.src < b.dst → (b.dst,true) ∉ b.conj) ∧ (b.dst < b.src → (b.src,false) ∉ b.conj)

lemma memRev (i : Fin n) (b : Bool) (u : Word n) :
    (i,b) ∈ invertWord u ↔ (i,!b) ∈ u := by
  induction u with
  | nil => simp [invertWord]
  | cons p u ih =>
    obtain ⟨j,c⟩ := p
    cases b <;> cases c <;> simp [invertWord, ih, or_comm]

lemma cleanInv (b : BandRel n) : clean (invertBand b) ↔ clean b := by
  simp [clean, invertBand, memRev, and_comm]

lemma cleanSlide (b : BandRel n) :
    clean {b with conj := b.conj ++ [(b.src,true)]} ↔ clean b := by
  simp [clean]
  grind

lemma cleanLift (b : BandRel n) : clean (liftB b) ↔ clean b := by
  simp [clean, liftB, List.mem_map]

def good (X : RibbonPres) := ∀ b ∈ X.bands, clean b

lemma stable {X Y : RibbonPres} (e : StableEquiv X Y) : good X ↔ good Y := by
  induction e with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | stab X i u =>
    change good X ↔ ∀ b ∈ (⟨i.castSucc, Fin.last _, u.map (fun p => (p.1.castSucc,p.2))⟩ ::
      X.bands.map liftB), clean b
    rw [List.forall_mem_cons, List.forall_mem_map]
    simp only [cleanLift]
    have hn (j : Fin (X.numDisks+1)) : j.castSucc ≠ Fin.last _ :=
      ne_of_lt (Fin.castSucc_lt_last j)
    simp [good, clean, List.mem_map, hn, not_lt_of_ge (Fin.castSucc_lt_last i).le]
  | invBand X l t b h | swapBands X l t b c h | selfSlide X l t b h =>
    unfold good
    rw [h]
    simp only [List.forall_mem_append, List.forall_mem_cons, cleanInv, cleanSlide]
    <;> tauto

lemma ab (hc : ∀ x y, G.mul x y = G.mul y x) (x y : G.Carrier) :
    G.mul (G.mul x y) (G.inv x) = y := by
  rw [hc x y, G.mul_assoc, G.mul_right_inv, G.mul_one]

lemma constantRep (hc : ∀ x y, G.mul x y = G.mul y x)
    (s : Fin (P.numDisks+1) → G.Carrier) (hs : IsRibbonRep P G s)
    {i j} (h : BandReach P i j) : s j = s i := by
  have eqs (b) (hb : b ∈ P.bands) : s b.src = s b.dst := by
    simpa only [ab G hc] using hs b hb
  induction h with
  | refl => rfl
  | step_fwd hb _ ih => exact ih.trans (eqs _ hb).symm
  | step_bwd hb _ ih => exact ih.trans (eqs _ hb)

def single (u : Word 2) : RibbonPres := ⟨1,[⟨0,1,u⟩]⟩

lemma connected (u : Word 2) : IsConnectedRibbon (single u) := by
  refine ⟨rfl, fun i => ?_⟩
  change Fin 2 at i
  fin_cases i
  · exact BandReach.refl _
  · exact BandReach.step_fwd (b := ⟨0,1,u⟩) (List.mem_cons_self) (BandReach.refl _)

lemma bij {X Y : RibbonPres} (e : R X G ≃ R Y G) : RepBijection X Y G :=
  ⟨e, e.symm, e.left_inv, e.right_inv⟩

lemma singleRep (hc : ∀ x y, G.mul x y = G.mul y x) (u : Word 2)
    (s : Fin 2 → G.Carrier) : IsRibbonRep (single u) G s ↔ s 0 = s 1 := by
  change (∀ b ∈ ([⟨0,1,u⟩] : List (BandRel 2)), sat G s b) ↔ _
  simp [sat, ab G hc]

end OMA.Aux_mo_156150

open OMA.Aux_mo_156150 in
theorem OMA.solution : type_of% @OMA.S_mo_156150.main := by
  refine ⟨fun _ _ h G => bij G (equivRep G h).some,
    fun X h G hc s hs i => constantRep G X hc s hs (h.2 i), ?_⟩
  refine ⟨single [], single [(0,true),(1,true)], rfl, rfl, connected _, connected _, ?_, ?_⟩
  · intro G hc
    apply bij G
    exact Equiv.subtypeEquivRight fun s =>
      (singleRep G hc [] s).trans (singleRep G hc [(0,true),(1,true)] s).symm
  · intro h
    have hg : good (single []) := by
      change ∀ b ∈ ([⟨0,1,[]⟩] : List (S_mo_156150.BandRel 2)), clean b
      simp [clean]
    have bad := (stable h).mp hg ⟨0,1,[(0,true),(1,true)]⟩ List.mem_cons_self
    exact bad.1 (by decide) (by exact List.mem_cons_of_mem _ List.mem_cons_self)
