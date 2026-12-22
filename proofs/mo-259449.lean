import OMAStatements.S_mo_259449
import Mathlib

-- Problem: mo-259449
-- Upstream: https://mathoverflow.net/questions/259449
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_259449
open OMA.S_mo_259449
variable {k : Nat} (R : (Fin k → Nat) → Bool)

lemma allEval (n : Nat) (f : Nat → PropForm k) :
    evalProp R (bigAnd n f) = boolAll n (fun i => evalProp R (f i)) := by
  induction n <;> simp_all [bigAnd, evalProp, boolAll]

lemma anyEval (n : Nat) (f : Nat → PropForm k) :
    evalProp R (bigOr n f) = boolAny n (fun i => evalProp R (f i)) := by
  induction n <;> simp_all [bigOr, evalProp, boolAny]

lemma semantics (e : Nat → Nat) (p : BForm k) :
    evalProp R (pwTrans e p) = evalBForm R e p := by
  induction p generalizing e <;>
    simp_all [pwTrans, evalBForm, evalProp, allEval, anyEval] <;>
    split <;> simp_all [evalProp]

lemma sound {p : PropForm k} (d : HilbertProof p) : evalProp R p = true := by
  induction d <;> simp_all only [evalProp] <;> grind

variable {A B C : PropForm k}

def ident (p : PropForm k) : HilbertProof (p.imp p) :=
  .mp (.mp (.axS p (p.imp p) p) (.axK p (p.imp p))) (.axK p p)

def chain (d : HilbertProof (B.imp C)) (e : HilbertProof (A.imp B)) :
    HilbertProof (A.imp C) :=
  .mp (.mp (.axS A B C) (.mp (.axK _ A) d)) e

def signed (p : PropForm k) : Prop :=
  ProvableIn (16 * propSize p) (if evalProp R p then p else p.imp .bot)

lemma top : signed R .top := by
  exact ⟨.axTop, by simp [proofSize, propSize]⟩

lemma bot : signed R .bot := by
  exact ⟨.axBot .bot, by simp [proofSize, propSize]⟩

lemma andStep (ha : signed R A) (hb : signed R B) : signed R (A.and B) := by
  unfold signed at *
  cases ea : evalProp R A <;> cases eb : evalProp R B <;>
    simp [evalProp, ea, eb, propSize] at ha hb ⊢ <;>
    obtain ⟨a, sa⟩ := ha <;> obtain ⟨b, sb⟩ := hb
  · refine ⟨chain a (.axAndEL A B), ?_⟩
    simp only [chain, proofSize]
    omega
  · refine ⟨chain a (.axAndEL A B), ?_⟩
    simp only [chain, proofSize]
    omega
  · refine ⟨chain b (.axAndER A B), ?_⟩
    simp only [chain, proofSize]
    omega
  · refine ⟨.mp (.mp (.axAndI A B) a) b, ?_⟩
    simp only [proofSize]
    omega

lemma orStep (ha : signed R A) (hb : signed R B) : signed R (A.or B) := by
  unfold signed at *
  cases ea : evalProp R A <;> cases eb : evalProp R B <;>
    simp [evalProp, ea, eb, propSize] at ha hb ⊢ <;>
    obtain ⟨a, sa⟩ := ha <;> obtain ⟨b, sb⟩ := hb
  · refine ⟨.mp (.mp (.axOrE A B .bot) a) b, ?_⟩
    simp only [proofSize]
    omega
  · refine ⟨.mp (.axOrIR A B) b, ?_⟩
    simp only [proofSize]
    omega
  · refine ⟨.mp (.axOrIL A B) a, ?_⟩
    simp only [proofSize]
    omega
  · refine ⟨.mp (.axOrIL A B) a, ?_⟩
    simp only [proofSize]
    omega

lemma impStep (ha : signed R A) (hb : signed R B) : signed R (A.imp B) := by
  unfold signed at *
  cases ea : evalProp R A <;> cases eb : evalProp R B <;>
    simp [evalProp, ea, eb, propSize] at ha hb ⊢ <;>
    obtain ⟨a, sa⟩ := ha <;> obtain ⟨b, sb⟩ := hb
  · refine ⟨chain (.axBot B) a, ?_⟩
    simp only [chain, proofSize]
    omega
  · refine ⟨chain (.axBot B) a, ?_⟩
    simp only [chain, proofSize]
    omega
  · refine ⟨chain b (.mp (.mp (.axS (A.imp B) A B) (ident (A.imp B))) (.mp (.axK A (A.imp B)) a)), ?_⟩
    simp only [chain, ident, proofSize]
    omega
  · refine ⟨.mp (.axK B A) b, ?_⟩
    simp only [proofSize]
    omega


lemma free (e : Nat → Nat) (p : BForm k) (h : IsRFree p) :
    signed R (pwTrans e p) := by
  induction p generalizing e with
  | eq | lt =>
    simp only [pwTrans]
    split
    · exact top R
    · exact bot R
  | rel => exact False.elim h
  | and _ _ i j => exact andStep R (i e h.1) (j e h.2)
  | or _ _ i j => exact orStep R (i e h.1) (j e h.2)
  | imp _ _ i j => exact impStep R (i e h.1) (j e h.2)
  | ball x t p ih =>
    rw [pwTrans]
    induction evalTerm e t with
    | zero => exact top R
    | succ n hn => exact andStep R hn (ih (updateEnv e x n) h)
  | bex x t p ih =>
    rw [pwTrans]
    induction evalTerm e t with
    | zero => exact bot R
    | succ n hn => exact orStep R hn (ih (updateEnv e x n) h)

lemma taut (n : Nat) (f : Nat → PropForm k) :
    ProvableIn (8 * n + 1) (bigAnd n (fun i => (f i).imp (f i))) := by
  induction n with
  | zero => exact ⟨.axTop, by simp [proofSize]⟩
  | succ n ih =>
    obtain ⟨d, hd⟩ := ih
    rw [bigAnd]
    refine ⟨.mp (.mp (.axAndI _ _) d) (ident (f n)), ?_⟩
    simp only [proofSize, ident]
    omega

lemma non (n : Nat) (f : Nat → Fin k → Nat) (hn : 1 ≤ n) :
    ¬ ∃ B, ProvableIn B (bigAnd n (fun i => .atom (f i))) := by
  rintro ⟨_, d, _⟩
  have h := sound (fun _ => false) d
  cases n with
  | zero => omega
  | succ n => simp [bigAnd, evalProp] at h

end OMA.Aux_mo_259449

open OMA.S_mo_259449 OMA.Aux_mo_259449

theorem OMA.solution : type_of% @OMA.S_mo_259449.main := by
  refine ⟨fun _ => semantics, ?_, ?_, ?_, ?_⟩
  · rintro k p ⟨_, d, _⟩ R
    exact sound R d
  · rintro k e p ⟨_, d, _⟩ R
    rw [← semantics]
    exact sound R d
  · intro k R e p h
    rw [← semantics]
    constructor
    · intro ht
      have hs := free R e p h
      unfold signed at hs
      rw [if_pos ht] at hs
      obtain ⟨d, hd⟩ := hs
      exact ⟨d, Nat.le_succ_of_le hd⟩
    · rintro ⟨d, _⟩
      exact sound R d
  · intro e
    let f : Nat → Fin 1 → Nat := fun i _ => updateEnv e 0 i 0
    exact ⟨taut (e 1) (fun i => .atom (f i)), non (e 1) f⟩
