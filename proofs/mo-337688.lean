import OMAStatements.S_mo_337688
import Mathlib

-- Problem: mo-337688
-- Upstream: https://mathoverflow.net/questions/337688
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_337688
open OMA.S_mo_337688
variable {i : Nat}

lemma same (r : Env) (k c : Nat) (x : Obj k) :
    envInsert r k c x k = shiftObj (r k) c x := by simp [envInsert]

lemma diff (r : Env) (k c : Nat) (x : Obj k) (j : Nat) (h : j ≠ k) :
    envInsert r k c x j = r j := by simp [envInsert, h]

lemma swap (r : Env) (k c : Nat) (x : Obj k) (m : Nat) (y : Obj m) :
    envInsert (envInsert r k c x) m 0 y =
    envInsert (envInsert r m 0 y) k (if k = m then c+1 else c) x := by
  funext j n
  by_cases e : k = m
  · subst m
    by_cases a : j = k
    · subst j
      simp only [same]
      cases n with
      | zero => simp [shiftObj]
      | succ n => simp [shiftObj]; split_ifs <;> first | rfl | omega
    · simp [diff, a]
  · by_cases a : j = k
    · subst j
      simp [same, diff, e]
    · by_cases b : j = m
      · subst j
        simp [same, diff, a]
      · simp [diff, a, b]

lemma ltEval (r : Env) (c : Nat) (x : Obj 0) (t : Term) :
    evalTerm (shiftObj (r 0) c x) (liftTerm c t) = evalTerm (r 0) t := by
  induction t with
  | var n =>
    by_cases h : n < c
    · simp [liftTerm, h, evalTerm, shiftObj]; rfl
    · simp [liftTerm, h, evalTerm, shiftObj, show ¬ n+1 < c by omega,
        show n+1 ≠ c by omega]; rfl
  | _ => simp_all [liftTerm, evalTerm]

lemma stEval (r : Env) (c : Nat) (u t : Term) :
    evalTerm (r 0) (substTerm c u t) =
    evalTerm (shiftObj (r 0) c (evalTerm (r 0) u)) t := by
  induction t with
  | var n => simp only [substTerm, evalTerm, shiftObj]; split_ifs <;> simp_all [evalTerm] <;> rfl
  | _ => simp_all [substTerm, evalTerm]

lemma li (r : Env) (k c : Nat) (x : Obj k) (j n : Nat) :
    envInsert r k c x j (if k = j then liftIdx c n else n) = r j n := by
  by_cases e : k = j
  · subst j
    rw [same]
    unfold liftIdx shiftObj
    split_ifs <;> first | rfl | omega
  · simp [diff, e, Ne.symm e]

lemma liftE (r : Env) (k c : Nat) (x : Obj k) (u : Term) : evalTerm (envInsert r k c x 0)
      (if k = 0 then liftTerm c u else u) = evalTerm (r 0) u := by
    by_cases e : k = 0
    · subst k
      simp [same, ltEval]
    · simp [diff, e, Ne.symm e]
lemma liftSat (p : Form i) (r : Env) (k c : Nat) (x : Obj k) :
    SatNeg (envInsert r k c x) (liftForm k c p) ↔ SatNeg r p := by
  induction p generalizing r c with
  | bot => simp [liftForm, SatNeg]
  | eq0 u v =>
    by_cases e : k = 0
    · subst k; simp [liftForm, SatNeg, same, ltEval]
    · simp [liftForm, SatNeg, e, diff, Ne.symm e]
  | mem0 => simp only [liftForm, SatNeg, li, liftE]
  | memHi => simp only [liftForm, SatNeg, li]
  | imp _ _ a b => simp only [liftForm, SatNeg, a, b]
  | all m h p ih => simp only [liftForm, SatNeg, swap r k c x, ih]

lemma sub0 (p : Form i) (r : Env) (c : Nat) (u : Term) :
    SatNeg r (substForm0 c u p) ↔ SatNeg (envInsert r 0 c (evalTerm (r 0) u)) p := by
  induction p generalizing r c u with
  | all m h p ih =>
    by_cases e : m = 0
    · subst m
      simp [substForm0, SatNeg, ih, same, ltEval]
      exact forall_congr' fun y => by erw [swap r 0 c]; rfl
    · simp [substForm0, e, SatNeg, ih, diff, Ne.symm e]
      exact forall_congr' fun y => by erw [swap r 0 c, if_neg (Ne.symm e)]
  | imp _ _ a b => simp only [substForm0, SatNeg, a, b]
  | _ => simp [substForm0, SatNeg, stEval, envInsert]

lemma si (r : Env) (k c v j n : Nat) :
    r j (if k = j then substIdx c v n else n) =
    envInsert r k c (r k v) j n := by
  by_cases e : k = j
  · subst j
    rw [same, if_pos rfl]
    unfold substIdx shiftObj
    split_ifs <;> rfl
  · simp [diff, Ne.symm e, e]

lemma subH (p : Form i) (r : Env) (k c v : Nat) (hk : k ≠ 0) :
    SatNeg r (substFormHi k c v p) ↔ SatNeg (envInsert r k c (r k v)) p := by
  induction p generalizing r c v with
  | all m h p ih =>
    by_cases e : k = m
    · subst m
      simp [substFormHi, SatNeg, ih, swap r k c, same, shiftObj]
    · simp [substFormHi, SatNeg, ih, swap r k c, diff, e]
  | imp _ _ a b => simp only [substFormHi, SatNeg, a, b]
  | memHi m h a b => simp only [substFormHi, SatNeg]; rw [si r k c v (m+2) b, si r k c v (m+1) a]
  | mem0 t h b => simp only [substFormHi, SatNeg]; rw [si r k c v 1 b, diff _ k _ _ 0 (Ne.symm hk)]
  | _ => simp [substFormHi, SatNeg, diff, Ne.symm hk]

lemma sound (p : Form i) (d : Proof i p) (r : Env) : SatNeg r p := by
  induction d generalizing r with
  | axAllVac k h p => simp [SatNeg, liftSat]; exact fun a _ => a
  | axAllInst0 p t => simp only [SatNeg, sub0]; exact fun a => a _
  | axAllInstHi k h p v =>
    simp only [SatNeg, subH p r _ _ _ (Nat.succ_ne_zero k)]
    exact fun a => a _
  | mp _ _ a b => exact (show SatNeg r _ → SatNeg r _ from a r) (b r)
  | gen k h _ a => simp only [SatNeg]; exact fun _ => a _
  | axInd p =>
    simp only [SatNeg, sub0, evalTerm]
    intro base step n
    induction (show Nat from n) with
    | zero => exact base
    | succ n ih =>
      have s := step n ih
      erw [same r 0 0 n] at s
      simp only [shiftObj, lt_irrefl, if_false] at s
      erw [swap r 0 0 n 0, if_pos rfl, liftSat] at s
      exact s
  | axComp0 h p =>
    simp [fEx, fNot, fIff, fAnd, SatNeg]
    refine ⟨fun x => SatNeg (envInsert r 0 0 x) p, ?_⟩
    intro x
    erw [swap r 1 0 _ 0, if_neg (by decide : (1:Nat) ≠ 0)]
    erw [liftSat]; simp [evalTerm, envInsert, shiftObj]
  | axCompHi k h p =>
    simp [fEx, fNot, fIff, fAnd, SatNeg]
    refine ⟨fun x => SatNeg (envInsert r (k+1) 0 x) p, ?_⟩
    intro x
    erw [swap r (k+2) 0 _ (k+1), if_neg (by omega : k+2 ≠ k+1)]
    erw [liftSat]; simp [envInsert, shiftObj]
  | _ => simp [SatNeg, fNot, evalTerm, Nat.mul_succ] <;> grind

def baseEnv : Env
  | 0 => fun _ => (0 : Nat)
  | _ + 1 => fun _ _ => False

lemma con (i : Nat) (d : Proof i .bot) : False := by
  have h := sound _ d baseEnv
  exact h

end OMA.Aux_mo_337688

open OMA.Aux_mo_337688 in
theorem OMA.solution : type_of% @OMA.S_mo_337688.main := by
  refine ⟨fun _ => sound, fun i _ d _ => con i d, con,
    ⟨fun _ d _ => con 1 d, con 1⟩, ?_, ?_⟩
  · rintro i ⟨f, hf⟩
    obtain ⟨a, ha⟩ := hf (fun x => ¬ f x x)
    exact iff_not_self (iff_of_eq (congrFun ha a))
  · intro α T h
    obtain ⟨d, hd⟩ := h (fun x => ¬ T x)
    exact iff_not_self hd
