import OMAReductions.R_opg_p_vs_np_R9
import Mathlib

namespace OMA.R_opg_p_vs_np_R9.H4Proof

open Computability Turing StateTransition OMA.S_opg_p_vs_np
open Turing.TM2.Stmt

/-- Three control labels for the emptiness-and-empty-witness verifier machine. -/
private inductive Label
  | start
  | skipX
  | drain
  deriving DecidableEq

private instance : Fintype Label where
  elems := {.start, .skipX, .drain}
  complete
    | .start => by simp
    | .skipX => by simp
    | .drain => by simp

/-- The single-stack `FinTM2` deciding `(x.isEmpty == b) && w.isEmpty` on `encodeBitPair (x, w)`. -/
private def verifierTM (b : Bool) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Label
  main := .start
  σ := Option Bool
  initialState := none
  m
    | .start =>
        pop () (fun _ o => o) <|
        branch (fun v => v == some false)
          (pop () (fun _ o => o) <|
            branch (fun v => v.isNone)
              (push () (fun _ => b) <| load (fun _ => none) halt)
              (load (fun _ => none) <| goto (fun _ => .drain)))
          (pop () (fun _ _ => none) <| goto (fun _ => .skipX))
    | .skipX =>
        pop () (fun _ o => o) <|
        branch (fun v => v == some false)
          (pop () (fun _ o => o) <|
            branch (fun v => v.isNone)
              (push () (fun _ => !b) <| load (fun _ => none) halt)
              (load (fun _ => none) <| goto (fun _ => .drain)))
          (pop () (fun _ _ => none) <| goto (fun _ => .skipX))
    | .drain =>
        pop () (fun _ o => o) <|
        branch (fun v => v.isNone)
          (push () (fun _ => false) <| load (fun _ => none) halt)
          (load (fun _ => none) <| goto (fun _ => .drain))

private def cfg (b : Bool) (l : Label) (s : List Bool) : (verifierTM b).Cfg :=
  ⟨some l, none, fun _ => s⟩

private def haltCfg (b : Bool) (r : Bool) : (verifierTM b).Cfg :=
  ⟨none, none, fun _ => [r]⟩

private lemma initList_eq (b : Bool) (s : List Bool) :
    initList (verifierTM b) s = cfg b .start s := by
  simp only [initList, cfg, verifierTM]
  rfl

private lemma haltList_eq (b : Bool) (r : Bool) :
    haltList (verifierTM b) [r] = haltCfg b r := by
  simp only [haltList, haltCfg, verifierTM]
  rfl

private lemma evals_succ {σ : Type*} {f : σ → Option σ} {a a' : σ} {b : Option σ} {k : ℕ}
    (h1 : f a = some a') (h2 : (flip bind f)^[k] (some a') = b) :
    (flip bind f)^[k + 1] (some a) = b := by
  rw [Function.iterate_succ_apply]
  change (flip bind f)^[k] (f a) = b
  rw [h1, h2]

private lemma drain_evals (b : Bool) (s : List Bool) :
    (flip bind (verifierTM b).step)^[s.length + 1] (some (cfg b .drain s)) =
      some (haltCfg b false) := by
  induction s with
  | nil =>
    refine evals_succ ?_ rfl
    simp [verifierTM, cfg, haltCfg, TM2.step, TM2.stepAux, Function.update]
    congr 2
  | cons c cs ih =>
    refine evals_succ ?_ ih
    simp [verifierTM, cfg, TM2.step, TM2.stepAux, Function.update]
    congr 2

private lemma skipX_evals (b : Bool) (x w : List Bool) :
    (flip bind (verifierTM b).step)^[x.length + w.length + 1]
      (some (cfg b .skipX (encodeBitsWithEnd x ++ w))) =
      some (haltCfg b ((!b) && w.isEmpty)) := by
  induction x with
  | nil =>
    cases w with
    | nil =>
      refine evals_succ ?_ rfl
      simp [verifierTM, encodeBitsWithEnd, cfg, haltCfg, TM2.step, TM2.stepAux, Function.update]
      congr 2
    | cons c cs =>
      have hstep : (verifierTM b).step (cfg b .skipX (encodeBitsWithEnd [] ++ c :: cs)) =
          some (cfg b .drain cs) := by
        simp [verifierTM, encodeBitsWithEnd, cfg, TM2.step, TM2.stepAux, Function.update]
        congr 2
      simpa [Nat.add_assoc] using evals_succ hstep (drain_evals b cs)
  | cons a xs ih =>
    have hstep : (verifierTM b).step (cfg b .skipX (encodeBitsWithEnd (a :: xs) ++ w)) =
        some (cfg b .skipX (encodeBitsWithEnd xs ++ w)) := by
      simp [verifierTM, encodeBitsWithEnd, cfg, TM2.step, TM2.stepAux, Function.update]
      congr 2
    have hlen : (a :: xs).length + w.length + 1 = (xs.length + w.length + 1) + 1 := by
      simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    rw [hlen]
    exact evals_succ hstep ih

private lemma start_evals (b : Bool) (x w : List Bool) :
    (flip bind (verifierTM b).step)^[x.length + w.length + 1]
      (some (cfg b .start (encodeBitsWithEnd x ++ w))) =
      some (haltCfg b ((x.isEmpty == b) && w.isEmpty)) := by
  cases x with
  | nil =>
    cases w with
    | nil =>
      refine evals_succ ?_ rfl
      simp [verifierTM, encodeBitsWithEnd, cfg, haltCfg, TM2.step, TM2.stepAux, Function.update]
      congr 2
    | cons c cs =>
      have hstep : (verifierTM b).step (cfg b .start (encodeBitsWithEnd [] ++ c :: cs)) =
          some (cfg b .drain cs) := by
        simp [verifierTM, encodeBitsWithEnd, cfg, TM2.step, TM2.stepAux, Function.update]
        congr 2
      simpa [Nat.add_assoc] using evals_succ hstep (drain_evals b cs)
  | cons a xs =>
    have hstep : (verifierTM b).step (cfg b .start (encodeBitsWithEnd (a :: xs) ++ w)) =
        some (cfg b .skipX (encodeBitsWithEnd xs ++ w)) := by
      simp [verifierTM, encodeBitsWithEnd, cfg, TM2.step, TM2.stepAux, Function.update]
      congr 2
    have hlen : (a :: xs).length + w.length + 1 = (xs.length + w.length + 1) + 1 := by
      simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    rw [hlen]
    have hres : (((a :: xs).isEmpty == b) && w.isEmpty) = ((!b) && w.isEmpty) := by
      cases b <;> rfl
    rw [hres]
    exact evals_succ hstep (skipX_evals b xs w)

private lemma encodeBitsWithEnd_length (x : List Bool) :
    (encodeBitsWithEnd x).length = 2 * x.length + 1 := by
  induction x with
  | nil => rfl
  | cons a xs ih =>
    simp [encodeBitsWithEnd, ih]
    omega

end OMA.R_opg_p_vs_np_R9.H4Proof

theorem OMA.solution : OMA.R_opg_p_vs_np_R9.H4 := by
  intro b
  refine ⟨{
    tm := OMA.R_opg_p_vs_np_R9.H4Proof.verifierTM b
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X
    outputsFun := fun ⟨x, w⟩ => {
      steps := x.length + w.length + 1
      evals_in_steps := by
        convert OMA.R_opg_p_vs_np_R9.H4Proof.start_evals b x w using 2
        · rw [← OMA.R_opg_p_vs_np_R9.H4Proof.initList_eq]
          exact congrArg (Option.some ∘ Turing.initList (OMA.R_opg_p_vs_np_R9.H4Proof.verifierTM b))
            (List.map_id _)
        · rw [← OMA.R_opg_p_vs_np_R9.H4Proof.haltList_eq]
          congr 1
      steps_le_m := by
        simp only [Polynomial.eval_X, OMA.S_opg_p_vs_np.encodeBitPair, List.length_append,
          OMA.R_opg_p_vs_np_R9.H4Proof.encodeBitsWithEnd_length]
        omega
    }
  }⟩
