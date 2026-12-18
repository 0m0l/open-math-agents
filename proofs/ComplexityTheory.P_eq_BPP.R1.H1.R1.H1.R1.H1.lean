import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H1_R1
import Mathlib

/-!
# Proof of `ComplexityTheory.P_eq_BPP.R1.H1.R1.H1.R1.H1`

When the randomness polynomial `p : Polynomial ℕ` satisfies `p.natDegree = 0` and `p.eval 0 = 0`,
we have `p = 0`, so `p.eval n = 0` for every input length `n`.

We take the constant-1 sample-count polynomial `q = 1` and the constant empty-list generator
`G := fun _ => []`. We construct a single-stack `Turing.FinTM2` that clears its input stack in
`l.length + 1` steps and halts with the empty output `[] = bitEncode []`, showing `IsPolyTime G`.
Since `Fin 0 → Bool` has a single element `Fin.elim0` with `List.ofFn Fin.elim0 = []`, the
empirical and exact acceptance frequencies are both identical (`1` if `R (x, []) = true`, `0`
otherwise), so their difference is `0 < 1 / 6`.
-/

namespace PEqBPPEmptyRandomness

open Turing Turing.TM2.Stmt Computability

private def emptyComputer : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m _ := pop () (fun _ o => o.isSome) (branch id (goto fun _ => ()) halt)

private lemma emptyComputer_step_nil (v : Bool) :
    emptyComputer.step ⟨some (), v, fun _ => []⟩ = some (haltList emptyComputer []) := by
  change some (Turing.TM2.Cfg.mk none false
    (Function.update (fun _ : Unit => ([] : List Bool)) () [])) = _
  congr 1

private lemma emptyComputer_step_cons (v b : Bool) (bs : List Bool) :
    emptyComputer.step ⟨some (), v, fun _ => b :: bs⟩ = some ⟨some (), true, fun _ => bs⟩ := by
  change some (Turing.TM2.Cfg.mk (some ()) true
    (Function.update (fun _ : Unit => b :: bs) () bs)) = _
  congr 1

private lemma emptyComputer_evals (l : List Bool) (v : Bool) :
    (flip bind emptyComputer.step)^[l.length + 1] (some ⟨some (), v, fun _ => l⟩) =
      some (haltList emptyComputer []) := by
  induction l generalizing v with
  | nil =>
    change emptyComputer.step ⟨some (), v, fun _ => []⟩ = some (haltList emptyComputer [])
    exact emptyComputer_step_nil v
  | cons b bs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind emptyComputer.step)^[bs.length + 1]
      (emptyComputer.step ⟨some (), v, fun _ => b :: bs⟩) = _
    rw [emptyComputer_step_cons]
    exact ih true

private lemma initList_emptyComputer (l : List Bool) :
    initList emptyComputer l = ⟨some (), false, fun _ => l⟩ := by
  unfold initList
  congr 1

private noncomputable def constNilComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding (α := List Bool × ℕ)).encode
      (BitstringEncoding.toEncoding (α := List Bool)).encode
      (fun _ : List Bool × ℕ => ([] : List Bool)) where
  tm := emptyComputer
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + 1
  outputsFun a :=
    { steps := ((BitstringEncoding.toEncoding (α := List Bool × ℕ)).encode a).length + 1
      evals_in_steps := by
        let l := List.map (Equiv.refl Bool).invFun
          ((BitstringEncoding.toEncoding (α := List Bool × ℕ)).encode a)
        have hlen : l.length =
            ((BitstringEncoding.toEncoding (α := List Bool × ℕ)).encode a).length :=
          List.length_map _
        have hstep := emptyComputer_evals l false
        rw [hlen, ← initList_emptyComputer] at hstep
        exact hstep
      steps_le_m := by
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, le_refl] }

private lemma isPolyTime_const_nil :
    ComplexityTheory.IsPolyTime (fun _ : List Bool × ℕ => ([] : List Bool)) :=
  ⟨constNilComputable⟩

private lemma eval_eq_zero_of_natDegree_zero {p : Polynomial ℕ}
    (hdeg : p.natDegree = 0) (h0 : p.eval 0 = 0) (n : ℕ) : p.eval n = 0 := by
  have hp : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  rw [hp, Polynomial.eval_C] at h0 ⊢
  exact h0

theorem h1_proof : OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H1_R1.H1 := by
  intro p R hdeg h0 _hR
  refine ⟨1, fun _ => [], isPolyTime_const_nil, ?_⟩
  intro x
  have hp0 : p.eval x.length = 0 := eval_eq_zero_of_natDegree_zero hdeg h0 x.length
  refine ⟨by simp, fun _ _ => by simp [hp0], ?_⟩
  rw [hp0]
  have hcard1 :
      ((Finset.range (Polynomial.eval x.length 1)).filter
          fun _ => R (x, []) = true).card = if R (x, []) = true then 1 else 0 := by
    simp only [Polynomial.eval_one, Finset.range_one, Finset.filter_singleton]
    split_ifs <;> simp
  have hcard2 :
      (Finset.univ.filter
          fun r : Fin 0 → Bool => R (x, List.ofFn r) = true).card =
        if R (x, []) = true then 1 else 0 := by
    have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext r
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i
      exact i.elim0
    rw [huniv]
    simp only [Finset.filter_singleton, List.ofFn_zero]
    split_ifs <;> simp
  rw [hcard1, hcard2]
  simp only [Polynomial.eval_one, pow_zero, Nat.cast_one, div_one, sub_self, abs_zero]
  norm_num

end PEqBPPEmptyRandomness

theorem OMA.solution : OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H1_R1.H1 :=
  PEqBPPEmptyRandomness.h1_proof
