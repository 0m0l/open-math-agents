import OMAStatements.S_mo_458240
import Mathlib

open OMA.S_mo_458240

private lemma symContr (X : Type*) [TopologicalSpace X] [ContractibleSpace X] (n : ℕ) : ContractibleSpace (Quotient (permutationSetoid X n)) := by
  obtain ⟨a, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic X).mp inferInstance
  let s := permutationSetoid X n
  let q := @Quotient.mk _ s
  have hq : Topology.IsQuotientMap q := isQuotientMap_quotient_mk'
  let F (p : unitInterval × Quotient s) : Quotient s := Quotient.map (fun (v : Fin n → X) i => H (p.1, v i)) (by
    intro b c h
    obtain ⟨σ,hσ⟩ := h
    exact ⟨σ, fun i => congrArg (fun z => H (p.1,z)) (hσ i)⟩) p.2
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨q (fun _ => a), ⟨{ toFun := F, continuous_toFun := ?_, map_zero_left := ?_, map_one_left := ?_ }⟩⟩
  · let G (v : Quotient s) : C(unitInterval, Quotient s) := ⟨fun t => F (t,v), by
        induction v using Quotient.inductionOn with
        | _ b => change Continuous (fun t : unitInterval => q (fun i => H (t,b i))); apply hq.continuous.comp; fun_prop⟩
    have hg : Continuous G := by
      apply hq.continuous_iff.mpr
      let K : C((Fin n → X) × unitInterval, Quotient s) := ⟨fun p => q (fun i => H (p.2,p.1 i)), by apply hq.continuous.comp; fun_prop⟩
      exact K.curry.continuous
    change Continuous (fun p : unitInterval × Quotient s => G p.2 p.1)
    fun_prop
  · intro v
    induction v using Quotient.inductionOn with
    | _ b => change q (fun i => H (0,b i)) = q b; simp
  · intro v
    induction v using Quotient.inductionOn with
    | _ b => change q (fun i => H (1,b i)) = q (fun _ => a); simp

theorem OMA.solution : type_of% @OMA.S_mo_458240.main := by
  intro n hn
  refine ⟨fun X _ _ => symContr X n, ?_⟩
  letI := symContr (ℝ × ℝ) n
  intro x
  exact (simply_connected_iff_paths_homotopic.mp inferInstance).2 x x
