import OMAStatements.S_mo_82866
import Mathlib
/-- Counterexample m = n = 1, θ = 1, ω = dy, evaluated at the index {0}: signs differ (-1 vs 1). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82866.main) := by
  intro h
  have hS : OMA.S_mo_82866.IsSignature (fun _ : Fin 1 => (1 : ℝ)) := fun _ => Or.inl rfl
  have key := congrFun (h 1 1 0 1 (fun _ => 1) (fun _ => 1)
    (fun I => if I.card = 0 then 1 else 0) (fun J => if J.card = 1 then 1 else 0) hS hS
    (by intro I hI; simp [hI])
    (by intro J hJ; simp [hJ])) {0}
  simp only [OMA.S_mo_82866.hodgeStar, OMA.S_mo_82866.prodWedge,
    OMA.S_mo_82866.leftPart, OMA.S_mo_82866.rightPart, OMA.S_mo_82866.invCount] at key
  have h1 : ({0}ᶜ : Finset (Fin (1 + 1))) = {1} := by decide
  have h2 : ((({1} : Finset (Fin (1 + 1))) ×ˢ {0}).filter (fun p => p.2 < p.1)).card = 1 := by
    decide
  have h3 : Finset.univ.filter (fun i : Fin 1 => Fin.castAdd 1 i ∈ ({1} : Finset (Fin (1 + 1))))
      = ∅ := by decide
  have h4 : Finset.univ.filter (fun i : Fin 1 => Fin.natAdd 1 i ∈ ({1} : Finset (Fin (1 + 1))))
      = Finset.univ := by decide
  have h5 : Finset.univ.filter (fun i : Fin 1 => Fin.castAdd 1 i ∈ ({0} : Finset (Fin (1 + 1))))
      = Finset.univ := by decide
  have h6 : Finset.univ.filter (fun i : Fin 1 => Fin.natAdd 1 i ∈ ({0} : Finset (Fin (1 + 1))))
      = ∅ := by decide
  simp only [h1, h2, h3, h4, h5, h6] at key
  have h7 : (Finset.univ : Finset (Fin 1))ᶜ = ∅ := by decide
  have h8 : (∅ : Finset (Fin 1))ᶜ = Finset.univ := by decide
  simp only [h7, h8] at key
  simp [Fin.append] at key
  have h9 : (1 : Fin (1 + 1)) = Fin.natAdd 1 0 := rfl
  rw [h9, Fin.addCases_right] at key
  linarith
