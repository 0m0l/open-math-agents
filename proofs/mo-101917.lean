import OMAStatements.S_mo_101917

/-!
Source: https://mathoverflow.net/questions/101917
Credit: @Kay0k1

Periodic dynamics on any space: every finite observation has at most k^p distinct orbit names of any length for period p and alphabet size k. This uniform complexity bound is the zero entropy mechanism; no general smooth Ruelle theorem.
-/

open OMA.S_mo_101917

theorem OMA.solution : type_of% @OMA.S_mo_101917.main := by
  intro X f p k hp hf obs N
  have H : ∀ i : ℕ, f^[i] = f^[i % p] := by
    intro i
    calc
      f^[i] = f^[i % p + p * (i / p)] := congrArg (fun n => f^[n]) (Nat.mod_add_div i p).symm
      _ = f^[i % p] := by rw [Function.iterate_add, Function.iterate_mul, hf]; simp
  let g := fun w : Fin p → Fin k => fun i : Fin N => w ⟨i.val % p, Nat.mod_lt _ hp⟩
  have hs : Set.range (fun x : X => fun i : Fin N => obs (f^[i.val] x)) ⊆ Set.range g := by
    rintro _ ⟨x,rfl⟩
    refine ⟨fun j => obs (f^[j.val] x), ?_⟩
    funext i
    exact congrArg (fun u : X → X => obs (u x)) (H i.val).symm
  refine ⟨hs, (Set.ncard_le_ncard hs (Set.finite_range g)).trans ?_⟩
  rw [← Set.image_univ]
  apply le_trans (Set.ncard_image_le (s := Set.univ) (f := g))
  simp [Nat.card_eq_fintype_card]

