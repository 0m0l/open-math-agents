import OMAStatements.S_mo_475391

-- Credit: @wwise657

open OMA.S_mo_475391

private lemma L {α} [LinearOrder α] :
    ∀ {x y : List α}, x.Perm y → y.Pairwise (· ≥ ·) → x ≤ y
  | _, [], h, _ => by simp [h.eq_nil]
  | [], _ :: _, _, _ => le_of_lt .nil
  | a :: x, b :: y, h, .cons p q => by
    rcases lt_or_eq_of_le ((List.mem_cons.1 (h.mem_iff.1 (by simp))).elim le_of_eq (p a)) with l | rfl
    · exact le_of_lt (.rel l)
    · exact List.cons_le_cons _ (L h.cons_inv q)

theorem OMA.solution : type_of% @OMA.S_mo_475391.main := fun _ _ A =>
  ⟨fun ρ σ =>
    (L ((ρ.ofFn_comp_perm _).trans ((descendingRows A σ).ofFn_comp_perm _).symm)
        (Antitone.sortedGE_ofFn (f := rowWord A σ ∘ descendingRows A σ)
          (Tuple.monotone_sort (fun i => OrderDual.toDual (rowWord A σ i)))).pairwise).trans
      (Finset.le_max' _ _ (Finset.mem_image_of_mem (bestForColumns A) (Finset.mem_univ σ))),
   let ⟨σ, _, h⟩ := Finset.mem_image.1 (Finset.max'_mem (Finset.univ.image (bestForColumns A)) _)
   ⟨_, σ, h.symm⟩⟩
