import OMAStatements.S_mo_354302
import Mathlib

open OMA.S_mo_354302

theorem OMA.solution : type_of% @OMA.S_mo_354302.main := by
  refine ⟨⟨MvPolynomial.X 0, fun K _ => ?_, fun p hp => ?_⟩, fun n K _ S => ?_⟩
  · rw [MvPolynomial.map_X]
    exact (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero 0)).mpr MvPolynomial.X_prime
  · haveI : NeZero p := ⟨hp.ne_zero⟩
    have hpts : points p (MvPolynomial.X 0) = {x | x 0 = 0} := by
      ext x; simp [points]
    have e : (points p (MvPolynomial.X 0)) ≃ ZMod p := by
      rw [hpts]
      exact { toFun := fun x => x.1 1
              invFun := fun a => ⟨![0, a], by simp⟩
              left_inv := fun x => by
                ext i; fin_cases i <;> simp; exact x.2.symm
              right_inv := fun a => by simp }
    have h0 : project p (MvPolynomial.X 0) 0 = {0} := by
      ext a; simp only [project, hpts]; constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro ha; exact ⟨![a, 0], by simpa using ha, by simp⟩
    have h1 : project p (MvPolynomial.X 0) 1 = Set.univ := by
      ext a; simp only [project, hpts, Set.mem_univ, iff_true]
      exact ⟨![0, a], by simp, by simp⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.card_congr e, Nat.card_zmod]
    · rw [h0]; simp
    · rw [h1, Nat.card_univ, Nat.card_zmod]
  · haveI := Fintype.ofFinite K
    classical
    let T : Set (Fin n → K) := Set.pi Set.univ (fun i => (fun x => x i) '' S)
    have hST : S ⊆ T := fun x hx i _ => ⟨x, hx, rfl⟩
    calc Nat.card S ≤ Nat.card T := Nat.card_mono (Set.toFinite _) hST
      _ = ∏ i : Fin n, Nat.card ((fun x => x i) '' S) := by
        rw [Nat.card_congr (Equiv.Set.univPi _), Nat.card_pi]
