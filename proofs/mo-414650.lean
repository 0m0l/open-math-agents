import OMAStatements.S_mo_414650

open OMA.S_mo_414650 Matrix Finset

theorem OMA.solution : type_of% @OMA.S_mo_414650.main := by
  intro n
  classical
  let B := {A : OrthogonalTernary (n+1) // ∀ j, A.val 0 j = 0 ∨ A.val 0 j = 1}
  let q (A : B) : Quot (@SignedPermutation (n+1)) := Quot.mk _ A.val
  have hs : Function.Surjective q := by
    intro C
    induction C using Quot.inductionOn with
    | _ A =>
      let s (j : Fin (n+1)) : ℚ := if A.val 0 j = -1 then -1 else 1
      have hsign (j : Fin (n+1)) : s j = 1 ∨ s j = -1 := by
        by_cases h : A.val 0 j = -1 <;> simp [s,h]
      let M := A.val * diagonal s
      have hM (i j : Fin (n+1)) : M i j = A.val i j * s j := mul_diagonal s A.val i j
      have htern (i j : Fin (n+1)) : M i j = -1 ∨ M i j = 0 ∨ M i j = 1 := by
        rw [hM]
        rcases A.property.1 i j with ha|ha|ha <;> rcases hsign j with hb|hb <;> norm_num [ha,hb]
      have hdet : M.det ≠ 0 := by
        change (A.val * diagonal s).det ≠ 0
        rw [det_mul, det_diagonal]
        exact mul_ne_zero A.property.2.1 (prod_ne_zero_iff.mpr
          fun j _ => by rcases hsign j with h | h <;> norm_num [h])
      have horth (i j : Fin (n+1)) (hij : i ≠ j) : ∑ k, M i k * M j k = 0 := by
        rw [← A.property.2.2 i j hij]
        apply sum_congr rfl
        intro k _
        rw [hM,hM]
        rcases hsign k with h|h <;> simp [h]
      let A' : OrthogonalTernary (n+1) := ⟨M,htern,hdet,horth⟩
      have hfirst (j : Fin (n+1)) : M 0 j = 0 ∨ M 0 j = 1 := by
        rw [hM]
        rcases A.property.1 0 j with ha|ha|ha <;> norm_num [s,ha]
      refine ⟨⟨A',hfirst⟩, (Quot.sound ?_).symm⟩
      exact ⟨Equiv.refl _, Equiv.refl _, fun _ => 1, s, fun _ => Or.inl rfl, hsign,
        fun i j => by simpa only [Equiv.refl_apply, one_mul] using hM i j⟩
  let c₀ (x : ℚ) : Fin 2 := if x = 0 then 0 else 1
  let c (x : ℚ) : Fin 3 := if x = -1 then 0 else if x = 0 then 1 else 2
  let T := (Fin (n+1) → Fin 2) × (Fin n → Fin (n+1) → Fin 3)
  let code (A : B) : T :=
    (fun j => c₀ (A.val.val 0 j), fun i j => c (A.val.val i.succ j))
  have hcode : Function.Injective code := by
    intro A D h
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    refine Fin.cases ?_ (fun k => ?_) i
    · have he := congrArg (fun u : T => u.1 j) h
      change c₀ (A.val.val 0 j) = c₀ (D.val.val 0 j) at he
      rcases A.property j with ha|ha <;> rcases D.property j with hb|hb <;>
        norm_num [c₀,ha,hb] at he <;> norm_num [ha,hb]
    · have he := congrArg (fun u : T => u.2 k j) h
      change c (A.val.val k.succ j) = c (D.val.val k.succ j) at he
      rcases A.val.property.1 k.succ j with ha|ha|ha <;>
        rcases D.val.property.1 k.succ j with hb|hb|hb <;>
        norm_num [c,ha,hb] at he <;> norm_num [ha,hb] <;> omega
  letI : Finite B := Finite.of_injective code hcode
  have hT : Nat.card T = 2^(n+1) * 3^(n*(n+1)) := by
    dsimp only [T]
    simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, ← pow_mul]
    rw [Nat.mul_comm (n+1) n]
  exact (Nat.card_le_card_of_surjective q hs).trans
    ((Nat.card_le_card_of_injective code hcode).trans_eq hT)
