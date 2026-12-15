import OMAStatements.S_mo_100595

open Set Topology OMA.S_mo_100595

theorem OMA.solution : type_of% @OMA.S_mo_100595.main := by
  intro R
  -- In each row, coordinate zero selects R or its complement, and the tail is a Baire point.
  let U : Set Baire := {y | ∃ n : ℕ,
    (fun k : ℕ => y (Nat.pair n (k + 1))) ∈
      (if y (Nat.pair n 0) = 0 then R else Rᶜ)}
  have hUnion (A : ℕ → Set Baire) (hA : ∀ n, WRed (A n) R) : WRed (⋃ n, A n) U := by
    have hTagged (n : ℕ) :
        ∃ (tag : ℕ) (f : Baire → Baire), Continuous f ∧
          f ⁻¹' (if tag = 0 then R else Rᶜ) = A n := by
      obtain ⟨f, hf, h | h⟩ := hA n
      · exact ⟨0, f, hf, by simpa using h⟩
      · exact ⟨1, f, hf, by simpa using h⟩
    choose tag f hContinuous hPreimage using hTagged
    let F : Baire → Baire := fun x j =>
      Nat.casesOn (Nat.unpair j).2 (tag (Nat.unpair j).1) (f (Nat.unpair j).1 x)
    have hRow (x : Baire) (n k : ℕ) :
        F x (Nat.pair n k) = Nat.casesOn k (tag n) (f n x) := by
      simp only [F, Nat.unpair_pair]
    refine ⟨F, continuous_pi ?_, Or.inl ?_⟩
    · intro j
      dsimp only [F]
      cases (Nat.unpair j).2 with
      | zero => exact continuous_const
      | succ k => exact (continuous_apply k).comp (hContinuous (Nat.unpair j).1)
    · ext x
      simp only [mem_preimage, U, mem_ofPred_eq, mem_iUnion, hRow]
      refine exists_congr (fun n => ?_)
      change x ∈ f n ⁻¹' (if tag n = 0 then R else Rᶜ) ↔ x ∈ A n
      rw [hPreimage n]
  refine ⟨⟨U, ?_⟩, ⟨U, fun A hA => hUnion A (fun n => (hA n).1)⟩⟩
  intro A B hA hB
  let C : ℕ → Set Baire
    | 0 => A
    | _ + 1 => B
  have hC : ∀ n, WRed (C n) R := by
    intro n
    cases n with
    | zero => exact hA.1
    | succ n => exact hB.1
  have hEq : (⋃ n, C n) = A ∪ B := by
    rw [← union_iUnion_nat_succ C]
    change A ∪ (⋃ _ : ℕ, B) = A ∪ B
    rw [iUnion_const]
  rw [← hEq]
  exact hUnion C hC
