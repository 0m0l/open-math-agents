import OMAStatements.S_mo_379228
import Mathlib

namespace LocalProof
noncomputable def ind (p : ℤ → Prop) : BoundedContinuousFunction ℤ ℝ := by
  classical
  exact {
    toFun := fun x => if p x then 1 else 0
    continuous_toFun := continuous_of_discreteTopology
    map_bounded' := by
      refine ⟨1, ?_⟩
      intro x y
      split_ifs <;> norm_num }

end LocalProof

 theorem OMA.solution : type_of% @OMA.S_mo_379228.main := by
  classical
  intro L hpos htrans hunit
  constructor
  · intro e he
    have ht : L (1 - e) = L e := by
      apply htrans e (1 - e) 1
      intro x
      change 1 - e x = e (x + 1)
      rw [he, he]
      simp only [Int.even_add_one]
      split_ifs <;> norm_num
    rw [map_sub, hunit] at ht
    linarith
  · have hs (s : ℤ) : L (LocalProof.ind (fun x => x = s)) = 0 := by
      let f := LocalProof.ind (fun x => x ≤ s)
      let d := LocalProof.ind (fun x => x = s)
      have ht : L (f - d) = L f := by
        apply htrans f (f - d) 1
        intro x
        dsimp [f, d, LocalProof.ind]
        split_ifs <;> first | omega | norm_num
      rw [map_sub] at ht
      change L d = 0
      linarith
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro e he
      have : e = 0 := by ext x; simpa using he x
      simp [this]
    | @insert s S hnot ih =>
      intro e he
      let d := LocalProof.ind (fun x => x = s)
      have ht : L (e - d) = 0 := by
        apply ih
        intro x
        dsimp [d, LocalProof.ind]
        rw [he]
        by_cases hx : x = s
        · subst x; simp [hnot]
        · simp [Finset.mem_insert, hx]
      rw [map_sub] at ht
      have hd : L d = 0 := hs s
      linarith
