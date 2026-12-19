import OMAStatements.S_mo_46444

-- Credit: @bigdegenenergy
namespace OMA.R_mo_46444_R3

/-- The fixed-point exclusion for prime orders. -/
def H1 : Prop :=
  ∀ n : ℕ, n.Prime → ¬ OMA.S_mo_46444.HasGnu n n

/-- The remaining fixed-point exclusion for composite orders. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime → ¬ OMA.S_mo_46444.HasGnu n n

/-- Any two groups in the proposed prime-order list would be isomorphic. -/
theorem primeCase : H1 := by
  intro n hp h
  obtain ⟨G, groups, hcard, hdistinct, _⟩ := h
  let i : Fin n := ⟨0, lt_trans Nat.zero_lt_one hp.one_lt⟩
  let j : Fin n := ⟨1, hp.one_lt⟩
  letI : Fact n.Prime := ⟨hp⟩
  have hiso : Nonempty (@MulEquiv (G i) (G j) (groups i).toMul (groups j).toMul) :=
    ⟨@mulEquivOfPrimeCardEq (G i) (G j) n (groups i) (groups j) inferInstance
      (hcard i) (hcard j)⟩
  have hij : i = j := hdistinct i j hiso
  exact Nat.noConfusion (congrArg Fin.val hij)

/-- An order strictly greater than one is either prime or composite. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_46444.main := by
  intro hprime hcomposite n hn
  by_cases hp : n.Prime
  · exact hprime n hp
  · exact hcomposite n hn hp

end OMA.R_mo_46444_R3
