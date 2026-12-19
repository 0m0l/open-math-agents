import OMAStatements.S_mo_283449

open OMA.S_mo_283449

-- A two-element left-zero semigroup {0,1} with two successively adjoined identities 2 and 3.
def L : Semigroup (Fin 4) where
  mul x y := ite (x < 2) x (min x y)
  mul_assoc := by decide

-- Fin 6 with I = {0,3} (identity 3) for the commutative case, the right-zero semigroup on Bool,
-- and L for the rest; every clause is checked by decide after unfolding the definitions.
theorem OMA.solution : type_of% @OMA.S_mo_283449.main := by
  refine ⟨⟨Fin 6, inferInstance, (· * 2 = 0), ?_⟩, ⟨_, L, (· < 3), ?_⟩, ⟨Bool, {mul := fun _ y => y, mul_assoc := by decide}, id, ?_⟩, ⟨_, L, (· = 0), ?_⟩, ⟨_, L, (· < 3), ?_⟩⟩ <;>
  delta idealMonoid idealGroup leftIdeal rightIdeal identityOn <;> decide
