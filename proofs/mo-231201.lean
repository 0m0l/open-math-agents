import OMAStatements.S_mo_231201

def OMA_H_S.symS (K : Type) [Field K] (g : ℕ) : Submodule K (Matrix (Fin g) (Fin g) K) :=
  { carrier := {M | M.IsSymm}
    add_mem' := fun {A B} hA hB => hA.add hB
    zero_mem' := Matrix.isSymm_zero
    smul_mem' := fun c {A} hA => hA.smul c }

def OMA_H_S.symEquiv (K : Type) [Field K] (g : ℕ) : symS K g ≃ₗ[K] (Sym2 (Fin g) → K) where
  toFun M := Sym2.lift ⟨fun i j => M.1 i j, fun i j => M.2.apply j i⟩
  map_add' A B := funext (Sym2.ind fun i j => by simp)
  map_smul' c A := funext (Sym2.ind fun i j => by simp)
  invFun f := ⟨.of fun i j => f s(i, j), .ext fun i j => by simp [Sym2.eq_swap]⟩
  left_inv M := by ext; simp
  right_inv f := funext (Sym2.ind fun i j => by simp)

theorem OMA.solution : type_of% @OMA.S_mo_231201.main := by
  refine ⟨fun K _ g => (OMA_H_S.symEquiv K g).finrank_eq.trans
      (by simp [Sym2.card, Nat.choose_two_right, mul_comm]),
    fun g d hg hd => by dsimp only; omega,
    fun R P E _ _ _ _ _ _ π hπ => Module.projective_lifting_property π .id hπ, fun g hg => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self n
  have : (n+1) * (n+1+1) = n * (n+1) + 2 * (n+1) := by ring
  have : (n+1) * (n+1-1) = n * (n+1) := by simp [mul_comm]
  omega
