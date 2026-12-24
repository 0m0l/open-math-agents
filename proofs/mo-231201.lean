import OMAStatements.S_mo_231201
import Mathlib

namespace OMA_H_S

def symS (K : Type) [Field K] (g : ℕ) : Submodule K (Matrix (Fin g) (Fin g) K) :=
  { carrier := {M | M.IsSymm}
    add_mem' := fun {A B} hA hB => hA.add hB
    zero_mem' := Matrix.isSymm_zero
    smul_mem' := fun c {A} hA => hA.smul c }

def symEquiv (K : Type) [Field K] (g : ℕ) : symS K g ≃ₗ[K] (Sym2 (Fin g) → K) where
  toFun M := Sym2.lift ⟨fun i j => M.1 i j, fun i j => (Matrix.IsSymm.apply M.2 j i)⟩
  map_add' A B := by
    funext z
    induction z using Sym2.ind with
    | _ i j => simp
  map_smul' c A := by
    funext z
    induction z using Sym2.ind with
    | _ i j => simp
  invFun f := ⟨Matrix.of fun i j => f s(i, j), by
    refine Matrix.IsSymm.ext fun i j => ?_
    simp [Sym2.eq_swap]⟩
  left_inv M := by
    apply Subtype.ext
    ext i j
    simp
  right_inv f := by
    funext z
    induction z using Sym2.ind with
    | _ i j => simp

lemma rank (K : Type) [Field K] (g : ℕ) : Module.finrank K (symS K g) = g * (g + 1) / 2 := by
  rw [(symEquiv K g).finrank_eq, Module.finrank_fintype_fun_eq_card, Sym2.card, Fintype.card_fin,
    Nat.choose_two_right]
  simp [Nat.mul_comm]

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_231201.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ g
    exact OMA_H_S.rank K g
  · intro g d hg hd
    dsimp only
    refine ⟨by ring, by ring, by ring, by omega⟩
  · intro R P E _ _ _ _ _ _ π hπ
    exact Module.projective_lifting_property π LinearMap.id hπ
  · intro g hg
    have h : 2 ∣ g * (g + 1) := (Nat.even_mul_succ_self g).two_dvd
    refine ⟨Nat.mul_div_cancel' h, ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have : (n+1) * (n+1+1) = (n+1) * n + (n+1) * 2 := by ring
    rw [this, Nat.add_mul_div_right _ _ (by norm_num), Nat.add_comm]
