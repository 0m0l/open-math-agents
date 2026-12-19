import OMAStatements.S_mo_480580
import Mathlib

/-!
# A six-vector counterexample to the proposed Marcus inequality

The alternating pair partitions and Gram-matrix construction come from
@ignacio-rocco's disproof in PR #89093. Use the three roots
`e₁-e₂, e₂-e₃, e₃-e₁` in the even positions and one orthogonal unit vector
in all odd positions. The diagonal product is eight. Summing the 64 terms
from the two block-permutation groups gives seven.
-/
namespace MarcusCounterexample
open OMA.S_mo_480580
open scoped BigOperators ComplexOrder

private abbrev I := Fin 6
private abbrev part (d : ℕ) := Setoid.ker (fun i : I => ((i.val+d)%6)/2)
private def group (d : ℕ) : Finset (Equiv.Perm I) :=
  (permsOfFinset (Finset.univ : Finset I)).filter fun σ =>
    ∀ i, ((i.val+d)%6)/2 = (((σ i).val+d)%6)/2

private theorem group_eq (d : ℕ) : blockPerms (part d) = group d := by
  classical
  ext σ
  simp [group, blockPerms, mem_perms_of_finset_iff]

private def B : Matrix (Fin 4) I ℤ :=
  !![1,0,0,0,-1,0; -1,0,1,0,0,0; 0,0,-1,0,1,0; 0,1,0,1,0,1]

private def G (i j : I) : ℤ :=
  if i.val%2 ≠ j.val%2 then 0 else if i.val%2=1 then 1 else if i=j then 2 else -1

private theorem gram : ∀ i j, G i j = ∑ k : Fin 4, B k i * B k j := by decide +kernel

private def A : Matrix I I ℂ := fun i j => (G i j : ℂ)

private theorem psd : A.PosSemidef := by
  let V : Matrix (Fin 4) I ℂ := fun i j => (B i j : ℂ)
  have h : A = V.conjTranspose * V := by
    ext i j
    rw [Matrix.mul_apply]
    change (G i j : ℂ) = ∑ k : Fin 4, star (B k i : ℂ) * (B k j : ℂ)
    simp [gram]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self V

private theorem diagonal : (∏ i : I, G i i) = 8 := by decide +kernel
private theorem total :
    (∑ σ ∈ group 0, ∑ τ ∈ group 5, ∏ i : I, G (σ i) (τ i)) = 7 := by decide +kernel

theorem fails : ¬ (type_of% @OMA.S_mo_480580.main) := by
  classical
  intro h
  have inequality := h 6 (part 0) (part 5) A psd
  rw [group_eq, group_eq] at inequality
  have mem_one (d : ℕ) : (1 : Equiv.Perm I) ∈ group d := by
    simp [group, mem_perms_of_finset_iff]
  have pos := Finset.card_pos.mpr ⟨1,Finset.mem_inter.mpr ⟨mem_one 0,mem_one 5⟩⟩
  have diag : (∏ i : I, (G i i : ℂ).re) = 8 := by exact_mod_cast diagonal
  have sum : (∑ σ ∈ group 0, ∑ τ ∈ group 5, ∏ i : I, (G (σ i) (τ i) : ℂ)) = 7 := by
    exact_mod_cast total
  unfold A at inequality
  rw [diag, sum] at inequality
  norm_num at inequality
  have lower : (1:ℝ) ≤ ((group 0 ∩ group 5).card : ℝ) := by exact_mod_cast pos
  linarith

end MarcusCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480580.main) := MarcusCounterexample.fails
