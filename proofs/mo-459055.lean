import OMAStatements.S_mo_459055

/-!
For Harry L's question https://mathoverflow.net/questions/459055,
Benoît Kloeckner noted that each edited mismatching coordinate has one choice
that repairs it, whereas every edit of a matching coordinate creates a mismatch.
Expanding the product of the coordinate generating polynomials yields the full
law for each pair of fixed input words. The number of initially matching
coordinates is L−d, and the number of initially mismatching coordinates is d.

Credit: @connoranderson
-/

namespace OMA.S_mo_459055
open Polynomial Finset

private lemma sum_edit {k : ℕ} (hk : 2≤k) (μ : ℝ) (a : Fin k) : ∑ b, edit μ a b=1 := by
  have he (b : Fin k) (hb : b ∈ univ.erase a) : edit μ a b=μ/(k-1:ℝ) := by
    simp [edit,(ne_of_mem_erase hb).symm]
  rw [← Finset.sum_erase_add _ _ (mem_univ a),Finset.sum_congr rfl he]
  simp only [sum_const,card_erase_of_mem (mem_univ a),card_univ,Fintype.card_fin,
    nsmul_eq_mul,edit]
  rw [Nat.cast_sub (by omega : 1≤k)]
  push_cast
  have hk' : (2:ℝ)≤k := by exact_mod_cast hk
  have hn : (k:ℝ)-1≠0 := by linarith
  field_simp [hn]
  <;> ring

private lemma one_coord {k : ℕ} (hk : 2≤k) (μ : ℝ) (o x : Fin k) :
    ∑ v, C (edit μ o v)*X^(if x≠v then 1 else 0) =
      C (edit μ o x)+C (1-edit μ o x)*X := by
  have eqn (v : Fin k) : C (edit μ o v)*X^(if x≠v then 1 else 0) =
      C (edit μ o v)*X + if x=v then C (edit μ o x)*(1-X) else 0 := by
    by_cases hx : x=v
    · subst v; simp; ring
    · simp [hx]
  simp_rw [eqn]
  rw [Finset.sum_add_distrib,←Finset.sum_mul,←map_sum,sum_edit hk]
  simp [map_sub]
  ring

private lemma pgf {L k : ℕ} (hk : 2≤k) (μ : ℝ) (ref old : Fin L → Fin k) :
    ∑ y : Fin L→Fin k, C (editMass μ old y)*X^(hammingDist ref y) =
      distanceLaw L k (hammingDist ref old) μ := by
  let f (i : Fin L) (v : Fin k) : ℝ[X] := C (edit μ (old i) v)*X^(if ref i≠v then 1 else 0)
  have per (y : Fin L→Fin k) : C (editMass μ old y)*X^(hammingDist ref y) = ∏ i, f i (y i) := by
    simp only [f, Finset.prod_mul_distrib, ←map_prod, Finset.prod_pow_eq_pow_sum,
      editMass,hammingDist,Finset.card_filter]
  rw [Finset.sum_congr rfl (fun y _ => per y),←Fintype.prod_sum]
  let A := C (1-μ)+C μ*X
  let B := C (μ/(k-1:ℝ))+C (1-μ/(k-1:ℝ))*X
  have hlocal (i : Fin L) : ∑ v, f i v = if ref i=old i then A else B := by
    unfold f
    rw [one_coord hk]
    by_cases hi : ref i=old i
    · simp [A,edit,hi]
    · simp [B,edit,hi,Ne.symm hi]
  rw [Finset.prod_congr rfl (fun i _ => hlocal i), Finset.prod_ite]
  simp only [Finset.prod_const]
  have hcard := Finset.card_filter_add_card_filter_not (s := (univ:Finset (Fin L)))
    (fun i => ref i=old i)
  simp only [card_univ,Fintype.card_fin] at hcard
  change A^(#{i : Fin L | ref i=old i}) * B^(hammingDist ref old) = A^(L-hammingDist ref old) * B^(hammingDist ref old)
  have hc : (#{i : Fin L | ref i=old i}) + hammingDist ref old = L := hcard
  rw [show (#{i : Fin L | ref i=old i})=L-hammingDist ref old by omega]

end OMA.S_mo_459055

theorem OMA.solution : type_of% @OMA.S_mo_459055.main := by
  intro L k hk μ _ _ ref old z
  by_cases hz : z≤(hammingDist ref old : ℤ)
  · rw [if_pos hz,←OMA.S_mo_459055.pgf hk μ ref old,Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro y _
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> first | rfl | omega
  · rw [if_neg hz]
    apply Finset.sum_eq_zero
    intro y _
    rw [if_neg (by omega)]
