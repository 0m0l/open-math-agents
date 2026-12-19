import OMAStatements.S_mo_456218
import Mathlib

open Cardinal
open OMA.S_mo_456218

theorem OMA.solution : type_of% @OMA.S_mo_456218.main := by
  classical
  intro I M _ _ _ U A hA hfin
  let Q := Quotient (ultrapowerSetoid (M := M) U)
  let q : (I → M) → Q := Quotient.mk _
  change mk Q = _
  let J (i : I) := {j : I // i ∈ A j}
  letI (i : I) : Fintype (J i) := (hfin i).fintype
  let code (i : I) (b : J i → Bool) : M :=
    Infinite.natEmbedding M ((Fintype.equivFin (J i → Bool)) b).val
  have hcode (i : I) : Function.Injective (code i) := by
    intro b c h
    apply (Fintype.equivFin (J i → Bool)).injective
    apply Fin.ext
    exact (Infinite.natEmbedding M).injective h
  let encode (S : Set I) (i : I) : M := code i (fun j => if j.val ∈ S then true else false)
  have hencode : Function.Injective (fun S : Set I => q (encode S)) := by
    intro S T h
    have he : ∀ᶠ i in (U : Filter I), encode S i = encode T i := Quotient.exact h
    ext j
    have hn : ∃ i, encode S i = encode T i ∧ i ∈ A j :=
      (he.and (hA j)).exists
    obtain ⟨i, hi, hj⟩ := hn
    have hh := congrFun (hcode i hi) (⟨j, hj⟩ : J i)
    change (if j ∈ S then true else false) = (if j ∈ T then true else false) at hh
    by_cases hs : j ∈ S <;> by_cases ht : j ∈ T <;> simp_all
  have hpow : 2 ^ mk I ≤ mk Q := by
    rw [← mk_set]
    exact mk_le_of_injective hencode
  apply le_antisymm _ hpow
  have hm : mk M ≤ 2 ^ mk I := by
    have hcount : mk M ≤ aleph0 := mk_le_aleph0
    have hsing : mk I ≤ mk (Set I) :=
      mk_le_of_injective (f := fun i : I => ({i} : Set I)) Set.singleton_injective
    rw [mk_set] at hsing
    exact hcount.trans ((aleph0_le_mk I).trans hsing)
  calc
    mk Q ≤ mk (I → M) := mk_le_of_surjective (fun x => Quotient.inductionOn x fun f => ⟨f, rfl⟩)
    _ = mk M ^ mk I := (power_def M I).symm
    _ ≤ (2 ^ mk I) ^ mk I := power_le_power_right hm
    _ = 2 ^ mk I := by
      rw [← power_mul, mul_eq_max (aleph0_le_mk I)
        (aleph0_le_mk I), max_self]

