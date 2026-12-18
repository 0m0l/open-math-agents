import OMAStatements.S_mo_441200
import Mathlib

namespace P441200
open OMA.S_mo_441200

def fa : Fin 15 → Fin 6 := ![0, 0, 1, 1, 0, 0, 1, 0, 1, 2, 2, 2, 4, 3, 3]
def fb : Fin 15 → Fin 6 := ![1, 2, 2, 3, 3, 4, 4, 5, 5, 4, 5, 3, 5, 4, 5]
def fs : Fin 15 → ℤ := ![1, 1, -1, 1, 1, 1, -1, 1, -1, -1, -1, 1, -1, 1, -1]

def N (k : Fin 15) : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of fun r c =>
  if r = fa k ∧ c = fb k then fs k else if r = fb k ∧ c = fa k then -fs k else 0

def M (i : ℕ) : Matrix (Fin 6) (Fin 6) ℤ :=
  if h : 1 ≤ i ∧ i ≤ 15 then N ⟨i - 1, by omega⟩ else 0

noncomputable def x (i : ℕ) : Matrix (Fin 6) (Fin 6) ℂ := (Int.castRingHom ℂ).mapMatrix (M i)

theorem hT : ∀ i ∈ Finset.Icc 1 15, Matrix.transpose (M i) = -(M i) := by decide +kernel

theorem hTr : ∀ t ∈ triples,
    M t.1 * M t.2.1 - M t.2.1 * M t.1 = M t.2.2 ∧
    M t.2.1 * M t.2.2 - M t.2.2 * M t.2.1 = M t.1 ∧
    M t.2.2 * M t.1 - M t.1 * M t.2.2 = M t.2.1 := by decide +kernel

theorem hC : ∀ i ∈ Finset.Icc 1 15, ∀ j ∈ Finset.Icc 1 15,
    (∃ t ∈ triples, (i = t.1 ∨ i = t.2.1 ∨ i = t.2.2) ∧ (j = t.1 ∨ j = t.2.1 ∨ j = t.2.2)) ∨
      M i * M j - M j * M i = 0 := by decide +kernel

theorem hI : ∀ i j : Fin 15, fs j * M (i.val + 1) (fa j) (fb j) = if i = j then 1 else 0 := by
  decide +kernel

theorem comm_map (i j : ℕ) : x i * x j - x j * x i =
    (Int.castRingHom ℂ).mapMatrix (M i * M j - M j * M i) := by
  simp only [x, map_mul, map_sub]

noncomputable def φ : Matrix (Fin 6) (Fin 6) ℂ →ₗ[ℂ] (Fin 15 → ℂ) where
  toFun A j := (fs j : ℂ) * A (fa j) (fb j)
  map_add' A B := by ext j; simp [mul_add]
  map_smul' c A := by ext j; simp only [Matrix.smul_apply, smul_eq_mul, Pi.smul_apply,
    RingHom.id_apply]; ring

end P441200

open OMA.S_mo_441200 P441200 in
theorem OMA.solution : type_of% @OMA.S_mo_441200.main := by
  refine ⟨P441200.x, ?_, ?_, ?_, ?_⟩
  · intro i hi
    show ((Int.castRingHom ℂ).mapMatrix (M i)).transpose = -((Int.castRingHom ℂ).mapMatrix (M i))
    rw [RingHom.mapMatrix_apply, ← Matrix.transpose_map, hT i hi]
    ext a b
    simp
  · apply LinearIndependent.of_comp φ
    have h : φ ∘ (fun i : Fin 15 => x (i.val + 1)) = fun i => Pi.basisFun ℂ (Fin 15) i := by
      funext i
      ext j
      rw [Pi.basisFun_apply]
      have e := hI i j
      simp only [Function.comp_apply, φ, LinearMap.coe_mk, AddHom.coe_mk, x,
        RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
      rw [← Int.cast_mul, e, Pi.single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · rw [if_neg hij, if_neg (Ne.symm hij)]; simp
    rw [h]
    exact (Pi.basisFun ℂ (Fin 15)).linearIndependent
  · intro t ht
    obtain ⟨h1, h2, h3⟩ := hTr t ht
    refine ⟨?_, ?_, ?_⟩
    · rw [comm_map, h1]; rfl
    · rw [comm_map, h2]; rfl
    · rw [comm_map, h3]; rfl
  · intro i hi j hj hnt
    rcases hC i hi j hj with h | h
    · exact absurd h hnt
    · rw [comm_map, h, map_zero]
