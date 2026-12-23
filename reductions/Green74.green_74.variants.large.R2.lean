import FormalConjectures.GreensOpenProblems.«74»
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Field.ZMod

/-! Reduce the large-set bound to prime, nonprime, and higher-dimensional cases. -/

-- Credit: @bigdegenenergy

namespace OMA.R_Green74_green_74_variants_large_R2

open Filter Green74
open scoped BigOperators

private theorem card_le_grid_max {d N : ℕ} {A : Finset (Fin d → ℕ)}
    (hA : A ⊆ Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc 1 N))
    (hcop : NoFiveCoplanar A) : A.card ≤ maxNoFiveCoplanar d N := by
  unfold maxNoFiveCoplanar
  apply le_csSup
  · refine ⟨(Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc 1 N)).card, ?_⟩
    rintro _ ⟨B, hB, rfl, _⟩
    exact Finset.card_le_card hB
  · exact ⟨A, hA, rfl, hcop⟩

private theorem one_le_grid_max (d N : ℕ) (hN : 1 ≤ N) :
    1 ≤ maxNoFiveCoplanar d N := by
  classical
  let x : Fin d → ℕ := fun _ ↦ 1
  have h := card_le_grid_max (A := {x}) (N := N) (by
      simp [x, Fintype.mem_piFinset, hN]) (by
      intro S hS hcard
      have hle := Finset.card_le_card hS
      simp at hle
      omega)
  simpa using h

/-- The prime side lengths in the first dimension with positive exponent. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ maxNoFiveCoplanar 101 p

/-- The remaining side lengths in dimension 101. -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in atTop, ¬ N.Prime → N ≤ maxNoFiveCoplanar 101 N

/-- The higher-dimensional remainder. -/
def H3 : Prop :=
  ∀ d : ℕ, 102 ≤ d → ∀ᶠ N in atTop, N ^ (d - 100) ≤ maxNoFiveCoplanar d N

section

set_option maxHeartbeats 1000000 in
/-- Take integer representatives of the moment curve and shift into the positive grid.
The homogeneous determinant of any four points is nonzero modulo the prime. -/
theorem prime_case : H1 := by
  classical
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  let point (t : ZMod p) (j : Fin 101) : ℕ :=
    if j.val < 3 then (t ^ (j.val + 1)).val + 1 else 1
  have hpoint : Function.Injective point := by
    intro a b h
    have hv := congrFun h 0
    change (a ^ 1).val + 1 = (b ^ 1).val + 1 at hv
    apply ZMod.val_injective p
    simpa using hv
  let A := Finset.univ.map (⟨point, hpoint⟩ : ZMod p ↪ (Fin 101 → ℕ))
  have hcard : A.card = p := by simp [A, ZMod.card]
  refine hcard.ge.trans (card_le_grid_max (A := A) (N := p) ?_ ?_)
  · intro x hx
    rcases Finset.mem_map.mp hx with ⟨t, _, rfl⟩
    apply Fintype.mem_piFinset.mpr
    intro j
    apply Finset.mem_Icc.mpr
    change 1 ≤ point t j ∧ point t j ≤ p
    by_cases hj : j.val < 3
    · have ht := ZMod.val_lt (t ^ (j.val + 1))
      simp only [point, if_pos hj]
      omega
    · simp [point, hj, hp.one_lt.le]
  · intro S hS hS5 hc
    obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin 4)
      (s := S) (by simp [hS5])
    have hpre (i : Fin 4) : ∃ t : ZMod p, point t = f i := by
      have hi : f i ∈ A := hS (hf (Set.mem_range_self i))
      rcases Finset.mem_map.mp hi with ⟨t, _, ht⟩
      exact ⟨t, ht⟩
    choose t ht using hpre
    have htinj : Function.Injective t := by
      intro i j hij
      apply f.injective
      rw [← ht i, ← ht j, hij]
    let M : Matrix (Fin 4) (Fin 4) ℤ :=
      fun i ↦ Fin.cases 1 (fun j : Fin 3 ↦ ((t i ^ (j.val + 1)).val : ℤ))
    let modp : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
    have hmod : modp.mapMatrix M = Matrix.vandermonde t := by
      ext i j
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · change modp 1 = t i ^ (0 : ℕ)
        rw [map_one, pow_zero]
      · change ((↑((t i ^ (k.val + 1)).val : ℤ) : ZMod p)) = t i ^ k.succ.val
        simp
    let toReal : ℤ →+* ℝ := Int.castRingHom ℝ
    have hdet : (toReal.mapMatrix M).det ≠ 0 := by
      intro hz
      have hz' : M.det = 0 := by
        rw [← toReal.map_det] at hz
        change (M.det : ℝ) = 0 at hz
        exact_mod_cast hz
      have hzmod := congrArg modp hz'
      rw [modp.map_det, hmod, map_zero] at hzmod
      exact (Matrix.det_vandermonde_ne_zero_iff.mpr htinj) hzmod
    have hli : LinearIndependent ℝ (fun i : Fin 4 ↦ toReal.mapMatrix M i) :=
      Matrix.linearIndependent_rows_of_det_ne_zero hdet
    let v : Fin 4 → Fin 101 → ℝ := fun i ↦ embed (f i)
    have ha : AffineIndependent ℝ v := by
      apply (affineIndependent_iff_of_fintype ℝ v).mpr
      intro w hw hv
      rw [Finset.weightedVSub_eq_linear_combination _ hw] at hv
      apply Fintype.linearIndependent_iff.mp hli w
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · have hentry (i : Fin 4) : (toReal.mapMatrix M) i 0 = 1 := by
          change toReal 1 = 1
          exact map_one toReal
        simpa only [hentry, smul_eq_mul, mul_one] using hw
      · let k' : Fin 101 := ⟨k.val, by omega⟩
        have hs : ∑ i, w i * v i k' = 0 := by
          simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] using
            congrFun hv k'
        have hentry (i : Fin 4) : (toReal.mapMatrix M) i k.succ = v i k' - 1 := by
          have hk : k.val < 3 := k.isLt
          change ((↑((t i ^ (k.val + 1)).val : ℤ) : ℝ)) = ((f i k' : ℕ) : ℝ) - 1
          rw [← ht i]
          simp [point, k', hk]
        simp only [hentry, smul_eq_mul, mul_sub, mul_one, Finset.sum_sub_distrib, hs, hw,
          sub_zero]
    have hspan : vectorSpan ℝ (Set.range v) ≤ vectorSpan ℝ (embed '' (S : Set _)) := by
      apply vectorSpan_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨f i, hf (Set.mem_range_self i), rfl⟩
    have hle := Submodule.finrank_mono hspan
    have hcop := hc.finrank_le_two
    have hfour := ha.finrank_vectorSpan (n := 3) (by simp)
    omega

end

/-- Combine the three nontrivial regimes; dimensions at most 100 need only one point. -/
theorem main : H1 → H2 → H3 → type_of% @Green74.green_74.variants.large := by
  intro h1 h2 h3 d
  by_cases hd : d ≤ 100
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    rw [Nat.sub_eq_zero_of_le hd, pow_zero]
    exact one_le_grid_max d N hN
  · by_cases hd' : d = 101
    · subst d
      change ∀ᶠ N : ℕ in atTop, ¬ N.Prime → N ≤ maxNoFiveCoplanar 101 N at h2
      filter_upwards [h2] with N hN
      rw [show 101 - 100 = (1 : ℕ) by decide, pow_one]
      by_cases hp : N.Prime
      · exact h1 N hp
      · exact hN hp
    · exact h3 d (by omega)

end OMA.R_Green74_green_74_variants_large_R2
