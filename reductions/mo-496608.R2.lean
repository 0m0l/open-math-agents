import OMAStatements.S_mo_496608
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A reduction to normalized configurations in a single countable algebraically
closed field. Doubling the columns to remove signs is the argument in
@para1lel's proposed R1 (lefttosolve2/open-math-agents PR 256609). The two-way
finite configuration transfer and normalization are separate parts below. -/
namespace OMA.R_mo_496608_R2
open scoped BigOperators

/-- Only normalized pairs of rows, in even dimension, with product +1,
over the algebraic numbers. -/
def H1 : Prop := ∃ C : ℕ, 0 < C ∧ ∀ (n m : ℕ), 0 < n →
  ∀ (u v : Fin m), u ≠ v → ∀ x : Fin m → Fin (n+n) → AlgebraicClosure ℚ,
  (∀ k, x u k = 0) → (∀ k, x v k = 1) →
  (∀ i j, i ≠ j → (∏ k, (x i k - x j k)) = 1) → m ≤ C*n

/-- Fixed configuration sizes have the same feasibility in all algebraically
closed fields of characteristic zero or sufficiently large characteristic. -/
def H2 : Prop := ∀ n m : ℕ, ∃ B : ℕ, ∀ (K : Type) [Field K] [IsAlgClosed K],
  ringChar K = 0 ∨ B < ringChar K → ((∃ x : Fin m → Fin n → K, ∀ i j, i ≠ j → (∏ k, (x i k - x j k)) = 1 ∨ (∏ k, (x i k - x j k)) = -1) ↔ (∃ x : Fin m → Fin n → (AlgebraicClosure ℚ), ∀ i j, i ≠ j → (∏ k, (x i k - x j k)) = 1 ∨ (∏ k, (x i k - x j k)) = -1))


open OMA.S_mo_496608
open scoped BigOperators

/-- Selecting any prescribed number of members of a unit-difference set yields
a rectangular array realizing the same pairwise equations. -/
theorem fits_of_card_le {K : Type} [Field K] {n m : ℕ}
    {S : Finset (Fin n → K)} (hS : UnitDifferences S) (hm : m ≤ S.card) :
    (∃ x : Fin m → Fin n → K, ∀ i j, i ≠ j → (∏ k, (x i k - x j k)) = 1 ∨ (∏ k, (x i k - x j k)) = -1) := by
  classical
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin m) (s := S) (by simpa using hm)
  refine ⟨fun i => e i, ?_⟩
  intro i j hij
  exact hS (e i) (he ⟨i, rfl⟩) (e j) (he ⟨j, rfl⟩)
    (fun heq => hij (e.injective heq))

/-- In particular an array over a field remains a witness over its algebraic
closure, using the canonical algebra map. -/
theorem fits_map {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {n m : ℕ} (h : (∃ x : Fin m → Fin n → K, ∀ i j, i ≠ j → (∏ k, (x i k - x j k)) = 1 ∨ (∏ k, (x i k - x j k)) = -1)) : (∃ x : Fin m → Fin n → L, ∀ i j, i ≠ j → (∏ k, (x i k - x j k)) = 1 ∨ (∏ k, (x i k - x j k)) = -1) := by
  obtain ⟨x, hx⟩ := h
  refine ⟨fun i k => φ (x i k), ?_⟩
  intro i j hij
  rcases hx i j hij with hp | hp
  · exact Or.inl (by simpa only [map_prod, map_sub, map_one] using congrArg φ hp)
  · exact Or.inr (by simpa only [map_prod, map_sub, map_neg, map_one] using congrArg φ hp)


private theorem double_one {K : Type} [Field K] {n : ℕ} {x y : Fin n → K}
    (h : (∏ k, (x k-y k)) = 1 ∨ (∏ k, (x k-y k)) = -1) :
    (∏ k : Fin (n+n), (Fin.append x x k - Fin.append y y k)) = 1 := by
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rcases h with h | h <;> simp [h]

private theorem normalize {K : Type} [Field K] {d m : ℕ} (u v : Fin m) (huv : u ≠ v)
    (x : Fin m → Fin d → K) (hx : ∀ i j, i ≠ j → (∏ k, (x i k-x j k)) = 1) :
    ∃ y : Fin m → Fin d → K, (∀ k, y u k = 0) ∧ (∀ k, y v k = 1) ∧
      ∀ i j, i ≠ j → (∏ k, (y i k-y j k)) = 1 := by
  let a := fun k => x v k - x u k
  have ha : (∏ k, a k) = 1 := hx v u (Ne.symm huv)
  have hne (k : Fin d) : a k ≠ 0 := by
    intro hz
    have := Finset.prod_eq_zero (Finset.mem_univ k) hz
    simpa only [ha, one_ne_zero] using this
  refine ⟨fun i k => (x i k - x u k)/a k, ?_, ?_, ?_⟩
  · intro k; simp
  · exact fun k => div_self (hne k)
  · intro i j hij
    have he (k : Fin d) : (x i k - x u k)/a k - (x j k - x u k)/a k =
        (x i k - x j k)/a k := by ring
    simp_rw [he]
    rw [Finset.prod_div_distrib, hx i j hij, ha, div_one]

theorem main : H1 → H2 → type_of% @OMA.S_mo_496608.main := by
  rintro ⟨C,hC,hlin⟩ htransfer
  refine ⟨C,hC,?_⟩
  intro n hn
  let m := C*n+1
  obtain ⟨B,hB⟩ := htransfer n m
  refine ⟨B,?_⟩
  intro K _ hc S hS
  by_contra hcard
  have hfit : (∃ x : Fin m → Fin n → K, ∀ i j, i ≠ j → (∏ k, (x i k - x j k)) = 1 ∨ (∏ k, (x i k - x j k)) = -1) := fits_of_card_le hS (Nat.lt_of_not_ge hcard)
  have hcl : ringChar (AlgebraicClosure K) = ringChar K := (Algebra.ringChar_eq K _).symm
  have hfc := (hB (AlgebraicClosure K) (hcl ▸ hc)).mp (fits_map (algebraMap K _) hfit)
  obtain ⟨x,hx⟩ := hfc
  have htwo : 1 < m := by dsimp [m]; have := Nat.mul_pos hC hn; omega
  let u : Fin m := ⟨0, by omega⟩
  let v : Fin m := ⟨1, htwo⟩
  have huv : u ≠ v := by intro h; have := congrArg Fin.val h; simp [u,v] at this
  obtain ⟨y,hu,hv,hy⟩ := normalize u v huv (fun i => Fin.append (x i) (x i))
    (fun i j hij => double_one (hx i j hij))
  exact Nat.not_succ_le_self _ (hlin n m hn u v huv y hu hv hy)

end OMA.R_mo_496608_R2
