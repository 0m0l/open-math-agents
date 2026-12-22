import OMAStatements.S_mo_408626
import Mathlib

namespace OMA.P_mo_408626
open OMA.S_mo_408626

theorem p1 (q X : ℝ) (hq : 0 < q) (hX : |X| < 1) :
    HasSum (fun m => splitShellVol q m * (X / q) ^ m) ((1 - X / q) / (1 - X)) := by
  have hX1 : 1 - X ≠ 0 := by have := (abs_lt.1 hX).2; intro h; linarith
  have hq0 : q ≠ 0 := hq.ne'
  have h1 := (hasSum_geometric_of_abs_lt_one hX).mul_left (1 - 1 / q)
  have h2 := hasSum_ite_eq (0 : ℕ) (1 / q)
  have h := h1.add h2
  have e1 : (fun m => splitShellVol q m * (X / q) ^ m) =
      (fun b => (1 - 1 / q) * X ^ b + if b = 0 then 1 / q else 0) := by
    funext m
    cases m with
    | zero => simp [splitShellVol]
    | succ m =>
      simp only [splitShellVol, Nat.succ_ne_zero, if_false, add_zero, div_pow]
      field_simp
      ring
  have e2 : (1 - X / q) / (1 - X) = (1 - 1 / q) * (1 - X)⁻¹ + 1 / q := by
    field_simp
    ring
  rw [e1, e2]
  exact h

theorem p2 (q X : ℝ) (hq : 0 < q) (hX : |X| < 1) :
    HasSum (fun m => su3ShellVol q m * (X / q ^ 2) ^ m)
      (((1 - X / q ^ 2) / (1 - X)) * ((1 + X / q) / (1 + X))) := by
  have hX1 : 1 - X ≠ 0 := by have := (abs_lt.1 hX).2; intro h; linarith
  have hX2 : 1 + X ≠ 0 := by have := (abs_lt.1 hX).1; intro h; linarith
  have hq0 : q ≠ 0 := hq.ne'
  have hXn : |(-X)| < 1 := by rwa [abs_neg]
  set α : ℝ := (1 - 1 / q ^ 3 + 1 / q - 1 / q ^ 2) / 2
  set β : ℝ := (1 - 1 / q ^ 3 - 1 / q + 1 / q ^ 2) / 2
  have h1 := (hasSum_geometric_of_abs_lt_one hX).mul_left α
  have h2 := (hasSum_geometric_of_abs_lt_one hXn).mul_left β
  have h3 := hasSum_ite_eq (0 : ℕ) (1 / q ^ 3)
  have h := (h1.add h2).add h3
  have e0 : (fun m => su3ShellVol q m * (X / q ^ 2) ^ m) =
      (fun b => α * X ^ b + β * (-X) ^ b + if b = 0 then 1 / q ^ 3 else 0) := by
    funext m
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · cases j with
      | zero =>
        simp [su3ShellVol, su3BallVol, α, β]
        field_simp
        ring
      | succ j =>
        have e : 2 * (j + 1) = (2 * j + 1) + 1 := by ring
        rw [e]
        have e1 : 2 * (2 * j + 1 + 1) - (2 * j + 1 + 1) % 2 = 4 * j + 4 := by omega
        have e2 : 2 * (2 * j + 1) - (2 * j + 1) % 2 = 4 * j + 1 := by omega
        have hn : (-X) ^ (2 * j + 1 + 1) = X ^ (2 * j + 1 + 1) :=
          Even.neg_pow ⟨j + 1, by ring⟩ X
        simp only [su3ShellVol, su3BallVol, e1, e2, hn, Nat.succ_ne_zero, if_false, add_zero, α, β, div_pow]
        field_simp
        ring
    · have e1 : 2 * (2 * j + 1) - (2 * j + 1) % 2 = 4 * j + 1 := by omega
      have e2 : 2 * (2 * j) - (2 * j) % 2 = 4 * j := by omega
      have hn : (-X) ^ (2 * j + 1) = -X ^ (2 * j + 1) := Odd.neg_pow ⟨j, rfl⟩ X
      simp only [su3ShellVol, su3BallVol, e1, e2, hn, Nat.succ_ne_zero, if_false, add_zero, α, β, div_pow]
      field_simp
      ring
  have e3 : ((1 - X / q ^ 2) / (1 - X)) * ((1 + X / q) / (1 + X)) =
      α * (1 - X)⁻¹ + β * (1 - -X)⁻¹ + 1 / q ^ 3 := by
    simp only [α, β, sub_neg_eq_add]
    field_simp
    ring
  rw [e0, e3]
  exact h

theorem p3 (K k : Type) [AddCommGroup K] [AddCommGroup k] [Fintype K] [Fintype k]
    [DecidableEq k] (Tr : K →+ k) (Nm : K → k) (hs : Function.Surjective Tr) :
    Fintype.card { p : K × K // Nm p.1 + Tr p.2 = 0 } * Fintype.card k =
      Fintype.card K * Fintype.card K := by
  have fib : ∀ c : k, Fintype.card {v : K // Tr v = c} = Fintype.card {v : K // Tr v = 0} := by
    intro c
    obtain ⟨v0, hv0⟩ := hs c
    apply Fintype.card_congr
    exact
      { toFun := fun v => ⟨v.1 - v0, by rw [map_sub, v.2, hv0, sub_self]⟩
        invFun := fun w => ⟨w.1 + v0, by rw [map_add, w.2, hv0, zero_add]⟩
        left_inv := fun v => by ext; simp
        right_inv := fun w => by ext; simp }
  have hK : Fintype.card K = Fintype.card k * Fintype.card {v : K // Tr v = 0} := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv Tr), Fintype.card_sigma]
    simp only [fib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hS : Fintype.card { p : K × K // Nm p.1 + Tr p.2 = 0 } =
      Fintype.card K * Fintype.card {v : K // Tr v = 0} := by
    have e : { p : K × K // Nm p.1 + Tr p.2 = 0 } ≃ Σ u : K, {v : K // Tr v = -Nm u} :=
      { toFun := fun p => ⟨p.1.1, p.1.2, by rw [eq_neg_iff_add_eq_zero, add_comm]; exact p.2⟩
        invFun := fun s => ⟨(s.1, s.2.1), by
          show Nm s.1 + Tr s.2.1 = 0
          rw [s.2.2, add_neg_cancel]⟩
        left_inv := fun p => rfl
        right_inv := fun s => rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp only [fib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [hS, hK]
  ring

theorem p4 (f : RootFactor) (h : 0 < f.q ∧ |f.X| < 1) :
    HasSum (rootShellTerm f) (gkFactor f) := by
  rcases f with ⟨kind, q, X⟩
  cases kind
  · exact p1 q X h.1 h.2
  · exact p2 q X h.1 h.2

end OMA.P_mo_408626

open OMA.S_mo_408626 OMA.P_mo_408626 in
/-- Shell volumes telescope into geometric series in X and -X; the finite-field count sums
fibre cardinalities of the surjective trace; the product formula is the rank-one case factorwise. -/
theorem OMA.solution : type_of% @OMA.S_mo_408626.main := by
  refine ⟨p1, p2, fun K k _ _ _ _ _ Tr Nm hs => p3 K k Tr Nm hs, ?_⟩
  intro ι _ spec h
  exact Finset.prod_congr rfl fun i _ => (p4 (spec i) (h i)).tsum_eq
