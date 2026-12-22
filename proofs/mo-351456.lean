import OMAStatements.S_mo_351456
import Mathlib.Tactic.Ring

namespace OMA.S_mo_351456_Helpers

open OMA.S_mo_351456

private theorem fin3_cases (i : Fin 3) :
    i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩ := by
  have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases hi with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

private def pathToBase {R : Type} [CommRing R] :
    Vertex R → List (Int × (R × R × R))
  | Sum.inl (b, y) =>
      [(1, (0, b, y)), (-1, (0, 1, y)), (1, (-y, 1, 0)), (-1, (-y, 0, 0))]
  | Sum.inr (a, c) =>
      [(-1, (a - c, 0, 0)), (1, (a - c, 1, 0)), (-1, (a, 1, c))]

private def scaleChain {R : Type} (n : Int) (ch : List (Int × (R × R × R))) :
    List (Int × (R × R × R)) :=
  ch.map fun p => (n * p.1, p.2)

private def chainFor0 {R : Type} [CommRing R] :
    List (Int × Vertex R) → List (Int × (R × R × R))
  | [] => []
  | (n, x) :: rest => scaleChain n (pathToBase x) ++ chainFor0 rest

private theorem bdry1_append {R : Type} [CommRing R] [DecidableEq R]
    (ch tail : List (Int × (R × R × R))) (v : Vertex R) :
    bdry1 (ch ++ tail) v = bdry1 ch v + bdry1 tail v := by
  induction ch with
  | nil => simp [bdry1]
  | cons hd tl ih =>
    rcases hd with ⟨n, e⟩
    simp only [List.cons_append, bdry1, ih]
    ring

private theorem bdry1_scaleChain {R : Type} [CommRing R] [DecidableEq R]
    (n : Int) (ch : List (Int × (R × R × R))) (v : Vertex R) :
    bdry1 (scaleChain n ch) v = n * bdry1 ch v := by
  induction ch with
  | nil => simp [scaleChain, bdry1]
  | cons hd tl ih =>
    rcases hd with ⟨c, e⟩
    have hmap : scaleChain n ((c, e) :: tl) = (n * c, e) :: scaleChain n tl := rfl
    simp only [hmap, bdry1, ih]
    split_ifs <;> ring

private theorem ite_neg_one (p : Prop) [Decidable p] :
    (if p then (-1 : Int) else 0) = -(if p then 1 else 0) := by
  by_cases h : p <;> simp [h]

private theorem bdry1_pathToBase {R : Type} [CommRing R] [DecidableEq R]
    (x v : Vertex R) :
    bdry1 (pathToBase x) v =
      (if v = x then (1 : Int) else 0) - (if v = Sum.inl (0, 0) then 1 else 0) := by
  rcases x with ⟨b, y⟩ | ⟨a, c⟩ <;> cases v <;>
    simp [pathToBase, bdry1, d1Map, d2Map, neg_sub, ite_neg_one] <;>
    repeat' split_ifs <;> omega

private theorem bdry1_chainFor0 {R : Type} [CommRing R] [DecidableEq R]
    (z : List (Int × Vertex R)) (v : Vertex R) :
    bdry1 (chainFor0 z) v =
      eval0 z v - aug0 z * (if v = Sum.inl (0, 0) then 1 else 0) := by
  induction z with
  | nil => simp [chainFor0, bdry1, eval0, aug0]
  | cons hd tl ih =>
    rcases hd with ⟨n, x⟩
    simp only [chainFor0, bdry1_append, bdry1_scaleChain, bdry1_pathToBase, ih, eval0, aug0]
    split_ifs <;> ring

end OMA.S_mo_351456_Helpers

open OMA.S_mo_351456 OMA.S_mo_351456_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_351456.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ a b c
    refine ⟨?_, ?_, ?_, ?_⟩
    · funext i j
      rcases fin3_cases i with rfl | rfl | rfl <;>
        rcases fin3_cases j with rfl | rfl | rfl <;>
        simp only [mat3Mul, u1Mat, p1Mat, u12Mat] <;> ring
    · funext i j
      rcases fin3_cases i with rfl | rfl | rfl <;>
        rcases fin3_cases j with rfl | rfl | rfl <;>
        simp only [mat3Mul, u2Mat, p2Mat, u12Mat] <;> ring
    · intro b' y' P h00 h01 _ h11 _ h20 h21 _ hmul
      have e21 := congrFun (congrFun hmul ⟨2, by decide⟩) ⟨1, by decide⟩
      have e10 := congrFun (congrFun hmul ⟨1, by decide⟩) ⟨0, by decide⟩
      have e20 := congrFun (congrFun hmul ⟨2, by decide⟩) ⟨0, by decide⟩
      simp only [mat3Mul, u1Mat, u12Mat, h00, h01, h11, h20, h21, mul_one, one_mul,
        mul_zero, add_zero, zero_add] at e21 e10 e20
      rw [e21, e10] at e20
      refine ⟨e21, ?_⟩
      calc
        y' = (y' + b * a) - a * b := by ring
        _ = c - a * b := by rw [e20]
    · intro a' c' P h00 _ _ h10 _ _ h20 _ hmul
      have e10 := congrFun (congrFun hmul ⟨1, by decide⟩) ⟨0, by decide⟩
      have e20 := congrFun (congrFun hmul ⟨2, by decide⟩) ⟨0, by decide⟩
      simp only [mat3Mul, u2Mat, u12Mat, h00, h10, h20, mul_one, mul_zero,
        add_zero] at e10 e20
      exact ⟨e10, e20⟩
  · intro R _ _ z hz
    refine ⟨chainFor0 z, fun v => ?_⟩
    simp [bdry1_chainFor0, hz]
  · refine ⟨?_, ?_, ?_⟩
    · intro R _ hdom a₁ a₂ b₁ b₂ c₁ c₂ y₁ y₂ h1 h2 h3 h4
      have hprod : (a₁ - a₂) * (b₂ - b₁) = 0 := by
        calc
          (a₁ - a₂) * (b₂ - b₁) =
              (c₁ - a₁ * b₁) - (c₁ - a₁ * b₂) -
                ((c₂ - a₂ * b₁) - (c₂ - a₂ * b₂)) := by ring
          _ = 0 := by rw [← h1, ← h2, ← h3, ← h4, sub_self]
      rcases hdom _ _ hprod with ha | hb
      · exact Or.inl (sub_eq_zero.mp ha)
      · exact Or.inr (sub_eq_zero.mp hb).symm
    · intro R _ _ h1 h2
      refine ⟨?_, ?_⟩
      · intro v
        have h : (1 : R) + 1 = 2 := by ring
        cases v <;> simp [uniformSixCycle, bdry1, d1Map, d2Map, h, ite_neg_one] <;>
          repeat' split_ifs <;> omega
      · simp [uniformSixCycle, eval1, Ne.symm h1, Ne.symm h2]
    · refine ⟨?_, by decide, ?_⟩
      · intro v
        rcases v with ⟨b, y⟩ | ⟨a, c⟩
        · cases b <;> cases y <;> decide
        · cases a <;> cases c <;> decide
      · rintro ⟨a₁, a₂, a₃, h₁₂, h₂₃, h₁₃⟩
        cases a₁ <;> cases a₂ <;> cases a₃ <;> simp_all
  · refine ⟨?_, ?_, by decide, by decide⟩
    · intro q
      ring
    · intro q hq
      have hq0 : 0 ≤ q := by omega
      have hprod : 0 ≤ q * q * (q - 2) :=
        Int.mul_nonneg (Int.mul_nonneg hq0 hq0) (by omega)
      calc
        1 ≤ q * q * (q - 2) + 1 := by omega
        _ = q * q * q - 2 * (q * q) + 1 := by ring
