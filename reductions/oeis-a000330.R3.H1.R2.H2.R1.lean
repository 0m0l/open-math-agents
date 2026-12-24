import OMAReductions.R_oeis_a000330_R3_H1_R2

open OMA.S_oeis_a000330
namespace OMA.R_oeis_a000330_R3_H1_R2_H2_R1

/-- Even case of `oeis-a000330.R3.H1.R2.H2`. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → n ∈ ([5323, 5557, 5883, 6312, 7872] : List ℕ) →
  ∃ a b c : ℤ, (n : ℤ) = generalizedPolygonalPyramidal 4 a +
    generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c

/-- Odd case of `oeis-a000330.R3.H1.R2.H2`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → n ∈ ([5323, 5557, 5883, 6312, 7872] : List ℕ) →
  ∃ a b c : ℤ, (n : ℤ) = generalizedPolygonalPyramidal 4 a +
    generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c

theorem main : H1 → H2 → OMA.R_oeis_a000330_R3_H1_R2.H2 := by
  intro h1 h2 n
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n he
  · exact h2 n ho

end OMA.R_oeis_a000330_R3_H1_R2_H2_R1
