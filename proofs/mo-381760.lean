import OMAStatements.S_mo_381760
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace OMA.P_mo_381760

open scoped BigOperators
open OMA.S_mo_381760

section Helpers

private lemma dot_comm {K : Type*} [CommRing K] {m : ℕ} (u v : Fin m → K) :
    dot u v = dot v u := by
  unfold dot
  refine Finset.sum_congr rfl ?_
  intro i _
  exact mul_comm (u i) (v i)

private lemma dot_add_left {K : Type*} [CommRing K] {m : ℕ} (u v w : Fin m → K) :
    dot (u + v) w = dot u w + dot v w := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  exact add_mul (u i) (v i) (w i)

private lemma dot_add_right {K : Type*} [CommRing K] {m : ℕ} (u v w : Fin m → K) :
    dot u (v + w) = dot u v + dot u w := by
  rw [dot_comm, dot_add_left, dot_comm v u, dot_comm w u]

private lemma dot_sub_left {K : Type*} [CommRing K] {m : ℕ} (u v w : Fin m → K) :
    dot (u - v) w = dot u w - dot v w := by
  unfold dot
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  exact sub_mul (u i) (v i) (w i)

private lemma dot_sub_right {K : Type*} [CommRing K] {m : ℕ} (u v w : Fin m → K) :
    dot u (v - w) = dot u v - dot u w := by
  rw [dot_comm, dot_sub_left, dot_comm v u, dot_comm w u]

private lemma dot_neg_left {K : Type*} [CommRing K] {m : ℕ} (u v : Fin m → K) :
    dot (-u) v = -dot u v := by
  unfold dot
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  exact neg_mul (u i) (v i)

private lemma dot_neg_right {K : Type*} [CommRing K] {m : ℕ} (u v : Fin m → K) :
    dot u (-v) = -dot u v := by
  rw [dot_comm, dot_neg_left, dot_comm v u]

private lemma dot_smul_left {K : Type*} [CommRing K] {m : ℕ} (c : K) (u v : Fin m → K) :
    dot (c • u) v = c * dot u v := by
  unfold dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  exact mul_assoc c (u i) (v i)

private lemma dot_smul_right {K : Type*} [CommRing K] {m : ℕ} (c : K) (u v : Fin m → K) :
    dot u (c • v) = c * dot u v := by
  rw [dot_comm, dot_smul_left, dot_comm v u]

private lemma dot_sum_left {K : Type*} [CommRing K] {m : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → Fin m → K) (w : Fin m → K) :
    dot (∑ j ∈ s, f j) w = ∑ j ∈ s, dot (f j) w := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp [dot]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, dot_add_left, ih, Finset.sum_insert ha]

private lemma dot_sum_right {K : Type*} [CommRing K] {m : ℕ} {ι : Type*}
    (s : Finset ι) (w : Fin m → K) (f : ι → Fin m → K) :
    dot w (∑ j ∈ s, f j) = ∑ j ∈ s, dot w (f j) := by
  rw [dot_comm, dot_sum_left]
  refine Finset.sum_congr rfl ?_
  intro j _
  exact dot_comm (f j) w

private lemma dot_stdBasis_right {K : Type*} [CommRing K] {m : ℕ}
    (u : Fin m → K) (i : Fin m) :
    dot u (stdBasis i) = u i := by
  unfold dot stdBasis
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma vec_eq_of_dot_stdBasis {K : Type*} [CommRing K] {m : ℕ}
    {u v : Fin m → K} (h : ∀ i : Fin m, dot u (stdBasis i) = dot v (stdBasis i)) :
    u = v := by
  funext i
  have hi := h i
  rwa [dot_stdBasis_right, dot_stdBasis_right] at hi

private lemma finset_sum_apply {K : Type*} [CommRing K] {m : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → Fin m → K) (j : Fin m) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Pi.add_apply, ih, Finset.sum_insert ha]

private lemma vec_expand {K : Type*} [CommRing K] {m : ℕ} (u : Fin m → K) :
    u = ∑ i : Fin m, u i • stdBasis i := by
  funext j
  rw [finset_sum_apply, Finset.sum_eq_single j]
  · simp [stdBasis]
  · intro i _ hij
    simp [stdBasis, Ne.symm hij]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

private lemma linear_map_zero {K : Type*} [CommRing K] {m : ℕ}
    {L : (Fin m → K) → (Fin m → K)} (hL : isLinearMap L) : L 0 = 0 := by
  have h0 : (0 : K) • (0 : Fin m → K) = 0 := by funext i; simp
  have h := hL.2 0 0
  rw [h0] at h
  rw [h]
  funext i; simp

private lemma linear_map_neg {K : Type*} [CommRing K] {m : ℕ}
    {L : (Fin m → K) → (Fin m → K)} (hL : isLinearMap L) (X : Fin m → K) :
    L (-X) = -L X := by
  have h1 : (-1 : K) • X = -X := by funext i; simp
  have h2 : (-1 : K) • L X = -L X := by funext i; simp
  have h := hL.2 (-1) X
  rwa [h1, h2] at h

private lemma linear_map_sub {K : Type*} [CommRing K] {m : ℕ}
    {L : (Fin m → K) → (Fin m → K)} (hL : isLinearMap L) (X Y : Fin m → K) :
    L (X - Y) = L X - L Y := by
  rw [sub_eq_add_neg, hL.1, linear_map_neg hL, ← sub_eq_add_neg]

private lemma linear_map_sum {K : Type*} [CommRing K] {m : ℕ} {ι : Type*}
    {L : (Fin m → K) → (Fin m → K)} (hL : isLinearMap L)
    (s : Finset ι) (f : ι → Fin m → K) :
    L (∑ j ∈ s, f j) = ∑ j ∈ s, L (f j) := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp [linear_map_zero hL]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, hL.1, ih, Finset.sum_insert ha]

private lemma bil_add_left {K : Type*} [CommRing K] {m : ℕ}
    {B : (Fin m → K) → (Fin m → K) → (Fin m → K)}
    (hB : isBilinearOp B) (X1 X2 Y : Fin m → K) :
    B (X1 + X2) Y = B X1 Y + B X2 Y := (hB.2 Y).1 X1 X2

private lemma bil_add_right {K : Type*} [CommRing K] {m : ℕ}
    {B : (Fin m → K) → (Fin m → K) → (Fin m → K)}
    (hB : isBilinearOp B) (X Y1 Y2 : Fin m → K) :
    B X (Y1 + Y2) = B X Y1 + B X Y2 := (hB.1 X).1 Y1 Y2

private lemma bil_smul_left {K : Type*} [CommRing K] {m : ℕ}
    {B : (Fin m → K) → (Fin m → K) → (Fin m → K)}
    (hB : isBilinearOp B) (c : K) (X Y : Fin m → K) :
    B (c • X) Y = c • B X Y := (hB.2 Y).2 c X

private lemma bil_smul_right {K : Type*} [CommRing K] {m : ℕ}
    {B : (Fin m → K) → (Fin m → K) → (Fin m → K)}
    (hB : isBilinearOp B) (c : K) (X Y : Fin m → K) :
    B X (c • Y) = c • B X Y := (hB.1 X).2 c Y

private lemma lie_antisymm {K : Type*} [CommRing K] {m : ℕ}
    {br : (Fin m → K) → (Fin m → K) → (Fin m → K)}
    (hbr : isLieAlgebra br) (X Y : Fin m → K) :
    br Y X = -br X Y := by
  rcases hbr with ⟨hbil, halt, _⟩
  have h0 : br (X + Y) (X + Y) = 0 := halt (X + Y)
  rw [bil_add_left hbil, bil_add_right hbil, bil_add_right hbil,
      halt X, halt Y, zero_add, add_zero] at h0
  exact eq_neg_of_add_eq_zero_right h0

private lemma two_ne_zero_ordered {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (2 : K) ≠ 0 := by
  have h1 : (0 : K) < 1 := zero_lt_one
  have h2 : (0 : K) < 1 + 1 := add_pos h1 h1
  rw [show (1 : K) + 1 = 2 by rw [one_add_one_eq_two]] at h2
  exact ne_of_gt h2

private lemma half_mul_two {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (a : K) :
    (1 / 2 : K) * (a + a) = a := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_ordered
  rw [← two_mul, ← mul_assoc, one_div_mul_cancel h2, one_mul]

private lemma koszul_identity {K : Type*} [Field K] {m : ℕ}
    {br : (Fin m → K) → (Fin m → K) → (Fin m → K)}
    (hbil : isBilinearOp br) (X Y Z : Fin m → K) :
    dot (leviCivita br X Y) Z =
      (1 / 2 : K) * (dot (br X Y) Z - dot (br Y Z) X + dot (br Z X) Y) := by
  have hZ : Z = ∑ i : Fin m, Z i • stdBasis i := vec_expand Z
  have hterm :
      (∑ i : Fin m,
        (dot (br X Y) (stdBasis i) - dot (br Y (stdBasis i)) X + dot (br (stdBasis i) X) Y) * Z i) =
      dot (br X Y) Z - dot (br Y Z) X + dot (br Z X) Y := by
    have h1 : (∑ i : Fin m, dot (br X Y) (stdBasis i) * Z i) = dot (br X Y) Z := by
      conv_rhs => rw [hZ]
      rw [dot_sum_right]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [dot_smul_right, mul_comm]
    have h2 : (∑ i : Fin m, dot (br Y (stdBasis i)) X * Z i) = dot (br Y Z) X := by
      conv_rhs => rw [hZ]
      rw [linear_map_sum (hbil.1 Y), dot_sum_left]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [bil_smul_right hbil, dot_smul_left, mul_comm]
    have h3 : (∑ i : Fin m, dot (br (stdBasis i) X) Y * Z i) = dot (br Z X) Y := by
      conv_rhs => rw [hZ]
      rw [linear_map_sum (hbil.2 X), dot_sum_left]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [bil_smul_left hbil, dot_smul_left, mul_comm]
    rw [← h1, ← h2, ← h3, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [add_mul, sub_mul]
  rw [← hterm, Finset.mul_sum]
  change (∑ i : Fin m, leviCivita br X Y i * Z i) = _
  refine Finset.sum_congr rfl ?_
  intro i _
  unfold leviCivita
  rw [mul_assoc]

end Helpers

section Part1NormalMod

private lemma phi_modBracket_zero {K : Type*} [CommRing K] {m : ℕ}
    {br φ : (Fin m → K) → (Fin m → K) → (Fin m → K)}
    (hmod : isNormalMod br φ) (X Y Z : Fin m → K) :
    φ (modBracket br φ X Y) Z = 0 := by
  rcases hmod with ⟨hφbil, _, hφbr, hφφ, _⟩
  unfold modBracket
  rw [linear_map_sub (hφbil.2 Z), bil_add_left hφbil, hφbr, hφφ, hφφ]
  simp

private lemma modBracket_bilinear {K : Type*} [CommRing K] {m : ℕ}
    {br φ : (Fin m → K) → (Fin m → K) → (Fin m → K)}
    (hbr : isBilinearOp br) (hφ : isBilinearOp φ) :
    isBilinearOp (modBracket br φ) := by
  refine ⟨?_, ?_⟩
  · intro X
    refine ⟨?_, ?_⟩
    · intro Y1 Y2
      funext i
      simp only [modBracket, Pi.add_apply, Pi.sub_apply,
        (hbr.1 X).1, (hφ.1 X).1, (hφ.2 X).1]
      abel
    · intro c Y
      funext i
      simp only [modBracket, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        (hbr.1 X).2, (hφ.1 X).2, (hφ.2 X).2]
      rw [mul_sub, mul_add]
  · intro Y
    refine ⟨?_, ?_⟩
    · intro X1 X2
      funext i
      simp only [modBracket, Pi.add_apply, Pi.sub_apply,
        (hbr.2 Y).1, (hφ.2 Y).1, (hφ.1 Y).1]
      abel
    · intro c X
      funext i
      simp only [modBracket, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        (hbr.2 Y).2, (hφ.2 Y).2, (hφ.1 Y).2]
      rw [mul_sub, mul_add]

private lemma modBracket_isLieAlgebra {K : Type*} [CommRing K] {m : ℕ}
    {br φ : (Fin m → K) → (Fin m → K) → (Fin m → K)}
    (hbr : isLieAlgebra br) (hmod : isNormalMod br φ) :
    isLieAlgebra (modBracket br φ) := by
  have hφ0 := phi_modBracket_zero hmod
  rcases hbr with ⟨hbrbil, halt, hjac⟩
  rcases hmod with ⟨hφbil, hder, _, _, hcomm⟩
  refine ⟨modBracket_bilinear hbrbil hφbil, ?_, ?_⟩
  · intro X
    simp [modBracket, halt X]
  · intro X Y Z
    have expand : ∀ A B C : Fin m → K,
        modBracket br φ (modBracket br φ A B) C =
          br (br A B) C + br (φ A B) C - br (φ B A) C -
          φ C (br A B) - φ C (φ A B) + φ C (φ B A) := by
      intro A B C
      have h1 : modBracket br φ (modBracket br φ A B) C =
          br (modBracket br φ A B) C + φ (modBracket br φ A B) C - φ C (modBracket br φ A B) := rfl
      rw [h1, hφ0 A B C, add_zero]
      unfold modBracket
      rw [linear_map_sub (hbrbil.2 C), bil_add_left hbrbil,
          linear_map_sub (hφbil.1 C), bil_add_right hφbil]
      funext i
      simp only [Pi.add_apply, Pi.sub_apply]
      abel
    rw [expand X Y Z, expand Y Z X, expand Z X Y]
    have hdX : φ X (br Y Z) = br (φ X Y) Z + br Y (φ X Z) := (hder X).2 Y Z
    have hdY : φ Y (br Z X) = br (φ Y Z) X + br Z (φ Y X) := (hder Y).2 Z X
    have hdZ : φ Z (br X Y) = br (φ Z X) Y + br X (φ Z Y) := (hder Z).2 X Y
    have hasX : br (φ X Z) Y = -br Y (φ X Z) :=
      lie_antisymm ⟨hbrbil, halt, hjac⟩ Y (φ X Z)
    have hasY : br (φ Y X) Z = -br Z (φ Y X) :=
      lie_antisymm ⟨hbrbil, halt, hjac⟩ Z (φ Y X)
    have hasZ : br (φ Z Y) X = -br X (φ Z Y) :=
      lie_antisymm ⟨hbrbil, halt, hjac⟩ X (φ Z Y)
    have hcXY : φ X (φ Y Z) = φ Y (φ X Z) := hcomm X Y Z
    have hcYZ : φ Y (φ Z X) = φ Z (φ Y X) := hcomm Y Z X
    have hcZX : φ Z (φ X Y) = φ X (φ Z Y) := hcomm Z X Y
    have hjacXYZ := hjac X Y Z
    funext i
    have hji : (br (br X Y) Z) i + (br (br Y Z) X) i + (br (br Z X) Y) i = 0 := by
      have := congrFun hjacXYZ i
      simpa using this
    have hdXi := congrFun hdX i
    have hdYi := congrFun hdY i
    have hdZi := congrFun hdZ i
    have hasXi := congrFun hasX i
    have hasYi := congrFun hasY i
    have hasZi := congrFun hasZ i
    have hcXYi := congrFun hcXY i
    have hcYZi := congrFun hcYZ i
    have hcZXi := congrFun hcZX i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at *
    rw [hdXi, hdYi, hdZi, hasXi, hasYi, hasZi, hcXYi, hcYZi, hcZXi]
    calc (br (br X Y) Z i + br (φ X Y) Z i - -(br Z (φ Y X) i) -
            (br (φ Z X) Y i + br X (φ Z Y) i) - φ X (φ Z Y) i + φ Z (φ Y X) i) +
          (br (br Y Z) X i + br (φ Y Z) X i - -(br X (φ Z Y) i) -
            (br (φ X Y) Z i + br Y (φ X Z) i) - φ Y (φ X Z) i + φ X (φ Z Y) i) +
          (br (br Z X) Y i + br (φ Z X) Y i - -(br Y (φ X Z) i) -
            (br (φ Y Z) X i + br Z (φ Y X) i) - φ Z (φ Y X) i + φ Y (φ X Z) i)
        = br (br X Y) Z i + br (br Y Z) X i + br (br Z X) Y i := by abel
      _ = 0 := hji

end Part1NormalMod

section Part2CurvatureInvariance

private lemma leviCivita_add_left {K : Type*} [Field K] {m : ℕ}
    {br : (Fin m → K) → (Fin m → K) → (Fin m → K)}
    (hbil : isBilinearOp br) (X1 X2 Y : Fin m → K) :
    leviCivita br (X1 + X2) Y = leviCivita br X1 Y + leviCivita br X2 Y := by
  refine vec_eq_of_dot_stdBasis ?_
  intro i
  rw [dot_add_left, koszul_identity hbil, koszul_identity hbil, koszul_identity hbil,
      bil_add_left hbil, bil_add_right hbil,
      dot_add_left, dot_add_right, dot_add_left]
  rw [← mul_add]
  congr 1
  abel

private lemma leviCivita_sub_left {K : Type*} [Field K] {m : ℕ}
    {br : (Fin m → K) → (Fin m → K) → (Fin m → K)}
    (hbil : isBilinearOp br) (X1 X2 Y : Fin m → K) :
    leviCivita br (X1 - X2) Y = leviCivita br X1 Y - leviCivita br X2 Y := by
  refine vec_eq_of_dot_stdBasis ?_
  intro i
  rw [dot_sub_left, koszul_identity hbil, koszul_identity hbil, koszul_identity hbil,
      linear_map_sub (hbil.2 Y), linear_map_sub (hbil.1 (stdBasis i)),
      dot_sub_left, dot_sub_right, dot_sub_left]
  rw [← mul_sub]
  congr 1
  abel

private lemma leviCivita_add_right {K : Type*} [Field K] {m : ℕ}
    {br : (Fin m → K) → (Fin m → K) → (Fin m → K)}
    (hbil : isBilinearOp br) (X Y1 Y2 : Fin m → K) :
    leviCivita br X (Y1 + Y2) = leviCivita br X Y1 + leviCivita br X Y2 := by
  refine vec_eq_of_dot_stdBasis ?_
  intro i
  rw [dot_add_left, koszul_identity hbil, koszul_identity hbil, koszul_identity hbil,
      bil_add_right hbil, bil_add_left hbil,
      dot_add_left, dot_add_left, dot_add_right]
  rw [← mul_add]
  congr 1
  abel

private lemma leviCivita_modBracket {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {m : ℕ} {br φ : (Fin m → K) → (Fin m → K) → (Fin m → K)}
    (hbr : isLieAlgebra br) (hmod : isNormalMod br φ) (hskew : ∀ X, isSkewSymm (φ X))
    (X Y : Fin m → K) :
    leviCivita (modBracket br φ) X Y = leviCivita br X Y + φ X Y := by
  have hmbil : isBilinearOp (modBracket br φ) := modBracket_bilinear hbr.1 hmod.1
  refine vec_eq_of_dot_stdBasis ?_
  intro i
  let W : Fin m → K := stdBasis i
  rw [dot_add_left, koszul_identity hmbil, koszul_identity hbr.1]
  have h1 : dot (modBracket br φ X Y) W = dot (br X Y) W + dot (φ X Y) W - dot (φ Y X) W := by
    simp only [modBracket, dot_sub_left, dot_add_left]
  have h2 : dot (modBracket br φ Y W) X = dot (br Y W) X + dot (φ Y W) X - dot (φ W Y) X := by
    simp only [modBracket, dot_sub_left, dot_add_left]
  have h3 : dot (modBracket br φ W X) Y = dot (br W X) Y + dot (φ W X) Y - dot (φ X W) Y := by
    simp only [modBracket, dot_sub_left, dot_add_left]
  have hsY : dot (φ Y X) W + dot (φ Y W) X = 0 := by
    have h := hskew Y X W
    rwa [dot_comm X (φ Y W)] at h
  have hsW : dot (φ W Y) X + dot (φ W X) Y = 0 := by
    have h := hskew W Y X
    rwa [dot_comm Y (φ W X)] at h
  have hsX : -dot (φ X W) Y = dot (φ X Y) W := by
    have h := hskew X W Y
    have h' : -dot (φ X W) Y = dot W (φ X Y) := by
      rw [eq_neg_of_add_eq_zero_left h, neg_neg]
    rwa [dot_comm W (φ X Y)] at h'
  rw [h1, h2, h3]
  have hsplit :
      (dot (br X Y) W + dot (φ X Y) W - dot (φ Y X) W) -
        (dot (br Y W) X + dot (φ Y W) X - dot (φ W Y) X) +
        (dot (br W X) Y + dot (φ W X) Y - dot (φ X W) Y) =
      (dot (br X Y) W - dot (br Y W) X + dot (br W X) Y) +
        (dot (φ X Y) W + (-dot (φ X W) Y) - (dot (φ Y X) W + dot (φ Y W) X) +
          (dot (φ W Y) X + dot (φ W X) Y)) := by
    abel
  rw [hsplit, hsY, hsW, hsX, sub_zero, add_zero, mul_add, half_mul_two]

private lemma derivation_skew_leviCivita {K : Type*} [Field K] {m : ℕ}
    {br : (Fin m → K) → (Fin m → K) → (Fin m → K)}
    {D : (Fin m → K) → (Fin m → K)}
    (hbil : isBilinearOp br) (hder : isDerivation br D) (hskew : isSkewSymm D)
    (Y Z : Fin m → K) :
    D (leviCivita br Y Z) = leviCivita br (D Y) Z + leviCivita br Y (D Z) := by
  refine vec_eq_of_dot_stdBasis ?_
  intro i
  let W : Fin m → K := stdBasis i
  have hDW : dot (D (leviCivita br Y Z)) W = -dot (leviCivita br Y Z) (D W) :=
    eq_neg_of_add_eq_zero_left (hskew (leviCivita br Y Z) W)
  rw [hDW, dot_add_left, koszul_identity hbil, koszul_identity hbil, koszul_identity hbil]
  have h1 : -dot (br Y Z) (D W) = dot (br (D Y) Z) W + dot (br Y (D Z)) W := by
    have h := eq_neg_of_add_eq_zero_right (hskew (br Y Z) W)
    rw [hder.2 Y Z, dot_add_left] at h
    rw [h, neg_neg]
  have h2 : dot (br Z (D W)) Y = -dot (br Z W) (D Y) - dot (br (D Z) W) Y := by
    have hd : br Z (D W) = D (br Z W) - br (D Z) W := by
      have := hder.2 Z W
      exact eq_sub_of_add_eq' this.symm
    rw [hd, dot_sub_left]
    have h := eq_neg_of_add_eq_zero_left (hskew (br Z W) Y)
    rw [h]
  have h3 : -dot (br (D W) Y) Z = dot (br W Y) (D Z) + dot (br W (D Y)) Z := by
    have hd : br (D W) Y = D (br W Y) - br W (D Y) := by
      have := hder.2 W Y
      exact eq_sub_of_add_eq this.symm
    rw [hd, dot_sub_left, neg_sub]
    have h := eq_neg_of_add_eq_zero_left (hskew (br W Y) Z)
    rw [h, sub_neg_eq_add, add_comm]
  rw [← mul_neg, ← mul_add]
  congr 1
  have hlin : -(dot (br Y Z) (D W) - dot (br Z (D W)) Y + dot (br (D W) Y) Z) =
      (-dot (br Y Z) (D W)) + dot (br Z (D W)) Y + (-dot (br (D W) Y) Z) := by
    abel
  rw [hlin, h1, h2, h3]
  abel

private lemma riemannCurv_modBracket {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {m : ℕ} {br φ : (Fin m → K) → (Fin m → K) → (Fin m → K)}
    (hbr : isLieAlgebra br) (hmod : isNormalMod br φ) (hskew : ∀ X, isSkewSymm (φ X))
    (X Y Z : Fin m → K) :
    riemannCurv (modBracket br φ) X Y Z = riemannCurv br X Y Z := by
  have hφ0 := phi_modBracket_zero hmod
  unfold riemannCurv
  rw [leviCivita_modBracket hbr hmod hskew Y Z,
      leviCivita_modBracket hbr hmod hskew X (leviCivita br Y Z + φ Y Z),
      leviCivita_modBracket hbr hmod hskew X Z,
      leviCivita_modBracket hbr hmod hskew Y (leviCivita br X Z + φ X Z),
      leviCivita_modBracket hbr hmod hskew (modBracket br φ X Y) Z,
      hφ0 X Y Z, add_zero]
  have hφXadd : φ X (leviCivita br Y Z + φ Y Z) = φ X (leviCivita br Y Z) + φ X (φ Y Z) :=
    (hmod.1.1 X).1 (leviCivita br Y Z) (φ Y Z)
  have hφYadd : φ Y (leviCivita br X Z + φ X Z) = φ Y (leviCivita br X Z) + φ Y (φ X Z) :=
    (hmod.1.1 Y).1 (leviCivita br X Z) (φ X Z)
  rw [leviCivita_add_right hbr.1 X (leviCivita br Y Z) (φ Y Z), hφXadd,
      leviCivita_add_right hbr.1 Y (leviCivita br X Z) (φ X Z), hφYadd]
  have hXder : φ X (leviCivita br Y Z) =
      leviCivita br (φ X Y) Z + leviCivita br Y (φ X Z) :=
    derivation_skew_leviCivita hbr.1 (hmod.2.1 X) (hskew X) Y Z
  have hYder : φ Y (leviCivita br X Z) =
      leviCivita br (φ Y X) Z + leviCivita br X (φ Y Z) :=
    derivation_skew_leviCivita hbr.1 (hmod.2.1 Y) (hskew Y) X Z
  have hcomm : φ X (φ Y Z) = φ Y (φ X Z) := hmod.2.2.2.2 X Y Z
  have hmodL : leviCivita br (modBracket br φ X Y) Z =
      leviCivita br (br X Y) Z + leviCivita br (φ X Y) Z - leviCivita br (φ Y X) Z := by
    unfold modBracket
    rw [leviCivita_sub_left hbr.1, leviCivita_add_left hbr.1]
  rw [hXder, hYder, hcomm, hmodL]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply]
  abel

end Part2CurvatureInvariance

section Part3GlobalIsometry

private lemma act_one {A N : Type*} [AddCommGroup A] [Group N]
    {act : A → N → N} (hact : isGroupActionByAut act) (a : A) :
    act a 1 = 1 := by
  have h : act a 1 * act a 1 = act a 1 := by
    rw [← hact.2.2 a 1 1, one_mul]
  have h' : act a 1 * act a 1 = act a 1 * 1 := by rwa [mul_one]
  exact mul_left_cancel h'

private lemma sdp_full_action {A N : Type*} [AddCommGroup A] [Group N]
    {σ κ : A → N → N}
    (hσ : isGroupActionByAut σ) (hκ : isGroupActionByAut κ)
    (hcomm : ∀ a b v, σ a (κ b v) = κ b (σ a v)) :
    isGroupActionByAut (fun a v => σ a (κ a v)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    dsimp only
    rw [hκ.1 v, hσ.1 v]
  · intro a b v
    dsimp only
    rw [hκ.2.1 a b v, hσ.2.1 a b (κ a (κ b v)), hcomm b a (κ b v)]
  · intro a u v
    dsimp only
    rw [hκ.2.2 a u v, hσ.2.2 a (κ a u) (κ a v)]

private lemma sdpMul_assoc {A N : Type*} [AddCommGroup A] [Group N]
    {σ : A → N → N} (hσ : isGroupActionByAut σ) (p q r : A × N) :
    sdpMul σ (sdpMul σ p q) r = sdpMul σ p (sdpMul σ q r) := by
  unfold sdpMul
  ext
  · exact add_assoc p.1 q.1 r.1
  · simp only [hσ.2.1, hσ.2.2, mul_assoc]

private lemma sdpMul_one {A N : Type*} [AddCommGroup A] [Group N]
    {σ : A → N → N} (hσ : isGroupActionByAut σ) (p : A × N) :
    sdpMul σ (0, 1) p = p ∧ sdpMul σ p (0, 1) = p := by
  refine ⟨?_, ?_⟩
  · unfold sdpMul
    ext
    · exact zero_add p.1
    · simp only [hσ.1, one_mul]
  · unfold sdpMul
    ext
    · exact add_zero p.1
    · simp only [act_one hσ, mul_one]

private lemma sdpMul_inv {A N : Type*} [AddCommGroup A] [Group N]
    {σ : A → N → N} (hσ : isGroupActionByAut σ) (p : A × N) :
    ∃ q : A × N, sdpMul σ p q = (0, 1) ∧ sdpMul σ q p = (0, 1) := by
  refine ⟨(-p.1, σ (-p.1) p.2⁻¹), ?_, ?_⟩
  · unfold sdpMul
    ext
    · exact add_neg_cancel p.1
    · simp only [← hσ.2.1, add_neg_cancel, hσ.1, mul_inv_cancel]
  · unfold sdpMul
    ext
    · exact neg_add_cancel p.1
    · simp only [← hσ.2.2, inv_mul_cancel, act_one hσ]

private lemma sdpMul_isometry {A N D : Type*} [AddCommGroup A] [Group N]
    {σ κ : A → N → N} {d : (A × N) → (A × N) → D}
    (hκ : isGroupActionByAut κ)
    (hleft : ∀ p q r, d (sdpMul (fun a v => σ a (κ a v)) p q)
                        (sdpMul (fun a v => σ a (κ a v)) p r) = d q r)
    (hκiso : ∀ c q r, d (q.1, κ c q.2) (r.1, κ c r.2) = d q r)
    (p q r : A × N) :
    d (sdpMul σ p q) (sdpMul σ p r) = d q r := by
  have hrew : ∀ x : A × N,
      sdpMul σ p x = sdpMul (fun a v => σ a (κ a v)) p (x.1, κ (-p.1) x.2) := by
    intro x
    unfold sdpMul
    ext
    · rfl
    · simp only [← hκ.2.1, add_neg_cancel, hκ.1]
  rw [hrew q, hrew r, hleft p (q.1, κ (-p.1) q.2) (r.1, κ (-p.1) r.2), hκiso (-p.1) q r]

end Part3GlobalIsometry

section Part4SemidirectAndSpiral

private def projK {K : Type*} {k n : ℕ} (X : Fin (k + n) → K) : Fin k → K :=
  fun i => X ⟨i.val, by omega⟩

private def projN {K : Type*} {k n : ℕ} (X : Fin (k + n) → K) : Fin n → K :=
  fun j => X ⟨k + j.val, by omega⟩

private lemma projK_add {K : Type*} [CommRing K] {k n : ℕ} (X Y : Fin (k + n) → K) :
    projK (k := k) (n := n) (X + Y) = projK X + projK Y := rfl

private lemma projK_smul {K : Type*} [CommRing K] {k n : ℕ} (c : K) (X : Fin (k + n) → K) :
    projK (k := k) (n := n) (c • X) = c • projK X := rfl

private lemma projN_add {K : Type*} [CommRing K] {k n : ℕ} (X Y : Fin (k + n) → K) :
    projN (k := k) (n := n) (X + Y) = projN X + projN Y := rfl

private lemma projK_sub {K : Type*} [CommRing K] {k n : ℕ} (X Y : Fin (k + n) → K) :
    projK (k := k) (n := n) (X - Y) = projK X - projK Y := rfl

private lemma projN_sub {K : Type*} [CommRing K] {k n : ℕ} (X Y : Fin (k + n) → K) :
    projN (k := k) (n := n) (X - Y) = projN X - projN Y := rfl

private lemma projN_smul {K : Type*} [CommRing K] {k n : ℕ} (c : K) (X : Fin (k + n) → K) :
    projN (k := k) (n := n) (c • X) = c • projN X := rfl

private lemma projK_zero {K : Type*} [CommRing K] {k n : ℕ} :
    projK (k := k) (n := n) (0 : Fin (k + n) → K) = 0 := rfl

private lemma projN_zero {K : Type*} [CommRing K] {k n : ℕ} :
    projN (k := k) (n := n) (0 : Fin (k + n) → K) = 0 := rfl

private lemma smul_zero_vec {K : Type*} [CommRing K] {m : ℕ} (c : K) :
    c • (0 : Fin m → K) = 0 := by
  funext i; simp

private lemma smul_neg_vec {K : Type*} [CommRing K] {m : ℕ} (c : K) (u : Fin m → K) :
    c • (-u) = -(c • u) := by
  funext i; simp

private lemma projK_sdpBracket {K : Type*} [CommRing K] {k n : ℕ}
    (brN : (Fin n → K) → (Fin n → K) → (Fin n → K))
    (D : (Fin k → K) → (Fin n → K) → (Fin n → K))
    (X Y : Fin (k + n) → K) :
    projK (k := k) (n := n) (sdpBracket brN D X Y) = 0 := by
  funext i
  simp [projK, sdpBracket, i.isLt]

private lemma projN_sdpBracket {K : Type*} [CommRing K] {k n : ℕ}
    (brN : (Fin n → K) → (Fin n → K) → (Fin n → K))
    (D : (Fin k → K) → (Fin n → K) → (Fin n → K))
    (X Y : Fin (k + n) → K) :
    projN (k := k) (n := n) (sdpBracket brN D X Y) =
      brN (projN X) (projN Y) + D (projK X) (projN Y) - D (projK Y) (projN X) := by
  funext j
  have hnot : ¬ (k + j.val < k) := by omega
  simp only [projN, sdpBracket, dif_neg hnot, Nat.add_sub_cancel_left]
  rfl

private lemma projK_sdpModMap {K : Type*} [CommRing K] {k n : ℕ}
    (Kact : (Fin k → K) → (Fin n → K) → (Fin n → K))
    (X Y : Fin (k + n) → K) :
    projK (k := k) (n := n) (sdpModMap Kact X Y) = 0 := by
  funext i
  simp [projK, sdpModMap, i.isLt]

private lemma projN_sdpModMap {K : Type*} [CommRing K] {k n : ℕ}
    (Kact : (Fin k → K) → (Fin n → K) → (Fin n → K))
    (X Y : Fin (k + n) → K) :
    projN (k := k) (n := n) (sdpModMap Kact X Y) = -Kact (projK X) (projN Y) := by
  funext j
  have hnot : ¬ (k + j.val < k) := by omega
  simp only [projN, sdpModMap, dif_neg hnot, Nat.add_sub_cancel_left, zero_sub]
  rfl

private lemma ext_kn {K : Type*} {k n : ℕ} {X Y : Fin (k + n) → K}
    (hK : projK (k := k) (n := n) X = projK Y)
    (hN : projN (k := k) (n := n) X = projN Y) : X = Y := by
  funext r
  by_cases hr : r.val < k
  · have := congrFun hK ⟨r.val, hr⟩
    simpa [projK] using this
  · have := congrFun hN ⟨r.val - k, by omega⟩
    have heq : (⟨k + (r.val - k), by omega⟩ : Fin (k + n)) = r := Fin.ext (by simp; omega)
    simpa [projN, heq] using this

private lemma dot_kn_split {K : Type*} [CommRing K] {k n : ℕ} (X Y : Fin (k + n) → K) :
    dot X Y = dot (projK (k := k) (n := n) X) (projK Y) +
              dot (projN (k := k) (n := n) X) (projN Y) := by
  unfold dot projK projN
  rw [Fin.sum_univ_add]
  congr 1

private lemma act_zero_left {K : Type*} [CommRing K] {k n : ℕ}
    {D : (Fin k → K) → (Fin n → K) → (Fin n → K)}
    (hsmul : ∀ (c : K) a u, D (c • a) u = c • D a u) (u : Fin n → K) :
    D 0 u = 0 := by
  have h0 : (0 : K) • (0 : Fin k → K) = 0 := by funext i; simp
  have h := hsmul 0 0 u
  rw [h0] at h
  rw [h]
  funext j; simp

private lemma sdpBracket_isLieAlgebra {K : Type*} [CommRing K] {k n : ℕ}
    {brN : (Fin n → K) → (Fin n → K) → (Fin n → K)}
    {D : (Fin k → K) → (Fin n → K) → (Fin n → K)}
    (hbrN : isLieAlgebra brN)
    (hDadd : ∀ a b u, D (a + b) u = D a u + D b u)
    (hDsmul : ∀ (c : K) a u, D (c • a) u = c • D a u)
    (hDder : ∀ a, isDerivation brN (D a))
    (hDcomm : ∀ a b u, D a (D b u) = D b (D a u)) :
    isLieAlgebra (sdpBracket brN D) := by
  have hD0 : ∀ u, D 0 u = 0 := act_zero_left hDsmul
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro X
    refine ⟨?_, ?_⟩
    · intro Y1 Y2
      apply ext_kn (k := k) (n := n)
      · simp [projK_add, projK_sdpBracket]
      · simp only [projN_add, projN_sdpBracket, projK_add,
          (hbrN.1.1 (projN X)).1, (hDder (projK X)).1.1, hDadd]
        funext j; simp only [Pi.add_apply, Pi.sub_apply]; abel
    · intro c Y
      apply ext_kn (k := k) (n := n)
      · simp [projK_smul, projK_sdpBracket, smul_zero_vec]
      · simp only [projN_smul, projN_sdpBracket, projK_smul,
          (hbrN.1.1 (projN X)).2, (hDder (projK X)).1.2, hDsmul]
        funext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [mul_sub, mul_add]
  · intro Y
    refine ⟨?_, ?_⟩
    · intro X1 X2
      apply ext_kn (k := k) (n := n)
      · simp [projK_add, projK_sdpBracket]
      · simp only [projN_add, projN_sdpBracket, projK_add,
          (hbrN.1.2 (projN Y)).1, (hDder (projK Y)).1.1, hDadd]
        funext j; simp only [Pi.add_apply, Pi.sub_apply]; abel
    · intro c X
      apply ext_kn (k := k) (n := n)
      · simp [projK_smul, projK_sdpBracket, smul_zero_vec]
      · simp only [projN_smul, projN_sdpBracket, projK_smul,
          (hbrN.1.2 (projN Y)).2, (hDder (projK Y)).1.2, hDsmul]
        funext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [mul_sub, mul_add]
  · intro X
    apply ext_kn (k := k) (n := n)
    · simp [projK_sdpBracket, projK_zero]
    · simp [projN_sdpBracket, projN_zero, hbrN.2.1]
  · intro X Y Z
    apply ext_kn (k := k) (n := n)
    · simp [projK_add, projK_sdpBracket, projK_zero]
    · simp only [projN_add, projN_sdpBracket, projK_sdpBracket, projN_zero, hD0, add_zero]
      have expand : ∀ A B C : Fin (k + n) → K,
          brN (brN (projN A) (projN B) + D (projK A) (projN B) - D (projK B) (projN A)) (projN C) -
            D (projK C) (brN (projN A) (projN B) + D (projK A) (projN B) - D (projK B) (projN A)) =
          brN (brN (projN A) (projN B)) (projN C) +
            brN (D (projK A) (projN B)) (projN C) - brN (D (projK B) (projN A)) (projN C) -
            D (projK C) (brN (projN A) (projN B)) -
            D (projK C) (D (projK A) (projN B)) + D (projK C) (D (projK B) (projN A)) := by
        intro A B C
        have hbrAdd : ∀ U V, brN (U + V) (projN C) = brN U (projN C) + brN V (projN C) :=
          (hbrN.1.2 (projN C)).1
        rw [linear_map_sub (hbrN.1.2 (projN C)), hbrAdd,
            linear_map_sub (hDder (projK C)).1, (hDder (projK C)).1.1]
        funext j; simp only [Pi.add_apply, Pi.sub_apply]; abel
      rw [expand X Y Z, expand Y Z X, expand Z X Y]
      have hdX := (hDder (projK X)).2 (projN Y) (projN Z)
      have hdY := (hDder (projK Y)).2 (projN Z) (projN X)
      have hdZ := (hDder (projK Z)).2 (projN X) (projN Y)
      have hasX := lie_antisymm hbrN (projN Y) (D (projK X) (projN Z))
      have hasY := lie_antisymm hbrN (projN Z) (D (projK Y) (projN X))
      have hasZ := lie_antisymm hbrN (projN X) (D (projK Z) (projN Y))
      have hcXY := hDcomm (projK X) (projK Y) (projN Z)
      have hcYZ := hDcomm (projK Y) (projK Z) (projN X)
      have hcZX := hDcomm (projK Z) (projK X) (projN Y)
      have hjN := hbrN.2.2 (projN X) (projN Y) (projN Z)
      funext j
      have hjNi : (brN (brN (projN X) (projN Y)) (projN Z)) j +
                  (brN (brN (projN Y) (projN Z)) (projN X)) j +
                  (brN (brN (projN Z) (projN X)) (projN Y)) j = 0 := by
        have := congrFun hjN j
        simpa using this
      have hdXi := congrFun hdX j
      have hdYi := congrFun hdY j
      have hdZi := congrFun hdZ j
      have hasXi := congrFun hasX j
      have hasYi := congrFun hasY j
      have hasZi := congrFun hasZ j
      have hcXYi := congrFun hcXY j
      have hcYZi := congrFun hcYZ j
      have hcZXi := congrFun hcZX j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at *
      rw [hdXi, hdYi, hdZi, hasXi, hasYi, hasZi, hcXYi, hcYZi, hcZXi]
      calc (brN (brN (projN X) (projN Y)) (projN Z) j +
              brN (D (projK X) (projN Y)) (projN Z) j - -(brN (projN Z) (D (projK Y) (projN X)) j) -
              (brN (D (projK Z) (projN X)) (projN Y) j + brN (projN X) (D (projK Z) (projN Y)) j) -
              D (projK X) (D (projK Z) (projN Y)) j + D (projK Z) (D (projK Y) (projN X)) j) +
            (brN (brN (projN Y) (projN Z)) (projN X) j +
              brN (D (projK Y) (projN Z)) (projN X) j - -(brN (projN X) (D (projK Z) (projN Y)) j) -
              (brN (D (projK X) (projN Y)) (projN Z) j + brN (projN Y) (D (projK X) (projN Z)) j) -
              D (projK Y) (D (projK X) (projN Z)) j + D (projK X) (D (projK Z) (projN Y)) j) +
            (brN (brN (projN Z) (projN X)) (projN Y) j +
              brN (D (projK Z) (projN X)) (projN Y) j - -(brN (projN Y) (D (projK X) (projN Z)) j) -
              (brN (D (projK Y) (projN Z)) (projN X) j + brN (projN Z) (D (projK Y) (projN X)) j) -
              D (projK Z) (D (projK Y) (projN X)) j + D (projK Y) (D (projK X) (projN Z)) j)
          = brN (brN (projN X) (projN Y)) (projN Z) j +
            brN (brN (projN Y) (projN Z)) (projN X) j +
            brN (brN (projN Z) (projN X)) (projN Y) j := by abel
        _ = 0 := hjNi

private lemma sdpModMap_isNormalMod {K : Type*} [CommRing K] {k n : ℕ}
    {brN : (Fin n → K) → (Fin n → K) → (Fin n → K)}
    {D Kact : (Fin k → K) → (Fin n → K) → (Fin n → K)}
    (hbrN : isLieAlgebra brN)
    (hDlin : ∀ a, isLinearMap (D a))
    (hD0 : ∀ u, D 0 u = 0)
    (hKadd : ∀ a b u, Kact (a + b) u = Kact a u + Kact b u)
    (hKsmul : ∀ (c : K) a u, Kact (c • a) u = c • Kact a u)
    (hKder : ∀ a, isDerivation brN (Kact a))
    (hKcomm : ∀ a b u, Kact a (Kact b u) = Kact b (Kact a u))
    (hDKcomm : ∀ a b u, D a (Kact b u) = Kact b (D a u)) :
    isNormalMod (sdpBracket brN D) (sdpModMap Kact) := by
  have hK0 : ∀ u, Kact 0 u = 0 := act_zero_left hKsmul
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro X
    refine ⟨?_, ?_⟩
    · intro Y1 Y2
      apply ext_kn (k := k) (n := n)
      · simp [projK_add, projK_sdpModMap]
      · rw [projN_add, projN_sdpModMap, projN_sdpModMap, projN_sdpModMap, projN_add,
            (hKder (projK X)).1.1, neg_add_rev, add_comm]
    · intro c Y
      apply ext_kn (k := k) (n := n)
      · simp [projK_smul, projK_sdpModMap, smul_zero_vec]
      · rw [projN_smul, projN_sdpModMap, projN_sdpModMap, projN_smul,
            (hKder (projK X)).1.2, smul_neg_vec]
  · intro Y
    refine ⟨?_, ?_⟩
    · intro X1 X2
      apply ext_kn (k := k) (n := n)
      · simp [projK_add, projK_sdpModMap]
      · rw [projN_add, projN_sdpModMap, projN_sdpModMap, projN_sdpModMap, projK_add,
            hKadd, neg_add_rev, add_comm]
    · intro c X
      apply ext_kn (k := k) (n := n)
      · simp [projK_smul, projK_sdpModMap, smul_zero_vec]
      · rw [projN_smul, projN_sdpModMap, projN_sdpModMap, projK_smul, hKsmul, smul_neg_vec]
  · intro X
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro Y1 Y2
      apply ext_kn (k := k) (n := n)
      · simp [projK_add, projK_sdpModMap]
      · rw [projN_add, projN_sdpModMap, projN_sdpModMap, projN_sdpModMap, projN_add,
            (hKder (projK X)).1.1, neg_add_rev, add_comm]
    · intro c Y
      apply ext_kn (k := k) (n := n)
      · simp [projK_smul, projK_sdpModMap, smul_zero_vec]
      · rw [projN_smul, projN_sdpModMap, projN_sdpModMap, projN_smul,
            (hKder (projK X)).1.2, smul_neg_vec]
    · intro Y Z
      apply ext_kn (k := k) (n := n)
      · simp [projK_add, projK_sdpModMap, projK_sdpBracket]
      · simp only [projN_add, projN_sdpModMap, projN_sdpBracket, projK_sdpModMap,
          linear_map_sub (hKder (projK X)).1, (hKder (projK X)).1.1,
          (hKder (projK X)).2, linear_map_neg (hbrN.1.2 (projN Z)),
          linear_map_neg (hbrN.1.1 (projN Y)),
          linear_map_neg (hDlin (projK Y)), linear_map_neg (hDlin (projK Z)),
          hDKcomm]
        simp [hD0]; funext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; abel
  · intro X Y Z
    apply ext_kn (k := k) (n := n)
    · simp [projK_sdpModMap, projK_zero]
    · simp [projN_sdpModMap, projK_sdpBracket, projN_zero, hK0]
  · intro X Y Z
    apply ext_kn (k := k) (n := n)
    · simp [projK_sdpModMap, projK_zero]
    · simp [projN_sdpModMap, projK_sdpModMap, projN_zero, hK0]
  · intro X Y Z
    apply ext_kn (k := k) (n := n)
    · simp [projK_sdpModMap]
    · simp [projN_sdpModMap, linear_map_neg (hKder _).1, hKcomm]

private lemma sdpModMap_isSkewSymm {K : Type*} [CommRing K] {k n : ℕ}
    {Kact : (Fin k → K) → (Fin n → K) → (Fin n → K)}
    (hKskew : ∀ a, isSkewSymm (Kact a)) (X : Fin (k + n) → K) :
    isSkewSymm (sdpModMap Kact X) := by
  intro Y Z
  rw [dot_kn_split (k := k) (n := n), dot_kn_split (k := k) (n := n),
      projK_sdpModMap, projN_sdpModMap, projK_sdpModMap, projN_sdpModMap]
  have hz1 : dot (0 : Fin k → K) (projK Z) = 0 := by simp [dot]
  have hz2 : dot (projK Y) (0 : Fin k → K) = 0 := by simp [dot]
  rw [hz1, hz2, zero_add, zero_add, dot_neg_left, dot_neg_right, ← neg_add,
      hKskew (projK X) (projN Y) (projN Z), neg_zero]

private lemma modBracket_sdpBracket {K : Type*} [CommRing K] {k n : ℕ}
    (brN : (Fin n → K) → (Fin n → K) → (Fin n → K))
    (S Kact : (Fin k → K) → (Fin n → K) → (Fin n → K)) :
    modBracket (sdpBracket brN (fun a u => S a u + Kact a u)) (sdpModMap Kact) =
      sdpBracket brN S := by
  funext X Y
  apply ext_kn (k := k) (n := n)
  · simp [modBracket, projK_sub, projK_add, projK_sdpBracket, projK_sdpModMap]
  · simp only [modBracket, projN_sub, projN_add, projN_sdpBracket, projN_sdpModMap]
    funext j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    abel

private lemma spiralHeintze_eval0 {K : Type*} [CommRing K] (α β : K) (X Y : Fin 3 → K) :
    spiralHeintzeBracket α β X Y 0 = 0 := by
  simp [spiralHeintzeBracket]

private lemma spiralHeintze_eval1 {K : Type*} [CommRing K] (α β : K) (X Y : Fin 3 → K) :
    spiralHeintzeBracket α β X Y 1 =
      X 0 * (α * Y 1 - β * Y 2) - Y 0 * (α * X 1 - β * X 2) := by
  simp [spiralHeintzeBracket]

private lemma spiralHeintze_eval2 {K : Type*} [CommRing K] (α β : K) (X Y : Fin 3 → K) :
    spiralHeintzeBracket α β X Y 2 =
      X 0 * (β * Y 1 + α * Y 2) - Y 0 * (β * X 1 + α * X 2) := by
  simp [spiralHeintzeBracket]

private lemma spiralMod_eval0 {K : Type*} [CommRing K] (β : K) (X Y : Fin 3 → K) :
    spiralModMap β X Y 0 = 0 := by
  simp [spiralModMap]

private lemma spiralMod_eval1 {K : Type*} [CommRing K] (β : K) (X Y : Fin 3 → K) :
    spiralModMap β X Y 1 = X 0 * (β * Y 2) := by
  simp [spiralModMap]

private lemma spiralMod_eval2 {K : Type*} [CommRing K] (β : K) (X Y : Fin 3 → K) :
    spiralModMap β X Y 2 = -(X 0 * (β * Y 1)) := by
  simp [spiralModMap]

private lemma fin3_ext {K : Type*} {u v : Fin 3 → K}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  funext r
  match r with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2

private lemma dot_fin3 {K : Type*} [CommRing K] (u v : Fin 3 → K) :
    dot u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [dot, Fin.sum_univ_three]

private lemma spiralHeintze_isLieAlgebra {K : Type*} [CommRing K] (α β : K) :
    isLieAlgebra (spiralHeintzeBracket α β) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro X
    refine ⟨?_, ?_⟩
    · intro Y1 Y2
      apply fin3_ext
      · simp [spiralHeintze_eval0]
      · simp only [spiralHeintze_eval1, Pi.add_apply]; ring
      · simp only [spiralHeintze_eval2, Pi.add_apply]; ring
    · intro c Y
      apply fin3_ext
      · simp [spiralHeintze_eval0]
      · simp only [spiralHeintze_eval1, Pi.smul_apply, smul_eq_mul]; ring
      · simp only [spiralHeintze_eval2, Pi.smul_apply, smul_eq_mul]; ring
  · intro Y
    refine ⟨?_, ?_⟩
    · intro X1 X2
      apply fin3_ext
      · simp [spiralHeintze_eval0]
      · simp only [spiralHeintze_eval1, Pi.add_apply]; ring
      · simp only [spiralHeintze_eval2, Pi.add_apply]; ring
    · intro c X
      apply fin3_ext
      · simp [spiralHeintze_eval0]
      · simp only [spiralHeintze_eval1, Pi.smul_apply, smul_eq_mul]; ring
      · simp only [spiralHeintze_eval2, Pi.smul_apply, smul_eq_mul]; ring
  · intro X
    apply fin3_ext
    · simp [spiralHeintze_eval0]
    · simp [spiralHeintze_eval1]
    · simp [spiralHeintze_eval2]
  · intro X Y Z
    apply fin3_ext
    · simp [spiralHeintze_eval0]
    · simp only [Pi.add_apply, Pi.zero_apply, spiralHeintze_eval0, spiralHeintze_eval1,
        spiralHeintze_eval2]; ring
    · simp only [Pi.add_apply, Pi.zero_apply, spiralHeintze_eval0, spiralHeintze_eval1,
        spiralHeintze_eval2]; ring

private lemma spiralMod_isNormalMod {K : Type*} [CommRing K] (α β : K) :
    isNormalMod (spiralHeintzeBracket α β) (spiralModMap β) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro X
    refine ⟨?_, ?_⟩
    · intro Y1 Y2
      apply fin3_ext
      · simp [spiralMod_eval0]
      · simp only [spiralMod_eval1, Pi.add_apply]; ring
      · simp only [spiralMod_eval2, Pi.add_apply]; ring
    · intro c Y
      apply fin3_ext
      · simp [spiralMod_eval0]
      · simp only [spiralMod_eval1, Pi.smul_apply, smul_eq_mul]; ring
      · simp only [spiralMod_eval2, Pi.smul_apply, smul_eq_mul]; ring
  · intro Y
    refine ⟨?_, ?_⟩
    · intro X1 X2
      apply fin3_ext
      · simp [spiralMod_eval0]
      · simp only [spiralMod_eval1, Pi.add_apply]; ring
      · simp only [spiralMod_eval2, Pi.add_apply]; ring
    · intro c X
      apply fin3_ext
      · simp [spiralMod_eval0]
      · simp only [spiralMod_eval1, Pi.smul_apply, smul_eq_mul]; ring
      · simp only [spiralMod_eval2, Pi.smul_apply, smul_eq_mul]; ring
  · intro X
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro Y1 Y2
      apply fin3_ext
      · simp [spiralMod_eval0]
      · simp only [spiralMod_eval1, Pi.add_apply]; ring
      · simp only [spiralMod_eval2, Pi.add_apply]; ring
    · intro c Y
      apply fin3_ext
      · simp [spiralMod_eval0]
      · simp only [spiralMod_eval1, Pi.smul_apply, smul_eq_mul]; ring
      · simp only [spiralMod_eval2, Pi.smul_apply, smul_eq_mul]; ring
    · intro Y Z
      apply fin3_ext
      · simp [spiralMod_eval0, spiralHeintze_eval0]
      · simp only [Pi.add_apply, spiralMod_eval0, spiralMod_eval1, spiralMod_eval2,
          spiralHeintze_eval1, spiralHeintze_eval2]; ring
      · simp only [Pi.add_apply, spiralMod_eval0, spiralMod_eval1, spiralMod_eval2,
          spiralHeintze_eval1, spiralHeintze_eval2]; ring
  · intro X Y Z
    apply fin3_ext
    · simp [spiralMod_eval0]
    · simp [spiralMod_eval1, spiralHeintze_eval0]
    · simp [spiralMod_eval2, spiralHeintze_eval0]
  · intro X Y Z
    apply fin3_ext
    · simp [spiralMod_eval0]
    · simp [spiralMod_eval1, spiralMod_eval0]
    · simp [spiralMod_eval2, spiralMod_eval0]
  · intro X Y Z
    apply fin3_ext
    · simp [spiralMod_eval0]
    · simp only [spiralMod_eval1, spiralMod_eval2]; ring
    · simp only [spiralMod_eval1, spiralMod_eval2]; ring

private lemma spiralMod_isSkewSymm {K : Type*} [CommRing K] (β : K) (X : Fin 3 → K) :
    isSkewSymm (spiralModMap β X) := by
  intro Y Z
  rw [dot_fin3, dot_fin3, spiralMod_eval0, spiralMod_eval1, spiralMod_eval2,
      spiralMod_eval0, spiralMod_eval1, spiralMod_eval2]
  ring

private lemma modBracket_spiralHeintze {K : Type*} [CommRing K] (α β : K) :
    modBracket (spiralHeintzeBracket α β) (spiralModMap β) = spiralHeintzeBracket α 0 := by
  funext X Y
  apply fin3_ext
  · simp [modBracket, spiralHeintze_eval0, spiralMod_eval0]
  · simp only [modBracket, Pi.add_apply, Pi.sub_apply, spiralHeintze_eval1, spiralMod_eval1]; ring
  · simp only [modBracket, Pi.add_apply, Pi.sub_apply, spiralHeintze_eval2, spiralMod_eval2]; ring

private lemma spiralHeintze_no_real_eigenvalue
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (α β : K) (hβ : β ≠ 0) (lam : K) (v : Fin 3 → K)
    (hv0 : v 0 = 0) (hvne : v 1 ≠ 0 ∨ v 2 ≠ 0) :
    spiralHeintzeBracket α β (stdBasis 0) v ≠ lam • v := by
  intro heq
  have h1 : α * v 1 - β * v 2 = lam * v 1 := by
    have := congrFun heq 1
    simpa [spiralHeintze_eval1, stdBasis, hv0] using this
  have h2 : β * v 1 + α * v 2 = lam * v 2 := by
    have := congrFun heq 2
    simpa [spiralHeintze_eval2, stdBasis, hv0] using this
  have hlin : β * (v 1 * v 1 + v 2 * v 2) = 0 := by
    calc β * (v 1 * v 1 + v 2 * v 2)
        = v 1 * (β * v 1 + α * v 2 - lam * v 2) - v 2 * (α * v 1 - β * v 2 - lam * v 1) := by ring
      _ = v 1 * 0 - v 2 * 0 := by rw [h2, h1, sub_self, sub_self]
      _ = 0 := by simp
  have hvpos : 0 < v 1 * v 1 + v 2 * v 2 := by
    rcases hvne with hne1 | hne2
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hne1) (mul_self_nonneg (v 2))
    · exact add_pos_of_nonneg_of_pos (mul_self_nonneg (v 1)) (mul_self_pos.mpr hne2)
  exact mul_ne_zero hβ (ne_of_gt hvpos) hlin

private lemma spiralHeintze_real_diag {K : Type*} [CommRing K] (α : K) (X v : Fin 3 → K)
    (hv0 : v 0 = 0) :
    spiralHeintzeBracket α 0 X v = (α * X 0) • v := by
  apply fin3_ext
  · simp [spiralHeintze_eval0, hv0]
  · simp only [spiralHeintze_eval1, Pi.smul_apply, smul_eq_mul, hv0]; ring
  · simp only [spiralHeintze_eval2, Pi.smul_apply, smul_eq_mul, hv0]; ring

private lemma leviCivita_spiral_real
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (α : K) (X Y : Fin 3 → K) :
    leviCivita (spiralHeintzeBracket α 0) X Y =
      fun r =>
        if r.val = 0 then α * (X 1 * Y 1 + X 2 * Y 2)
        else if r.val = 1 then -(α * X 1 * Y 0)
        else -(α * X 2 * Y 0) := by
  apply fin3_ext
  · simp only [leviCivita, dot_fin3, stdBasis, spiralHeintze_eval0, spiralHeintze_eval1,
      spiralHeintze_eval2, Fin.val_zero, ↓reduceIte]
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    simp only [h10, h20, ↓reduceIte]
    have hinner :
        0 * 1 + (X 0 * (α * Y 1 - 0 * Y 2) - Y 0 * (α * X 1 - 0 * X 2)) * 0 +
          (X 0 * (0 * Y 1 + α * Y 2) - Y 0 * (0 * X 1 + α * X 2)) * 0 -
        (0 * X 0 + (Y 0 * (α * 0 - 0 * 0) - 1 * (α * Y 1 - 0 * Y 2)) * X 1 +
          (Y 0 * (0 * 0 + α * 0) - 1 * (0 * Y 1 + α * Y 2)) * X 2) +
        (0 * Y 0 + (1 * (α * X 1 - 0 * X 2) - X 0 * (α * 0 - 0 * 0)) * Y 1 +
          (1 * (0 * X 1 + α * X 2) - X 0 * (0 * 0 + α * 0)) * Y 2) =
        α * (X 1 * Y 1 + X 2 * Y 2) + α * (X 1 * Y 1 + X 2 * Y 2) := by ring
    rw [hinner, half_mul_two]
  · simp only [leviCivita, dot_fin3, stdBasis, spiralHeintze_eval0, spiralHeintze_eval1,
      spiralHeintze_eval2, Fin.val_one]
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp only [h01, h21, ↓reduceIte, one_ne_zero]
    have hinner :
        0 * 0 + (X 0 * (α * Y 1 - 0 * Y 2) - Y 0 * (α * X 1 - 0 * X 2)) * 1 +
          (X 0 * (0 * Y 1 + α * Y 2) - Y 0 * (0 * X 1 + α * X 2)) * 0 -
        (0 * X 0 + (Y 0 * (α * 1 - 0 * 0) - 0 * (α * Y 1 - 0 * Y 2)) * X 1 +
          (Y 0 * (0 * 1 + α * 0) - 0 * (0 * Y 1 + α * Y 2)) * X 2) +
        (0 * Y 0 + (0 * (α * X 1 - 0 * X 2) - X 0 * (α * 1 - 0 * 0)) * Y 1 +
          (0 * (0 * X 1 + α * X 2) - X 0 * (0 * 1 + α * 0)) * Y 2) =
        -(α * X 1 * Y 0) + -(α * X 1 * Y 0) := by ring
    rw [hinner, half_mul_two]
  · simp only [leviCivita, dot_fin3, stdBasis, spiralHeintze_eval0, spiralHeintze_eval1,
      spiralHeintze_eval2, Fin.val_two]
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have h20 : (2 : ℕ) ≠ 0 := by decide
    have h21 : (2 : ℕ) ≠ 1 := by decide
    simp only [h02, h12, h20, h21, ↓reduceIte]
    have hinner :
        0 * 0 + (X 0 * (α * Y 1 - 0 * Y 2) - Y 0 * (α * X 1 - 0 * X 2)) * 0 +
          (X 0 * (0 * Y 1 + α * Y 2) - Y 0 * (0 * X 1 + α * X 2)) * 1 -
        (0 * X 0 + (Y 0 * (α * 0 - 0 * 1) - 0 * (α * Y 1 - 0 * Y 2)) * X 1 +
          (Y 0 * (0 * 0 + α * 1) - 0 * (0 * Y 1 + α * Y 2)) * X 2) +
        (0 * Y 0 + (0 * (α * X 1 - 0 * X 2) - X 0 * (α * 0 - 0 * 1)) * Y 1 +
          (0 * (0 * X 1 + α * X 2) - X 0 * (0 * 0 + α * 1)) * Y 2) =
        -(α * X 2 * Y 0) + -(α * X 2 * Y 0) := by ring
    rw [hinner, half_mul_two]

private lemma spiralHeintze_curv_real
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (α : K) (X Y : Fin 3 → K) :
    dot (riemannCurv (spiralHeintzeBracket α 0) X Y Y) X =
      -(α * α) * (dot X X * dot Y Y - dot X Y * dot X Y) := by
  unfold riemannCurv
  rw [leviCivita_spiral_real, leviCivita_spiral_real, leviCivita_spiral_real,
      leviCivita_spiral_real, leviCivita_spiral_real]
  have h20 : (2 : ℕ) ≠ 0 := by decide
  have h21 : (2 : ℕ) ≠ 1 := by decide
  simp only [dot_fin3, Pi.sub_apply, spiralHeintze_eval1,
    spiralHeintze_eval2, Fin.val_zero, Fin.val_one, Fin.val_two, one_ne_zero, h20, h21, ↓reduceIte]
  ring

private lemma lagrange_nonneg {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (X Y : Fin 3 → K) :
    0 ≤ dot X X * dot Y Y - dot X Y * dot X Y := by
  have hlag : dot X X * dot Y Y - dot X Y * dot X Y =
      (X 0 * Y 1 - X 1 * Y 0) * (X 0 * Y 1 - X 1 * Y 0) +
      (X 0 * Y 2 - X 2 * Y 0) * (X 0 * Y 2 - X 2 * Y 0) +
      (X 1 * Y 2 - X 2 * Y 1) * (X 1 * Y 2 - X 2 * Y 1) := by
    rw [dot_fin3, dot_fin3, dot_fin3]
    ring
  rw [hlag]
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

end Part4SemidirectAndSpiral

end OMA.P_mo_381760

open OMA.S_mo_381760 in
theorem OMA.solution : type_of% @OMA.S_mo_381760.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ m br φ hbr hmod
    exact ⟨OMA.P_mo_381760.modBracket_isLieAlgebra hbr hmod,
           OMA.P_mo_381760.phi_modBracket_zero hmod⟩
  · intro K _ _ _ m br φ hbr hmod hskew
    refine ⟨OMA.P_mo_381760.leviCivita_modBracket hbr hmod hskew,
            OMA.P_mo_381760.riemannCurv_modBracket hbr hmod hskew,
            ?_⟩
    intro X Y
    rw [OMA.P_mo_381760.riemannCurv_modBracket hbr hmod hskew]
  · intro A N D _ _ σ κ d hσ hκ hcomm hleft hκiso
    exact ⟨OMA.P_mo_381760.sdp_full_action hσ hκ hcomm,
           OMA.P_mo_381760.sdpMul_assoc hσ,
           OMA.P_mo_381760.sdpMul_one hσ,
           OMA.P_mo_381760.sdpMul_inv hσ,
           OMA.P_mo_381760.sdpMul_isometry hκ hleft hκiso⟩
  · intro K _ _ _ k n brN S Kact hbrN hSadd hSsmul hSder hKadd hKsmul hKder hKskew
      hScomm hKcomm hSKcomm
    dsimp only
    let Dfull : (Fin k → K) → (Fin n → K) → (Fin n → K) := fun a u => S a u + Kact a u
    have hDadd : ∀ a b u, Dfull (a + b) u = Dfull a u + Dfull b u := by
      intro a b u; simp only [Dfull, hSadd, hKadd]; funext j; simp only [Pi.add_apply]; abel
    have hDsmul : ∀ (c : K) a u, Dfull (c • a) u = c • Dfull a u := by
      intro c a u; simp only [Dfull, hSsmul, hKsmul]; funext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [mul_add]
    have hDder : ∀ a, isDerivation brN (Dfull a) := by
      intro a
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro u v; simp only [Dfull, (hSder a).1.1, (hKder a).1.1]; funext j; simp only [Pi.add_apply]; abel
      · intro c u; simp only [Dfull, (hSder a).1.2, (hKder a).1.2]; funext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [mul_add]
      · intro u v
        simp only [Dfull, (hSder a).2, (hKder a).2, (hbrN.1.2 v).1, (hbrN.1.1 u).1]
        funext j; simp only [Pi.add_apply]; abel
    have hDcomm : ∀ a b u, Dfull a (Dfull b u) = Dfull b (Dfull a u) := by
      intro a b u
      simp only [Dfull, (hSder a).1.1, (hKder a).1.1, (hSder b).1.1, (hKder b).1.1,
        hScomm a b u, hKcomm a b u, hSKcomm a b u, hSKcomm b a u]
      funext j; simp only [Pi.add_apply]; abel
    have hDKcomm : ∀ a b u, Dfull a (Kact b u) = Kact b (Dfull a u) := by
      intro a b u
      simp only [Dfull, (hKder b).1.1, hSKcomm a b u, hKcomm a b u]
    have hLie : isLieAlgebra (sdpBracket brN Dfull) :=
      OMA.P_mo_381760.sdpBracket_isLieAlgebra hbrN hDadd hDsmul hDder hDcomm
    have hMod : isNormalMod (sdpBracket brN Dfull) (sdpModMap Kact) :=
      OMA.P_mo_381760.sdpModMap_isNormalMod hbrN (fun a => (hDder a).1)
        (OMA.P_mo_381760.act_zero_left hDsmul) hKadd hKsmul hKder hKcomm hDKcomm
    have hSkew : ∀ X, isSkewSymm (sdpModMap Kact X) :=
      OMA.P_mo_381760.sdpModMap_isSkewSymm hKskew
    have hEq : modBracket (sdpBracket brN Dfull) (sdpModMap Kact) = sdpBracket brN S :=
      OMA.P_mo_381760.modBracket_sdpBracket brN S Kact
    refine ⟨hLie, hMod, hSkew, hEq, ?_⟩
    intro X Y Z
    rw [← hEq]
    exact OMA.P_mo_381760.riemannCurv_modBracket hLie hMod hSkew X Y Z
  · intro K _ _ _ α β
    have hLie := OMA.P_mo_381760.spiralHeintze_isLieAlgebra α β
    have hMod := OMA.P_mo_381760.spiralMod_isNormalMod α β
    have hSkew := OMA.P_mo_381760.spiralMod_isSkewSymm β
    have hEq := OMA.P_mo_381760.modBracket_spiralHeintze α β
    refine ⟨hLie, hMod, hSkew, hEq,
            OMA.P_mo_381760.spiralHeintze_no_real_eigenvalue α β,
            OMA.P_mo_381760.spiralHeintze_real_diag α,
            ?_⟩
    intro X Y
    have hcurv_eq : riemannCurv (spiralHeintzeBracket α β) X Y Y =
        riemannCurv (spiralHeintzeBracket α 0) X Y Y := by
      rw [← hEq]
      exact (OMA.P_mo_381760.riemannCurv_modBracket hLie hMod hSkew X Y Y).symm
    have hreal := OMA.P_mo_381760.spiralHeintze_curv_real α X Y
    have hfull : dot (riemannCurv (spiralHeintzeBracket α β) X Y Y) X =
        -(α * α) * (dot X X * dot Y Y - dot X Y * dot X Y) := by
      rw [hcurv_eq, hreal]
    refine ⟨hfull, hreal, ?_⟩
    rw [hfull]
    have hα : -(α * α) ≤ 0 := neg_nonpos.mpr (mul_self_nonneg α)
    exact mul_nonpos_of_nonpos_of_nonneg hα (OMA.P_mo_381760.lagrange_nonneg X Y)
