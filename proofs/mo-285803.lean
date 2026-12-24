import OMAStatements.S_mo_285803

open OMA.S_mo_285803

namespace OMA.P_mo_285803

lemma matrix_obstruction (ε : Mat2 → Int)
    (hadd : ∀ X Y, ε (mat2Add X Y) = ε X + ε Y)
    (hmul : ∀ X Y, ε (mat2Mul X Y) = ε X * ε Y) :
    ε mat2One ≠ 1 := by
  let Z : Mat2 := ⟨0, 0, 0, 0⟩
  let X : Mat2 := ⟨0, 1, 0, 0⟩
  let Y : Mat2 := ⟨0, 0, 1, 0⟩
  have hZ := hadd Z Z
  change ε Z = ε Z + ε Z at hZ
  have hz : ε Z = 0 := by omega
  have hXX := hmul X X
  change ε Z = ε X * ε X at hXX
  have hx : ε X = 0 := by
    rw [hz] at hXX
    exact (Int.mul_eq_zero.mp hXX.symm).elim id id
  have hI : mat2Add (mat2Mul X Y) (mat2Mul Y X) = mat2One := rfl
  rw [← hI, hadd, hmul, hmul, hx, Int.zero_mul, Int.mul_zero, Int.zero_add]
  decide

lemma mc_add {R : Type} [CommRing R] (A : DGAlg R) (x y : A.odd.carrier)
    (hx : IsMC A x) (hy : IsMC A y)
    (hxy : A.even.add (A.mulOO x y) (A.mulOO y x) = A.even.zero) :
    IsMC A (A.odd.add x y) := by
  letI : Std.Associative A.even.add := ⟨A.even.add_assoc⟩
  letI : Std.Commutative A.even.add := ⟨A.even.add_comm⟩
  unfold IsMC at hx hy ⊢
  rw [A.dO_lin.1, A.mulOO_add_L, A.mulOO_add_R, A.mulOO_add_R]
  calc
    _ = A.even.add (A.even.add (A.dO x) (A.mulOO x x))
          (A.even.add (A.even.add (A.dO y) (A.mulOO y y))
            (A.even.add (A.mulOO x y) (A.mulOO y x))) := by ac_rfl
    _ = A.even.zero := by rw [hx, hy, hxy, A.even.zero_add, A.even.zero_add]

def squareZero : DGAlg Int := by
  refine
    { even := (baseEndOperad Int).carrier 0
      odd := (baseEndOperad Int).carrier 1
      one := (1 : Int)
      mulEE := fun (x y : Int) => x * y
      mulEO := fun (x y : Int) => x * y
      mulOE := fun (x y : Int) => x * y
      mulOO := fun _ _ => (0 : Int)
      dE := fun _ => (0 : Int)
      dO := fun _ => (0 : Int)
      mulEE_assoc := ?_
      mulEO_assoc := ?_
      mulOE_assoc := ?_
      mulOO_assoc_L := ?_
      mulOO_assoc_R := ?_
      one_mulE := ?_
      one_mulO := ?_
      mulE_one := ?_
      mulO_one := ?_
      dE_lin := ?_
      dO_lin := ?_
      d_sq_E := ?_
      d_sq_O := ?_
      mulEE_add_L := ?_
      mulEE_add_R := ?_
      mulOO_add_L := ?_
      mulOO_add_R := ?_
      mulEO_add_L := ?_
      mulEO_add_R := ?_
      mulOE_add_L := ?_
      mulOE_add_R := ?_
      d_leibniz_EE := ?_
      d_leibniz_EO := ?_
      d_leibniz_OE := ?_
      d_leibniz_OO := ?_ } <;>
    simp [baseEndOperad, IsRLinear, mul_assoc, mul_add, add_mul]

end OMA.P_mo_285803

open OMA.P_mo_285803

theorem OMA.solution : type_of% @OMA.S_mo_285803.main := by
  refine ⟨?_, ?_, matrix_obstruction, @mc_add, ?_⟩
  · intro R _ O h
    refine ⟨O.counit_lin, O.counit_id, ?_⟩
    intro m n μ ν
    exact h μ ν
  · intro R _ O E1 E2 α1 α2 h1 h2 n μ f1 f2 ha1 hs1 ha2 hs2
    exact ⟨O.delta_counit_right μ (fun x => f1 (α1 x))
        (fun a b => (congrArg f1 ((h1.1 n).1 a b)).trans (ha1 _ _))
        (fun r a => (congrArg f1 ((h1.1 n).2 r a)).trans (hs1 _ _)),
      O.delta_counit_left μ (fun x => f2 (α2 x))
        (fun a b => (congrArg f2 ((h2.1 n).1 a b)).trans (ha2 _ _))
        (fun r a => (congrArg f2 ((h2.1 n).2 r a)).trans (hs2 _ _))⟩
  · refine ⟨squareZero, (1 : Int), (1 : Int), ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
    · change (1 : Int) ≠ 0
      decide
    · change (1 : Int) ≠ 0
      decide
    · change (1 : Int) + 1 ≠ 0
      decide
