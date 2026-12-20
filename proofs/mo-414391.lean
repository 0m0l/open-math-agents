import OMAStatements.S_mo_414391

namespace OMA_mo_414391

open OMA.S_mo_414391

/-! ### `F2Vec` algebraic helpers -/

private theorem f2_add_zero (V : F2Vec) (a : V.Carrier) : V.add a V.zero = a := by
  rw [V.add_comm, V.zero_add]

private theorem f2_eq_of_add_eq_zero (V : F2Vec) {a b : V.Carrier} (h : V.add a b = V.zero) : a = b := by
  calc a = V.add a V.zero := (f2_add_zero V a).symm
    _ = V.add a (V.add b b) := by rw [V.add_self]
    _ = V.add (V.add a b) b := (V.add_assoc a b b).symm
    _ = b := by rw [h, V.zero_add]

private theorem f2_add_eq_iff (V : F2Vec) (a b c : V.Carrier) :
    V.add a b = c ↔ a = V.add b c := by
  constructor
  · intro h
    calc a = V.add a V.zero := (f2_add_zero V a).symm
      _ = V.add a (V.add b b) := by rw [V.add_self]
      _ = V.add (V.add a b) b := (V.add_assoc a b b).symm
      _ = V.add b c := by rw [h, V.add_comm]
  · intro h
    rw [h, V.add_comm b c, V.add_assoc, V.add_self, f2_add_zero]

private theorem f2_add_cancel_left (V : F2Vec) (a b : V.Carrier) :
    V.add a (V.add a b) = b := by
  rw [← V.add_assoc, V.add_self, V.zero_add]

private theorem f2_add_left_comm (V : F2Vec) (a b c : V.Carrier) :
    V.add a (V.add b c) = V.add b (V.add a c) := by
  rw [← V.add_assoc, V.add_comm a b, V.add_assoc]

private theorem f2_add4_rearrange (V : F2Vec) (a b c d : V.Carrier) :
    V.add (V.add a b) (V.add c d) = V.add (V.add a c) (V.add b d) := by
  rw [V.add_assoc, f2_add_left_comm V b c d, ← V.add_assoc]

/-! ### Part 1: Kadeishvili `A_∞` Homotopy Transfer -/

private theorem part1 (A : DGAlg) (H : DGMod) (S : SDR H A.M) :
    (∀ x y, H.d.toFun (transM2 S x y) =
      H.V.add (transM2 S (H.d.toFun x) y) (transM2 S x (H.d.toFun y))) ∧
    (∀ x y z,
      H.V.add (H.d.toFun (transM3 S x y z))
        (H.V.add (transM3 S (H.d.toFun x) y z)
          (H.V.add (transM3 S x (H.d.toFun y) z) (transM3 S x y (H.d.toFun z)))) =
      H.V.add (transM2 S (transM2 S x y) z) (transM2 S x (transM2 S y z))) ∧
    ((∀ u, H.d.toFun u = H.V.zero) →
      ∀ x y z, transM2 S (transM2 S x y) z = transM2 S x (transM2 S y z)) := by
  have hLeib : ∀ x y, H.d.toFun (transM2 S x y) =
      H.V.add (transM2 S (H.d.toFun x) y) (transM2 S x (H.d.toFun y)) := by
    intro x y
    dsimp only [transM2]
    rw [S.p.comm, A.leibniz, S.p.f.map_add, S.i.comm, S.i.comm]
  have hM3 : ∀ x y z,
      H.V.add (H.d.toFun (transM3 S x y z))
        (H.V.add (transM3 S (H.d.toFun x) y z)
          (H.V.add (transM3 S x (H.d.toFun y) z) (transM3 S x y (H.d.toFun z)))) =
      H.V.add (transM2 S (transM2 S x y) z) (transM2 S x (transM2 S y z)) := by
    intro x y z
    dsimp only [transM3, transM2]
    rw [S.p.comm]
    simp only [← S.p.f.map_add]
    congr 1
    let ix := S.i.f.toFun x
    let iy := S.i.f.toFun y
    let iz := S.i.f.toFun z
    let dix := A.M.d.toFun ix
    let diy := A.M.d.toFun iy
    let diz := A.M.d.toFun iz
    have hix : S.i.f.toFun (H.d.toFun x) = dix := (S.i.comm x).symm
    have hiy : S.i.f.toFun (H.d.toFun y) = diy := (S.i.comm y).symm
    have hiz : S.i.f.toFun (H.d.toFun z) = diz := (S.i.comm z).symm
    change A.M.V.add
      (A.M.d.toFun (A.M.V.add (A.mul (S.h.toFun (A.mul ix iy)) iz) (A.mul ix (S.h.toFun (A.mul iy iz)))))
      (A.M.V.add
        (A.M.V.add (A.mul (S.h.toFun (A.mul (S.i.f.toFun (H.d.toFun x)) iy)) iz)
                   (A.mul (S.i.f.toFun (H.d.toFun x)) (S.h.toFun (A.mul iy iz))))
        (A.M.V.add
          (A.M.V.add (A.mul (S.h.toFun (A.mul ix (S.i.f.toFun (H.d.toFun y)))) iz)
                     (A.mul ix (S.h.toFun (A.mul (S.i.f.toFun (H.d.toFun y)) iz))))
          (A.M.V.add (A.mul (S.h.toFun (A.mul ix iy)) (S.i.f.toFun (H.d.toFun z)))
                     (A.mul ix (S.h.toFun (A.mul iy (S.i.f.toFun (H.d.toFun z)))))))) =
      A.M.V.add
        (A.mul (S.i.f.toFun (S.p.f.toFun (A.mul ix iy))) iz)
        (A.mul ix (S.i.f.toFun (S.p.f.toFun (A.mul iy iz))))
    rw [hix, hiy, hiz]
    -- Split into left part (h(ix*iy)*iz terms) and right part (ix*h(iy*iz) terms)
    have hLeft : A.M.V.add (A.M.d.toFun (A.mul (S.h.toFun (A.mul ix iy)) iz))
        (A.M.V.add (A.mul (S.h.toFun (A.mul dix iy)) iz)
          (A.M.V.add (A.mul (S.h.toFun (A.mul ix diy)) iz)
                     (A.mul (S.h.toFun (A.mul ix iy)) diz))) =
        A.M.V.add (A.mul (A.mul ix iy) iz) (A.mul (S.i.f.toFun (S.p.f.toFun (A.mul ix iy))) iz) := by
      rw [A.leibniz]
      have hhom := S.homotopy (A.mul ix iy)
      rw [A.leibniz, S.h.map_add] at hhom
      calc A.M.V.add
            (A.M.V.add (A.mul (A.M.d.toFun (S.h.toFun (A.mul ix iy))) iz) (A.mul (S.h.toFun (A.mul ix iy)) diz))
            (A.M.V.add (A.mul (S.h.toFun (A.mul dix iy)) iz)
              (A.M.V.add (A.mul (S.h.toFun (A.mul ix diy)) iz) (A.mul (S.h.toFun (A.mul ix iy)) diz)))
          = A.M.V.add (A.mul (A.M.d.toFun (S.h.toFun (A.mul ix iy))) iz)
              (A.M.V.add (A.mul (S.h.toFun (A.mul dix iy)) iz)
                (A.M.V.add (A.mul (S.h.toFun (A.mul ix diy)) iz)
                  (A.M.V.add (A.mul (S.h.toFun (A.mul ix iy)) diz) (A.mul (S.h.toFun (A.mul ix iy)) diz)))) := by
            rw [A.M.V.add_assoc, f2_add_left_comm A.M.V (A.mul (S.h.toFun (A.mul ix iy)) diz),
                f2_add_left_comm A.M.V (A.mul (S.h.toFun (A.mul ix iy)) diz)]
        _ = A.M.V.add (A.mul (A.M.d.toFun (S.h.toFun (A.mul ix iy))) iz)
              (A.M.V.add (A.mul (S.h.toFun (A.mul dix iy)) iz) (A.mul (S.h.toFun (A.mul ix diy)) iz)) := by
            rw [A.M.V.add_self, f2_add_zero]
        _ = A.mul (A.M.V.add (A.M.d.toFun (S.h.toFun (A.mul ix iy)))
              (A.M.V.add (S.h.toFun (A.mul dix iy)) (S.h.toFun (A.mul ix diy)))) iz := by
            rw [A.mul_add_left, A.mul_add_left]
        _ = A.mul (A.M.V.add (A.mul ix iy) (S.i.f.toFun (S.p.f.toFun (A.mul ix iy)))) iz := by
            rw [← hhom]
        _ = A.M.V.add (A.mul (A.mul ix iy) iz) (A.mul (S.i.f.toFun (S.p.f.toFun (A.mul ix iy))) iz) :=
            A.mul_add_left _ _ _
    have hRight : A.M.V.add (A.M.d.toFun (A.mul ix (S.h.toFun (A.mul iy iz))))
        (A.M.V.add (A.mul dix (S.h.toFun (A.mul iy iz)))
          (A.M.V.add (A.mul ix (S.h.toFun (A.mul diy iz)))
                     (A.mul ix (S.h.toFun (A.mul iy diz))))) =
        A.M.V.add (A.mul ix (A.mul iy iz)) (A.mul ix (S.i.f.toFun (S.p.f.toFun (A.mul iy iz)))) := by
      rw [A.leibniz]
      have hhom := S.homotopy (A.mul iy iz)
      rw [A.leibniz, S.h.map_add] at hhom
      calc A.M.V.add
            (A.M.V.add (A.mul dix (S.h.toFun (A.mul iy iz))) (A.mul ix (A.M.d.toFun (S.h.toFun (A.mul iy iz)))))
            (A.M.V.add (A.mul dix (S.h.toFun (A.mul iy iz)))
              (A.M.V.add (A.mul ix (S.h.toFun (A.mul diy iz))) (A.mul ix (S.h.toFun (A.mul iy diz)))))
          = A.M.V.add (A.mul ix (A.M.d.toFun (S.h.toFun (A.mul iy iz))))
              (A.M.V.add (A.mul ix (S.h.toFun (A.mul diy iz))) (A.mul ix (S.h.toFun (A.mul iy diz)))) := by
            rw [A.M.V.add_comm (A.mul dix _), A.M.V.add_assoc, f2_add_cancel_left]
        _ = A.mul ix (A.M.V.add (A.M.d.toFun (S.h.toFun (A.mul iy iz)))
              (A.M.V.add (S.h.toFun (A.mul diy iz)) (S.h.toFun (A.mul iy diz)))) := by
            rw [A.mul_add_right, A.mul_add_right]
        _ = A.mul ix (A.M.V.add (A.mul iy iz) (S.i.f.toFun (S.p.f.toFun (A.mul iy iz)))) := by
            rw [← hhom]
        _ = A.M.V.add (A.mul ix (A.mul iy iz)) (A.mul ix (S.i.f.toFun (S.p.f.toFun (A.mul iy iz)))) :=
            A.mul_add_right _ _ _
    rw [A.M.d.map_add]
    calc A.M.V.add (A.M.V.add (A.M.d.toFun (A.mul (S.h.toFun (A.mul ix iy)) iz))
            (A.M.d.toFun (A.mul ix (S.h.toFun (A.mul iy iz)))))
          (A.M.V.add
            (A.M.V.add (A.mul (S.h.toFun (A.mul dix iy)) iz) (A.mul dix (S.h.toFun (A.mul iy iz))))
            (A.M.V.add
              (A.M.V.add (A.mul (S.h.toFun (A.mul ix diy)) iz) (A.mul ix (S.h.toFun (A.mul diy iz))))
              (A.M.V.add (A.mul (S.h.toFun (A.mul ix iy)) diz) (A.mul ix (S.h.toFun (A.mul iy diz))))))
        = A.M.V.add
            (A.M.V.add (A.M.d.toFun (A.mul (S.h.toFun (A.mul ix iy)) iz))
              (A.M.V.add (A.mul (S.h.toFun (A.mul dix iy)) iz)
                (A.M.V.add (A.mul (S.h.toFun (A.mul ix diy)) iz) (A.mul (S.h.toFun (A.mul ix iy)) diz))))
            (A.M.V.add (A.M.d.toFun (A.mul ix (S.h.toFun (A.mul iy iz))))
              (A.M.V.add (A.mul dix (S.h.toFun (A.mul iy iz)))
                (A.M.V.add (A.mul ix (S.h.toFun (A.mul diy iz))) (A.mul ix (S.h.toFun (A.mul iy diz)))))) := by
          rw [f2_add4_rearrange A.M.V (A.mul (S.h.toFun (A.mul ix diy)) iz),
              f2_add4_rearrange A.M.V (A.mul (S.h.toFun (A.mul dix iy)) iz),
              f2_add4_rearrange A.M.V (A.M.d.toFun (A.mul (S.h.toFun (A.mul ix iy)) iz))]
      _ = A.M.V.add
            (A.M.V.add (A.mul (A.mul ix iy) iz) (A.mul (S.i.f.toFun (S.p.f.toFun (A.mul ix iy))) iz))
            (A.M.V.add (A.mul ix (A.mul iy iz)) (A.mul ix (S.i.f.toFun (S.p.f.toFun (A.mul iy iz))))) := by
          rw [hLeft, hRight]
      _ = A.M.V.add
            (A.M.V.add (A.mul (A.mul ix iy) iz) (A.mul ix (A.mul iy iz)))
            (A.M.V.add (A.mul (S.i.f.toFun (S.p.f.toFun (A.mul ix iy))) iz)
                       (A.mul ix (S.i.f.toFun (S.p.f.toFun (A.mul iy iz))))) :=
          f2_add4_rearrange A.M.V _ _ _ _
      _ = A.M.V.add (A.mul (S.i.f.toFun (S.p.f.toFun (A.mul ix iy))) iz)
            (A.mul ix (S.i.f.toFun (S.p.f.toFun (A.mul iy iz)))) := by
          rw [A.mul_assoc, A.M.V.add_self, A.M.V.zero_add]
  refine ⟨hLeib, hM3, fun hd x y z => ?_⟩
  have h := hM3 x y z
  have hzero : transM3 S H.V.zero y z = H.V.zero := by
    dsimp only [transM3]
    rw [S.i.f.map_zero, A.mul_zero_left, S.h.map_zero, A.mul_zero_left, A.mul_zero_left,
        A.M.V.zero_add, S.p.f.map_zero]
  have hzero2 : transM3 S x H.V.zero z = H.V.zero := by
    dsimp only [transM3]
    rw [S.i.f.map_zero, A.mul_zero_right, A.mul_zero_left, S.h.map_zero, A.mul_zero_left,
        A.mul_zero_right, A.M.V.zero_add, S.p.f.map_zero]
  have hzero3 : transM3 S x y H.V.zero = H.V.zero := by
    dsimp only [transM3]
    rw [S.i.f.map_zero, A.mul_zero_right, A.mul_zero_right, S.h.map_zero, A.mul_zero_right,
        A.M.V.zero_add, S.p.f.map_zero]
  rw [hd, hd, hd, hd, hzero, hzero2, hzero3, H.V.zero_add, H.V.zero_add, H.V.zero_add] at h
  exact f2_eq_of_add_eq_zero H.V h.symm

/-! ### Part 2: `E_∞`-level-1 (`∪₁`) Homotopy Transfer & Steenrod Square Invariance -/

private theorem part2 (C : Cup1Alg) (H : DGMod) (S : SDR H C.A.M) :
    (∀ x y,
      H.V.add (H.d.toFun (transCup1 S x y))
        (H.V.add (transCup1 S (H.d.toFun x) y) (transCup1 S x (H.d.toFun y))) =
      H.V.add (transM2 S x y) (transM2 S y x)) ∧
    (∀ x, IsCocycle H x →
      IsCocycle H (transCup1 S x x) ∧
      Cohomologous C.A.M (S.i.f.toFun (transCup1 S x x))
        (C.cup1 (S.i.f.toFun x) (S.i.f.toFun x))) := by
  have hBound : ∀ x y,
      H.V.add (H.d.toFun (transCup1 S x y))
        (H.V.add (transCup1 S (H.d.toFun x) y) (transCup1 S x (H.d.toFun y))) =
      H.V.add (transM2 S x y) (transM2 S y x) := by
    intro x y
    dsimp only [transCup1, transM2]
    rw [S.p.comm]
    simp only [← S.p.f.map_add]
    let ix := S.i.f.toFun x
    let iy := S.i.f.toFun y
    let dix := C.A.M.d.toFun ix
    let diy := C.A.M.d.toFun iy
    have hix : S.i.f.toFun (H.d.toFun x) = dix := (S.i.comm x).symm
    have hiy : S.i.f.toFun (H.d.toFun y) = diy := (S.i.comm y).symm
    change S.p.f.toFun (C.A.M.V.add
      (C.A.M.d.toFun (C.A.M.V.add (C.cup1 ix iy) (S.h.toFun (C.A.M.V.add (C.A.mul ix iy) (C.A.mul iy ix)))))
      (C.A.M.V.add
        (C.A.M.V.add (C.cup1 (S.i.f.toFun (H.d.toFun x)) iy)
          (S.h.toFun (C.A.M.V.add (C.A.mul (S.i.f.toFun (H.d.toFun x)) iy) (C.A.mul iy (S.i.f.toFun (H.d.toFun x))))))
        (C.A.M.V.add (C.cup1 ix (S.i.f.toFun (H.d.toFun y)))
          (S.h.toFun (C.A.M.V.add (C.A.mul ix (S.i.f.toFun (H.d.toFun y))) (C.A.mul (S.i.f.toFun (H.d.toFun y)) ix)))))) =
      S.p.f.toFun (C.A.M.V.add (C.A.mul ix iy) (C.A.mul iy ix))
    rw [hix, hiy]
    let comm := C.A.M.V.add (C.A.mul ix iy) (C.A.mul iy ix)
    have hdcomm : C.A.M.d.toFun comm =
        C.A.M.V.add
          (C.A.M.V.add (C.A.mul dix iy) (C.A.mul iy dix))
          (C.A.M.V.add (C.A.mul ix diy) (C.A.mul diy ix)) := by
      dsimp only [comm]
      rw [C.A.M.d.map_add, C.A.leibniz, C.A.leibniz]
      rw [C.A.M.V.add_comm (C.A.mul diy ix), f2_add4_rearrange C.A.M.V]
    have hhom := S.homotopy comm
    rw [hdcomm] at hhom
    have hInner : C.A.M.V.add
        (C.A.M.d.toFun (C.A.M.V.add (C.cup1 ix iy) (S.h.toFun comm)))
        (C.A.M.V.add
          (C.A.M.V.add (C.cup1 dix iy) (S.h.toFun (C.A.M.V.add (C.A.mul dix iy) (C.A.mul iy dix))))
          (C.A.M.V.add (C.cup1 ix diy) (S.h.toFun (C.A.M.V.add (C.A.mul ix diy) (C.A.mul diy ix))))) =
        S.i.f.toFun (S.p.f.toFun comm) := by
      rw [C.A.M.d.map_add]
      calc C.A.M.V.add (C.A.M.V.add (C.A.M.d.toFun (C.cup1 ix iy)) (C.A.M.d.toFun (S.h.toFun comm)))
            (C.A.M.V.add
              (C.A.M.V.add (C.cup1 dix iy) (S.h.toFun (C.A.M.V.add (C.A.mul dix iy) (C.A.mul iy dix))))
              (C.A.M.V.add (C.cup1 ix diy) (S.h.toFun (C.A.M.V.add (C.A.mul ix diy) (C.A.mul diy ix)))))
          = C.A.M.V.add
              (C.A.M.V.add (C.A.M.d.toFun (C.cup1 ix iy)) (C.A.M.V.add (C.cup1 dix iy) (C.cup1 ix diy)))
              (C.A.M.V.add (C.A.M.d.toFun (S.h.toFun comm))
                (C.A.M.V.add (S.h.toFun (C.A.M.V.add (C.A.mul dix iy) (C.A.mul iy dix)))
                             (S.h.toFun (C.A.M.V.add (C.A.mul ix diy) (C.A.mul diy ix))))) := by
            rw [f2_add4_rearrange C.A.M.V (C.cup1 dix iy),
                f2_add4_rearrange C.A.M.V (C.A.M.d.toFun (C.cup1 ix iy))]
        _ = C.A.M.V.add comm (C.A.M.V.add comm (S.i.f.toFun (S.p.f.toFun comm))) := by
            rw [C.cup1_boundary ix iy, ← S.h.map_add, ← hhom]
        _ = S.i.f.toFun (S.p.f.toFun comm) := f2_add_cancel_left C.A.M.V _ _
    rw [hInner, S.pi_id]
  refine ⟨hBound, fun x hx => ?_⟩
  have htsq : transCup1 S x x = S.p.f.toFun (C.cup1 (S.i.f.toFun x) (S.i.f.toFun x)) := by
    dsimp only [transCup1]
    rw [C.A.M.V.add_self, S.h.map_zero, f2_add_zero]
  constructor
  · have hb := hBound x x
    have hzero1 : transCup1 S H.V.zero x = H.V.zero := by
      dsimp only [transCup1]
      rw [S.i.f.map_zero, C.cup1_zero_left, C.A.mul_zero_left, C.A.mul_zero_right,
          C.A.M.V.zero_add, C.A.M.V.zero_add, S.h.map_zero, S.p.f.map_zero]
    have hzero2 : transCup1 S x H.V.zero = H.V.zero := by
      dsimp only [transCup1]
      rw [S.i.f.map_zero, C.cup1_zero_right, C.A.mul_zero_right, C.A.mul_zero_left,
          C.A.M.V.zero_add, C.A.M.V.zero_add, S.h.map_zero, S.p.f.map_zero]
    rw [hx, hzero1, hzero2, H.V.zero_add, f2_add_zero, H.V.add_self] at hb
    exact hb
  · rw [htsq]
    refine ⟨S.h.toFun (C.cup1 (S.i.f.toFun x) (S.i.f.toFun x)), ?_⟩
    have hcoc : C.A.M.d.toFun (C.cup1 (S.i.f.toFun x) (S.i.f.toFun x)) = C.A.M.V.zero := by
      have hb := C.cup1_boundary (S.i.f.toFun x) (S.i.f.toFun x)
      rw [S.i.comm, hx, S.i.f.map_zero, C.cup1_zero_left, C.cup1_zero_right,
          C.A.M.V.zero_add, f2_add_zero, C.A.M.V.add_self] at hb
      exact hb
    have hhom := S.homotopy (C.cup1 (S.i.f.toFun x) (S.i.f.toFun x))
    rw [hcoc, S.h.map_zero, f2_add_zero, C.A.M.V.add_comm] at hhom
    exact hhom.symm

/-! ### Part 3: Obstruction to Strict Commutative Formality -/

private theorem part3 (C D : Cup1Alg) (hD : IsStrictComm D) (hq : Nonempty (Cup1QuasiIso C D))
    (x : C.A.M.V.Carrier) (hx : IsCocycle C.A.M x) :
    IsCoboundary C.A.M (C.cup1 x x) := by
  rcases hq with ⟨q⟩
  have hcoc : IsCocycle C.A.M (C.cup1 x x) := by
    have hb := C.cup1_boundary x x
    rw [hx, C.cup1_zero_left, C.cup1_zero_right, C.A.M.V.zero_add, f2_add_zero, C.A.M.V.add_self] at hb
    exact hb
  have hsq := q.preserves_sq1 x hx
  dsimp only [Cohomologous] at hsq
  rw [hD, f2_add_zero] at hsq
  exact q.qiso.1 (C.cup1 x x) hcoc hsq

/-! ### Part 4: Concrete Witness over `𝔽₂` -/

private def boolF2Vec : F2Vec where
  Carrier := Bool
  zero := false
  add := xor
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  zero_add a := by cases a <;> rfl
  add_self a := by cases a <;> rfl

private def boolZeroDGMod : DGMod where
  V := boolF2Vec
  d := { toFun := fun _ => false, map_zero := rfl, map_add := fun _ _ => rfl }
  d_sq _ := rfl

private def witnessCup1Alg : Cup1Alg where
  A := {
    M := boolZeroDGMod
    mul := fun _ _ => false
    mul_zero_left := fun _ => rfl
    mul_zero_right := fun _ => rfl
    mul_add_left := fun _ _ _ => rfl
    mul_add_right := fun _ _ _ => rfl
    mul_assoc := fun _ _ _ => rfl
    leibniz := fun _ _ => rfl
  }
  cup1 := fun a b => a && b
  cup1_zero_left _ := rfl
  cup1_zero_right a := by cases a <;> rfl
  cup1_add_left a1 a2 b := by cases a1 <;> cases a2 <;> cases b <;> rfl
  cup1_add_right a b1 b2 := by cases a <;> cases b1 <;> cases b2 <;> rfl
  cup1_boundary a _ := by cases a <;> rfl

private def witnessSDR : SDR boolZeroDGMod witnessCup1Alg.A.M where
  i := { f := { toFun := fun x => x, map_zero := rfl, map_add := fun _ _ => rfl }, comm := fun _ => rfl }
  p := { f := { toFun := fun x => x, map_zero := rfl, map_add := fun _ _ => rfl }, comm := fun _ => rfl }
  h := { toFun := fun _ => false, map_zero := rfl, map_add := fun _ _ => rfl }
  pi_id _ := rfl
  homotopy a := by cases a <;> rfl

private theorem part4 :
    ∃ (C : Cup1Alg) (H : DGMod) (S : SDR H C.A.M) (x : H.V.Carrier),
      (∀ u, H.d.toFun u = H.V.zero) ∧
      IsCocycle H x ∧
      transCup1 S x x ≠ H.V.zero ∧
      ∀ D : Cup1Alg, IsStrictComm D → ¬ Nonempty (Cup1QuasiIso C D) := by
  refine ⟨witnessCup1Alg, boolZeroDGMod, witnessSDR, true, fun _ => rfl, rfl, ?_, ?_⟩
  · intro h; exact Bool.noConfusion h
  · intro D hD hq
    rcases part3 witnessCup1Alg D hD hq true rfl with ⟨y, hy⟩
    exact Bool.noConfusion hy

end OMA_mo_414391

theorem OMA.solution : type_of% @OMA.S_mo_414391.main :=
  ⟨OMA_mo_414391.part1, OMA_mo_414391.part2, OMA_mo_414391.part3, OMA_mo_414391.part4⟩
