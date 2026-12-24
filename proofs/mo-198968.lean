import OMAStatements.S_mo_198968

/-!
# Proof of Exploiting a Finite Presentation of a Lie Algebra (MathOverflow 198968)

Purely constructive proof (`[propext]`, zero `Classical.choice`, zero `Quot.sound`,
zero extra imports beyond `OMAStatements.S_mo_198968`).
-/

namespace OMA.P_mo_198968

open OMA.S_mo_198968

/-! ## Section 1: Algebraic Helpers & Generator Rigidity -/

private theorem lie_neg_eq {R : Type} [CommRing R] (L : LieAlg R) {x y : L.carrier}
    (h : L.add x y = L.zero) : y = L.neg x := by
  calc
    y = L.add L.zero y := (L.zero_add y).symm
    _ = L.add (L.add (L.neg x) x) y := by rw [L.add_comm (L.neg x) x, L.add_neg_cancel]
    _ = L.add (L.neg x) (L.add x y) := L.add_assoc _ _ _
    _ = L.add (L.neg x) L.zero := by rw [h]
    _ = L.neg x := L.add_zero _

private theorem mod_neg_eq {R : Type} [CommRing R] {L : LieAlg R} (M : LieMod L)
    {x y : M.carrier} (h : M.add x y = M.zero) : y = M.neg x := by
  calc
    y = M.add M.zero y := (M.zero_add y).symm
    _ = M.add (M.add (M.neg x) x) y := by rw [M.add_comm (M.neg x) x, M.add_neg_cancel]
    _ = M.add (M.neg x) (M.add x y) := M.add_assoc _ _ _
    _ = M.add (M.neg x) M.zero := by rw [h]
    _ = M.neg x := M.add_zero _

private theorem lie_sub_eq_zero {R : Type} [CommRing R] (L : LieAlg R) {x y : L.carrier}
    (h : L.add x (L.neg y) = L.zero) : x = y := by
  have hny : L.neg y = L.neg x := lie_neg_eq L h
  have h1 : L.add y (L.neg y) = L.zero := L.add_neg_cancel y
  rw [hny] at h1
  have h2 : L.add (L.add x (L.neg x)) y = L.add L.zero y := by rw [L.add_neg_cancel]
  calc
    x = L.add x L.zero := (L.add_zero x).symm
    _ = L.add x (L.add (L.neg x) y) := by rw [L.add_comm (L.neg x) y, h1]
    _ = L.add (L.add x (L.neg x)) y := (L.add_assoc _ _ _).symm
    _ = y := by rw [L.add_neg_cancel, L.zero_add]

private theorem lie_hom_zero {R : Type} [CommRing R] {L1 L2 : LieAlg R}
    {φ : L1.carrier → L2.carrier} (hφ : IsLieHom L1 L2 φ) : φ L1.zero = L2.zero := by
  have h := hφ.1 L1.zero L1.zero
  rw [L1.zero_add] at h
  have hsub : L2.add (φ L1.zero) (L2.neg (φ L1.zero)) =
      L2.add (L2.add (φ L1.zero) (φ L1.zero)) (L2.neg (φ L1.zero)) :=
    congrArg (fun z => L2.add z (L2.neg (φ L1.zero))) h
  rw [L2.add_neg_cancel, L2.add_assoc, L2.add_neg_cancel, L2.add_zero] at hsub
  exact hsub.symm

private theorem lie_hom_neg {R : Type} [CommRing R] {L1 L2 : LieAlg R}
    {φ : L1.carrier → L2.carrier} (hφ : IsLieHom L1 L2 φ) (x : L1.carrier) :
    φ (L1.neg x) = L2.neg (φ x) := by
  apply lie_neg_eq L2
  rw [← hφ.1, L1.add_neg_cancel, lie_hom_zero hφ]

private theorem mod_smul_zero {R : Type} [CommRing R] {L : LieAlg R} (M : LieMod L) (r : R) :
    M.smul r M.zero = M.zero := by
  have h := M.smul_add r M.zero M.zero
  rw [M.zero_add] at h
  have hsub : M.add (M.smul r M.zero) (M.neg (M.smul r M.zero)) =
      M.add (M.add (M.smul r M.zero) (M.smul r M.zero)) (M.neg (M.smul r M.zero)) :=
    congrArg (fun z => M.add z (M.neg (M.smul r M.zero))) h
  rw [M.add_neg_cancel, M.add_assoc, M.add_neg_cancel, M.add_zero] at hsub
  exact hsub.symm

private theorem mod_neg_zero {R : Type} [CommRing R] {L : LieAlg R} (M : LieMod L) :
    M.neg M.zero = M.zero := by
  have h : M.add M.zero M.zero = M.zero := M.zero_add M.zero
  exact (mod_neg_eq M h).symm

private theorem mod_act_zero_L {R : Type} [CommRing R] {L : LieAlg R} (M : LieMod L)
    (m : M.carrier) : M.act L.zero m = M.zero := by
  have h := M.act_add_L L.zero L.zero m
  rw [L.zero_add] at h
  have hsub : M.add (M.act L.zero m) (M.neg (M.act L.zero m)) =
      M.add (M.add (M.act L.zero m) (M.act L.zero m)) (M.neg (M.act L.zero m)) :=
    congrArg (fun z => M.add z (M.neg (M.act L.zero m))) h
  rw [M.add_neg_cancel, M.add_assoc, M.add_neg_cancel, M.add_zero] at hsub
  exact hsub.symm

private theorem mod_act_zero_R {R : Type} [CommRing R] {L : LieAlg R} (M : LieMod L)
    (x : L.carrier) : M.act x M.zero = M.zero := by
  have h := M.act_add_R x M.zero M.zero
  rw [M.zero_add] at h
  have hsub : M.add (M.act x M.zero) (M.neg (M.act x M.zero)) =
      M.add (M.add (M.act x M.zero) (M.act x M.zero)) (M.neg (M.act x M.zero)) :=
    congrArg (fun z => M.add z (M.neg (M.act x M.zero))) h
  rw [M.add_neg_cancel, M.add_assoc, M.add_neg_cancel, M.add_zero] at hsub
  exact hsub.symm

private theorem mod_act_neg_L {R : Type} [CommRing R] {L : LieAlg R} (M : LieMod L)
    (x : L.carrier) (m : M.carrier) : M.act (L.neg x) m = M.neg (M.act x m) := by
  apply mod_neg_eq M
  rw [← M.act_add_L, L.add_neg_cancel, mod_act_zero_L]

private theorem ce1_zero {R : Type} [CommRing R] {L : LieAlg R} {M : LieMod L}
    {d : L.carrier → M.carrier} (hd : IsCE1 M d) : d L.zero = M.zero := by
  have h := hd.1 L.zero L.zero
  rw [L.zero_add] at h
  have hsub : M.add (d L.zero) (M.neg (d L.zero)) =
      M.add (M.add (d L.zero) (d L.zero)) (M.neg (d L.zero)) :=
    congrArg (fun z => M.add z (M.neg (d L.zero))) h
  rw [M.add_neg_cancel, M.add_assoc, M.add_neg_cancel, M.add_zero] at hsub
  exact hsub.symm

private theorem ce1_neg {R : Type} [CommRing R] {L : LieAlg R} {M : LieMod L}
    {d : L.carrier → M.carrier} (hd : IsCE1 M d) (x : L.carrier) :
    d (L.neg x) = M.neg (d x) := by
  apply mod_neg_eq M
  rw [← hd.1, L.add_neg_cancel, ce1_zero hd]

private theorem part1 {R : Type} [CommRing R] (L1 L2 : LieAlg R) (S : L1.carrier → Prop)
    (hgen : LieGen L1 S) (φ ψ : L1.carrier → L2.carrier)
    (hφ : IsLieHom L1 L2 φ) (hψ : IsLieHom L1 L2 ψ)
    (hs : ∀ s, S s → φ s = ψ s) : ∀ x, φ x = ψ x := by
  let A : LieSubalg L1 :=
    { mem := fun x => φ x = ψ x
      zero_mem := (lie_hom_zero hφ).trans (lie_hom_zero hψ).symm
      add_mem := fun hx hy => by rw [hφ.1, hψ.1, hx, hy]
      neg_mem := fun hx => by rw [lie_hom_neg hφ, lie_hom_neg hψ, hx]
      smul_mem := fun r _ hx => by rw [hφ.2.1, hψ.2.1, hx]
      bracket_mem := fun hx hy => by rw [hφ.2.2, hψ.2.2, hx, hy] }
  exact hgen A hs

private theorem part2 {R : Type} [CommRing R] (L : LieAlg R) (M : LieMod L) (S : L.carrier → Prop)
    (hgen : LieGen L S) :
    (∀ m, (∀ s, S s → M.act s m = M.zero) → IsCE0 M m) ∧
    (∀ d1 d2, IsCE1 M d1 → IsCE1 M d2 → (∀ s, S s → d1 s = d2 s) → ∀ x, d1 x = d2 x) := by
  constructor
  · intro m hm
    let A : LieSubalg L :=
      { mem := fun x => M.act x m = M.zero
        zero_mem := mod_act_zero_L M m
        add_mem := fun hx hy => by rw [M.act_add_L, hx, hy, M.zero_add]
        neg_mem := fun hx => by rw [mod_act_neg_L, hx, mod_neg_zero]
        smul_mem := fun r _ hx => by rw [M.act_smul_L, hx, mod_smul_zero]
        bracket_mem := fun hx hy => by
          rw [M.act_bracket, hx, hy, mod_act_zero_R, mod_act_zero_R, mod_neg_zero, M.zero_add] }
    exact hgen A hm
  · intro d1 d2 hd1 hd2 hs
    let A : LieSubalg L :=
      { mem := fun x => d1 x = d2 x
        zero_mem := (ce1_zero hd1).trans (ce1_zero hd2).symm
        add_mem := fun hx hy => by rw [hd1.1, hd2.1, hx, hy]
        neg_mem := fun hx => by rw [ce1_neg hd1, ce1_neg hd2, hx]
        smul_mem := fun r _ hx => by rw [hd1.2.1, hd2.2.1, hx]
        bracket_mem := fun hx hy => by rw [hd1.2.2, hd2.2.2, hx, hy] }
    exact hgen A hs

/-! ## Section 2: Chevalley–Eilenberg Complex & `H¹(so(3), so(3)) = 0` Witness -/

private theorem part3 {R : Type} [CommRing R] (L : LieAlg R) (M : LieMod L)
    (d : L.carrier → M.carrier) (hd : IsCE1Coboundary M d) : IsCE1 M d := by
  rcases hd with ⟨m, hm⟩
  refine ⟨fun x y => ?_, fun r x => ?_, fun x y => ?_⟩
  · rw [hm, hm, hm, M.act_add_L]
  · rw [hm, hm, M.act_smul_L]
  · rw [hm, hm, hm, M.act_bracket]

private structure Vec3 where
  x1 : Int
  x2 : Int
  x3 : Int

private theorem int_jacobi_coord (a1 a2 a3 b1 b2 b3 c1 c2 c3 : Int) :
    ((a2 * (b1 * c2 - b2 * c1) - a3 * (b3 * c1 - b1 * c3)) +
     (b2 * (c1 * a2 - c2 * a1) - b3 * (c3 * a1 - c1 * a3))) +
     (c2 * (a1 * b2 - a2 * b1) - c3 * (a3 * b1 - a1 * b3)) = 0 := by
  have hpos :
      ((a2 * (b1 * c2) + a3 * (b1 * c3)) + (b2 * (c1 * a2) + b3 * (c1 * a3))) +
        (c2 * (a1 * b2) + c3 * (a1 * b3)) =
      ((a2 * (b2 * c1) + a3 * (b3 * c1)) + (b2 * (c2 * a1) + b3 * (c3 * a1))) +
        (c2 * (a2 * b1) + c3 * (a3 * b1)) := by
    ac_rfl
  rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
  simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
  have hre :
      ((a2 * (b1 * c2) + -(a2 * (b2 * c1)) + (-(a3 * (b3 * c1)) + a3 * (b1 * c3))) +
       (b2 * (c1 * a2) + -(b2 * (c2 * a1)) + (-(b3 * (c3 * a1)) + b3 * (c1 * a3)))) +
       (c2 * (a1 * b2) + -(c2 * (a2 * b1)) + (-(c3 * (a3 * b1)) + c3 * (a1 * b3))) =
      (((a2 * (b1 * c2) + a3 * (b1 * c3)) + (b2 * (c1 * a2) + b3 * (c1 * a3))) +
        (c2 * (a1 * b2) + c3 * (a1 * b3))) +
      -(((a2 * (b2 * c1) + a3 * (b3 * c1)) + (b2 * (c2 * a1) + b3 * (c3 * a1))) +
        (c2 * (a2 * b1) + c3 * (a3 * b1))) := by
    simp only [Int.neg_add]
    ac_rfl
  rw [hre, hpos, Int.add_right_neg]

private theorem int_cross_add_L (u1 u2 v1 v2 w1 w2 : Int) :
    (u1 + u2) * w2 - (v1 + v2) * w1 = (u1 * w2 - v1 * w1) + (u2 * w2 - v2 * w1) := by
  rw [Int.add_mul, Int.add_mul, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
    Int.neg_add]
  ac_rfl

private theorem int_cross_add_R (u v w1 w2 z1 z2 : Int) :
    u * (z1 + z2) - v * (w1 + w2) = (u * z1 - v * w1) + (u * z2 - v * w2) := by
  rw [Int.mul_add, Int.mul_add, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
    Int.neg_add]
  ac_rfl

private theorem int_cross_smul_L (r u v w1 w2 : Int) :
    (r * u) * w2 - (r * v) * w1 = r * (u * w2 - v * w1) := by
  rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]

private theorem int_cross_smul_R (r u v w1 w2 : Int) :
    u * (r * w2) - v * (r * w1) = r * (u * w2 - v * w1) := by
  rw [Int.mul_sub, Int.mul_left_comm u r w2, Int.mul_left_comm v r w1]

private def so3 : LieAlg Int where
  carrier := Vec3
  zero := ⟨0, 0, 0⟩
  add := fun a b => ⟨a.x1 + b.x1, a.x2 + b.x2, a.x3 + b.x3⟩
  neg := fun a => ⟨-a.x1, -a.x2, -a.x3⟩
  smul := fun r a => ⟨r * a.x1, r * a.x2, r * a.x3⟩
  bracket := fun a b =>
    ⟨a.x2 * b.x3 - a.x3 * b.x2,
     a.x3 * b.x1 - a.x1 * b.x3,
     a.x1 * b.x2 - a.x2 * b.x1⟩
  add_assoc := fun a b c => by
    rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩; rcases c with ⟨c1, c2, c3⟩
    congr 1 <;> exact Int.add_assoc _ _ _
  add_comm := fun a b => by
    rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
    congr 1 <;> exact Int.add_comm _ _
  zero_add := fun a => by
    rcases a with ⟨a1, a2, a3⟩
    congr 1 <;> exact Int.zero_add _
  add_zero := fun a => by
    rcases a with ⟨a1, a2, a3⟩
    congr 1 <;> exact Int.add_zero _
  add_neg_cancel := fun a => by
    rcases a with ⟨a1, a2, a3⟩
    congr 1 <;> exact Int.add_right_neg _
  smul_add := fun r a b => by
    rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
    congr 1 <;> exact Int.mul_add _ _ _
  add_smul := fun r s a => by
    rcases a with ⟨a1, a2, a3⟩
    congr 1 <;> exact Int.add_mul _ _ _
  mul_smul := fun r s a => by
    rcases a with ⟨a1, a2, a3⟩
    congr 1 <;> exact Int.mul_assoc _ _ _
  one_smul := fun a => by
    rcases a with ⟨a1, a2, a3⟩
    congr 1 <;> exact Int.one_mul _
  bracket_add_L := fun a1 a2 b => by
    rcases a1 with ⟨x1, x2, x3⟩; rcases a2 with ⟨y1, y2, y3⟩; rcases b with ⟨z1, z2, z3⟩
    congr 1
    · exact int_cross_add_L x2 y2 x3 y3 z2 z3
    · exact int_cross_add_L x3 y3 x1 y1 z3 z1
    · exact int_cross_add_L x1 y1 x2 y2 z1 z2
  bracket_add_R := fun a b1 b2 => by
    rcases a with ⟨x1, x2, x3⟩; rcases b1 with ⟨y1, y2, y3⟩; rcases b2 with ⟨z1, z2, z3⟩
    congr 1
    · exact int_cross_add_R x2 x3 y2 z2 y3 z3
    · exact int_cross_add_R x3 x1 y3 z3 y1 z1
    · exact int_cross_add_R x1 x2 y1 z1 y2 z2
  bracket_smul_L := fun r a b => by
    rcases a with ⟨x1, x2, x3⟩; rcases b with ⟨y1, y2, y3⟩
    congr 1
    · exact int_cross_smul_L r x2 x3 y2 y3
    · exact int_cross_smul_L r x3 x1 y3 y1
    · exact int_cross_smul_L r x1 x2 y1 y2
  bracket_smul_R := fun r a b => by
    rcases a with ⟨x1, x2, x3⟩; rcases b with ⟨y1, y2, y3⟩
    congr 1
    · exact int_cross_smul_R r x2 x3 y2 y3
    · exact int_cross_smul_R r x3 x1 y3 y1
    · exact int_cross_smul_R r x1 x2 y1 y2
  bracket_self := fun a => by
    rcases a with ⟨x1, x2, x3⟩
    congr 1
    · rw [Int.mul_comm x3 x2, Int.sub_self]
    · rw [Int.mul_comm x1 x3, Int.sub_self]
    · rw [Int.mul_comm x2 x1, Int.sub_self]
  jacobi := fun a b c => by
    rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩; rcases c with ⟨c1, c2, c3⟩
    congr 1
    · exact int_jacobi_coord a1 a2 a3 b1 b2 b3 c1 c2 c3
    · exact int_jacobi_coord a2 a3 a1 b2 b3 b1 c2 c3 c1
    · exact int_jacobi_coord a3 a1 a2 b3 b1 b2 c3 c1 c2

private def so3Adj : LieMod so3 where
  carrier := Vec3
  zero := so3.zero
  add := so3.add
  neg := so3.neg
  smul := so3.smul
  act := so3.bracket
  add_assoc := so3.add_assoc
  add_comm := so3.add_comm
  zero_add := so3.zero_add
  add_zero := so3.add_zero
  add_neg_cancel := so3.add_neg_cancel
  smul_add := so3.smul_add
  add_smul := so3.add_smul
  mul_smul := so3.mul_smul
  one_smul := so3.one_smul
  act_add_L := so3.bracket_add_L
  act_add_R := so3.bracket_add_R
  act_smul_L := so3.bracket_smul_L
  act_smul_R := so3.bracket_smul_R
  act_bracket := fun x y m => by
    have hanti : ∀ u v : so3.carrier, so3.bracket u v = so3.neg (so3.bracket v u) := fun u v => by
      rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩
      dsimp [so3]
      congr 1
      · rw [Int.neg_sub, Int.mul_comm u3 v2, Int.mul_comm u2 v3]
      · rw [Int.neg_sub, Int.mul_comm u1 v3, Int.mul_comm u3 v1]
      · rw [Int.neg_sub, Int.mul_comm u2 v1, Int.mul_comm u1 v2]
    have hneg_neg : ∀ u : so3.carrier, so3.neg (so3.neg u) = u := fun u => by
      rcases u with ⟨u1, u2, u3⟩; dsimp [so3]; congr 1 <;> exact Int.neg_neg _
    have hbr_neg : ∀ u v : so3.carrier,
        so3.bracket u (so3.neg v) = so3.neg (so3.bracket u v) := by
      intro u v
      have h0 : so3.bracket u so3.zero = so3.zero := by
        have hz := so3.bracket_add_R u so3.zero so3.zero
        rw [so3.zero_add] at hz
        have hsub : so3.add (so3.bracket u so3.zero) (so3.neg (so3.bracket u so3.zero)) =
            so3.add (so3.add (so3.bracket u so3.zero) (so3.bracket u so3.zero))
              (so3.neg (so3.bracket u so3.zero)) :=
          congrArg (fun z => so3.add z (so3.neg (so3.bracket u so3.zero))) hz
        rw [so3.add_neg_cancel, so3.add_assoc, so3.add_neg_cancel, so3.add_zero] at hsub
        exact hsub.symm
      have hsum : so3.add (so3.bracket u v) (so3.bracket u (so3.neg v)) = so3.zero := by
        rw [← so3.bracket_add_R, so3.add_neg_cancel, h0]
      exact lie_neg_eq so3 hsum
    have hj := so3.jacobi x y m
    rw [hanti m (so3.bracket x y), hanti m x, hbr_neg y (so3.bracket x m)] at hj
    have hne := lie_neg_eq so3 hj
    have hne2 := congrArg so3.neg hne
    rw [hneg_neg (so3.bracket (so3.bracket x y) m),
        hneg_neg (so3.add (so3.bracket x (so3.bracket y m))
          (so3.neg (so3.bracket y (so3.bracket x m))))] at hne2
    exact hne2

private theorem part4 :
    ∃ (L : LieAlg Int) (M : LieMod L) (e1 e2 e3 : L.carrier)
      (ι : L.carrier → M.carrier) (κ : M.carrier → L.carrier),
      e1 ≠ L.zero ∧
      L.bracket e1 e2 = e3 ∧ L.bracket e2 e3 = e1 ∧ L.bracket e3 e1 = e2 ∧
      (∀ x, κ (ι x) = x) ∧ (∀ m, ι (κ m) = m) ∧
      (∀ x y, ι (L.bracket x y) = M.act x (ι y)) ∧
      (∀ d : L.carrier → M.carrier, IsCE1 M d → IsCE1Coboundary M d) := by
  let e1 : Vec3 := ⟨1, 0, 0⟩
  let e2 : Vec3 := ⟨0, 1, 0⟩
  let e3 : Vec3 := ⟨0, 0, 1⟩
  refine ⟨so3, so3Adj, e1, e2, e3, id, id, ?_, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, ?_⟩
  · intro h
    have hx := congrArg Vec3.x1 h
    exact absurd hx (by decide)
  · intro d hd
    have h12 := hd.2.2 e1 e2
    have h23 := hd.2.2 e2 e3
    have h31 := hd.2.2 e3 e1
    change d e3 = so3.add (so3.bracket e1 (d e2)) (so3.neg (so3.bracket e2 (d e1))) at h12
    change d e1 = so3.add (so3.bracket e2 (d e3)) (so3.neg (so3.bracket e3 (d e2))) at h23
    change d e2 = so3.add (so3.bracket e3 (d e1)) (so3.neg (so3.bracket e1 (d e3))) at h31
    have c12_1 := congrArg Vec3.x1 h12
    have c12_2 := congrArg Vec3.x2 h12
    have c12_3 := congrArg Vec3.x3 h12
    have c23_1 := congrArg Vec3.x1 h23
    have c23_2 := congrArg Vec3.x2 h23
    have c23_3 := congrArg Vec3.x3 h23
    have c31_1 := congrArg Vec3.x1 h31
    have c31_2 := congrArg Vec3.x2 h31
    have c31_3 := congrArg Vec3.x3 h31
    dsimp [so3, e1, e2, e3] at c12_1 c12_2 c12_3 c23_1 c23_2 c23_3 c31_1 c31_2 c31_3
    simp only [Int.zero_mul, Int.one_mul, Int.sub_zero, Int.zero_sub,
      Int.neg_zero, Int.add_zero, Int.zero_add, Int.neg_neg] at c12_1 c12_2 c12_3 c23_1 c23_2 c23_3 c31_1 c31_2 c31_3
    have ha1_eq : (d e1).x1 = ((d e2).x2 + (d e1).x1) + (d e2).x2 := by
      dsimp [e1, e2]
      calc
        (d { x1 := 1, x2 := 0, x3 := 0 }).x1
          = (d { x1 := 0, x2 := 0, x3 := 1 }).x3 + (d { x1 := 0, x2 := 1, x3 := 0 }).x2 := c23_1
        _ = ((d { x1 := 0, x2 := 1, x3 := 0 }).x2 + (d { x1 := 1, x2 := 0, x3 := 0 }).x1) +
            (d { x1 := 0, x2 := 1, x3 := 0 }).x2 := by rw [c12_3]
    have hb2_0 : (d e2).x2 = 0 := by
      dsimp [e1, e2] at ha1_eq ⊢
      omega
    have hc3_eq : (d e3).x3 = (d e1).x1 := by
      dsimp [e1, e2, e3] at c12_3 hb2_0 ⊢
      rw [c12_3, hb2_0, Int.zero_add]
    have ha1_0 : (d e1).x1 = 0 := by
      have hb2_eq : (d e2).x2 = (d e1).x1 + (d e3).x3 := c31_2
      dsimp [e1, e2, e3] at hb2_0 hc3_eq hb2_eq ⊢
      omega
    have hc3_0 : (d e3).x3 = 0 := hc3_eq.trans ha1_0
    have vec_ext : ∀ p q : Vec3, p.x1 = q.x1 → p.x2 = q.x2 → p.x3 = q.x3 → p = q :=
      fun ⟨_, _, _⟩ ⟨_, _, _⟩ h1 h2 h3 => by subst h1 h2 h3; rfl
    let m : Vec3 := ⟨-(d e2).x3, (d e1).x3, -(d e1).x2⟩
    have hde1 : d e1 = so3Adj.act e1 m := by
      apply vec_ext
      · dsimp [so3Adj, so3, e1, m]
        simp only [Int.zero_mul, Int.sub_self]
        exact ha1_0
      · dsimp [so3Adj, so3, e1, m]
        simp only [Int.zero_mul, Int.one_mul, Int.zero_sub, Int.neg_neg]
      · dsimp [so3Adj, so3, e1, m]
        simp only [Int.zero_mul, Int.one_mul, Int.sub_zero]
    have hde2 : d e2 = so3Adj.act e2 m := by
      apply vec_ext
      · dsimp [so3Adj, so3, e1, e2, m]
        simp only [Int.zero_mul, Int.one_mul, Int.sub_zero]
        exact c31_1
      · dsimp [so3Adj, so3, e2, m]
        simp only [Int.zero_mul, Int.sub_self]
        exact hb2_0
      · dsimp [so3Adj, so3, e2, m]
        simp only [Int.zero_mul, Int.one_mul, Int.zero_sub, Int.neg_neg]
    have hde3 : d e3 = so3Adj.act e3 m := by
      apply vec_ext
      · dsimp [so3Adj, so3, e1, e2, e3, m]
        simp only [Int.zero_mul, Int.one_mul, Int.zero_sub]
        exact c12_1
      · dsimp [so3Adj, so3, e2, e3, m]
        simp only [Int.zero_mul, Int.one_mul, Int.sub_zero]
        exact c12_2
      · dsimp [so3Adj, so3, e3, m]
        simp only [Int.zero_mul, Int.sub_self]
        exact hc3_0
    refine ⟨m, fun x => ?_⟩
    rcases x with ⟨a, b, c⟩
    have hx : (⟨a, b, c⟩ : Vec3) =
        so3.add (so3.add (so3.smul a e1) (so3.smul b e2)) (so3.smul c e3) := by
      congr 1 <;> dsimp [so3, e1, e2, e3] <;> omega
    calc
      d ⟨a, b, c⟩ = d (so3.add (so3.add (so3.smul a e1) (so3.smul b e2)) (so3.smul c e3)) :=
        congrArg d hx
      _ = so3Adj.add (so3Adj.add (so3Adj.smul a (d e1)) (so3Adj.smul b (d e2)))
            (so3Adj.smul c (d e3)) := by
        erw [hd.1, hd.1, hd.2.1, hd.2.1, hd.2.1]
      _ = so3Adj.add (so3Adj.add (so3Adj.smul a (so3Adj.act e1 m))
            (so3Adj.smul b (so3Adj.act e2 m))) (so3Adj.smul c (so3Adj.act e3 m)) := by
        rw [hde1, hde2, hde3]
      _ = so3Adj.act (so3.add (so3.add (so3.smul a e1) (so3.smul b e2))
            (so3.smul c e3)) m := by
        erw [so3Adj.act_add_L, so3Adj.act_add_L,
            so3Adj.act_smul_L, so3Adj.act_smul_L, so3Adj.act_smul_L]
      _ = so3Adj.act ⟨a, b, c⟩ m := congrArg (fun z => so3Adj.act z m) hx.symm

/-! ## Section 3: Dense Subalgebras & Topological Separation -/

private theorem part5 {R : Type} [CommRing R] (L1 L2 : LieAlg R)
    (F1 : SeparatedFilt L1) (F2 : SeparatedFilt L2) (S : L1.carrier → Prop)
    (hdense : IsDense F1 S) (φ ψ : L1.carrier → L2.carrier)
    (hφa : ∀ x y, φ (L1.add x y) = L2.add (φ x) (φ y))
    (hψa : ∀ x y, ψ (L1.add x y) = L2.add (ψ x) (ψ y))
    (hφc : IsCont F1 F2 φ) (hψc : IsCont F1 F2 ψ)
    (hs : ∀ s, S s → φ s = ψ s) : ∀ x, φ x = ψ x := by
  have hneg_add : ∀ (h : L1.carrier → L2.carrier),
      (∀ x y, h (L1.add x y) = L2.add (h x) (h y)) →
      ∀ x, h (L1.neg x) = L2.neg (h x) := by
    intro h ha x
    have h0 : h L1.zero = L2.zero := by
      have hz := ha L1.zero L1.zero
      rw [L1.zero_add] at hz
      have hsub : L2.add (h L1.zero) (L2.neg (h L1.zero)) =
          L2.add (L2.add (h L1.zero) (h L1.zero)) (L2.neg (h L1.zero)) :=
        congrArg (fun z => L2.add z (L2.neg (h L1.zero))) hz
      rw [L2.add_neg_cancel, L2.add_assoc, L2.add_neg_cancel, L2.add_zero] at hsub
      exact hsub.symm
    apply lie_neg_eq L2
    rw [← ha, L1.add_neg_cancel, h0]
  intro x
  apply lie_sub_eq_zero L2
  apply F2.separated
  intro k
  rcases hφc k with ⟨m1, hm1⟩
  rcases hψc k with ⟨m2, hm2⟩
  let m := max m1 m2
  rcases hdense x m with ⟨a, haS, haBall⟩
  have hb1 : F1.inBall m1 (L1.add x (L1.neg a)) := F1.mono (Nat.le_max_left m1 m2) haBall
  have hb2 : F1.inBall m2 (L1.add x (L1.neg a)) := F1.mono (Nat.le_max_right m1 m2) haBall
  have hf1 : F2.inBall k (φ (L1.add x (L1.neg a))) := hm1 _ hb1
  have hf2 : F2.inBall k (ψ (L1.add x (L1.neg a))) := hm2 _ hb2
  have hf2n : F2.inBall k (L2.neg (ψ (L1.add x (L1.neg a)))) := F2.neg_inBall k hf2
  have hsum := F2.add_inBall k hf1 hf2n
  have hrel : L2.add (φ (L1.add x (L1.neg a))) (L2.neg (ψ (L1.add x (L1.neg a)))) =
      L2.add (φ x) (L2.neg (ψ x)) := by
    rw [hφa, hψa, hneg_add φ hφa, hneg_add ψ hψa, hs a haS]
    have hneg_add2 : ∀ u v : L2.carrier,
        L2.neg (L2.add u (L2.neg v)) = L2.add (L2.neg u) v := by
      intro u v
      apply (lie_neg_eq L2 _).symm
      calc
        L2.add (L2.add u (L2.neg v)) (L2.add (L2.neg u) v)
          = L2.add (L2.add u (L2.neg u)) (L2.add (L2.neg v) v) := by
            rw [L2.add_assoc, L2.add_assoc]
            congr 1
            rw [← L2.add_assoc (L2.neg v), L2.add_comm (L2.neg v) (L2.neg u), L2.add_assoc]
        _ = L2.zero := by
            rw [L2.add_neg_cancel, L2.add_comm (L2.neg v) v, L2.add_neg_cancel, L2.zero_add]
    rw [hneg_add2]
    calc
      L2.add (L2.add (φ x) (L2.neg (ψ a))) (L2.add (L2.neg (ψ x)) (ψ a))
        = L2.add (L2.add (φ x) (L2.neg (ψ x))) (L2.add (L2.neg (ψ a)) (ψ a)) := by
          rw [L2.add_assoc, L2.add_assoc]
          congr 1
          rw [← L2.add_assoc (L2.neg (ψ a)), L2.add_comm (L2.neg (ψ a)) (L2.neg (ψ x)), L2.add_assoc]
      _ = L2.add (φ x) (L2.neg (ψ x)) := by
          rw [L2.add_comm (L2.neg (ψ a)) (ψ a), L2.add_neg_cancel, L2.add_zero]
  rw [hrel] at hsum
  exact hsum

private def seqLie : LieAlg Int where
  carrier := Nat → Int
  zero := fun _ => 0
  add := fun f g i => f i + g i
  neg := fun f i => -f i
  smul := fun r f i => r * f i
  bracket := fun _ _ _ => 0
  add_assoc := fun a b c => funext fun i => Int.add_assoc (a i) (b i) (c i)
  add_comm := fun a b => funext fun i => Int.add_comm (a i) (b i)
  zero_add := fun a => funext fun i => Int.zero_add (a i)
  add_zero := fun a => funext fun i => Int.add_zero (a i)
  add_neg_cancel := fun a => funext fun i => Int.add_right_neg (a i)
  smul_add := fun r a b => funext fun i => Int.mul_add r (a i) (b i)
  add_smul := fun r s a => funext fun i => Int.add_mul r s (a i)
  mul_smul := fun r s a => funext fun i => Int.mul_assoc r s (a i)
  one_smul := fun a => funext fun i => Int.one_mul (a i)
  bracket_add_L := fun _ _ _ => funext fun _ => (Int.add_zero 0).symm
  bracket_add_R := fun _ _ _ => funext fun _ => (Int.add_zero 0).symm
  bracket_smul_L := fun r _ _ => funext fun _ => (Int.mul_zero r).symm
  bracket_smul_R := fun r _ _ => funext fun _ => (Int.mul_zero r).symm
  bracket_self := fun _ => rfl
  jacobi := fun _ _ _ => rfl

private def intLie : LieAlg Int where
  carrier := Int
  zero := 0
  add := (· + ·)
  neg := (-·)
  smul := (· * ·)
  bracket := fun _ _ => 0
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_neg_cancel := Int.add_right_neg
  smul_add := Int.mul_add
  add_smul := Int.add_mul
  mul_smul := Int.mul_assoc
  one_smul := Int.one_mul
  bracket_add_L := fun _ _ _ => (Int.add_zero 0).symm
  bracket_add_R := fun _ _ _ => (Int.add_zero 0).symm
  bracket_smul_L := fun r _ _ => (Int.mul_zero r).symm
  bracket_smul_R := fun r _ _ => (Int.mul_zero r).symm
  bracket_self := fun _ => rfl
  jacobi := fun _ _ _ => rfl

private def seqFilt : SeparatedFilt seqLie where
  inBall := fun k f => ∀ i, i < k → f i = 0
  zero_inBall := fun _ _ _ => rfl
  neg_inBall := fun _ _ h i hi => by
    dsimp [seqLie]
    rw [h i hi, Int.neg_zero]
  add_inBall := fun _ _ _ hx hy i hi => by
    dsimp [seqLie]
    rw [hx i hi, hy i hi, Int.add_zero]
  mono := fun {j k _} hjk hk i hi => hk i (Nat.lt_of_lt_of_le hi hjk)
  separated := fun f hf => funext fun i => hf (i + 1) i (Nat.lt_succ_self i)

private def discFilt : SeparatedFilt intLie where
  inBall := fun k y => k = 0 ∨ y = (0 : Int)
  zero_inBall := fun _ => Or.inr rfl
  neg_inBall := fun _ _ h => match h with
    | Or.inl hk => Or.inl hk
    | Or.inr hy => Or.inr (by change -( _ : Int) = 0; rw [hy, Int.neg_zero])
  add_inBall := fun _ _ _ hx hy => match hx with
    | Or.inl hk => Or.inl hk
    | Or.inr hx0 => match hy with
      | Or.inl hk => Or.inl hk
      | Or.inr hy0 => Or.inr (by change (_ : Int) + _ = 0; rw [hx0, hy0, Int.add_zero])
  mono := fun {j k _} hjk hk => match hk with
    | Or.inl hk0 => Or.inl (Nat.eq_zero_of_le_zero (hk0 ▸ hjk))
    | Or.inr hy => Or.inr hy
  separated := fun y hy => match hy 1 with
    | Or.inl h => absurd h (by decide)
    | Or.inr h => h

private def finSuppSubalg : LieSubalg seqLie where
  mem := fun f => ∃ N : Nat, ∀ i, N ≤ i → f i = 0
  zero_mem := ⟨0, fun _ _ => rfl⟩
  add_mem := fun ⟨N1, h1⟩ ⟨N2, h2⟩ => ⟨max N1 N2, fun i hi => by
    dsimp [seqLie]
    rw [h1 i (Nat.le_trans (Nat.le_max_left N1 N2) hi),
        h2 i (Nat.le_trans (Nat.le_max_right N1 N2) hi), Int.add_zero]⟩
  neg_mem := fun ⟨N, h⟩ => ⟨N, fun i hi => by
    dsimp [seqLie]
    rw [h i hi, Int.neg_zero]⟩
  smul_mem := fun r _ ⟨N, h⟩ => ⟨N, fun i hi => by
    dsimp [seqLie]
    rw [h i hi, Int.mul_zero]⟩
  bracket_mem := fun _ _ => ⟨0, fun _ _ => rfl⟩

private theorem part6 :
    ∃ (L1 L2 : LieAlg Int) (F1 : SeparatedFilt L1) (F2 : SeparatedFilt L2)
      (A : LieSubalg L1) (e : Nat → L1.carrier) (u : L2.carrier),
      IsDense F1 A.mem ∧ (∃ x, ¬ A.mem x) ∧ u ≠ L2.zero ∧ (∀ n, A.mem (e n)) ∧
      ¬ ∃ ψ : L1.carrier → L2.carrier, IsCont F1 F2 ψ ∧ ∀ n, ψ (e n) = u := by
  let e : Nat → (Nat → Int) := fun n i => if i = n then 1 else 0
  refine ⟨seqLie, intLie, seqFilt, discFilt, finSuppSubalg, e, (1 : Int), ?_, ?_, ?_, ?_, ?_⟩
  · intro f k
    refine ⟨fun i => if i < k then f i else 0, ⟨k, fun i hi => ?_⟩, ?_⟩
    · simp [Nat.not_lt.mpr hi]
    · dsimp [seqFilt, seqLie]
      intro i hi
      simp [hi]
  · refine ⟨fun _ => 1, fun ⟨N, hN⟩ => ?_⟩
    have h := hN N (Nat.le_refl N)
    cases h
  · intro h
    change (1 : Int) = 0 at h
    cases h
  · intro n
    refine ⟨n + 1, fun i hi => ?_⟩
    have hne : i ≠ n := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hi)
    simp [e, hne]
  · rintro ⟨ψ, hcont, hval⟩
    rcases hcont 1 with ⟨m, hm⟩
    have hbm : seqFilt.inBall m (e m) := by
      dsimp [seqFilt]
      intro i hi
      have hne : i ≠ m := Nat.ne_of_lt hi
      simp [e, hne]
    have hfb := hm (e m) hbm
    rw [hval m] at hfb
    dsimp [discFilt] at hfb
    rcases hfb with h1 | h1 <;> cases h1

end OMA.P_mo_198968

/-- Complete proof of `OMA.S_mo_198968.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_198968.main :=
  ⟨OMA.P_mo_198968.part1,
   OMA.P_mo_198968.part2,
   OMA.P_mo_198968.part3,
   OMA.P_mo_198968.part4,
   OMA.P_mo_198968.part5,
   OMA.P_mo_198968.part6⟩
