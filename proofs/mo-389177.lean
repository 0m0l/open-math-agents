import OMAStatements.S_mo_389177

open OMA.S_mo_389177

namespace OMA.P_mo_389177

/-! ## Section 1: Abelian Group and Homology Helpers (Purely Constructive) -/

private theorem ab_add_zero (G : AbGroup) (a : G.Carrier) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

private theorem ab_add_neg_cancel (G : AbGroup) (a : G.Carrier) : G.add a (G.neg a) = G.zero := by
  rw [G.add_comm, G.neg_add_cancel]

private theorem ab_add_left_cancel (G : AbGroup) {a b c : G.Carrier}
    (h : G.add a b = G.add a c) : b = c := by
  have h1 := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, ← G.add_assoc, G.neg_add_cancel, G.zero_add, G.zero_add] at h1
  exact h1

private theorem ab_neg_zero (G : AbGroup) : G.neg G.zero = G.zero := by
  apply ab_add_left_cancel G (a := G.zero)
  rw [ab_add_neg_cancel, G.zero_add]

private theorem ab_neg_neg (G : AbGroup) (a : G.Carrier) : G.neg (G.neg a) = a := by
  apply ab_add_left_cancel G (a := G.neg a)
  rw [ab_add_neg_cancel, G.neg_add_cancel]

private theorem ab_neg_add (G : AbGroup) (a b : G.Carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  apply ab_add_left_cancel G (a := G.add a b)
  rw [ab_add_neg_cancel]
  symm
  calc G.add (G.add a b) (G.add (G.neg a) (G.neg b))
    _ = G.add a (G.add b (G.add (G.neg a) (G.neg b))) := G.add_assoc _ _ _
    _ = G.add a (G.add (G.neg a) (G.add b (G.neg b))) := by
          rw [← G.add_assoc b, G.add_comm b (G.neg a), G.add_assoc]
    _ = G.add a (G.add (G.neg a) G.zero) := by rw [ab_add_neg_cancel]
    _ = G.add a (G.neg a) := by rw [ab_add_zero]
    _ = G.zero := ab_add_neg_cancel G a

private theorem ab_eq_neg_of_add_eq_zero (G : AbGroup) {a b : G.Carrier}
    (h : G.add a b = G.zero) : a = G.neg b := by
  apply ab_add_left_cancel G (a := b)
  rw [G.add_comm, h, ab_add_neg_cancel]

private theorem ab_sub_eq_zero (G : AbGroup) {a b : G.Carrier}
    (h : G.add a (G.neg b) = G.zero) : a = b := by
  have h1 := ab_eq_neg_of_add_eq_zero G h
  rw [ab_neg_neg] at h1
  exact h1

private theorem ab_add_sub_cancel (G : AbGroup) (a b : G.Carrier) :
    G.add (G.add a b) (G.neg b) = a := by
  rw [G.add_assoc, ab_add_neg_cancel, ab_add_zero]

private theorem ab_sub_add_cancel (G : AbGroup) (a b : G.Carrier) :
    G.add (G.add a (G.neg b)) b = a := by
  rw [G.add_assoc, G.neg_add_cancel, ab_add_zero]

private theorem ab_add_four (G : AbGroup) (a b c d : G.Carrier) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  rw [G.add_assoc, ← G.add_assoc b c d, G.add_comm b c, G.add_assoc c b d, ← G.add_assoc]

private theorem abHom_map_zero {G H : AbGroup} (f : AbHom G H) :
    f.toFun G.zero = H.zero := by
  apply ab_add_left_cancel H (a := f.toFun G.zero)
  rw [← f.map_add, G.zero_add, ab_add_zero]

private theorem abHom_map_neg {G H : AbGroup} (f : AbHom G H) (a : G.Carrier) :
    f.toFun (G.neg a) = H.neg (f.toFun a) := by
  apply ab_add_left_cancel H (a := f.toFun a)
  rw [← f.map_add, ab_add_neg_cancel, abHom_map_zero, ab_add_neg_cancel]

private theorem signAct_zero (G : AbGroup) (m : Nat) : signAct G m G.zero = G.zero := by
  dsimp only [signAct]
  split
  · rfl
  · exact ab_neg_zero G

private theorem signAct_add (G : AbGroup) (m : Nat) (a b : G.Carrier) :
    signAct G m (G.add a b) = G.add (signAct G m a) (signAct G m b) := by
  dsimp only [signAct]
  split
  · rfl
  · exact ab_neg_add G a b

private theorem hom_refl (C : ChainComplex) (n : Nat) (x : Cycles C n) :
    Homologous C n x x :=
  ⟨(C.obj (n + 1)).zero, by rw [abHom_map_zero, ab_add_neg_cancel]⟩

private theorem hom_symm (C : ChainComplex) (n : Nat) {x y : Cycles C n}
    (h : Homologous C n x y) : Homologous C n y x := by
  rcases h with ⟨w, hw⟩
  refine ⟨(C.obj (n + 1)).neg w, ?_⟩
  rw [abHom_map_neg, hw, ab_neg_add, ab_neg_neg, (C.obj n).add_comm]

private theorem hom_trans (C : ChainComplex) (n : Nat) {x y z : Cycles C n}
    (h1 : Homologous C n x y) (h2 : Homologous C n y z) : Homologous C n x z := by
  rcases h1 with ⟨w1, hw1⟩
  rcases h2 with ⟨w2, hw2⟩
  refine ⟨(C.obj (n + 1)).add w1 w2, ?_⟩
  rw [(C.d n).map_add, hw1, hw2, (C.obj n).add_assoc, ← (C.obj n).add_assoc ((C.obj n).neg y.1),
    (C.obj n).neg_add_cancel, (C.obj n).zero_add]

private theorem mkHomology_eq_iff (C : ChainComplex) (n : Nat) (x y : Cycles C n) :
    mkHomology C n x = mkHomology C n y ↔ Homologous C n x y := by
  constructor
  · intro heq
    let P : Homology C n → Prop :=
      Quot.lift (fun z => Homologous C n x z) (fun z1 z2 h12 =>
        propext ⟨fun h => hom_trans C n h h12, fun h => hom_trans C n h (hom_symm C n h12)⟩)
    have hx : P (mkHomology C n x) := hom_refl C n x
    rw [heq] at hx
    exact hx
  · exact Quot.sound

private theorem isBoundary_zero (C : ChainComplex) (n : Nat) :
    IsBoundary C n (C.obj n).zero :=
  ⟨(C.obj (n + 1)).zero, abHom_map_zero (C.d n)⟩

private theorem isBoundary_add (C : ChainComplex) (n : Nat) {x y : (C.obj n).Carrier}
    (hx : IsBoundary C n x) (hy : IsBoundary C n y) :
    IsBoundary C n ((C.obj n).add x y) := by
  rcases hx with ⟨wx, hwx⟩
  rcases hy with ⟨wy, hwy⟩
  exact ⟨(C.obj (n + 1)).add wx wy, by rw [(C.d n).map_add, hwx, hwy]⟩

private theorem isBoundary_neg (C : ChainComplex) (n : Nat) {x : (C.obj n).Carrier}
    (hx : IsBoundary C n x) : IsBoundary C n ((C.obj n).neg x) := by
  rcases hx with ⟨wx, hwx⟩
  exact ⟨(C.obj (n + 1)).neg wx, by rw [abHom_map_neg, hwx]⟩

private theorem isCycle_add (C : ChainComplex) (n : Nat) {x y : (C.obj n).Carrier}
    (hx : IsCycle C n x) (hy : IsCycle C n y) :
    IsCycle C n ((C.obj n).add x y) := by
  cases n with
  | zero => trivial
  | succ k =>
      dsimp only [IsCycle] at hx hy ⊢
      rw [(C.d k).map_add, hx, hy, (C.obj k).zero_add]

private theorem isCycle_neg (C : ChainComplex) (n : Nat) {x : (C.obj n).Carrier}
    (hx : IsCycle C n x) : IsCycle C n ((C.obj n).neg x) := by
  cases n with
  | zero => trivial
  | succ k =>
      dsimp only [IsCycle] at hx ⊢
      rw [abHom_map_neg, hx, ab_neg_zero]

/-! ## Section 2: Zig-Zag Basics and Transpose Symmetry -/

private theorem castObj_zero (D : AugDoubleComplex) {p p' q q' : Nat}
    (hp : p = p') (hq : q = q') :
    castObj D hp hq (D.obj p q).zero = (D.obj p' q').zero := by
  subst hp; subst hq; rfl

private theorem castObj_add (D : AugDoubleComplex) {p p' q q' : Nat}
    (hp : p = p') (hq : q = q') (x y : (D.obj p q).Carrier) :
    castObj D hp hq ((D.obj p q).add x y) =
      (D.obj p' q').add (castObj D hp hq x) (castObj D hp hq y) := by
  subst hp; subst hq; rfl

private theorem castObj_neg (D : AugDoubleComplex) {p p' q q' : Nat}
    (hp : p = p') (hq : q = q') (x : (D.obj p q).Carrier) :
    castObj D hp hq ((D.obj p q).neg x) = (D.obj p' q').neg (castObj D hp hq x) := by
  subst hp; subst hq; rfl

private theorem castObj_signAct (D : AugDoubleComplex) {p p' q q' : Nat}
    (hp : p = p') (hq : q = q') (m : Nat) (x : (D.obj p q).Carrier) :
    castObj D hp hq (signAct (D.obj p q) m x) = signAct (D.obj p' q') m (castObj D hp hq x) := by
  subst hp; subst hq; rfl

private theorem castObj_trans (D : AugDoubleComplex) {p1 p2 p3 q1 q2 q3 : Nat}
    (hp1 : p1 = p2) (hq1 : q1 = q2) (hp2 : p2 = p3) (hq2 : q2 = q3) (x : (D.obj p1 q1).Carrier) :
    castObj D hp2 hq2 (castObj D hp1 hq1 x) = castObj D (hp1.trans hp2) (hq1.trans hq2) x := by
  subst hp1; subst hq1; subst hp2; subst hq2; rfl

private theorem castObj_rfl (D : AugDoubleComplex) {p q : Nat} (x : (D.obj p q).Carrier) :
    castObj D rfl rfl x = x := rfl

private theorem castObj_dh (D : AugDoubleComplex) {p p' q q' : Nat}
    (hp : p = p') (hq : q = q') (x : (D.obj (p + 1) q).Carrier) :
    (D.dh p' q').toFun (castObj D (congrArg (· + 1) hp) hq x) =
      castObj D hp hq ((D.dh p q).toFun x) := by
  subst hp; subst hq; rfl

private theorem castObj_dv (D : AugDoubleComplex) {p p' q q' : Nat}
    (hp : p = p') (hq : q = q') (x : (D.obj p (q + 1)).Carrier) :
    (D.dv p' q').toFun (castObj D hp (congrArg (· + 1) hq) x) =
      castObj D hp hq ((D.dv p q).toFun x) := by
  subst hp; subst hq; rfl

private theorem castObj_entry {D : AugDoubleComplex} {n p p' q q' : Nat}
    (z : ZigZag D n) (hp : p = p') (hq : q = q') (h1 : p + q = n) (h2 : p' + q' = n) :
    castObj D hp hq (z.entry p q h1) = z.entry p' q' h2 := by
  subst hp; subst hq; rfl

private theorem castObj_mul {D1 D2 D12 : AugDoubleComplex} (P : DoubleComplexPairing D1 D2 D12)
    {p1 p1' q1 q1' p2 p2' q2 q2' p q : Nat}
    (hp1 : p1 = p1') (hq1 : q1 = q1') (hp2 : p2 = p2') (hq2 : q2 = q2')
    (hp : p1 + p2 = p) (hq : q1 + q2 = q) (hp' : p1' + p2' = p) (hq' : q1' + q2' = q)
    (x : (D1.obj p1 q1).Carrier) (y : (D2.obj p2 q2).Carrier) :
    castObj D12 hp hq (P.mul p1 q1 p2 q2 x y) =
      castObj D12 hp' hq' (P.mul p1' q1' p2' q2' (castObj D1 hp1 hq1 x) (castObj D2 hp2 hq2 y)) := by
  subst hp1; subst hq1; subst hp2; subst hq2; rfl

private theorem leftEnd_isCycle {D : AugDoubleComplex} {n : Nat} (z : ZigZag D n) :
    IsCycle D.leftEdge n (leftEnd z) := by
  cases n with
  | zero => trivial
  | succ k =>
      dsimp only [IsCycle, leftEnd]
      rw [D.augV_comm]
      have hz := z.zz_eq k 0 rfl (by omega)
      have hneg := ab_eq_neg_of_add_eq_zero (D.obj k 0) hz
      rw [hneg, abHom_map_neg, D.augV_dv, ab_neg_zero]

private theorem rightEnd_isCycle {D : AugDoubleComplex} {n : Nat} (z : ZigZag D n) :
    IsCycle D.rightEdge n (rightEnd z) := by
  cases n with
  | zero => trivial
  | succ k =>
      dsimp only [IsCycle, rightEnd]
      rw [D.augH_comm]
      have hz := z.zz_eq 0 k (by omega) (Nat.zero_add (k + 1))
      rw [(D.obj 0 k).add_comm] at hz
      have hneg := ab_eq_neg_of_add_eq_zero (D.obj 0 k) hz
      rw [hneg, abHom_map_neg, D.augH_dh, ab_neg_zero]

private def zigZagAdd {D : AugDoubleComplex} {n : Nat} (z1 z2 : ZigZag D n) : ZigZag D n where
  entry := fun p q h => (D.obj p q).add (z1.entry p q h) (z2.entry p q h)
  zz_eq := fun p q h1 h2 => by
    rw [(D.dh p q).map_add, (D.dv p q).map_add, ab_add_four, z1.zz_eq, z2.zz_eq, (D.obj p q).zero_add]

private def zigZagNeg {D : AugDoubleComplex} {n : Nat} (z : ZigZag D n) : ZigZag D n where
  entry := fun p q h => (D.obj p q).neg (z.entry p q h)
  zz_eq := fun p q h1 h2 => by
    rw [abHom_map_neg, abHom_map_neg, ← ab_neg_add, z.zz_eq, ab_neg_zero]

private def transposeDC (D : AugDoubleComplex) : AugDoubleComplex where
  obj := fun p q => D.obj q p
  dh := fun p q => D.dv q p
  dv := fun p q => D.dh q p
  dh_dh := fun p q x => D.dv_dv q p x
  dv_dv := fun p q x => D.dh_dh q p x
  dh_dv := fun p q x => by
    rw [(D.obj q p).add_comm]
    exact D.dh_dv q p x
  leftEdge := D.rightEdge
  rightEdge := D.leftEdge
  augV := D.augH
  augH := D.augV
  augV_dv := D.augH_dh
  augV_comm := D.augH_comm
  augH_dh := D.augV_dv
  augH_comm := D.augV_comm

private theorem transposeDC_colsExact {D : AugDoubleComplex} (hR : RowsExact D) :
    ColsExact (transposeDC D) :=
  ⟨hR.1, hR.2.1, fun p q => hR.2.2 q p⟩

private theorem transposeDC_rowsExact {D : AugDoubleComplex} (hC : ColsExact D) :
    RowsExact (transposeDC D) :=
  ⟨hC.1, hC.2.1, fun p q => hC.2.2 q p⟩

private def transposeZZ {D : AugDoubleComplex} {n : Nat} (z : ZigZag D n) :
    ZigZag (transposeDC D) n where
  entry := fun p q h => z.entry q p ((Nat.add_comm q p).trans h)
  zz_eq := fun p q h1 h2 => by
    dsimp only [transposeDC]
    rw [(D.obj q p).add_comm]
    exact z.zz_eq q p ((Nat.add_comm (q + 1) p).trans h2) ((Nat.add_comm q (p + 1)).trans h1)

/-! ## Section 3: Part 1 — Explicit Zig-Zag Balancing of Tor -/

/-- Partial zig-zag defined up to vertical degree `k ≤ n`. -/
private structure PartialZZ (D : AugDoubleComplex) (n k : Nat) where
  entry : ∀ p q, p + q = n → q ≤ k → (D.obj p q).Carrier
  zz_eq : ∀ p q (h1 : (p + 1) + q = n) (h2 : p + (q + 1) = n) (hq : q + 1 ≤ k),
    (D.obj p q).add ((D.dh p q).toFun (entry (p + 1) q h1 (Nat.le_of_succ_le hq)))
      ((D.dv p q).toFun (entry p (q + 1) h2 hq)) = (D.obj p q).zero

private theorem partialZZ_exists (D : AugDoubleComplex) (hC : ColsExact D) (n : Nat)
    (a : Cycles D.leftEdge n) :
    ∀ k, (hk : k ≤ n) → ∃ P : PartialZZ D n k,
      (D.augV n).toFun (P.entry n 0 rfl (Nat.zero_le k)) = a.1 := by
  intro k
  induction k with
  | zero =>
      intro _
      rcases hC.1 n a.1 with ⟨x0, hx0⟩
      refine ⟨{
        entry := fun p q hpq hq => castObj D (by omega) (by omega) x0
        zz_eq := fun _ _ _ _ hq => by omega
      }, ?_⟩
      simpa [castObj] using hx0
  | succ k ih =>
      intro hkn
      rcases ih (Nat.le_of_succ_le hkn) with ⟨P, hP⟩
      let p0 := n - (k + 1)
      have hp0 : (p0 + 1) + k = n := by omega
      have htop_rhs : ∃ y : (D.obj p0 (k + 1)).Carrier,
          (D.dv p0 k).toFun y = (D.obj p0 k).neg ((D.dh p0 k).toFun (P.entry (p0 + 1) k hp0 (Nat.le_refl k))) := by
        cases k with
        | zero =>
            cases n with
            | zero => omega
            | succ n' =>
                apply hC.2.1 n'
                change (D.augV n').toFun
                  ((D.obj n' 0).neg ((D.dh n' 0).toFun (P.entry (n' + 1) 0 rfl (Nat.le_refl 0)))) =
                  (D.leftEdge.obj n').zero
                rw [abHom_map_neg, ← D.augV_comm, hP]
                have hcyc : (D.leftEdge.d n').toFun a.1 = (D.leftEdge.obj n').zero := a.2
                rw [hcyc, ab_neg_zero]
        | succ k' =>
            apply hC.2.2 p0 k'
            rw [abHom_map_neg]
            have hanti := D.dh_dv p0 k' (P.entry (p0 + 1) (k' + 1) hp0 (Nat.le_refl (k' + 1)))
            rw [(D.obj p0 k').add_comm] at hanti
            have hdv_dh := ab_eq_neg_of_add_eq_zero (D.obj p0 k') hanti
            rw [hdv_dh, ab_neg_neg]
            have hzz := P.zz_eq (p0 + 1) k' (by omega) hp0 (Nat.le_refl (k' + 1))
            rw [(D.obj (p0 + 1) k').add_comm] at hzz
            have hdv := ab_eq_neg_of_add_eq_zero (D.obj (p0 + 1) k') hzz
            rw [hdv, abHom_map_neg, D.dh_dh, ab_neg_zero]
      rcases htop_rhs with ⟨y, hy⟩
      refine ⟨{
        entry := fun p q hpq hq =>
          if hle : q ≤ k then P.entry p q hpq hle
          else castObj D (by omega) (by omega) y
        zz_eq := fun p q h1 h2 hq => by
          rcases Decidable.em (q + 1 ≤ k) with hle | hgt
          · have hqle : q ≤ k := Nat.le_of_succ_le hle
            simp only [hqle, hle, ↓reduceDIte]
            exact P.zz_eq p q h1 h2 hle
          · have hqk : q = k := by omega
            have hpp0 : p = p0 := by omega
            have hqle : q ≤ k := by omega
            simp only [hqle, hgt, ↓reduceDIte]
            subst hqk
            subst hpp0
            rw [castObj_rfl, hy, ab_add_neg_cancel]
      }, ?_⟩
      simp only [Nat.zero_le, ↓reduceDIte]
      exact hP

private theorem zigZag_exists_from_left (D : AugDoubleComplex) (hC : ColsExact D) (n : Nat)
    (a : Cycles D.leftEdge n) :
    ∃ z : ZigZag D n, leftEnd z = a.1 := by
  rcases partialZZ_exists D hC n a n (Nat.le_refl n) with ⟨P, hP⟩
  exact ⟨{
    entry := fun p q hpq => P.entry p q hpq (by omega)
    zz_eq := fun p q h1 h2 => P.zz_eq p q h1 h2 (by omega)
  }, hP⟩

private theorem zigZag_zero_left_imp_boundary_right (D : AugDoubleComplex) (hC : ColsExact D)
    (n : Nat) (z : ZigZag D n) (hb : IsBoundary D.leftEdge n (leftEnd z)) :
    IsBoundary D.rightEdge n (rightEnd z) := by
  rcases hb with ⟨w, hw⟩
  have hStep : ∀ k, (hk : k ≤ n) →
      ∃ (y : (D.obj (n - k) (k + 1)).Carrier) (yp : (D.obj (n - k + 1) k).Carrier),
        (D.dv (n - k) k).toFun y =
          (D.obj (n - k) k).add (z.entry (n - k) k (by omega))
            ((D.obj (n - k) k).neg ((D.dh (n - k) k).toFun yp)) := by
    intro k
    induction k with
    | zero =>
        intro _
        rcases hC.1 (n + 1) w with ⟨y0, hy0⟩
        have hker : (D.augV n).toFun
            ((D.obj n 0).add (z.entry n 0 rfl) ((D.obj n 0).neg ((D.dh n 0).toFun y0))) =
            (D.leftEdge.obj n).zero := by
          rw [(D.augV n).map_add, abHom_map_neg, ← D.augV_comm, hy0, hw]
          exact ab_add_neg_cancel (D.leftEdge.obj n) (leftEnd z)
        rcases hC.2.1 n _ hker with ⟨y1, hy1⟩
        exact ⟨y1, y0, hy1⟩
    | succ k ih =>
        intro hkn
        rcases ih (Nat.le_of_succ_le hkn) with ⟨yk, yprev, hyk⟩
        let p := n - (k + 1)
        have hpk : p + 1 = n - k := by omega
        let yk' : (D.obj (p + 1) (k + 1)).Carrier := castObj D hpk.symm rfl yk
        have hdv_rhs : (D.dv p k).toFun
            ((D.obj p (k + 1)).add (z.entry p (k + 1) (by omega))
              ((D.obj p (k + 1)).neg ((D.dh p (k + 1)).toFun yk'))) =
            (D.obj p k).zero := by
          rw [(D.dv p k).map_add, abHom_map_neg]
          have hanti := D.dh_dv p k yk'
          rw [(D.obj p k).add_comm] at hanti
          have hdv_dh := ab_eq_neg_of_add_eq_zero (D.obj p k) hanti
          rw [hdv_dh, ab_neg_neg]
          have hyk' : (D.dv (p + 1) k).toFun yk' =
              (D.obj (p + 1) k).add (z.entry (p + 1) k (by omega))
                ((D.obj (p + 1) k).neg ((D.dh (p + 1) k).toFun
                  (castObj D (by omega) rfl yprev))) := by
            dsimp only [yk']
            rw [castObj_dv D hpk.symm rfl yk, hyk, castObj_add, castObj_neg]
            have h1 : castObj D hpk.symm rfl (z.entry (n - k) k (by omega)) =
                z.entry (p + 1) k (by omega) :=
              castObj_entry z hpk.symm rfl _ _
            have h2 : castObj D hpk.symm rfl ((D.dh (n - k) k).toFun yprev) =
                (D.dh (p + 1) k).toFun (castObj D (by omega) rfl yprev) :=
              (castObj_dh D hpk.symm rfl yprev).symm
            rw [h1, h2]
          rw [hyk', (D.dh p k).map_add, abHom_map_neg, D.dh_dh, ab_neg_zero, ab_add_zero,
            (D.obj p k).add_comm]
          exact z.zz_eq p k (by omega) (by omega)
        rcases hC.2.2 p k _ hdv_rhs with ⟨y_next, hy_next⟩
        exact ⟨y_next, yk', hy_next⟩
  rcases hStep n (Nat.le_refl n) with ⟨yn, yprev, hyn⟩
  have h0 : n - n = 0 := Nat.sub_self n
  let yn0 : (D.obj 0 (n + 1)).Carrier := castObj D h0 rfl yn
  let yp0 : (D.obj 1 n).Carrier := castObj D (congrArg (· + 1) h0) rfl yprev
  refine ⟨(D.augH (n + 1)).toFun yn0, ?_⟩
  rw [D.augH_comm]
  have hdv0 : (D.dv 0 n).toFun yn0 =
      (D.obj 0 n).add (z.entry 0 n (Nat.zero_add n))
        ((D.obj 0 n).neg ((D.dh 0 n).toFun yp0)) := by
    dsimp only [yn0, yp0]
    rw [castObj_dv D h0 rfl yn, hyn, castObj_add, castObj_neg]
    have h1 : castObj D h0 rfl (z.entry (n - n) n (by omega)) = z.entry 0 n (Nat.zero_add n) :=
      castObj_entry z h0 rfl _ _
    have h2 : castObj D h0 rfl ((D.dh (n - n) n).toFun yprev) =
        (D.dh 0 n).toFun (castObj D (congrArg (· + 1) h0) rfl yprev) :=
      (castObj_dh D h0 rfl yprev).symm
    rw [h1, h2]
  rw [hdv0, (D.augH n).map_add, abHom_map_neg, D.augH_dh, ab_neg_zero, ab_add_zero]
  rfl

private theorem zigZag_exists_from_right (D : AugDoubleComplex) (hR : RowsExact D) (n : Nat)
    (b : Cycles D.rightEdge n) :
    ∃ z : ZigZag D n, rightEnd z = b.1 := by
  rcases zigZag_exists_from_left (transposeDC D) (transposeDC_colsExact hR) n b with ⟨zt, hzt⟩
  refine ⟨{
    entry := fun p q h => zt.entry q p ((Nat.add_comm q p).trans h)
    zz_eq := fun p q h1 h2 => by
      have h := zt.zz_eq q p ((Nat.add_comm (q + 1) p).trans h2) ((Nat.add_comm q (p + 1)).trans h1)
      dsimp only [transposeDC] at h
      rw [(D.obj p q).add_comm] at h
      exact h
  }, ?_⟩
  exact hzt

private theorem zigZag_zero_right_imp_boundary_left (D : AugDoubleComplex) (hR : RowsExact D)
    (n : Nat) (z : ZigZag D n) (hb : IsBoundary D.rightEdge n (rightEnd z)) :
    IsBoundary D.leftEdge n (leftEnd z) := by
  have h := zigZag_zero_left_imp_boundary_right (transposeDC D) (transposeDC_colsExact hR)
    n (transposeZZ z) hb
  exact h

private theorem part1_balancing (D : AugDoubleComplex) (hR : RowsExact D) (hC : ColsExact D)
    (n : Nat) :
    (∀ a, ∃ b, ZigZagRel D n a b ∧ ∀ b', ZigZagRel D n a b' → b' = b) ∧
    (∀ b, ∃ a, ZigZagRel D n a b ∧ ∀ a', ZigZagRel D n a' b → a' = a) ∧
    (∀ (x1 x2 : Cycles D.leftEdge n) (y1 y2 : Cycles D.rightEdge n)
      (hx : IsCycle D.leftEdge n ((D.leftEdge.obj n).add x1.1 x2.1))
      (hy : IsCycle D.rightEdge n ((D.rightEdge.obj n).add y1.1 y2.1)),
      ZigZagRel D n (mkHomology D.leftEdge n x1) (mkHomology D.rightEdge n y1) →
      ZigZagRel D n (mkHomology D.leftEdge n x2) (mkHomology D.rightEdge n y2) →
      ZigZagRel D n (mkHomology D.leftEdge n ⟨_, hx⟩) (mkHomology D.rightEdge n ⟨_, hy⟩)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    induction a using Quot.ind with
    | _ x =>
        rcases zigZag_exists_from_left D hC n x with ⟨z, hz⟩
        have ha : IsCycle D.leftEdge n (leftEnd z) := leftEnd_isCycle z
        have hb : IsCycle D.rightEdge n (rightEnd z) := rightEnd_isCycle z
        refine ⟨mkHomology D.rightEdge n ⟨rightEnd z, hb⟩, ⟨z, ha, hb, ?_, rfl⟩, ?_⟩
        · apply congrArg (mkHomology D.leftEdge n); exact Subtype.ext hz
        · intro b' ⟨z', ha', hb', hLeft', hRight'⟩
          have hEqA : mkHomology D.leftEdge n ⟨leftEnd z', ha'⟩ =
              mkHomology D.leftEdge n ⟨leftEnd z, ha⟩ := by
            rw [hLeft']; apply congrArg (mkHomology D.leftEdge n); exact Subtype.ext hz.symm
          have hHomA : Homologous D.leftEdge n ⟨leftEnd z', ha'⟩ ⟨leftEnd z, ha⟩ :=
            (mkHomology_eq_iff D.leftEdge n _ _).mp hEqA
          let zdiff := zigZagAdd z' (zigZagNeg z)
          have hLeftDiff : leftEnd zdiff =
              (D.leftEdge.obj n).add (leftEnd z') ((D.leftEdge.obj n).neg (leftEnd z)) := by
            dsimp only [zdiff, zigZagAdd, zigZagNeg, leftEnd]
            rw [(D.augV n).map_add, abHom_map_neg]
          have hRightDiff : rightEnd zdiff =
              (D.rightEdge.obj n).add (rightEnd z') ((D.rightEdge.obj n).neg (rightEnd z)) := by
            dsimp only [zdiff, zigZagAdd, zigZagNeg, rightEnd]
            rw [(D.augH n).map_add, abHom_map_neg]
          have hBndLeft : IsBoundary D.leftEdge n (leftEnd zdiff) := by
            rw [hLeftDiff]; exact hHomA
          have hBndRight : IsBoundary D.rightEdge n (rightEnd zdiff) :=
            zigZag_zero_left_imp_boundary_right D hC n zdiff hBndLeft
          rw [hRightDiff] at hBndRight
          rw [← hRight']
          exact (mkHomology_eq_iff D.rightEdge n ⟨rightEnd z', hb'⟩ ⟨rightEnd z, hb⟩).mpr hBndRight
  · intro b
    induction b using Quot.ind with
    | _ y =>
        rcases zigZag_exists_from_right D hR n y with ⟨z, hz⟩
        have ha : IsCycle D.leftEdge n (leftEnd z) := leftEnd_isCycle z
        have hb : IsCycle D.rightEdge n (rightEnd z) := rightEnd_isCycle z
        refine ⟨mkHomology D.leftEdge n ⟨leftEnd z, ha⟩, ⟨z, ha, hb, rfl, ?_⟩, ?_⟩
        · apply congrArg (mkHomology D.rightEdge n); exact Subtype.ext hz
        · intro a' ⟨z', ha', hb', hLeft', hRight'⟩
          have hEqB : mkHomology D.rightEdge n ⟨rightEnd z', hb'⟩ =
              mkHomology D.rightEdge n ⟨rightEnd z, hb⟩ := by
            rw [hRight']; apply congrArg (mkHomology D.rightEdge n); exact Subtype.ext hz.symm
          have hHomB : Homologous D.rightEdge n ⟨rightEnd z', hb'⟩ ⟨rightEnd z, hb⟩ :=
            (mkHomology_eq_iff D.rightEdge n _ _).mp hEqB
          let zdiff := zigZagAdd z' (zigZagNeg z)
          have hLeftDiff : leftEnd zdiff =
              (D.leftEdge.obj n).add (leftEnd z') ((D.leftEdge.obj n).neg (leftEnd z)) := by
            dsimp only [zdiff, zigZagAdd, zigZagNeg, leftEnd]
            rw [(D.augV n).map_add, abHom_map_neg]
          have hRightDiff : rightEnd zdiff =
              (D.rightEdge.obj n).add (rightEnd z') ((D.rightEdge.obj n).neg (rightEnd z)) := by
            dsimp only [zdiff, zigZagAdd, zigZagNeg, rightEnd]
            rw [(D.augH n).map_add, abHom_map_neg]
          have hBndRight : IsBoundary D.rightEdge n (rightEnd zdiff) := by
            rw [hRightDiff]; exact hHomB
          have hBndLeft : IsBoundary D.leftEdge n (leftEnd zdiff) :=
            zigZag_zero_right_imp_boundary_left D hR n zdiff hBndRight
          rw [hLeftDiff] at hBndLeft
          rw [← hLeft']
          exact (mkHomology_eq_iff D.leftEdge n ⟨leftEnd z', ha'⟩ ⟨leftEnd z, ha⟩).mpr hBndLeft
  · intro x1 x2 y1 y2 hx hy h1 h2
    rcases h1 with ⟨z1, ha1, hb1, hL1, hR1⟩
    rcases h2 with ⟨z2, ha2, hb2, hL2, hR2⟩
    let z := zigZagAdd z1 z2
    have ha : IsCycle D.leftEdge n (leftEnd z) := leftEnd_isCycle z
    have hb : IsCycle D.rightEdge n (rightEnd z) := rightEnd_isCycle z
    refine ⟨z, ha, hb, ?_, ?_⟩
    · have hHom1 := (mkHomology_eq_iff D.leftEdge n _ _).mp hL1
      have hHom2 := (mkHomology_eq_iff D.leftEdge n _ _).mp hL2
      apply (mkHomology_eq_iff D.leftEdge n _ _).mpr
      have hSum := isBoundary_add D.leftEdge n hHom1 hHom2
      have hEq : (D.leftEdge.obj n).add (leftEnd z) ((D.leftEdge.obj n).neg ((D.leftEdge.obj n).add x1.1 x2.1)) =
          (D.leftEdge.obj n).add
            ((D.leftEdge.obj n).add (leftEnd z1) ((D.leftEdge.obj n).neg x1.1))
            ((D.leftEdge.obj n).add (leftEnd z2) ((D.leftEdge.obj n).neg x2.1)) := by
        dsimp only [z, zigZagAdd, leftEnd]
        rw [(D.augV n).map_add, ab_neg_add, ab_add_four]
      dsimp only [Homologous]
      rw [hEq]
      exact hSum
    · have hHom1 := (mkHomology_eq_iff D.rightEdge n _ _).mp hR1
      have hHom2 := (mkHomology_eq_iff D.rightEdge n _ _).mp hR2
      apply (mkHomology_eq_iff D.rightEdge n _ _).mpr
      have hSum := isBoundary_add D.rightEdge n hHom1 hHom2
      have hEq : (D.rightEdge.obj n).add (rightEnd z) ((D.rightEdge.obj n).neg ((D.rightEdge.obj n).add y1.1 y2.1)) =
          (D.rightEdge.obj n).add
            ((D.rightEdge.obj n).add (rightEnd z1) ((D.rightEdge.obj n).neg y1.1))
            ((D.rightEdge.obj n).add (rightEnd z2) ((D.rightEdge.obj n).neg y2.1)) := by
        dsimp only [z, zigZagAdd, rightEnd]
        rw [(D.augH n).map_add, ab_neg_add, ab_add_four]
      dsimp only [Homologous]
      rw [hEq]
      exact hSum

/-! ## Section 4: Part 2 — Minimal Free Resolution Specialization -/

private theorem minimal_isCycle (C : ChainComplex) (hMin : IsMinimal C) (n : Nat)
    (x : (C.obj n).Carrier) : IsCycle C n x := by
  cases n with
  | zero => trivial
  | succ k => exact hMin k x

private theorem minimal_homologous_iff (C : ChainComplex) (hMin : IsMinimal C) (n : Nat)
    (x y : Cycles C n) : Homologous C n x y ↔ x.1 = y.1 := by
  constructor
  · rintro ⟨w, hw⟩
    rw [hMin n w] at hw
    exact ab_sub_eq_zero (C.obj n) hw.symm
  · intro h
    refine ⟨(C.obj (n + 1)).zero, ?_⟩
    rw [hMin n, h, ab_add_neg_cancel]

private theorem part2_minimal (D : AugDoubleComplex) (hR : RowsExact D) (hC : ColsExact D)
    (hMin : IsMinimal D.leftEdge) (n : Nat) :
    (∀ x : (D.leftEdge.obj n).Carrier,
      ∃ b : Homology D.rightEdge n,
        (∃ (z : ZigZag D n) (hb : IsCycle D.rightEdge n (rightEnd z)),
          leftEnd z = x ∧ mkHomology D.rightEdge n ⟨rightEnd z, hb⟩ = b) ∧
        (∀ b' (z' : ZigZag D n) (hb' : IsCycle D.rightEdge n (rightEnd z')),
          leftEnd z' = x → mkHomology D.rightEdge n ⟨rightEnd z', hb'⟩ = b' → b' = b)) ∧
    (∀ b : Homology D.rightEdge n,
      ∃ x : (D.leftEdge.obj n).Carrier,
        (∃ (z : ZigZag D n) (hb : IsCycle D.rightEdge n (rightEnd z)),
          leftEnd z = x ∧ mkHomology D.rightEdge n ⟨rightEnd z, hb⟩ = b) ∧
        (∀ x' (z' : ZigZag D n) (hb' : IsCycle D.rightEdge n (rightEnd z')),
          leftEnd z' = x' → mkHomology D.rightEdge n ⟨rightEnd z', hb'⟩ = b → x' = x)) := by
  have hBal := part1_balancing D hR hC n
  constructor
  · intro x
    let xc : Cycles D.leftEdge n := ⟨x, minimal_isCycle D.leftEdge hMin n x⟩
    rcases zigZag_exists_from_left D hC n xc with ⟨z, hz⟩
    have hb : IsCycle D.rightEdge n (rightEnd z) := rightEnd_isCycle z
    let b := mkHomology D.rightEdge n ⟨rightEnd z, hb⟩
    refine ⟨b, ⟨z, hb, hz, rfl⟩, ?_⟩
    intro b' z' hb' hL' hR'
    rcases hBal.1 (mkHomology D.leftEdge n xc) with ⟨b0, _, hUniq⟩
    have hRel : ZigZagRel D n (mkHomology D.leftEdge n xc) b :=
      ⟨z, leftEnd_isCycle z, hb, by apply congrArg (mkHomology D.leftEdge n); exact Subtype.ext hz, rfl⟩
    have hRel' : ZigZagRel D n (mkHomology D.leftEdge n xc) b' :=
      ⟨z', leftEnd_isCycle z', hb', by apply congrArg (mkHomology D.leftEdge n); exact Subtype.ext hL', hR'⟩
    exact (hUniq b' hRel').trans (hUniq b hRel).symm
  · intro b
    rcases hBal.2.1 b with ⟨a, ⟨z, ha, hb, hLa, hRb⟩, hUniq⟩
    refine ⟨leftEnd z, ⟨z, hb, rfl, hRb⟩, ?_⟩
    intro x' z' hb' hL' hR'
    have ha' : IsCycle D.leftEdge n (leftEnd z') := leftEnd_isCycle z'
    have hRel' : ZigZagRel D n (mkHomology D.leftEdge n ⟨leftEnd z', ha'⟩) b :=
      ⟨z', ha', hb', rfl, hR'⟩
    have hEq := hUniq (mkHomology D.leftEdge n ⟨leftEnd z', ha'⟩) hRel'
    rw [← hLa] at hEq
    have hHom := (mkHomology_eq_iff D.leftEdge n _ _).mp hEq
    have hVal := (minimal_homologous_iff D.leftEdge hMin n _ _).mp hHom
    rw [← hL']
    exact hVal

/-! ## Section 5: Part 3 — Explicit Künneth Product of Zig-Zags -/

private def finSum (G : AbGroup) : ∀ k, (Fin k → G.Carrier) → G.Carrier
  | 0, _ => G.zero
  | k + 1, f => G.add (finSum G k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (f ⟨k, Nat.lt_succ_self k⟩)

private theorem finSum_zero (G : AbGroup) : ∀ k (f : Fin k → G.Carrier),
    (∀ i, f i = G.zero) → finSum G k f = G.zero
  | 0, _, _ => rfl
  | k + 1, f, hf => by
      dsimp only [finSum]
      rw [finSum_zero G k _ (fun i => hf _), hf _, G.zero_add]

private theorem finSum_congr (G : AbGroup) : ∀ k (f g : Fin k → G.Carrier),
    (∀ i, f i = g i) → finSum G k f = finSum G k g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
      dsimp only [finSum]
      rw [finSum_congr G k _ _ (fun i => h _), h _]

private theorem finSum_add (G : AbGroup) : ∀ k (f g : Fin k → G.Carrier),
    finSum G k (fun i => G.add (f i) (g i)) = G.add (finSum G k f) (finSum G k g)
  | 0, _, _ => (G.zero_add G.zero).symm
  | k + 1, f, g => by
      dsimp only [finSum]
      rw [finSum_add G k, ab_add_four]

private theorem abHom_map_finSum {G H : AbGroup} (φ : AbHom G H) :
    ∀ k (f : Fin k → G.Carrier),
      φ.toFun (finSum G k f) = finSum H k (fun i => φ.toFun (f i))
  | 0, _ => abHom_map_zero φ
  | k + 1, f => by
      dsimp only [finSum]
      rw [φ.map_add, abHom_map_finSum φ k]

private theorem finSum_succ_first (G : AbGroup) : ∀ k (f : Fin (k + 1) → G.Carrier),
    finSum G (k + 1) f =
      G.add (f ⟨0, Nat.zero_lt_succ k⟩) (finSum G k (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
  | 0, f => by dsimp only [finSum]; rw [G.zero_add, ab_add_zero]
  | k + 1, f => by
      change G.add (finSum G (k + 1) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) = _
      rw [finSum_succ_first G k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), G.add_assoc]
      rfl

private theorem finSum_unique (G : AbGroup) : ∀ k (f : Fin k → G.Carrier) (j : Fin k),
    (∀ i, i ≠ j → f i = G.zero) → finSum G k f = f j
  | 0, _, j, _ => j.elim0
  | k + 1, f, j, hj => by
      dsimp only [finSum]
      rcases Decidable.em (j.val < k) with hlt | hge
      · have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ j := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        rw [hj _ hne, ab_add_zero]
        exact finSum_unique G k _ ⟨j.val, hlt⟩ (fun i hi => hj _ (fun heq => hi (Fin.ext (by simpa using congrArg Fin.val heq))))
      · have hjk : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := j.isLt; dsimp only; omega)
        subst hjk
        rw [finSum_zero G k _ (fun i => hj _ (fun heq => by have := congrArg Fin.val heq; have := i.isLt; dsimp only at *; omega)),
          G.zero_add]

private theorem mul_zero_left {D1 D2 D12 : AugDoubleComplex} (P : DoubleComplexPairing D1 D2 D12)
    (p1 q1 p2 q2 : Nat) (y : (D2.obj p2 q2).Carrier) :
    P.mul p1 q1 p2 q2 (D1.obj p1 q1).zero y = (D12.obj (p1 + p2) (q1 + q2)).zero := by
  apply ab_add_left_cancel (D12.obj (p1 + p2) (q1 + q2)) (a := P.mul p1 q1 p2 q2 (D1.obj p1 q1).zero y)
  rw [← P.mul_add_left, (D1.obj p1 q1).zero_add, ab_add_zero]

private theorem mul_zero_right {D1 D2 D12 : AugDoubleComplex} (P : DoubleComplexPairing D1 D2 D12)
    (p1 q1 p2 q2 : Nat) (x : (D1.obj p1 q1).Carrier) :
    P.mul p1 q1 p2 q2 x (D2.obj p2 q2).zero = (D12.obj (p1 + p2) (q1 + q2)).zero := by
  apply ab_add_left_cancel (D12.obj (p1 + p2) (q1 + q2)) (a := P.mul p1 q1 p2 q2 x (D2.obj p2 q2).zero)
  rw [← P.mul_add_right, (D2.obj p2 q2).zero_add, ab_add_zero]

private theorem part3_product {D1 D2 D12 : AugDoubleComplex} (P : DoubleComplexPairing D1 D2 D12)
    (m n : Nat) (z1 : ZigZag D1 m) (z2 : ZigZag D2 n) :
    ∃ z12 : ZigZag D12 (m + n),
      leftEnd z12 = P.mulA m n (leftEnd z1) (leftEnd z2) ∧
      rightEnd z12 = P.mulB m n (rightEnd z1) (rightEnd z2) := by
  let term (p q : Nat) (hpq : p + q = m + n) (r : Nat) : (D12.obj p q).Carrier :=
    if h : r ≤ m ∧ q - r ≤ n ∧ r ≤ q then
      castObj D12 (by omega) (by omega)
        (P.mul (m - r) r (n - (q - r)) (q - r)
          (z1.entry (m - r) r (by omega)) (z2.entry (n - (q - r)) (q - r) (by omega)))
    else (D12.obj p q).zero
  let entry (p q : Nat) (hpq : p + q = m + n) : (D12.obj p q).Carrier :=
    finSum (D12.obj p q) (q + 1) (fun i => term p q hpq i.val)
  -- For `dh (term (p+1) q h1 r)` split into A(r) + B(r)
  -- For `dv (term p (q+1) h2 r')` split into C(r') + E(r')
  let A (p q : Nat) (hpq : (p + 1) + q = m + n) (r : Nat) : (D12.obj p q).Carrier :=
    if h : r < m ∧ q - r ≤ n ∧ r ≤ q then
      castObj D12 (by omega) (by omega)
        (P.mul (m - r - 1) r (n - (q - r)) (q - r)
          ((D1.dh (m - r - 1) r).toFun (z1.entry (m - r - 1 + 1) r (by omega)))
          (z2.entry (n - (q - r)) (q - r) (by omega)))
    else (D12.obj p q).zero
  let B (p q : Nat) (hpq : (p + 1) + q = m + n) (r : Nat) : (D12.obj p q).Carrier :=
    if h : r ≤ m ∧ q - r < n ∧ r ≤ q then
      signAct (D12.obj p q) m
        (castObj D12 (by omega) (by omega)
          (P.mul (m - r) r (n - (q - r) - 1) (q - r)
            (z1.entry (m - r) r (by omega))
            ((D2.dh (n - (q - r) - 1) (q - r)).toFun (z2.entry (n - (q - r) - 1 + 1) (q - r) (by omega)))))
    else (D12.obj p q).zero
  let C (p q : Nat) (hpq : p + (q + 1) = m + n) (r' : Nat) : (D12.obj p q).Carrier :=
    if h : 1 ≤ r' ∧ r' ≤ m ∧ q + 1 - r' ≤ n ∧ r' ≤ q + 1 then
      castObj D12 (by omega) (by omega)
        (P.mul (m - r') (r' - 1) (n - (q + 1 - r')) (q + 1 - r')
          ((D1.dv (m - r') (r' - 1)).toFun (z1.entry (m - r') (r' - 1 + 1) (by omega)))
          (z2.entry (n - (q + 1 - r')) (q + 1 - r') (by omega)))
    else (D12.obj p q).zero
  let E (p q : Nat) (hpq : p + (q + 1) = m + n) (r' : Nat) : (D12.obj p q).Carrier :=
    if h : r' ≤ m ∧ q + 1 - r' ≤ n ∧ r' ≤ q then
      signAct (D12.obj p q) m
        (castObj D12 (by omega) (by omega)
          (P.mul (m - r') r' (n - (q + 1 - r')) (q - r')
            (z1.entry (m - r') r' (by omega))
            ((D2.dv (n - (q + 1 - r')) (q - r')).toFun (z2.entry (n - (q + 1 - r')) (q - r' + 1) (by omega)))))
    else (D12.obj p q).zero
  have hdh_term : ∀ p q (h1 : (p + 1) + q = m + n) (r : Nat),
      (D12.dh p q).toFun (term (p + 1) q h1 r) = (D12.obj p q).add (A p q h1 r) (B p q h1 r) := by
    intro p q h1 r
    dsimp only [term, A, B]
    rcases Decidable.em (r ≤ m ∧ q - r ≤ n ∧ r ≤ q) with ⟨hrm, hqrn, hrq⟩ | hno
    · simp only [hrm, hqrn, hrq, and_self, ↓reduceDIte]
      rcases Decidable.em (r < m) with hrlt | hreq
      · rcases Decidable.em (q - r < n) with hqrlt | hqreq
        · simp only [hrlt, hqrlt, and_self, ↓reduceDIte]
          let p1 := m - r - 1
          let p2 := n - (q - r) - 1
          have hp1 : m - r = p1 + 1 := by omega
          have hp2 : n - (q - r) = p2 + 1 := by omega
          have hp_eq : p1 + p2 + 1 = p := by omega
          have hq_eq : r + (q - r) = q := by omega
          have hleib := P.leibniz_dh_pos p1 r p2 (q - r)
            (z1.entry (p1 + 1) r (by omega)) (z2.entry (p2 + 1) (q - r) (by omega))
          have hcast_eq := congrArg (castObj D12 hp_eq hq_eq) hleib
          rw [← castObj_dh D12 hp_eq hq_eq, castObj_trans, castObj_add, castObj_signAct, castObj_trans] at hcast_eq
          have hm_deg : p1 + 1 + r = m := by omega
          rw [show signAct (D12.obj p q) (p1 + 1 + r) = signAct (D12.obj p q) m from congrArg (signAct (D12.obj p q)) hm_deg] at hcast_eq
          have hL : castObj D12 (by omega : m - r + (n - (q - r)) = p + 1) (by omega : r + (q - r) = q)
              (P.mul (m - r) r (n - (q - r)) (q - r)
                (z1.entry (m - r) r (by omega)) (z2.entry (n - (q - r)) (q - r) (by omega))) =
              castObj D12 (by omega : p1 + 1 + (p2 + 1) = p + 1) hq_eq
                (P.mul (p1 + 1) r (p2 + 1) (q - r)
                  (z1.entry (p1 + 1) r (by omega)) (z2.entry (p2 + 1) (q - r) (by omega))) := by
            rw [castObj_mul P hp1 rfl hp2 rfl (by omega : m - r + (n - (q - r)) = p + 1) (by omega : r + (q - r) = q)
              (by omega : p1 + 1 + (p2 + 1) = p + 1) hq_eq,
              castObj_entry z1 hp1 rfl, castObj_entry z2 hp2 rfl]
          have hR1 : castObj D12 hp_eq hq_eq
              (P.mul p1 r (p2 + 1) (q - r)
                ((D1.dh p1 r).toFun (z1.entry (p1 + 1) r (by omega)))
                (z2.entry (p2 + 1) (q - r) (by omega))) =
              castObj D12 (by omega) (by omega)
                (P.mul (m - r - 1) r (n - (q - r)) (q - r)
                  ((D1.dh (m - r - 1) r).toFun (z1.entry (m - r - 1 + 1) r (by omega)))
                  (z2.entry (n - (q - r)) (q - r) (by omega))) := by
            rw [castObj_mul P rfl rfl hp2.symm rfl hp_eq hq_eq (by omega : p1 + (n - (q - r)) = p) (by omega : r + (q - r) = q),
              castObj_rfl, castObj_entry z2 hp2.symm rfl]
          have hR2 : castObj D12 (by omega : p1 + 1 + p2 = p) hq_eq
              (P.mul (p1 + 1) r p2 (q - r)
                (z1.entry (p1 + 1) r (by omega))
                ((D2.dh p2 (q - r)).toFun (z2.entry (p2 + 1) (q - r) (by omega)))) =
              castObj D12 (by omega : m - r + (n - (q - r) - 1) = p) (by omega : r + (q - r) = q)
                (P.mul (m - r) r (n - (q - r) - 1) (q - r)
                  (z1.entry (m - r) r (by omega))
                  ((D2.dh (n - (q - r) - 1) (q - r)).toFun (z2.entry (n - (q - r) - 1 + 1) (q - r) (by omega)))) := by
            rw [castObj_mul P hp1.symm rfl rfl rfl (by omega : p1 + 1 + p2 = p) hq_eq (by omega : m - r + p2 = p) (by omega : r + (q - r) = q),
              castObj_entry z1 hp1.symm rfl, castObj_rfl]
          rw [hL, hcast_eq, hR1, hR2]
        · have hqr_n : q - r = n := by omega
          simp only [hrlt, hqreq, and_self, and_false, false_and, ↓reduceDIte, ab_add_zero]
          let p1 := m - r - 1
          have hp1 : m - r = p1 + 1 := by omega
          have hp2 : n - (q - r) = 0 := by omega
          have hp_eq : p1 = p := by omega
          have hq_eq : r + (q - r) = q := by omega
          have hleib := P.leibniz_dh_zero_right p1 r (q - r)
            (z1.entry (p1 + 1) r (by omega)) (z2.entry 0 (q - r) (by omega))
          have hcast_eq := congrArg (castObj D12 hp_eq hq_eq) hleib
          rw [← castObj_dh D12 hp_eq hq_eq] at hcast_eq
          have hL : castObj D12 (by omega) (by omega)
              (P.mul (m - r) r (n - (q - r)) (q - r)
                (z1.entry (m - r) r (by omega)) (z2.entry (n - (q - r)) (q - r) (by omega))) =
              castObj D12 (congrArg (· + 1) hp_eq) hq_eq
                (P.mul (p1 + 1) r 0 (q - r)
                  (z1.entry (p1 + 1) r (by omega)) (z2.entry 0 (q - r) (by omega))) := by
            rw [castObj_mul P hp1 rfl hp2 rfl (by omega : m - r + (n - (q - r)) = p + 1) (by omega : r + (q - r) = q)
              (congrArg (· + 1) hp_eq) hq_eq,
              castObj_entry z1 hp1 rfl, castObj_entry z2 hp2 rfl]
          have hR1 : castObj D12 hp_eq hq_eq
              (P.mul p1 r 0 (q - r)
                ((D1.dh p1 r).toFun (z1.entry (p1 + 1) r (by omega)))
                (z2.entry 0 (q - r) (by omega))) =
              castObj D12 (by omega) (by omega)
                (P.mul (m - r - 1) r (n - (q - r)) (q - r)
                  ((D1.dh (m - r - 1) r).toFun (z1.entry (m - r - 1 + 1) r (by omega)))
                  (z2.entry (n - (q - r)) (q - r) (by omega))) := by
            rw [castObj_mul P (rfl : p1 = m - r - 1) rfl hp2.symm rfl hp_eq hq_eq
              (by omega : m - r - 1 + (n - (q - r)) = p) (by omega : r + (q - r) = q),
              castObj_rfl, castObj_entry z2 hp2.symm rfl]
          rw [hL, hcast_eq, hR1]
      · have hrm_eq : r = m := by omega
        have hqrlt : q - r < n := by omega
        simp only [hreq, hqrlt, and_self, false_and, ↓reduceDIte, (D12.obj p q).zero_add]
        let p2 := n - (q - r) - 1
        have hp1 : m - r = 0 := by omega
        have hp2 : n - (q - r) = p2 + 1 := by omega
        have hp_eq : p2 = p := by omega
        have hq_eq : r + (q - r) = q := by omega
        have hleib := P.leibniz_dh_zero_left r p2 (q - r)
          (z1.entry 0 r (by omega)) (z2.entry (p2 + 1) (q - r) (by omega))
        have hcast_eq := congrArg (castObj D12 hp_eq hq_eq) hleib
        rw [← castObj_dh D12 hp_eq hq_eq, castObj_trans, castObj_signAct, castObj_trans] at hcast_eq
        have hL : castObj D12 (by omega : m - r + (n - (q - r)) = p + 1) (by omega : r + (q - r) = q)
            (P.mul (m - r) r (n - (q - r)) (q - r)
              (z1.entry (m - r) r (by omega)) (z2.entry (n - (q - r)) (q - r) (by omega))) =
            castObj D12 (by omega : 0 + (p2 + 1) = p + 1) hq_eq
              (P.mul 0 r (p2 + 1) (q - r)
                (z1.entry 0 r (by omega)) (z2.entry (p2 + 1) (q - r) (by omega))) := by
          rw [castObj_mul P hp1 rfl hp2 rfl (by omega : m - r + (n - (q - r)) = p + 1) (by omega : r + (q - r) = q)
            (by omega : 0 + (p2 + 1) = p + 1) hq_eq,
            castObj_entry z1 hp1 rfl, castObj_entry z2 hp2 rfl]
        have hR2 : castObj D12 (by omega : 0 + p2 = p) hq_eq
            (P.mul 0 r p2 (q - r)
              (z1.entry 0 r (by omega))
              ((D2.dh p2 (q - r)).toFun (z2.entry (p2 + 1) (q - r) (by omega)))) =
            castObj D12 (by omega : m - r + (n - (q - r) - 1) = p) (by omega : r + (q - r) = q)
              (P.mul (m - r) r (n - (q - r) - 1) (q - r)
                (z1.entry (m - r) r (by omega))
                ((D2.dh (n - (q - r) - 1) (q - r)).toFun (z2.entry (n - (q - r) - 1 + 1) (q - r) (by omega)))) := by
          rw [castObj_mul P hp1.symm rfl rfl rfl (by omega : 0 + p2 = p) hq_eq
            (by omega : m - r + p2 = p) (by omega : r + (q - r) = q),
            castObj_entry z1 hp1.symm rfl, castObj_rfl]
        rw [show signAct (D12.obj p q) r = signAct (D12.obj p q) m from congrArg (signAct (D12.obj p q)) hrm_eq] at hcast_eq
        rw [hL, hcast_eq, hR2]
    · have hno1 : ¬ (r < m ∧ q - r ≤ n ∧ r ≤ q) := fun h => hno ⟨Nat.le_of_lt h.1, h.2.1, h.2.2⟩
      have hno2 : ¬ (r ≤ m ∧ q - r < n ∧ r ≤ q) := fun h => hno ⟨h.1, Nat.le_of_lt h.2.1, h.2.2⟩
      simp only [hno, hno1, hno2, ↓reduceDIte, abHom_map_zero, (D12.obj p q).zero_add]
  have hdv_term : ∀ p q (h2 : p + (q + 1) = m + n) (r' : Nat),
      (D12.dv p q).toFun (term p (q + 1) h2 r') = (D12.obj p q).add (C p q h2 r') (E p q h2 r') := by
    intro p q h2 r'
    dsimp only [term, C, E]
    rcases Decidable.em (r' ≤ m ∧ q + 1 - r' ≤ n ∧ r' ≤ q + 1) with ⟨hrm, hqrn, hrq⟩ | hno
    · simp only [hrm, hqrn, hrq, and_self, ↓reduceDIte]
      rcases Decidable.em (1 ≤ r') with hrpos | hr0
      · rcases Decidable.em (r' ≤ q) with hrleq | hreq
        · simp only [hrpos, hrleq, and_self, ↓reduceDIte]
          let q1 := r' - 1
          let q2 := q - r'
          have hq1 : r' = q1 + 1 := by omega
          have hq2 : q + 1 - r' = q2 + 1 := by omega
          have hp_eq : (m - r') + (n - (q + 1 - r')) = p := by omega
          have hq_eq : q1 + q2 + 1 = q := by omega
          have hleib := P.leibniz_dv_pos (m - r') q1 (n - (q + 1 - r')) q2
            (z1.entry (m - r') (q1 + 1) (by omega)) (z2.entry (n - (q + 1 - r')) (q2 + 1) (by omega))
          have hcast_eq := congrArg (castObj D12 hp_eq hq_eq) hleib
          rw [← castObj_dv D12 hp_eq hq_eq, castObj_trans, castObj_add, castObj_signAct, castObj_trans] at hcast_eq
          have hm_deg : (m - r') + q1 + 1 = m := by omega
          rw [show signAct (D12.obj p q) ((m - r') + q1 + 1) = signAct (D12.obj p q) m from congrArg (signAct (D12.obj p q)) hm_deg] at hcast_eq
          have hL : castObj D12 (by omega : m - r' + (n - (q + 1 - r')) = p) (by omega : r' + (q + 1 - r') = q + 1)
              (P.mul (m - r') r' (n - (q + 1 - r')) (q + 1 - r')
                (z1.entry (m - r') r' (by omega)) (z2.entry (n - (q + 1 - r')) (q + 1 - r') (by omega))) =
              castObj D12 hp_eq (by omega : q1 + 1 + (q2 + 1) = q + 1)
                (P.mul (m - r') (q1 + 1) (n - (q + 1 - r')) (q2 + 1)
                  (z1.entry (m - r') (q1 + 1) (by omega)) (z2.entry (n - (q + 1 - r')) (q2 + 1) (by omega))) := by
            rw [castObj_mul P rfl hq1 rfl hq2 hp_eq (by omega : r' + (q + 1 - r') = q + 1)
              hp_eq (by omega : q1 + 1 + (q2 + 1) = q + 1),
              castObj_entry z1 rfl hq1, castObj_entry z2 rfl hq2]
          have hR1 : castObj D12 hp_eq hq_eq
              (P.mul (m - r') q1 (n - (q + 1 - r')) (q2 + 1)
                ((D1.dv (m - r') q1).toFun (z1.entry (m - r') (q1 + 1) (by omega)))
                (z2.entry (n - (q + 1 - r')) (q2 + 1) (by omega))) =
              castObj D12 (by omega) (by omega)
                (P.mul (m - r') (r' - 1) (n - (q + 1 - r')) (q + 1 - r')
                  ((D1.dv (m - r') (r' - 1)).toFun (z1.entry (m - r') (r' - 1 + 1) (by omega)))
                  (z2.entry (n - (q + 1 - r')) (q + 1 - r') (by omega))) := by
            rw [castObj_mul P rfl rfl rfl hq2.symm hp_eq hq_eq hp_eq (by omega : q1 + (q + 1 - r') = q),
              castObj_rfl, castObj_entry z2 rfl hq2.symm]
          have hR2 : castObj D12 hp_eq (by omega : q1 + 1 + q2 = q)
              (P.mul (m - r') (q1 + 1) (n - (q + 1 - r')) q2
                (z1.entry (m - r') (q1 + 1) (by omega))
                ((D2.dv (n - (q + 1 - r')) q2).toFun (z2.entry (n - (q + 1 - r')) (q2 + 1) (by omega)))) =
              castObj D12 (by omega : m - r' + (n - (q + 1 - r')) = p) (by omega : r' + (q - r') = q)
                (P.mul (m - r') r' (n - (q + 1 - r')) (q - r')
                  (z1.entry (m - r') r' (by omega))
                  ((D2.dv (n - (q + 1 - r')) (q - r')).toFun (z2.entry (n - (q + 1 - r')) (q - r' + 1) (by omega)))) := by
            rw [castObj_mul P rfl hq1.symm rfl rfl hp_eq (by omega : q1 + 1 + q2 = q)
              hp_eq (by omega : r' + q2 = q),
              castObj_entry z1 rfl hq1.symm, castObj_rfl]
          rw [hL, hcast_eq, hR1, hR2]
        · have hrq_eq : r' = q + 1 := by omega
          simp only [hrpos, hreq, and_self, and_false, ↓reduceDIte, ab_add_zero]
          let q1 := r' - 1
          have hq1 : r' = q1 + 1 := by omega
          have hq2 : q + 1 - r' = 0 := by omega
          have hp_eq : (m - r') + (n - (q + 1 - r')) = p := by omega
          have hq_eq : q1 = q := by omega
          have hleib := P.leibniz_dv_zero_right (m - r') q1 (n - (q + 1 - r'))
            (z1.entry (m - r') (q1 + 1) (by omega)) (z2.entry (n - (q + 1 - r')) 0 (by omega))
          have hcast_eq := congrArg (castObj D12 hp_eq hq_eq) hleib
          rw [← castObj_dv D12 hp_eq hq_eq] at hcast_eq
          have hL : castObj D12 (by omega) (by omega)
              (P.mul (m - r') r' (n - (q + 1 - r')) (q + 1 - r')
                (z1.entry (m - r') r' (by omega)) (z2.entry (n - (q + 1 - r')) (q + 1 - r') (by omega))) =
              castObj D12 hp_eq (congrArg (· + 1) hq_eq)
                (P.mul (m - r') (q1 + 1) (n - (q + 1 - r')) 0
                  (z1.entry (m - r') (q1 + 1) (by omega)) (z2.entry (n - (q + 1 - r')) 0 (by omega))) := by
            rw [castObj_mul P rfl hq1 rfl hq2 hp_eq (by omega : r' + (q + 1 - r') = q + 1)
              hp_eq (congrArg (· + 1) hq_eq),
              castObj_entry z1 rfl hq1, castObj_entry z2 rfl hq2]
          have hR1 : castObj D12 hp_eq hq_eq
              (P.mul (m - r') q1 (n - (q + 1 - r')) 0
                ((D1.dv (m - r') q1).toFun (z1.entry (m - r') (q1 + 1) (by omega)))
                (z2.entry (n - (q + 1 - r')) 0 (by omega))) =
              castObj D12 (by omega) (by omega)
                (P.mul (m - r') (r' - 1) (n - (q + 1 - r')) (q + 1 - r')
                  ((D1.dv (m - r') (r' - 1)).toFun (z1.entry (m - r') (r' - 1 + 1) (by omega)))
                  (z2.entry (n - (q + 1 - r')) (q + 1 - r') (by omega))) := by
            rw [castObj_mul P rfl (rfl : q1 = r' - 1) rfl hq2.symm hp_eq hq_eq
              hp_eq (by omega : r' - 1 + (q + 1 - r') = q),
              castObj_rfl, castObj_entry z2 rfl hq2.symm]
          rw [hL, hcast_eq, hR1]
      · have hr_eq : r' = 0 := by omega
        have hrleq : r' ≤ q := by omega
        simp only [hr0, hrleq, and_self, false_and, ↓reduceDIte, (D12.obj p q).zero_add]
        let q2 := q - r'
        have hq2 : q + 1 - r' = q2 + 1 := by omega
        have hp_eq : (m - r') + (n - (q + 1 - r')) = p := by omega
        have hq_eq : q2 = q := by omega
        have hleib := P.leibniz_dv_zero_left (m - r') (n - (q + 1 - r')) q2
          (z1.entry (m - r') 0 (by omega)) (z2.entry (n - (q + 1 - r')) (q2 + 1) (by omega))
        have hcast_eq := congrArg (castObj D12 hp_eq hq_eq) hleib
        rw [← castObj_dv D12 hp_eq hq_eq, castObj_trans, castObj_signAct, castObj_trans] at hcast_eq
        have hm_deg : m - r' = m := by omega
        rw [show signAct (D12.obj p q) (m - r') = signAct (D12.obj p q) m from congrArg (signAct (D12.obj p q)) hm_deg] at hcast_eq
        have hL : castObj D12 (by omega : m - r' + (n - (q + 1 - r')) = p) (by omega : r' + (q + 1 - r') = q + 1)
            (P.mul (m - r') r' (n - (q + 1 - r')) (q + 1 - r')
              (z1.entry (m - r') r' (by omega)) (z2.entry (n - (q + 1 - r')) (q + 1 - r') (by omega))) =
            castObj D12 hp_eq (by omega : 0 + (q2 + 1) = q + 1)
              (P.mul (m - r') 0 (n - (q + 1 - r')) (q2 + 1)
                (z1.entry (m - r') 0 (by omega)) (z2.entry (n - (q + 1 - r')) (q2 + 1) (by omega))) := by
          rw [castObj_mul P rfl hr_eq rfl hq2 hp_eq (by omega : r' + (q + 1 - r') = q + 1)
            hp_eq (by omega : 0 + (q2 + 1) = q + 1),
            castObj_entry z1 rfl hr_eq, castObj_entry z2 rfl hq2]
        have hR2 : castObj D12 hp_eq (by omega : 0 + q2 = q)
            (P.mul (m - r') 0 (n - (q + 1 - r')) q2
              (z1.entry (m - r') 0 (by omega))
              ((D2.dv (n - (q + 1 - r')) q2).toFun (z2.entry (n - (q + 1 - r')) (q2 + 1) (by omega)))) =
            castObj D12 (by omega : m - r' + (n - (q + 1 - r')) = p) (by omega : r' + (q - r') = q)
              (P.mul (m - r') r' (n - (q + 1 - r')) (q - r')
                (z1.entry (m - r') r' (by omega))
                ((D2.dv (n - (q + 1 - r')) (q - r')).toFun (z2.entry (n - (q + 1 - r')) (q - r' + 1) (by omega)))) := by
          rw [castObj_mul P rfl hr_eq.symm rfl rfl hp_eq (by omega : 0 + q2 = q)
            hp_eq (by omega : r' + q2 = q),
            castObj_entry z1 rfl hr_eq.symm, castObj_rfl]
        rw [hL, hcast_eq, hR2]
    · have hno2 : ¬ (r' ≤ m ∧ q + 1 - r' ≤ n ∧ r' ≤ q) := fun h => hno ⟨h.1, h.2.1, Nat.le_succ_of_le h.2.2⟩
      simp only [hno, hno2, and_false, ↓reduceDIte, abHom_map_zero, (D12.obj p q).zero_add]
  have hAC : ∀ p q (h1 : (p + 1) + q = m + n) (h2 : p + (q + 1) = m + n) (r : Nat),
      (D12.obj p q).add (A p q h1 r) (C p q h2 (r + 1)) = (D12.obj p q).zero := by
    intro p q h1 h2 r
    dsimp only [A, C]
    rcases Decidable.em (r < m ∧ q - r ≤ n ∧ r ≤ q) with ⟨hrm, hqrn, hrq⟩ | hno
    · have hCcond : 1 ≤ r + 1 ∧ r + 1 ≤ m ∧ q + 1 - (r + 1) ≤ n ∧ r + 1 ≤ q + 1 := by omega
      simp only [hrm, hqrn, hrq, hCcond, and_self, ↓reduceDIte]
      have hp1 : m - (r + 1) = m - r - 1 := by omega
      have hq1 : r + 1 - 1 = r := by omega
      have hq2 : q + 1 - (r + 1) = q - r := by omega
      have hCeq : castObj D12 (by omega : m - (r + 1) + (n - (q + 1 - (r + 1))) = p) (by omega : r + 1 - 1 + (q + 1 - (r + 1)) = q)
          (P.mul (m - (r + 1)) (r + 1 - 1) (n - (q + 1 - (r + 1))) (q + 1 - (r + 1))
            ((D1.dv (m - (r + 1)) (r + 1 - 1)).toFun (z1.entry (m - (r + 1)) (r + 1 - 1 + 1) (by omega)))
            (z2.entry (n - (q + 1 - (r + 1))) (q + 1 - (r + 1)) (by omega))) =
          castObj D12 (by omega : m - r - 1 + (n - (q - r)) = p) (by omega : r + (q - r) = q)
            (P.mul (m - r - 1) r (n - (q - r)) (q - r)
              ((D1.dv (m - r - 1) r).toFun (z1.entry (m - r - 1) (r + 1) (by omega)))
              (z2.entry (n - (q - r)) (q - r) (by omega))) := by
        have hp2' : n - (q + 1 - (r + 1)) = n - (q - r) := by omega
        rw [castObj_mul P hp1 hq1 hp2' hq2
          (by omega : m - (r + 1) + (n - (q + 1 - (r + 1))) = p) (by omega : r + 1 - 1 + (q + 1 - (r + 1)) = q)
          (by omega : m - r - 1 + (n - (q - r)) = p) (by omega : r + (q - r) = q),
          ← castObj_dv D1 hp1 hq1, castObj_entry z1 hp1 (congrArg (· + 1) hq1), castObj_entry z2 hp2' hq2]
      rw [hCeq, ← castObj_add, ← P.mul_add_left, z1.zz_eq, mul_zero_left, castObj_zero]
    · have hnoC : ¬ (1 ≤ r + 1 ∧ r + 1 ≤ m ∧ q + 1 - (r + 1) ≤ n ∧ r + 1 ≤ q + 1) := by omega
      simp only [hno, hnoC, ↓reduceDIte, (D12.obj p q).zero_add]
  have hBE : ∀ p q (h1 : (p + 1) + q = m + n) (h2 : p + (q + 1) = m + n) (r : Nat),
      (D12.obj p q).add (B p q h1 r) (E p q h2 r) = (D12.obj p q).zero := by
    intro p q h1 h2 r
    dsimp only [B, E]
    rcases Decidable.em (r ≤ m ∧ q - r < n ∧ r ≤ q) with ⟨hrm, hqrn, hrq⟩ | hno
    · have hEcond : r ≤ m ∧ q + 1 - r ≤ n ∧ r ≤ q := by omega
      simp only [hrm, hqrn, hrq, hEcond, and_self, ↓reduceDIte]
      have hp2 : n - (q + 1 - r) = n - (q - r) - 1 := by omega
      have hEeq : castObj D12 (by omega : m - r + (n - (q + 1 - r)) = p) (by omega : r + (q - r) = q)
          (P.mul (m - r) r (n - (q + 1 - r)) (q - r)
            (z1.entry (m - r) r (by omega))
            ((D2.dv (n - (q + 1 - r)) (q - r)).toFun (z2.entry (n - (q + 1 - r)) (q - r + 1) (by omega)))) =
          castObj D12 (by omega : m - r + (n - (q - r) - 1) = p) (by omega : r + (q - r) = q)
            (P.mul (m - r) r (n - (q - r) - 1) (q - r)
              (z1.entry (m - r) r (by omega))
              ((D2.dv (n - (q - r) - 1) (q - r)).toFun (z2.entry (n - (q - r) - 1) (q - r + 1) (by omega)))) := by
        rw [castObj_mul P rfl rfl hp2 rfl
          (by omega : m - r + (n - (q + 1 - r)) = p) (by omega : r + (q - r) = q)
          (by omega : m - r + (n - (q - r) - 1) = p) (by omega : r + (q - r) = q),
          castObj_rfl, ← castObj_dv D2 hp2 rfl, castObj_entry z2 hp2 rfl]
      rw [hEeq, ← signAct_add, ← castObj_add, ← P.mul_add_right, z2.zz_eq, mul_zero_right,
        castObj_zero, signAct_zero]
    · have hnoE : ¬ (r ≤ m ∧ q + 1 - r ≤ n ∧ r ≤ q) := by omega
      simp only [hno, hnoE, ↓reduceDIte, (D12.obj p q).zero_add]
  let z12 : ZigZag D12 (m + n) := {
    entry := entry
    zz_eq := fun p q h1 h2 => by
      dsimp only [entry]
      rw [abHom_map_finSum, abHom_map_finSum]
      rw [finSum_congr (D12.obj p q) (q + 1) _ _ (fun i => hdh_term p q h1 i.val)]
      rw [finSum_congr (D12.obj p q) (q + 2) _ _ (fun i => hdv_term p q h2 i.val)]
      rw [finSum_add, finSum_add]
      -- C at 0 is zero, E at q+1 is zero
      have hC0 : C p q h2 0 = (D12.obj p q).zero := by dsimp only [C]; simp
      have hEq1 : E p q h2 (q + 1) = (D12.obj p q).zero := by dsimp only [E]; rw [dif_neg (by omega)]
      rw [finSum_succ_first (D12.obj p q) (q + 1) (fun i => C p q h2 i.val), hC0, (D12.obj p q).zero_add]
      have hEsplit : finSum (D12.obj p q) (q + 2) (fun i => E p q h2 i.val) =
          finSum (D12.obj p q) (q + 1) (fun i => E p q h2 i.val) := by
        dsimp only [finSum]
        rw [hEq1, ab_add_zero]
      rw [hEsplit, ab_add_four, ← finSum_add, ← finSum_add]
      rw [finSum_zero (D12.obj p q) (q + 1) _ (fun i => hAC p q h1 h2 i.val)]
      rw [finSum_zero (D12.obj p q) (q + 1) _ (fun i => hBE p q h1 h2 i.val)]
      exact (D12.obj p q).zero_add _
  }
  refine ⟨z12, ?_, ?_⟩
  · -- leftEnd z12
    dsimp only [leftEnd, z12, entry, finSum, term]
    rw [(D12.obj (m + n) 0).zero_add]
    have hcond : 0 ≤ m ∧ 0 - 0 ≤ n ∧ 0 ≤ 0 := ⟨Nat.zero_le m, Nat.zero_le n, Nat.le_refl 0⟩
    simp only [hcond, and_self, ↓reduceDIte]
    have hcast : castObj D12 (by omega : m - 0 + (n - (0 - 0)) = m + n) (by omega : 0 + (0 - 0) = 0)
        (P.mul (m - 0) 0 (n - (0 - 0)) (0 - 0)
          (z1.entry (m - 0) 0 (by omega)) (z2.entry (n - (0 - 0)) (0 - 0) (by omega))) =
        P.mul m 0 n 0 (z1.entry m 0 rfl) (z2.entry n 0 rfl) := rfl
    rw [hcast, P.augV_mul]
  · -- rightEnd z12
    dsimp only [rightEnd, z12, entry]
    have huniq := finSum_unique (D12.obj 0 (m + n)) (m + n + 1)
      (fun i => term 0 (m + n) (Nat.zero_add (m + n)) i.val) ⟨m, by omega⟩ (fun i hi => by
        dsimp only [term]
        have hne : i.val ≠ m := fun h => hi (Fin.ext h)
        have hnot : ¬ (i.val ≤ m ∧ m + n - i.val ≤ n ∧ i.val ≤ m + n) := by omega
        simp only [hnot, ↓reduceDIte])
    rw [huniq]
    dsimp only [term]
    have hcond : m ≤ m ∧ m + n - m ≤ n ∧ m ≤ m + n := by omega
    simp only [hcond, and_self, ↓reduceDIte]
    have hm0 : m - m = 0 := Nat.sub_self m
    have hmn : m + n - m = n := by omega
    have hcast : castObj D12 (by omega) (by omega)
        (P.mul (m - m) m (n - (m + n - m)) (m + n - m)
          (z1.entry (m - m) m (by omega)) (z2.entry (n - (m + n - m)) (m + n - m) (by omega))) =
        P.mul 0 m 0 n (z1.entry 0 m (Nat.zero_add m)) (z2.entry 0 n (Nat.zero_add n)) := by
      have hn0 : n - (m + n - m) = 0 := by omega
      rw [castObj_mul P hm0 rfl hn0 hmn _ _ rfl rfl,
        castObj_entry z1 hm0 rfl, castObj_entry z2 hn0 hmn, castObj_rfl]
    rw [hcast, P.augH_mul]

/-! ## Section 6: Part 4 — Concrete Non-Degenerate Witness over `R = F_2[[x, y]]` -/

private abbrev F2Ser := Nat → Nat → Bool

private def f2SerZero : F2Ser := fun _ _ => false

private def f2SerAdd (f g : F2Ser) : F2Ser := fun i j => xor (f i j) (g i j)

private def f2SerAb : AbGroup where
  Carrier := F2Ser
  add := f2SerAdd
  zero := f2SerZero
  neg := id
  add_assoc := fun a b c => by funext i j; dsimp only [f2SerAdd]; cases a i j <;> cases b i j <;> cases c i j <;> rfl
  add_comm := fun a b => by funext i j; dsimp only [f2SerAdd]; cases a i j <;> cases b i j <;> rfl
  zero_add := fun a => by funext i j; dsimp only [f2SerAdd, f2SerZero]; cases a i j <;> rfl
  neg_add_cancel := fun a => by funext i j; dsimp only [f2SerAdd, f2SerZero, id]; cases a i j <;> rfl

private def boolAb : AbGroup where
  Carrier := Bool
  add := xor
  zero := false
  neg := id
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  zero_add := fun a => by cases a <;> rfl
  neg_add_cancel := fun a => by cases a <;> rfl

private def unitAb : AbGroup where
  Carrier := Unit
  add := fun _ _ => ()
  zero := ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun _ => rfl
  neg_add_cancel := fun _ => rfl

private def prodAb (G H : AbGroup) : AbGroup where
  Carrier := G.Carrier × H.Carrier
  add := fun a b => (G.add a.1 b.1, H.add a.2 b.2)
  zero := (G.zero, H.zero)
  neg := fun a => (G.neg a.1, H.neg a.2)
  add_assoc := fun _ _ _ => Prod.ext (G.add_assoc _ _ _) (H.add_assoc _ _ _)
  add_comm := fun _ _ => Prod.ext (G.add_comm _ _) (H.add_comm _ _)
  zero_add := fun _ => Prod.ext (G.zero_add _) (H.zero_add _)
  neg_add_cancel := fun _ => Prod.ext (G.neg_add_cancel _) (H.neg_add_cancel _)

private def qxAb : AbGroup where
  Carrier := Fin 2 → Nat → Bool
  add := fun f g i j => xor (f i j) (g i j)
  zero := fun _ _ => false
  neg := id
  add_assoc := fun a b c => by funext i j; dsimp only; cases a i j <;> cases b i j <;> cases c i j <;> rfl
  add_comm := fun a b => by funext i j; cases a i j <;> cases b i j <;> rfl
  zero_add := fun a => by funext i j; cases a i j <;> rfl
  neg_add_cancel := fun a => by funext i j; dsimp only [id]; cases a i j <;> rfl

private def qyAb : AbGroup where
  Carrier := Nat → Fin 2 → Bool
  add := fun f g i j => xor (f i j) (g i j)
  zero := fun _ _ => false
  neg := id
  add_assoc := fun a b c => by funext i j; dsimp only; cases a i j <;> cases b i j <;> cases c i j <;> rfl
  add_comm := fun a b => by funext i j; cases a i j <;> cases b i j <;> rfl
  zero_add := fun a => by funext i j; cases a i j <;> rfl
  neg_add_cancel := fun a => by funext i j; dsimp only [id]; cases a i j <;> rfl

private def qxyAb : AbGroup where
  Carrier := Fin 2 → Fin 2 → Bool
  add := fun f g i j => xor (f i j) (g i j)
  zero := fun _ _ => false
  neg := id
  add_assoc := fun a b c => by funext i j; dsimp only; cases a i j <;> cases b i j <;> cases c i j <;> rfl
  add_comm := fun a b => by funext i j; cases a i j <;> cases b i j <;> rfl
  zero_add := fun a => by funext i j; cases a i j <;> rfl
  neg_add_cancel := fun a => by funext i j; dsimp only [id]; cases a i j <;> rfl

private def mulX (f : F2Ser) : F2Ser
  | 0, _ => false
  | i + 1, j => f i j

private def mulY (f : F2Ser) : F2Ser
  | _, 0 => false
  | i, j + 1 => f i j

private def mulX2 (f : F2Ser) : F2Ser := mulX (mulX f)
private def mulY2 (f : F2Ser) : F2Ser := mulY (mulY f)

private def mulX_qx (f : Fin 2 → Nat → Bool) : Fin 2 → Nat → Bool
  | ⟨0, _⟩, _ => false
  | ⟨1, _⟩, j => f ⟨0, by decide⟩ j

private def mulY_qx (f : Fin 2 → Nat → Bool) : Fin 2 → Nat → Bool
  | _, 0 => false
  | i, j + 1 => f i j

private def mulX_qy (f : Nat → Fin 2 → Bool) : Nat → Fin 2 → Bool
  | 0, _ => false
  | i + 1, j => f i j

private def mulY_qy (f : Nat → Fin 2 → Bool) : Nat → Fin 2 → Bool
  | _, ⟨0, _⟩ => false
  | i, ⟨1, _⟩ => f i ⟨0, by decide⟩

private def mulX_qxy (f : Fin 2 → Fin 2 → Bool) : Fin 2 → Fin 2 → Bool
  | ⟨0, _⟩, _ => false
  | ⟨1, _⟩, j => f ⟨0, by decide⟩ j

private def mulY_qxy (f : Fin 2 → Fin 2 → Bool) : Fin 2 → Fin 2 → Bool
  | _, ⟨0, _⟩ => false
  | i, ⟨1, _⟩ => f i ⟨0, by decide⟩

private theorem mulX_add (f g : F2Ser) : mulX (f2SerAdd f g) = f2SerAdd (mulX f) (mulX g) := by
  funext i j; cases i <;> rfl

private theorem mulY_add (f g : F2Ser) : mulY (f2SerAdd f g) = f2SerAdd (mulY f) (mulY g) := by
  funext i j; cases j <;> rfl

private theorem mulX_mulY (f : F2Ser) : mulX (mulY f) = mulY (mulX f) := by
  funext i j; cases i <;> cases j <;> rfl

private theorem mulX2_add (f g : F2Ser) : mulX2 (f2SerAdd f g) = f2SerAdd (mulX2 f) (mulX2 g) := by
  dsimp only [mulX2]; rw [mulX_add, mulX_add]

private theorem mulY2_add (f g : F2Ser) : mulY2 (f2SerAdd f g) = f2SerAdd (mulY2 f) (mulY2 g) := by
  dsimp only [mulY2]; rw [mulY_add, mulY_add]

/-- Characteristic-2 finite xor-sum over `Fin n`. -/
private def xorSum : ∀ n, (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (xorSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (f ⟨n, Nat.lt_succ_self n⟩)

private theorem xorSum_zero : ∀ n (f : Fin n → Bool), (∀ i, f i = false) → xorSum n f = false
  | 0, _, _ => rfl
  | n + 1, f, h => by dsimp only [xorSum]; rw [xorSum_zero n _ (fun i => h _), h _]; rfl

private theorem xorSum_xor : ∀ n (f g : Fin n → Bool),
    xorSum n (fun i => xor (f i) (g i)) = xor (xorSum n f) (xorSum n g)
  | 0, _, _ => rfl
  | n + 1, f, g => by
      dsimp only [xorSum]
      rw [xorSum_xor n]
      cases xorSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) <;>
        cases xorSum n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) <;>
        cases f ⟨n, Nat.lt_succ_self n⟩ <;> cases g ⟨n, Nat.lt_succ_self n⟩ <;> rfl

private theorem xorSum_succ_first : ∀ n (f : Fin (n + 1) → Bool),
    xorSum (n + 1) f =
      xor (f ⟨0, Nat.zero_lt_succ n⟩) (xorSum n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
  | 0, f => by dsimp only [xorSum]; cases f ⟨0, Nat.zero_lt_succ 0⟩ <;> rfl
  | n + 1, f => by
      change xor (xorSum (n + 1) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) = _
      rw [xorSum_succ_first n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
      dsimp only [xorSum]
      cases f ⟨0, Nat.zero_lt_succ (n + 1)⟩ <;>
        cases xorSum n (fun i => f ⟨i.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ i.isLt)⟩) <;>
        cases f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ <;> rfl

/-- Cauchy product on `F_2[[x, y]]`. -/
private def serMul (f g : F2Ser) : F2Ser :=
  fun i j => xorSum (i + 1) (fun a => xorSum (j + 1) (fun b => f a.val b.val && g (i - a.val) (j - b.val)))

private theorem serMul_add_left (f1 f2 g : F2Ser) :
    serMul (f2SerAdd f1 f2) g = f2SerAdd (serMul f1 g) (serMul f2 g) := by
  funext i j
  dsimp only [serMul, f2SerAdd]
  rw [← xorSum_xor]
  congr 1; funext a
  rw [← xorSum_xor]
  congr 1; funext b
  cases f1 a.val b.val <;> cases f2 a.val b.val <;> cases g (i - a.val) (j - b.val) <;> rfl

private theorem serMul_add_right (f g1 g2 : F2Ser) :
    serMul f (f2SerAdd g1 g2) = f2SerAdd (serMul f g1) (serMul f g2) := by
  funext i j
  dsimp only [serMul, f2SerAdd]
  rw [← xorSum_xor]
  congr 1; funext a
  rw [← xorSum_xor]
  congr 1; funext b
  cases f a.val b.val <;> cases g1 (i - a.val) (j - b.val) <;> cases g2 (i - a.val) (j - b.val) <;> rfl

private theorem serMul_mulX_left (f g : F2Ser) :
    serMul (mulX f) g = mulX (serMul f g) := by
  funext i j
  cases i with
  | zero =>
      dsimp only [serMul, mulX]
      exact xorSum_zero 1 _ (fun a => xorSum_zero (j + 1) _ (fun _ => by
        have ha : a.val = 0 := Nat.lt_one_iff.mp a.isLt; rw [ha]; rfl))
  | succ i' =>
      change xorSum (i' + 2) (fun a => xorSum (j + 1) (fun b => mulX f a.val b.val && g (i' + 1 - a.val) (j - b.val))) =
        serMul f g i' j
      rw [xorSum_succ_first]
      have h0 : xorSum (j + 1) (fun b => mulX f 0 b.val && g (i' + 1 - 0) (j - b.val)) = false :=
        xorSum_zero (j + 1) _ (fun _ => rfl)
      rw [h0, Bool.false_xor]
      dsimp only [serMul]
      congr 1; funext a; congr 1; funext b
      dsimp only [mulX]
      rw [Nat.add_sub_add_right]

private theorem serMul_mulX_right (f g : F2Ser) :
    serMul f (mulX g) = mulX (serMul f g) := by
  funext i j
  cases i with
  | zero =>
      dsimp only [serMul, mulX]
      exact xorSum_zero 1 _ (fun _ => xorSum_zero (j + 1) _ (fun _ => by simp))
  | succ i' =>
      change xor (xorSum (i' + 1) (fun a => xorSum (j + 1) (fun b => f a.val b.val && mulX g (i' + 1 - a.val) (j - b.val))))
        (xorSum (j + 1) (fun b => f (i' + 1) b.val && mulX g (i' + 1 - (i' + 1)) (j - b.val))) =
        serMul f g i' j
      have hlast : xorSum (j + 1) (fun b => f (i' + 1) b.val && mulX g (i' + 1 - (i' + 1)) (j - b.val)) = false :=
        xorSum_zero (j + 1) _ (fun _ => by rw [Nat.sub_self]; simp [mulX])
      rw [hlast, Bool.xor_false]
      dsimp only [serMul]
      congr 1; funext a; congr 1; funext b
      have hsub : i' + 1 - a.val = (i' - a.val) + 1 := by have := a.isLt; omega
      rw [hsub]; rfl

private theorem serMul_mulY_left (f g : F2Ser) :
    serMul (mulY f) g = mulY (serMul f g) := by
  funext i j
  cases j with
  | zero =>
      dsimp only [serMul, mulY]
      exact xorSum_zero (i + 1) _ (fun _ => xorSum_zero 1 _ (fun b => by
        have hb : b.val = 0 := Nat.lt_one_iff.mp b.isLt; rw [hb]; rfl))
  | succ j' =>
      change xorSum (i + 1) (fun a => xorSum (j' + 2) (fun b => mulY f a.val b.val && g (i - a.val) (j' + 1 - b.val))) =
        serMul f g i j'
      dsimp only [serMul]
      congr 1; funext a
      rw [xorSum_succ_first]
      have h0 : (mulY f a.val 0 && g (i - a.val) (j' + 1 - 0)) = false := rfl
      rw [h0, Bool.false_xor]
      congr 1; funext b
      dsimp only [mulY]
      rw [Nat.add_sub_add_right]

private theorem serMul_mulY_right (f g : F2Ser) :
    serMul f (mulY g) = mulY (serMul f g) := by
  funext i j
  cases j with
  | zero =>
      dsimp only [serMul, mulY]
      exact xorSum_zero (i + 1) _ (fun _ => xorSum_zero 1 _ (fun _ => by simp))
  | succ j' =>
      change xorSum (i + 1) (fun a =>
        xor (xorSum (j' + 1) (fun b => f a.val b.val && mulY g (i - a.val) (j' + 1 - b.val)))
          (f a.val (j' + 1) && mulY g (i - a.val) (j' + 1 - (j' + 1)))) =
        serMul f g i j'
      dsimp only [serMul]
      congr 1; funext a
      have hlast : (f a.val (j' + 1) && mulY g (i - a.val) (j' + 1 - (j' + 1))) = false := by
        rw [Nat.sub_self]; simp [mulY]
      rw [hlast, Bool.xor_false]
      congr 1; funext b
      have hsub : j' + 1 - b.val = (j' - b.val) + 1 := by have := b.isLt; omega
      rw [hsub]; rfl

private theorem serMul_mulX2_left (f g : F2Ser) : serMul (mulX2 f) g = mulX2 (serMul f g) := by
  dsimp only [mulX2]; rw [serMul_mulX_left, serMul_mulX_left]

private theorem serMul_mulY2_right (f g : F2Ser) : serMul f (mulY2 g) = mulY2 (serMul f g) := by
  dsimp only [mulY2]; rw [serMul_mulY_right, serMul_mulY_right]

/-- Truncated Cauchy product `R/(x²) × R/(y²) → R/(x², y²)`. -/
private def qMul (f : Fin 2 → Nat → Bool) (g : Nat → Fin 2 → Bool) : Fin 2 → Fin 2 → Bool :=
  fun i j =>
    xorSum (i.val + 1) (fun a =>
      xorSum (j.val + 1) (fun b =>
        f ⟨a.val, by have := a.isLt; have := i.isLt; omega⟩ b.val &&
        g (i.val - a.val) ⟨j.val - b.val, by have := j.isLt; omega⟩))

private theorem qMul_aug (f g : F2Ser) :
    qMul (fun i j => f i.val j) (fun i j => g i j.val) = (fun i j => serMul f g i.val j.val) := by
  funext i j; rfl

/-- Koszul objects `K_q(x, y)` over `R = F_2[[x, y]]`: `R`, `R ⊕ R`, `R`, `0, 0, ...`. -/
private def koszulObj : Nat → AbGroup
  | 0 => f2SerAb
  | 1 => prodAb f2SerAb f2SerAb
  | 2 => f2SerAb
  | _ + 3 => unitAb

private def koszulD : ∀ q, AbHom (koszulObj (q + 1)) (koszulObj q)
  | 0 => {
      toFun := fun p => f2SerAdd (mulX p.1) (mulY p.2)
      map_add := fun a b => by
        dsimp only [koszulObj, prodAb, f2SerAb]
        rw [mulX_add, mulY_add]
        exact ab_add_four f2SerAb _ _ _ _
    }
  | 1 => {
      toFun := fun c => (mulY c, mulX c)
      map_add := fun a b => Prod.ext (mulY_add a b) (mulX_add a b)
    }
  | 2 => { toFun := fun _ => f2SerZero, map_add := fun _ _ => rfl }
  | _ + 3 => { toFun := fun _ => (), map_add := fun _ _ => rfl }

private theorem koszulObj_add_self : ∀ q (x : (koszulObj q).Carrier),
    (koszulObj q).add x x = (koszulObj q).zero
  | 0, x => f2SerAb.neg_add_cancel x
  | 1, x => Prod.ext (f2SerAb.neg_add_cancel x.1) (f2SerAb.neg_add_cancel x.2)
  | 2, x => f2SerAb.neg_add_cancel x
  | _ + 3, _ => rfl

private theorem mulX2_mulY2 (f : F2Ser) : mulX2 (mulY2 f) = mulY2 (mulX2 f) := by
  funext i j
  cases i with
  | zero => cases j with | zero => rfl | succ j => cases j <;> rfl
  | succ i => cases i with
    | zero => cases j with | zero => rfl | succ j => cases j <;> rfl
    | succ _ => cases j with | zero => rfl | succ j => cases j <;> rfl

private theorem koszulD_d : ∀ q x, (koszulD q).toFun ((koszulD (q + 1)).toFun x) = (koszulObj q).zero
  | 0, c => by
      dsimp only [koszulObj, f2SerAb] at c ⊢
      change f2SerAdd (mulX (mulY c)) (mulY (mulX c)) = f2SerZero
      rw [mulX_mulY]
      exact f2SerAb.neg_add_cancel (mulY (mulX c))
  | 1, _ => Prod.ext (by funext i j; cases j <;> rfl) (by funext i j; cases i <;> rfl)
  | 2, _ => rfl
  | _ + 3, _ => rfl

/-- Exactness of the Koszul complex `⋯ → K_1 → K_0 → F_2 → 0`. -/
private theorem koszul_exact_0 (f : F2Ser) (h0 : f 0 0 = false) :
    ∃ p : F2Ser × F2Ser, (koszulD 0).toFun p = f := by
  let g : F2Ser := fun i j => f (i + 1) j
  let h : F2Ser := fun i j => match i with | 0 => f 0 (j + 1) | _ + 1 => false
  refine ⟨(g, h), ?_⟩
  funext i j
  cases i with
  | zero =>
      cases j with
      | zero => dsimp only [koszulD, f2SerAdd, mulX, mulY]; exact h0.symm
      | succ j' => dsimp only [koszulD, f2SerAdd, mulX, mulY, h]; exact Bool.false_xor _
  | succ i' =>
      cases j with
      | zero => dsimp only [koszulD, f2SerAdd, mulX, mulY, g]; exact Bool.xor_false _
      | succ j' => dsimp only [koszulD, f2SerAdd, mulX, mulY, g, h]; exact Bool.xor_false _

private theorem koszul_exact_1 (p : F2Ser × F2Ser) (h : (koszulD 0).toFun p = f2SerZero) :
    ∃ c : F2Ser, (koszulD 1).toFun c = p := by
  let c : F2Ser := fun i j => p.1 i (j + 1)
  refine ⟨c, Prod.ext ?_ ?_⟩
  · funext i j
    cases j with
    | zero =>
        have h1 := congrFun (congrFun h (i + 1)) 0
        dsimp only [koszulD, f2SerAdd, mulX, mulY, f2SerZero] at h1
        rw [Bool.xor_false] at h1
        exact h1.symm
    | succ j' => dsimp only [koszulD, mulY, c]
  · funext i j
    cases i with
    | zero =>
        have h1 := congrFun (congrFun h 0) (j + 1)
        dsimp only [koszulD, f2SerAdd, mulX, mulY, f2SerZero] at h1
        rw [Bool.false_xor] at h1
        exact h1.symm
    | succ i' =>
        have h1 := congrFun (congrFun h (i' + 1)) (j + 1)
        dsimp only [koszulD, f2SerAdd, mulX, mulY, f2SerZero] at h1
        dsimp only [koszulD, mulX, c]
        cases hp1 : p.1 i' (j + 1) <;> cases hp2 : p.2 (i' + 1) j <;> simp [hp1, hp2] at h1 ⊢

private theorem koszul_exact_2 (c : F2Ser) (h : (koszulD 1).toFun c = (f2SerZero, f2SerZero)) :
    ∃ u : Unit, (koszulD 2).toFun u = c := by
  have h1 := congrArg Prod.fst h
  refine ⟨(), ?_⟩
  funext i j
  have h2 := congrFun (congrFun h1 i) (j + 1)
  dsimp only [koszulD, mulY, f2SerZero] at h2 ⊢
  exact h2.symm

/-- Scalar action of `x²` and `y²` on `koszulObj q`. -/
private def koszulMul (m : F2Ser → F2Ser) (hm : ∀ a b, m (f2SerAdd a b) = f2SerAdd (m a) (m b)) :
    ∀ q, AbHom (koszulObj q) (koszulObj q)
  | 0 => { toFun := m, map_add := hm }
  | 1 => { toFun := fun p => (m p.1, m p.2), map_add := fun _ _ => Prod.ext (hm _ _) (hm _ _) }
  | 2 => { toFun := m, map_add := hm }
  | _ + 3 => { toFun := fun _ => (), map_add := fun _ _ => rfl }

private theorem koszulMul_comm_D (m : F2Ser → F2Ser) (hm : ∀ a b, m (f2SerAdd a b) = f2SerAdd (m a) (m b))
    (hmx : ∀ a, m (mulX a) = mulX (m a)) (hmy : ∀ a, m (mulY a) = mulY (m a)) :
    ∀ q x, (koszulMul m hm q).toFun ((koszulD q).toFun x) =
      (koszulD q).toFun ((koszulMul m hm (q + 1)).toFun x)
  | 0, p => by
      dsimp only [koszulObj, prodAb, f2SerAb] at p ⊢
      change m (f2SerAdd (mulX p.1) (mulY p.2)) = f2SerAdd (mulX (m p.1)) (mulY (m p.2))
      rw [hm, hmx, hmy]
  | 1, c => by dsimp only [koszulMul, koszulD]; exact Prod.ext (hmy c) (hmx c)
  | 2, _ => by
      dsimp only [koszulMul, koszulD]
      exact abHom_map_zero { toFun := m, map_add := hm : AbHom f2SerAb f2SerAb }
  | _ + 3, _ => rfl

/-- Exactness of `0 → R →(x²) R → R/(x²) → 0` and `0 → R →(y²) R → R/(y²) → 0`. -/
private theorem exact_x2_0 (f : F2Ser) (h : (fun (i : Fin 2) j => f i.val j) = (fun _ _ => false)) :
    ∃ g : F2Ser, mulX2 g = f := by
  refine ⟨fun i j => f (i + 2) j, ?_⟩
  funext i j
  match i with
  | 0 => exact (congrFun (congrFun h ⟨0, by decide⟩) j).symm
  | 1 => exact (congrFun (congrFun h ⟨1, by decide⟩) j).symm
  | i' + 2 => rfl

private theorem exact_x2_inj (g : F2Ser) (h : mulX2 g = f2SerZero) : g = f2SerZero := by
  funext i j; exact congrFun (congrFun h (i + 2)) j

private theorem exact_y2_0 (f : F2Ser) (h : (fun i (j : Fin 2) => f i j.val) = (fun _ _ => false)) :
    ∃ g : F2Ser, mulY2 g = f := by
  refine ⟨fun i j => f i (j + 2), ?_⟩
  funext i j
  match j with
  | 0 => exact (congrFun (congrFun h i) ⟨0, by decide⟩).symm
  | 1 => exact (congrFun (congrFun h i) ⟨1, by decide⟩).symm
  | j' + 2 => rfl

private theorem exact_y2_inj (g : F2Ser) (h : mulY2 g = f2SerZero) : g = f2SerZero := by
  funext i j; exact congrFun (congrFun h i) (j + 2)

/-- Exactness of `0 → R →(y²,x²) R⊕R →(x²,y²) R → R/(x²,y²) → 0`. -/
private theorem exact_x2y2_0 (f : F2Ser)
    (h : (fun (i j : Fin 2) => f i.val j.val) = (fun _ _ => false)) :
    ∃ p : F2Ser × F2Ser, f2SerAdd (mulX2 p.1) (mulY2 p.2) = f := by
  let g : F2Ser := fun i j => f (i + 2) j
  let k : F2Ser := fun i j => match i with | 0 => f 0 (j + 2) | 1 => f 1 (j + 2) | _ + 2 => false
  refine ⟨(g, k), ?_⟩
  funext i j
  match i, j with
  | 0, 0 => exact (congrFun (congrFun h ⟨0, by decide⟩) ⟨0, by decide⟩).symm
  | 0, 1 => exact (congrFun (congrFun h ⟨0, by decide⟩) ⟨1, by decide⟩).symm
  | 1, 0 => exact (congrFun (congrFun h ⟨1, by decide⟩) ⟨0, by decide⟩).symm
  | 1, 1 => exact (congrFun (congrFun h ⟨1, by decide⟩) ⟨1, by decide⟩).symm
  | 0, j' + 2 => dsimp only [f2SerAdd, mulX2, mulX, mulY2, mulY, g, k]; exact Bool.false_xor _
  | 1, j' + 2 => dsimp only [f2SerAdd, mulX2, mulX, mulY2, mulY, g, k]; exact Bool.false_xor _
  | i' + 2, 0 => exact Bool.xor_false _
  | i' + 2, 1 => exact Bool.xor_false _
  | i' + 2, j' + 2 => exact Bool.xor_false _

private theorem exact_x2y2_1 (p : F2Ser × F2Ser)
    (h : f2SerAdd (mulX2 p.1) (mulY2 p.2) = f2SerZero) :
    ∃ c : F2Ser, (mulY2 c, mulX2 c) = p := by
  let c : F2Ser := fun i j => p.1 i (j + 2)
  refine ⟨c, Prod.ext ?_ ?_⟩
  · funext i j
    match j with
    | 0 =>
        have h1 := congrFun (congrFun h (i + 2)) 0
        dsimp only [f2SerAdd, mulX2, mulX, mulY2, mulY, f2SerZero] at h1
        rw [Bool.xor_false] at h1; exact h1.symm
    | 1 =>
        have h1 := congrFun (congrFun h (i + 2)) 1
        dsimp only [f2SerAdd, mulX2, mulX, mulY2, mulY, f2SerZero] at h1
        rw [Bool.xor_false] at h1; exact h1.symm
    | j' + 2 => rfl
  · funext i j
    match i with
    | 0 =>
        have h1 := congrFun (congrFun h 0) (j + 2)
        dsimp only [f2SerAdd, mulX2, mulX, mulY2, mulY, f2SerZero] at h1
        rw [Bool.false_xor] at h1; exact h1.symm
    | 1 =>
        have h1 := congrFun (congrFun h 1) (j + 2)
        dsimp only [f2SerAdd, mulX2, mulX, mulY2, mulY, f2SerZero] at h1
        rw [Bool.false_xor] at h1; exact h1.symm
    | i' + 2 =>
        have h1 := congrFun (congrFun h (i' + 2)) (j + 2)
        dsimp only [f2SerAdd, mulX2, mulX, mulY2, mulY, f2SerZero] at h1
        dsimp only [mulX2, mulX, c]
        cases hp1 : p.1 i' (j + 2) <;> cases hp2 : p.2 (i' + 2) j <;> simp [hp1, hp2] at h1 ⊢

private theorem exact_x2y2_2 (c : F2Ser) (h : (mulY2 c, mulX2 c) = (f2SerZero, f2SerZero)) :
    c = f2SerZero :=
  exact_y2_inj c (congrArg Prod.fst h)

/-- Right edge `K_• ⊗ R/(x²)`. -/
private def rightEdgeI : ChainComplex where
  obj := fun q => match q with
    | 0 => qxAb
    | 1 => prodAb qxAb qxAb
    | 2 => qxAb
    | _ + 3 => unitAb
  d := fun q => match q with
    | 0 => {
        toFun := fun p => qxAb.add (mulX_qx p.1) (mulY_qx p.2)
        map_add := fun a b => by
          funext i j
          match i, j with
          | ⟨0, _⟩, 0 => rfl
          | ⟨0, _⟩, j' + 1 =>
              dsimp only [prodAb, qxAb, mulX_qx, mulY_qx]
              cases a.2 ⟨0, by decide⟩ j' <;> cases b.2 ⟨0, by decide⟩ j' <;> rfl
          | ⟨1, _⟩, 0 =>
              dsimp only [prodAb, qxAb, mulX_qx, mulY_qx]
              cases a.1 ⟨0, by decide⟩ 0 <;> cases b.1 ⟨0, by decide⟩ 0 <;> rfl
          | ⟨1, _⟩, j' + 1 =>
              dsimp only [prodAb, qxAb, mulX_qx, mulY_qx]
              cases a.1 ⟨0, by decide⟩ (j' + 1) <;> cases b.1 ⟨0, by decide⟩ (j' + 1) <;>
                cases a.2 ⟨1, by decide⟩ j' <;> cases b.2 ⟨1, by decide⟩ j' <;> rfl
      }
    | 1 => {
        toFun := fun c => (mulY_qx c, mulX_qx c)
        map_add := fun _ _ => Prod.ext (by funext i j; cases j <;> rfl)
          (by funext i j; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
      }
    | 2 => { toFun := fun _ => qxAb.zero, map_add := fun _ _ => rfl }
    | _ + 3 => { toFun := fun _ => (), map_add := fun _ _ => rfl }
  d_d := fun q x => match q with
    | 0 => by
        funext i j
        match i, j with
        | ⟨0, _⟩, 0 => rfl
        | ⟨0, _⟩, j' + 1 => rfl
        | ⟨1, _⟩, 0 => rfl
        | ⟨1, _⟩, j' + 1 =>
            dsimp only [qxAb, mulX_qx, mulY_qx]
            cases x ⟨0, by decide⟩ j' <;> rfl
    | 1 => Prod.ext (by funext i j; cases j <;> rfl) (by funext i j; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
    | 2 => rfl
    | _ + 3 => rfl

/-- Right edge `K_• ⊗ R/(y²)`. -/
private def rightEdgeJ : ChainComplex where
  obj := fun q => match q with
    | 0 => qyAb
    | 1 => prodAb qyAb qyAb
    | 2 => qyAb
    | _ + 3 => unitAb
  d := fun q => match q with
    | 0 => {
        toFun := fun p => qyAb.add (mulX_qy p.1) (mulY_qy p.2)
        map_add := fun a b => by
          funext i j
          match i, j with
          | 0, ⟨0, _⟩ => rfl
          | i' + 1, ⟨0, _⟩ =>
              dsimp only [prodAb, qyAb, mulX_qy, mulY_qy]
              cases a.1 i' ⟨0, by decide⟩ <;> cases b.1 i' ⟨0, by decide⟩ <;> rfl
          | 0, ⟨1, _⟩ =>
              dsimp only [prodAb, qyAb, mulX_qy, mulY_qy]
              cases a.2 0 ⟨0, by decide⟩ <;> cases b.2 0 ⟨0, by decide⟩ <;> rfl
          | i' + 1, ⟨1, _⟩ =>
              dsimp only [prodAb, qyAb, mulX_qy, mulY_qy]
              cases a.1 i' ⟨1, by decide⟩ <;> cases b.1 i' ⟨1, by decide⟩ <;>
                cases a.2 (i' + 1) ⟨0, by decide⟩ <;> cases b.2 (i' + 1) ⟨0, by decide⟩ <;> rfl
      }
    | 1 => {
        toFun := fun c => (mulY_qy c, mulX_qy c)
        map_add := fun _ _ => Prod.ext
          (by funext i j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
          (by funext i j; cases i <;> rfl)
      }
    | 2 => { toFun := fun _ => qyAb.zero, map_add := fun _ _ => rfl }
    | _ + 3 => { toFun := fun _ => (), map_add := fun _ _ => rfl }
  d_d := fun q x => match q with
    | 0 => by
        funext i j
        match i, j with
        | 0, ⟨0, _⟩ => rfl
        | i' + 1, ⟨0, _⟩ => rfl
        | 0, ⟨1, _⟩ => rfl
        | i' + 1, ⟨1, _⟩ =>
            dsimp only [qyAb, mulX_qy, mulY_qy]
            cases x i' ⟨0, by decide⟩ <;> rfl
    | 1 => Prod.ext (by funext i j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl) (by funext i j; cases i <;> rfl)
    | 2 => rfl
    | _ + 3 => rfl

/-- Right edge `K_• ⊗ R/(x², y²)`. -/
private def rightEdgeIJ : ChainComplex where
  obj := fun q => match q with
    | 0 => qxyAb
    | 1 => prodAb qxyAb qxyAb
    | 2 => qxyAb
    | _ + 3 => unitAb
  d := fun q => match q with
    | 0 => {
        toFun := fun p => qxyAb.add (mulX_qxy p.1) (mulY_qxy p.2)
        map_add := fun a b => by
          funext i j
          match i, j with
          | ⟨0, _⟩, ⟨0, _⟩ => rfl
          | ⟨0, _⟩, ⟨1, _⟩ =>
              dsimp only [prodAb, qxyAb, mulX_qxy, mulY_qxy]
              cases a.2 ⟨0, by decide⟩ ⟨0, by decide⟩ <;> cases b.2 ⟨0, by decide⟩ ⟨0, by decide⟩ <;> rfl
          | ⟨1, _⟩, ⟨0, _⟩ =>
              dsimp only [prodAb, qxyAb, mulX_qxy, mulY_qxy]
              cases a.1 ⟨0, by decide⟩ ⟨0, by decide⟩ <;> cases b.1 ⟨0, by decide⟩ ⟨0, by decide⟩ <;> rfl
          | ⟨1, _⟩, ⟨1, _⟩ =>
              dsimp only [prodAb, qxyAb, mulX_qxy, mulY_qxy]
              cases a.1 ⟨0, by decide⟩ ⟨1, by decide⟩ <;> cases b.1 ⟨0, by decide⟩ ⟨1, by decide⟩ <;>
                cases a.2 ⟨1, by decide⟩ ⟨0, by decide⟩ <;> cases b.2 ⟨1, by decide⟩ ⟨0, by decide⟩ <;> rfl
      }
    | 1 => {
        toFun := fun c => (mulY_qxy c, mulX_qxy c)
        map_add := fun _ _ => Prod.ext
          (by funext i j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
          (by funext i j; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
      }
    | 2 => { toFun := fun _ => qxyAb.zero, map_add := fun _ _ => rfl }
    | _ + 3 => { toFun := fun _ => (), map_add := fun _ _ => rfl }
  d_d := fun q x => match q with
    | 0 => by
        funext i j
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => rfl
        | ⟨0, _⟩, ⟨1, _⟩ => rfl
        | ⟨1, _⟩, ⟨0, _⟩ => rfl
        | ⟨1, _⟩, ⟨1, _⟩ =>
            dsimp only [qxyAb, mulX_qxy, mulY_qxy]
            cases x ⟨0, by decide⟩ ⟨0, by decide⟩ <;> rfl
    | 1 => Prod.ext
        (by funext i j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
        (by funext i j; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
    | 2 => rfl
    | _ + 3 => rfl

/-- Minimal left edge `F_• ⊗ k` for `I = (x²)` and `J = (y²)`: `F_2` in degrees `0, 1`. -/
private def leftEdge1 : ChainComplex where
  obj := fun p => match p with | 0 => boolAb | 1 => boolAb | _ + 2 => unitAb
  d := fun p => {
    toFun := fun _ => match p with | 0 => false | 1 => false | _ + 2 => ()
    map_add := fun _ _ => by cases p with | zero => rfl | succ k => cases k <;> rfl
  }
  d_d := fun p _ => by cases p with | zero => rfl | succ k => cases k <;> rfl

/-- Minimal left edge `(F_• ⊗ G_•) ⊗ k` for `I + J = (x², y²)`: `F_2`, `F_2 ⊕ F_2`, `F_2`. -/
private def leftEdge2 : ChainComplex where
  obj := fun p => match p with | 0 => boolAb | 1 => prodAb boolAb boolAb | 2 => boolAb | _ + 3 => unitAb
  d := fun p => {
    toFun := fun _ => match p with | 0 => false | 1 => (false, false) | 2 => false | _ + 3 => ()
    map_add := fun _ _ => by cases p with | zero => rfl | succ k => cases k with | zero => rfl | succ k' => cases k' <;> rfl
  }
  d_d := fun p _ => by cases p with | zero => rfl | succ k => cases k with | zero => rfl | succ k' => cases k' <;> rfl

private theorem leftEdge1_minimal : IsMinimal leftEdge1 := fun p _ => by
  cases p with | zero => rfl | succ k => cases k <;> rfl

private theorem leftEdge2_minimal : IsMinimal leftEdge2 := fun p _ => by
  cases p with | zero => rfl | succ k => cases k with | zero => rfl | succ k' => cases k' <;> rfl

/-- Double complex `D_I = F_• ⊗_R K_•` for `I = (x²)`. -/
private def dcI : AugDoubleComplex where
  obj := fun p q => match p with | 0 => koszulObj q | 1 => koszulObj q | _ + 2 => unitAb
  dh := fun p q => match p with
    | 0 => koszulMul mulX2 mulX2_add q
    | 1 => { toFun := fun _ => (koszulObj q).zero, map_add := fun _ _ => ((koszulObj q).zero_add _).symm }
    | _ + 2 => { toFun := fun _ => (), map_add := fun _ _ => rfl }
  dv := fun p q => match p with
    | 0 => koszulD q
    | 1 => koszulD q
    | _ + 2 => { toFun := fun _ => (), map_add := fun _ _ => rfl }
  dh_dh := fun p q x => by
    cases p with
    | zero => exact abHom_map_zero (koszulMul mulX2 mulX2_add q)
    | succ p1 => cases p1 <;> rfl
  dv_dv := fun p q x => by
    cases p with
    | zero => exact koszulD_d q x
    | succ p1 => cases p1 with | zero => exact koszulD_d q x | succ _ => rfl
  dh_dv := fun p q x => by
    cases p with
    | zero =>
        dsimp only
        rw [koszulMul_comm_D mulX2 mulX2_add (fun _ => rfl) (fun a => by dsimp only [mulX2]; rw [mulX_mulY, mulX_mulY])]
        exact koszulObj_add_self q _
    | succ p1 =>
        cases p1 with
        | zero => dsimp only; rw [abHom_map_zero, (koszulObj q).zero_add]
        | succ _ => rfl
  leftEdge := leftEdge1
  rightEdge := rightEdgeI
  augV := fun p => match p with
    | 0 => { toFun := fun f => f 0 0, map_add := fun _ _ => rfl }
    | 1 => { toFun := fun f => f 0 0, map_add := fun _ _ => rfl }
    | _ + 2 => { toFun := fun _ => (), map_add := fun _ _ => rfl }
  augH := fun q => match q with
    | 0 => { toFun := fun (f : F2Ser) (i : Fin 2) j => f i.val j, map_add := fun _ _ => rfl }
    | 1 => { toFun := fun (p : F2Ser × F2Ser) => (fun (i : Fin 2) j => p.1 i.val j, fun (i : Fin 2) j => p.2 i.val j), map_add := fun _ _ => rfl }
    | 2 => { toFun := fun (f : F2Ser) (i : Fin 2) j => f i.val j, map_add := fun _ _ => rfl }
    | _ + 3 => { toFun := fun _ => (), map_add := fun _ _ => rfl }
  augV_dv := fun p x => by cases p with | zero => rfl | succ p1 => cases p1 <;> rfl
  augV_comm := fun p x => by cases p with | zero => rfl | succ p1 => cases p1 <;> rfl
  augH_dh := fun q x => by
    cases q with
    | zero => funext i j; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    | succ q1 =>
        cases q1 with
        | zero =>
            apply Prod.ext <;> (funext i j; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
        | succ q2 =>
            cases q2 with
            | zero => funext i j; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
            | succ _ => rfl
  augH_comm := fun q x => by
    cases q with
    | zero =>
        funext i j; match i, j with
        | ⟨0, _⟩, 0 => rfl | ⟨0, _⟩, _ + 1 => rfl | ⟨1, _⟩, 0 => rfl | ⟨1, _⟩, _ + 1 => rfl
    | succ q1 =>
        cases q1 with
        | zero =>
            apply Prod.ext
            · funext i j; cases j <;> rfl
            · funext i j; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
        | succ q2 => cases q2 <;> rfl

/-- Double complex `D_J = G_• ⊗_R K_•` for `J = (y²)`. -/
private def dcJ : AugDoubleComplex where
  obj := fun p q => match p with | 0 => koszulObj q | 1 => koszulObj q | _ + 2 => unitAb
  dh := fun p q => match p with
    | 0 => koszulMul mulY2 mulY2_add q
    | 1 => { toFun := fun _ => (koszulObj q).zero, map_add := fun _ _ => ((koszulObj q).zero_add _).symm }
    | _ + 2 => { toFun := fun _ => (), map_add := fun _ _ => rfl }
  dv := fun p q => match p with
    | 0 => koszulD q
    | 1 => koszulD q
    | _ + 2 => { toFun := fun _ => (), map_add := fun _ _ => rfl }
  dh_dh := fun p q x => by
    cases p with
    | zero => exact abHom_map_zero (koszulMul mulY2 mulY2_add q)
    | succ p1 => cases p1 <;> rfl
  dv_dv := fun p q x => by
    cases p with
    | zero => exact koszulD_d q x
    | succ p1 => cases p1 with | zero => exact koszulD_d q x | succ _ => rfl
  dh_dv := fun p q x => by
    cases p with
    | zero =>
        dsimp only
        rw [koszulMul_comm_D mulY2 mulY2_add (fun a => by dsimp only [mulY2]; rw [← mulX_mulY, ← mulX_mulY]) (fun _ => rfl)]
        exact koszulObj_add_self q _
    | succ p1 =>
        cases p1 with
        | zero => dsimp only; rw [abHom_map_zero, (koszulObj q).zero_add]
        | succ _ => rfl
  leftEdge := leftEdge1
  rightEdge := rightEdgeJ
  augV := fun p => match p with
    | 0 => { toFun := fun f => f 0 0, map_add := fun _ _ => rfl }
    | 1 => { toFun := fun f => f 0 0, map_add := fun _ _ => rfl }
    | _ + 2 => { toFun := fun _ => (), map_add := fun _ _ => rfl }
  augH := fun q => match q with
    | 0 => { toFun := fun (f : F2Ser) i (j : Fin 2) => f i j.val, map_add := fun _ _ => rfl }
    | 1 => { toFun := fun (p : F2Ser × F2Ser) => (fun i (j : Fin 2) => p.1 i j.val, fun i (j : Fin 2) => p.2 i j.val), map_add := fun _ _ => rfl }
    | 2 => { toFun := fun (f : F2Ser) i (j : Fin 2) => f i j.val, map_add := fun _ _ => rfl }
    | _ + 3 => { toFun := fun _ => (), map_add := fun _ _ => rfl }
  augV_dv := fun p x => by cases p with | zero => rfl | succ p1 => cases p1 <;> rfl
  augV_comm := fun p x => by cases p with | zero => rfl | succ p1 => cases p1 <;> rfl
  augH_dh := fun q x => by
    cases q with
    | zero => funext i j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    | succ q1 =>
        cases q1 with
        | zero =>
            apply Prod.ext <;> (funext i j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
        | succ q2 =>
            cases q2 with
            | zero => funext i j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
            | succ _ => rfl
  augH_comm := fun q x => by
    cases q with
    | zero =>
        funext i j; match i, j with
        | 0, ⟨0, _⟩ => rfl | _ + 1, ⟨0, _⟩ => rfl | 0, ⟨1, _⟩ => rfl | _ + 1, ⟨1, _⟩ => rfl
    | succ q1 =>
        cases q1 with
        | zero =>
            apply Prod.ext
            · funext i j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
            · funext i j; cases i <;> rfl
        | succ q2 => cases q2 <;> rfl

/-- Double complex `D_{I+J} = (F_• ⊗_R G_•) ⊗_R K_•` for `I + J = (x², y²)`. -/
private def dcIJ : AugDoubleComplex where
  obj := fun p q => match p with
    | 0 => koszulObj q
    | 1 => prodAb (koszulObj q) (koszulObj q)
    | 2 => koszulObj q
    | _ + 3 => unitAb
  dh := fun p q => match p with
    | 0 => {
        toFun := fun a => (koszulObj q).add
          ((koszulMul mulX2 mulX2_add q).toFun a.1)
          ((koszulMul mulY2 mulY2_add q).toFun a.2)
        map_add := fun a b => by
          dsimp only [prodAb]
          rw [(koszulMul mulX2 mulX2_add q).map_add, (koszulMul mulY2 mulY2_add q).map_add]
          exact ab_add_four (koszulObj q) _ _ _ _
      }
    | 1 => {
        toFun := fun c => ((koszulMul mulY2 mulY2_add q).toFun c, (koszulMul mulX2 mulX2_add q).toFun c)
        map_add := fun a b => Prod.ext
          ((koszulMul mulY2 mulY2_add q).map_add a b) ((koszulMul mulX2 mulX2_add q).map_add a b)
      }
    | 2 => { toFun := fun _ => (koszulObj q).zero, map_add := fun _ _ => ((koszulObj q).zero_add _).symm }
    | _ + 3 => { toFun := fun _ => (), map_add := fun _ _ => rfl }
  dv := fun p q => match p with
    | 0 => koszulD q
    | 1 => {
        toFun := fun a => ((koszulD q).toFun a.1, (koszulD q).toFun a.2)
        map_add := fun a b => Prod.ext ((koszulD q).map_add _ _) ((koszulD q).map_add _ _)
      }
    | 2 => koszulD q
    | _ + 3 => { toFun := fun _ => (), map_add := fun _ _ => rfl }
  dh_dh := fun p q x => by
    cases p with
    | zero =>
        cases q with
        | zero =>
            dsimp only [koszulObj, f2SerAb] at x ⊢
            change f2SerAdd (mulX2 (mulY2 x)) (mulY2 (mulX2 x)) = f2SerZero
            rw [mulX2_mulY2]; exact f2SerAb.neg_add_cancel _
        | succ q1 =>
            cases q1 with
            | zero =>
                dsimp only [koszulObj, prodAb, f2SerAb] at x ⊢
                change (f2SerAdd (mulX2 (mulY2 x.1)) (mulY2 (mulX2 x.1)),
                  f2SerAdd (mulX2 (mulY2 x.2)) (mulY2 (mulX2 x.2))) = (f2SerZero, f2SerZero)
                apply Prod.ext
                · dsimp only; rw [mulX2_mulY2]; exact f2SerAb.neg_add_cancel _
                · dsimp only; rw [mulX2_mulY2]; exact f2SerAb.neg_add_cancel _
            | succ q2 =>
                cases q2 with
                | zero =>
                    dsimp only [koszulObj, f2SerAb] at x ⊢
                    change f2SerAdd (mulX2 (mulY2 x)) (mulY2 (mulX2 x)) = f2SerZero
                    rw [mulX2_mulY2]; exact f2SerAb.neg_add_cancel _
                | succ _ => rfl
    | succ p1 =>
        cases p1 with
        | zero =>
            exact Prod.ext (abHom_map_zero (koszulMul mulY2 mulY2_add q))
              (abHom_map_zero (koszulMul mulX2 mulX2_add q))
        | succ p2 => cases p2 <;> rfl
  dv_dv := fun p q x => by
    cases p with
    | zero => exact koszulD_d q x
    | succ p1 =>
        cases p1 with
        | zero => exact Prod.ext (koszulD_d q x.1) (koszulD_d q x.2)
        | succ p2 => cases p2 with | zero => exact koszulD_d q x | succ _ => rfl
  dh_dv := fun p q x => by
    have hcommX : ∀ q y, (koszulMul mulX2 mulX2_add q).toFun ((koszulD q).toFun y) =
        (koszulD q).toFun ((koszulMul mulX2 mulX2_add (q + 1)).toFun y) :=
      koszulMul_comm_D mulX2 mulX2_add (fun _ => rfl) (fun a => by dsimp only [mulX2]; rw [mulX_mulY, mulX_mulY])
    have hcommY : ∀ q y, (koszulMul mulY2 mulY2_add q).toFun ((koszulD q).toFun y) =
        (koszulD q).toFun ((koszulMul mulY2 mulY2_add (q + 1)).toFun y) :=
      koszulMul_comm_D mulY2 mulY2_add (fun a => by dsimp only [mulY2]; rw [← mulX_mulY, ← mulX_mulY]) (fun _ => rfl)
    cases p with
    | zero =>
        dsimp only
        rw [(koszulD q).map_add, hcommX, hcommY]
        exact koszulObj_add_self q _
    | succ p1 =>
        cases p1 with
        | zero =>
            dsimp only [prodAb]
            apply Prod.ext
            · dsimp only; rw [hcommY]; exact koszulObj_add_self q _
            · dsimp only; rw [hcommX]; exact koszulObj_add_self q _
        | succ p2 =>
            cases p2 with
            | zero => dsimp only; rw [abHom_map_zero, (koszulObj q).zero_add]
            | succ _ => rfl
  leftEdge := leftEdge2
  rightEdge := rightEdgeIJ
  augV := fun p => match p with
    | 0 => { toFun := fun f => f 0 0, map_add := fun _ _ => rfl }
    | 1 => { toFun := fun a => (a.1 0 0, a.2 0 0), map_add := fun _ _ => rfl }
    | 2 => { toFun := fun f => f 0 0, map_add := fun _ _ => rfl }
    | _ + 3 => { toFun := fun _ => (), map_add := fun _ _ => rfl }
  augH := fun q => match q with
    | 0 => { toFun := fun (f : F2Ser) (i j : Fin 2) => f i.val j.val, map_add := fun _ _ => rfl }
    | 1 => { toFun := fun (p : F2Ser × F2Ser) => (fun (i j : Fin 2) => p.1 i.val j.val, fun (i j : Fin 2) => p.2 i.val j.val), map_add := fun _ _ => rfl }
    | 2 => { toFun := fun (f : F2Ser) (i j : Fin 2) => f i.val j.val, map_add := fun _ _ => rfl }
    | _ + 3 => { toFun := fun _ => (), map_add := fun _ _ => rfl }
  augV_dv := fun p x => by
    cases p with | zero => rfl | succ p1 => cases p1 with | zero => rfl | succ p2 => cases p2 <;> rfl
  augV_comm := fun p x => by
    cases p with | zero => rfl | succ p1 => cases p1 with | zero => rfl | succ p2 => cases p2 <;> rfl
  augH_dh := fun q x => by
    cases q with
    | zero =>
        funext i j; match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => rfl | ⟨0, _⟩, ⟨1, _⟩ => rfl | ⟨1, _⟩, ⟨0, _⟩ => rfl | ⟨1, _⟩, ⟨1, _⟩ => rfl
    | succ q1 =>
        cases q1 with
        | zero =>
            apply Prod.ext <;> (funext i j; match i, j with
              | ⟨0, _⟩, ⟨0, _⟩ => rfl | ⟨0, _⟩, ⟨1, _⟩ => rfl | ⟨1, _⟩, ⟨0, _⟩ => rfl | ⟨1, _⟩, ⟨1, _⟩ => rfl)
        | succ q2 =>
            cases q2 with
            | zero =>
                funext i j; match i, j with
                | ⟨0, _⟩, ⟨0, _⟩ => rfl | ⟨0, _⟩, ⟨1, _⟩ => rfl | ⟨1, _⟩, ⟨0, _⟩ => rfl | ⟨1, _⟩, ⟨1, _⟩ => rfl
            | succ _ => rfl
  augH_comm := fun q x => by
    cases q with
    | zero =>
        funext i j; match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => rfl | ⟨0, _⟩, ⟨1, _⟩ => rfl | ⟨1, _⟩, ⟨0, _⟩ => rfl | ⟨1, _⟩, ⟨1, _⟩ => rfl
    | succ q1 =>
        cases q1 with
        | zero =>
            apply Prod.ext
            · funext i j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
            · funext i j; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
        | succ q2 => cases q2 <;> rfl

/-- Exactness proofs for `dcI`, `dcJ`, `dcIJ`. -/
private theorem koszul_col_exact :
    (∀ b : Bool, ∃ f : F2Ser, f 0 0 = b) ∧
    (∀ f : F2Ser, f 0 0 = false → ∃ p : F2Ser × F2Ser, (koszulD 0).toFun p = f) ∧
    (∀ q x, (koszulD q).toFun x = (koszulObj q).zero → ∃ y, (koszulD (q + 1)).toFun y = x) := by
  refine ⟨fun b => ⟨fun _ _ => b, rfl⟩, koszul_exact_0, ?_⟩
  intro q x hx
  cases q with
  | zero => exact koszul_exact_1 x hx
  | succ q1 =>
      cases q1 with
      | zero => exact koszul_exact_2 x hx
      | succ _ => exact ⟨(), rfl⟩

private theorem dcI_colsExact : ColsExact dcI := by
  refine ⟨?_, ?_, ?_⟩
  · intro p a; cases p with | zero => exact koszul_col_exact.1 a | succ p1 => cases p1 with | zero => exact koszul_col_exact.1 a | succ _ => exact ⟨(), rfl⟩
  · intro p x hx; cases p with | zero => exact koszul_col_exact.2.1 x hx | succ p1 => cases p1 with | zero => exact koszul_col_exact.2.1 x hx | succ _ => exact ⟨(), rfl⟩
  · intro p q x hx; cases p with | zero => exact koszul_col_exact.2.2 q x hx | succ p1 => cases p1 with | zero => exact koszul_col_exact.2.2 q x hx | succ _ => exact ⟨(), rfl⟩

private theorem dcJ_colsExact : ColsExact dcJ := by
  refine ⟨?_, ?_, ?_⟩
  · intro p a; cases p with | zero => exact koszul_col_exact.1 a | succ p1 => cases p1 with | zero => exact koszul_col_exact.1 a | succ _ => exact ⟨(), rfl⟩
  · intro p x hx; cases p with | zero => exact koszul_col_exact.2.1 x hx | succ p1 => cases p1 with | zero => exact koszul_col_exact.2.1 x hx | succ _ => exact ⟨(), rfl⟩
  · intro p q x hx; cases p with | zero => exact koszul_col_exact.2.2 q x hx | succ p1 => cases p1 with | zero => exact koszul_col_exact.2.2 q x hx | succ _ => exact ⟨(), rfl⟩

private theorem dcIJ_colsExact : ColsExact dcIJ := by
  refine ⟨?_, ?_, ?_⟩
  · intro p a
    cases p with
    | zero => exact koszul_col_exact.1 a
    | succ p1 =>
        cases p1 with
        | zero =>
            rcases koszul_col_exact.1 a.1 with ⟨x1, hx1⟩
            rcases koszul_col_exact.1 a.2 with ⟨x2, hx2⟩
            exact ⟨(x1, x2), Prod.ext hx1 hx2⟩
        | succ p2 => cases p2 with | zero => exact koszul_col_exact.1 a | succ _ => exact ⟨(), rfl⟩
  · intro p x hx
    cases p with
    | zero => exact koszul_col_exact.2.1 x hx
    | succ p1 =>
        cases p1 with
        | zero =>
            rcases koszul_col_exact.2.1 x.1 (congrArg Prod.fst hx) with ⟨y1, hy1⟩
            rcases koszul_col_exact.2.1 x.2 (congrArg Prod.snd hx) with ⟨y2, hy2⟩
            exact ⟨(y1, y2), Prod.ext hy1 hy2⟩
        | succ p2 => cases p2 with | zero => exact koszul_col_exact.2.1 x hx | succ _ => exact ⟨(), rfl⟩
  · intro p q x hx
    cases p with
    | zero => exact koszul_col_exact.2.2 q x hx
    | succ p1 =>
        cases p1 with
        | zero =>
            rcases koszul_col_exact.2.2 q x.1 (congrArg Prod.fst hx) with ⟨y1, hy1⟩
            rcases koszul_col_exact.2.2 q x.2 (congrArg Prod.snd hx) with ⟨y2, hy2⟩
            exact ⟨(y1, y2), Prod.ext hy1 hy2⟩
        | succ p2 => cases p2 with | zero => exact koszul_col_exact.2.2 q x hx | succ _ => exact ⟨(), rfl⟩

private theorem dcI_rowsExact : RowsExact dcI := by
  refine ⟨?_, ?_, ?_⟩
  · intro q b
    let lift (f : Fin 2 → Nat → Bool) : F2Ser := fun i j => if h : i < 2 then f ⟨i, h⟩ j else false
    have hlift : ∀ f, (fun (i : Fin 2) j => lift f i.val j) = f := fun f => by
      funext i j; dsimp only [lift]; simp [i.isLt]
    cases q with
    | zero => exact ⟨lift b, hlift b⟩
    | succ q1 =>
        cases q1 with
        | zero => exact ⟨(lift b.1, lift b.2), Prod.ext (hlift b.1) (hlift b.2)⟩
        | succ q2 => cases q2 with | zero => exact ⟨lift b, hlift b⟩ | succ _ => exact ⟨(), rfl⟩
  · intro q x hx
    cases q with
    | zero => exact exact_x2_0 x hx
    | succ q1 =>
        cases q1 with
        | zero =>
            rcases exact_x2_0 x.1 (congrArg Prod.fst hx) with ⟨y1, hy1⟩
            rcases exact_x2_0 x.2 (congrArg Prod.snd hx) with ⟨y2, hy2⟩
            exact ⟨(y1, y2), Prod.ext hy1 hy2⟩
        | succ q2 => cases q2 with | zero => exact exact_x2_0 x hx | succ _ => exact ⟨(), rfl⟩
  · intro p q x hx
    cases p with
    | zero =>
        cases q with
        | zero => exact ⟨(), (exact_x2_inj x hx).symm⟩
        | succ q1 =>
            cases q1 with
            | zero => exact ⟨(), Prod.ext (exact_x2_inj x.1 (congrArg Prod.fst hx)).symm
                (exact_x2_inj x.2 (congrArg Prod.snd hx)).symm⟩
            | succ q2 => cases q2 with | zero => exact ⟨(), (exact_x2_inj x hx).symm⟩ | succ _ => exact ⟨(), rfl⟩
    | succ _ => exact ⟨(), rfl⟩

private theorem dcJ_rowsExact : RowsExact dcJ := by
  refine ⟨?_, ?_, ?_⟩
  · intro q b
    let lift (f : Nat → Fin 2 → Bool) : F2Ser := fun i j => if h : j < 2 then f i ⟨j, h⟩ else false
    have hlift : ∀ f, (fun i (j : Fin 2) => lift f i j.val) = f := fun f => by
      funext i j; dsimp only [lift]; simp [j.isLt]
    cases q with
    | zero => exact ⟨lift b, hlift b⟩
    | succ q1 =>
        cases q1 with
        | zero => exact ⟨(lift b.1, lift b.2), Prod.ext (hlift b.1) (hlift b.2)⟩
        | succ q2 => cases q2 with | zero => exact ⟨lift b, hlift b⟩ | succ _ => exact ⟨(), rfl⟩
  · intro q x hx
    cases q with
    | zero => exact exact_y2_0 x hx
    | succ q1 =>
        cases q1 with
        | zero =>
            rcases exact_y2_0 x.1 (congrArg Prod.fst hx) with ⟨y1, hy1⟩
            rcases exact_y2_0 x.2 (congrArg Prod.snd hx) with ⟨y2, hy2⟩
            exact ⟨(y1, y2), Prod.ext hy1 hy2⟩
        | succ q2 => cases q2 with | zero => exact exact_y2_0 x hx | succ _ => exact ⟨(), rfl⟩
  · intro p q x hx
    cases p with
    | zero =>
        cases q with
        | zero => exact ⟨(), (exact_y2_inj x hx).symm⟩
        | succ q1 =>
            cases q1 with
            | zero => exact ⟨(), Prod.ext (exact_y2_inj x.1 (congrArg Prod.fst hx)).symm
                (exact_y2_inj x.2 (congrArg Prod.snd hx)).symm⟩
            | succ q2 => cases q2 with | zero => exact ⟨(), (exact_y2_inj x hx).symm⟩ | succ _ => exact ⟨(), rfl⟩
    | succ _ => exact ⟨(), rfl⟩

private theorem dcIJ_rowsExact : RowsExact dcIJ := by
  refine ⟨?_, ?_, ?_⟩
  · intro q b
    let lift (f : Fin 2 → Fin 2 → Bool) : F2Ser :=
      fun i j => if hi : i < 2 then if hj : j < 2 then f ⟨i, hi⟩ ⟨j, hj⟩ else false else false
    have hlift : ∀ f, (fun (i j : Fin 2) => lift f i.val j.val) = f := fun f => by
      funext i j; dsimp only [lift]; simp [i.isLt, j.isLt]
    cases q with
    | zero => exact ⟨lift b, hlift b⟩
    | succ q1 =>
        cases q1 with
        | zero => exact ⟨(lift b.1, lift b.2), Prod.ext (hlift b.1) (hlift b.2)⟩
        | succ q2 => cases q2 with | zero => exact ⟨lift b, hlift b⟩ | succ _ => exact ⟨(), rfl⟩
  · intro q x hx
    cases q with
    | zero => exact exact_x2y2_0 x hx
    | succ q1 =>
        cases q1 with
        | zero =>
            rcases exact_x2y2_0 x.1 (congrArg Prod.fst hx) with ⟨y1, hy1⟩
            rcases exact_x2y2_0 x.2 (congrArg Prod.snd hx) with ⟨y2, hy2⟩
            exact ⟨((y1.1, y2.1), (y1.2, y2.2)), Prod.ext hy1 hy2⟩
        | succ q2 => cases q2 with | zero => exact exact_x2y2_0 x hx | succ _ => exact ⟨((), ()), rfl⟩
  · intro p q x hx
    cases p with
    | zero =>
        cases q with
        | zero => exact exact_x2y2_1 x hx
        | succ q1 =>
            cases q1 with
            | zero =>
                rcases exact_x2y2_1 (x.1.1, x.2.1) (congrArg Prod.fst hx) with ⟨c1, hc1⟩
                rcases exact_x2y2_1 (x.1.2, x.2.2) (congrArg Prod.snd hx) with ⟨c2, hc2⟩
                refine ⟨(c1, c2), ?_⟩
                dsimp only [dcIJ, koszulObj, prodAb, f2SerAb, koszulMul] at x ⊢
                apply Prod.ext <;> (apply Prod.ext <;> dsimp only)
                · exact congrArg Prod.fst hc1
                · exact congrArg Prod.fst hc2
                · exact congrArg Prod.snd hc1
                · exact congrArg Prod.snd hc2
            | succ q2 => cases q2 with | zero => exact exact_x2y2_1 x hx | succ _ => exact ⟨(), rfl⟩
    | succ p1 =>
        cases p1 with
        | zero =>
            cases q with
            | zero => exact ⟨(), (exact_x2y2_2 x hx).symm⟩
            | succ q1 =>
                cases q1 with
                | zero =>
                    have h1 : (mulY2 x.1, mulX2 x.1) = (f2SerZero, f2SerZero) :=
                      Prod.ext (congrArg (fun t => t.1.1) hx) (congrArg (fun t => t.2.1) hx)
                    have h2 : (mulY2 x.2, mulX2 x.2) = (f2SerZero, f2SerZero) :=
                      Prod.ext (congrArg (fun t => t.1.2) hx) (congrArg (fun t => t.2.2) hx)
                    exact ⟨(), Prod.ext (exact_x2y2_2 x.1 h1).symm (exact_x2y2_2 x.2 h2).symm⟩
                | succ q2 => cases q2 with | zero => exact ⟨(), (exact_x2y2_2 x hx).symm⟩ | succ _ => exact ⟨(), rfl⟩
        | succ _ => exact ⟨(), rfl⟩

/-- Koszul exterior product on `koszulObj q1 × koszulObj q2 → koszulObj (q1 + q2)`. -/
private def koszulWedge : ∀ q1 q2, (koszulObj q1).Carrier → (koszulObj q2).Carrier → (koszulObj (q1 + q2)).Carrier
  | 0, 0, a, b => serMul a b
  | 0, 1, a, b => (serMul a b.1, serMul a b.2)
  | 0, 2, a, b => serMul a b
  | 1, 0, a, b => (serMul a.1 b, serMul a.2 b)
  | 1, 1, a, b => f2SerAdd (serMul a.1 b.2) (serMul a.2 b.1)
  | 2, 0, a, b => serMul a b
  | q1, q2, _, _ => (koszulObj (q1 + q2)).zero

private theorem koszulWedge_add_left : ∀ q1 q2 x1 x2 y,
    koszulWedge q1 q2 ((koszulObj q1).add x1 x2) y =
      (koszulObj (q1 + q2)).add (koszulWedge q1 q2 x1 y) (koszulWedge q1 q2 x2 y)
  | 0, 0, x1, x2, y => serMul_add_left x1 x2 y
  | 0, 1, x1, x2, y => Prod.ext (serMul_add_left x1 x2 y.1) (serMul_add_left x1 x2 y.2)
  | 0, 2, x1, x2, y => serMul_add_left x1 x2 y
  | 1, 0, x1, x2, y => Prod.ext (serMul_add_left x1.1 x2.1 y) (serMul_add_left x1.2 x2.2 y)
  | 1, 1, x1, x2, y => by
      dsimp only [koszulObj, prodAb, f2SerAb] at x1 x2 y ⊢
      change f2SerAdd (serMul (f2SerAdd x1.1 x2.1) y.2) (serMul (f2SerAdd x1.2 x2.2) y.1) =
        f2SerAdd (f2SerAdd (serMul x1.1 y.2) (serMul x1.2 y.1)) (f2SerAdd (serMul x2.1 y.2) (serMul x2.2 y.1))
      rw [serMul_add_left, serMul_add_left]
      exact ab_add_four f2SerAb _ _ _ _
  | 2, 0, x1, x2, y => serMul_add_left x1 x2 y
  | 0, _ + 3, _, _, _ => rfl
  | 1, k + 2, _, _, _ => ((koszulObj (1 + (k + 2))).zero_add _).symm
  | 2, k + 1, _, _, _ => ((koszulObj (2 + (k + 1))).zero_add _).symm
  | k + 3, q2, _, _, _ => ((koszulObj (k + 3 + q2)).zero_add _).symm

private theorem koszulWedge_add_right : ∀ q1 q2 x y1 y2,
    koszulWedge q1 q2 x ((koszulObj q2).add y1 y2) =
      (koszulObj (q1 + q2)).add (koszulWedge q1 q2 x y1) (koszulWedge q1 q2 x y2)
  | 0, 0, x, y1, y2 => serMul_add_right x y1 y2
  | 0, 1, x, y1, y2 => Prod.ext (serMul_add_right x y1.1 y2.1) (serMul_add_right x y1.2 y2.2)
  | 0, 2, x, y1, y2 => serMul_add_right x y1 y2
  | 1, 0, x, y1, y2 => Prod.ext (serMul_add_right x.1 y1 y2) (serMul_add_right x.2 y1 y2)
  | 1, 1, x, y1, y2 => by
      dsimp only [koszulObj, prodAb, f2SerAb] at x y1 y2 ⊢
      change f2SerAdd (serMul x.1 (f2SerAdd y1.2 y2.2)) (serMul x.2 (f2SerAdd y1.1 y2.1)) =
        f2SerAdd (f2SerAdd (serMul x.1 y1.2) (serMul x.2 y1.1)) (f2SerAdd (serMul x.1 y2.2) (serMul x.2 y2.1))
      rw [serMul_add_right, serMul_add_right]
      exact ab_add_four f2SerAb _ _ _ _
  | 2, 0, x, y1, y2 => serMul_add_right x y1 y2
  | 0, _ + 3, _, _, _ => rfl
  | 1, k + 2, _, _, _ => ((koszulObj (1 + (k + 2))).zero_add _).symm
  | 2, k + 1, _, _, _ => ((koszulObj (2 + (k + 1))).zero_add _).symm
  | k + 3, q2, _, _, _ => ((koszulObj (k + 3 + q2)).zero_add _).symm

private theorem koszulWedge_mulX2_left : ∀ q1 q2 x y,
    koszulWedge q1 q2 ((koszulMul mulX2 mulX2_add q1).toFun x) y =
      (koszulMul mulX2 mulX2_add (q1 + q2)).toFun (koszulWedge q1 q2 x y)
  | 0, 0, x, y => serMul_mulX2_left x y
  | 0, 1, x, y => Prod.ext (serMul_mulX2_left x y.1) (serMul_mulX2_left x y.2)
  | 0, 2, x, y => serMul_mulX2_left x y
  | 1, 0, x, y => Prod.ext (serMul_mulX2_left x.1 y) (serMul_mulX2_left x.2 y)
  | 1, 1, x, y => by
      dsimp only [koszulObj, prodAb, f2SerAb] at x y ⊢
      change f2SerAdd (serMul (mulX2 x.1) y.2) (serMul (mulX2 x.2) y.1) =
        mulX2 (f2SerAdd (serMul x.1 y.2) (serMul x.2 y.1))
      rw [serMul_mulX2_left, serMul_mulX2_left, mulX2_add]
  | 2, 0, x, y => serMul_mulX2_left x y
  | 0, _ + 3, _, _ => rfl
  | 1, k + 2, _, _ => (abHom_map_zero (koszulMul mulX2 mulX2_add (1 + (k + 2)))).symm
  | 2, k + 1, _, _ => (abHom_map_zero (koszulMul mulX2 mulX2_add (2 + (k + 1)))).symm
  | k + 3, q2, _, _ => (abHom_map_zero (koszulMul mulX2 mulX2_add (k + 3 + q2))).symm

private theorem koszulWedge_mulY2_right : ∀ q1 q2 x y,
    koszulWedge q1 q2 x ((koszulMul mulY2 mulY2_add q2).toFun y) =
      (koszulMul mulY2 mulY2_add (q1 + q2)).toFun (koszulWedge q1 q2 x y)
  | 0, 0, x, y => serMul_mulY2_right x y
  | 0, 1, x, y => Prod.ext (serMul_mulY2_right x y.1) (serMul_mulY2_right x y.2)
  | 0, 2, x, y => serMul_mulY2_right x y
  | 1, 0, x, y => Prod.ext (serMul_mulY2_right x.1 y) (serMul_mulY2_right x.2 y)
  | 1, 1, x, y => by
      dsimp only [koszulObj, prodAb, f2SerAb] at x y ⊢
      change f2SerAdd (serMul x.1 (mulY2 y.2)) (serMul x.2 (mulY2 y.1)) =
        mulY2 (f2SerAdd (serMul x.1 y.2) (serMul x.2 y.1))
      rw [serMul_mulY2_right, serMul_mulY2_right, mulY2_add]
  | 2, 0, x, y => serMul_mulY2_right x y
  | 0, _ + 3, _, _ => rfl
  | 1, k + 2, _, _ => (abHom_map_zero (koszulMul mulY2 mulY2_add (1 + (k + 2)))).symm
  | 2, k + 1, _, _ => (abHom_map_zero (koszulMul mulY2 mulY2_add (2 + (k + 1)))).symm
  | k + 3, q2, _, _ => (abHom_map_zero (koszulMul mulY2 mulY2_add (k + 3 + q2))).symm

private theorem koszulWedge_dv_zero_left : ∀ q2 x y,
    (koszulD q2).toFun (castObj dcIJ (rfl : 0 = 0) (Nat.zero_add (q2 + 1)) (koszulWedge 0 (q2 + 1) x y)) =
      castObj dcIJ (rfl : 0 = 0) (Nat.zero_add q2) (koszulWedge 0 q2 x ((koszulD q2).toFun y))
  | 0, x, y => by
      dsimp only [koszulObj, prodAb, f2SerAb] at x y ⊢
      change f2SerAdd (mulX (serMul x y.1)) (mulY (serMul x y.2)) = serMul x (f2SerAdd (mulX y.1) (mulY y.2))
      rw [serMul_add_right, serMul_mulX_right, serMul_mulY_right]
  | 1, x, y => by
      dsimp only [koszulObj, prodAb, f2SerAb] at x y ⊢
      change (mulY (serMul x y), mulX (serMul x y)) = (serMul x (mulY y), serMul x (mulX y))
      exact Prod.ext (serMul_mulY_right x y).symm (serMul_mulX_right x y).symm
  | 2, x, _ => by
      dsimp only [koszulObj, f2SerAb] at x ⊢
      change f2SerZero = serMul x f2SerZero
      exact (abHom_map_zero { toFun := fun g => serMul x g, map_add := fun a b => serMul_add_right x a b : AbHom f2SerAb f2SerAb }).symm
  | _ + 3, _, _ => rfl

private theorem koszulWedge_dv_zero_right : ∀ q1 x y,
    (koszulD q1).toFun (koszulWedge (q1 + 1) 0 x y) =
      koszulWedge q1 0 ((koszulD q1).toFun x) y
  | 0, x, y => by
      dsimp only [koszulObj, prodAb, f2SerAb] at x y ⊢
      change f2SerAdd (mulX (serMul x.1 y)) (mulY (serMul x.2 y)) = serMul (f2SerAdd (mulX x.1) (mulY x.2)) y
      rw [serMul_add_left, serMul_mulX_left, serMul_mulY_left]
  | 1, x, y => by
      dsimp only [koszulObj, prodAb, f2SerAb] at x y ⊢
      change (mulY (serMul x y), mulX (serMul x y)) = (serMul (mulY x) y, serMul (mulX x) y)
      exact Prod.ext (serMul_mulY_left x y).symm (serMul_mulX_left x y).symm
  | 2, _, y => by
      dsimp only [koszulObj, f2SerAb] at y ⊢
      change f2SerZero = serMul f2SerZero y
      exact (abHom_map_zero { toFun := fun f => serMul f y, map_add := fun a b => serMul_add_left a b y : AbHom f2SerAb f2SerAb }).symm
  | _ + 3, _, _ => rfl

private theorem koszulWedge_dv_pos : ∀ q1 q2 x y,
    (koszulD (q1 + q2 + 1)).toFun (castObj dcIJ (rfl : 0 = 0) (by omega : (q1 + 1) + (q2 + 1) = q1 + q2 + 1 + 1)
        (koszulWedge (q1 + 1) (q2 + 1) x y)) =
      (koszulObj (q1 + q2 + 1)).add
        (koszulWedge q1 (q2 + 1) ((koszulD q1).toFun x) y)
        (castObj dcIJ (rfl : 0 = 0) (by omega : q1 + 1 + q2 = q1 + q2 + 1) (koszulWedge (q1 + 1) q2 x ((koszulD q2).toFun y)))
  | 0, 0, x, y => by
      dsimp only [koszulObj, prodAb, f2SerAb] at x y
      change (mulY (f2SerAdd (serMul x.1 y.2) (serMul x.2 y.1)),
          mulX (f2SerAdd (serMul x.1 y.2) (serMul x.2 y.1))) =
        (f2SerAdd (serMul (f2SerAdd (mulX x.1) (mulY x.2)) y.1) (serMul x.1 (f2SerAdd (mulX y.1) (mulY y.2))),
          f2SerAdd (serMul (f2SerAdd (mulX x.1) (mulY x.2)) y.2) (serMul x.2 (f2SerAdd (mulX y.1) (mulY y.2))))
      apply Prod.ext
      · dsimp only
        rw [mulY_add, ← serMul_mulY_right, ← serMul_mulY_left, serMul_add_left, serMul_add_right,
          serMul_mulX_left, serMul_mulX_right]
        funext i j
        dsimp only [f2SerAdd]
        cases mulX (serMul x.1 y.1) i j <;> cases serMul (mulY x.2) y.1 i j <;>
          cases serMul x.1 (mulY y.2) i j <;> rfl
      · dsimp only
        rw [mulX_add, ← serMul_mulX_left, ← serMul_mulX_right, serMul_add_left, serMul_add_right,
          serMul_mulY_left, serMul_mulY_right]
        funext i j
        dsimp only [f2SerAdd]
        cases serMul (mulX x.1) y.2 i j <;> cases mulY (serMul x.2 y.2) i j <;>
          cases serMul x.2 (mulX y.1) i j <;> rfl
  | 0, 1, x, y => by
      dsimp only [koszulObj, prodAb, f2SerAb] at x y
      change f2SerZero = f2SerAdd (serMul (f2SerAdd (mulX x.1) (mulY x.2)) y)
        (f2SerAdd (serMul x.1 (mulX y)) (serMul x.2 (mulY y)))
      rw [serMul_add_left, serMul_mulX_left, serMul_mulY_left, serMul_mulX_right, serMul_mulY_right]
      funext i j
      dsimp only [f2SerAdd, f2SerZero]
      cases mulX (serMul x.1 y) i j <;> cases mulY (serMul x.2 y) i j <;> rfl
  | 1, 0, x, y => by
      dsimp only [koszulObj, prodAb, f2SerAb] at x y
      change f2SerZero = f2SerAdd (f2SerAdd (serMul (mulY x) y.2) (serMul (mulX x) y.1))
        (serMul x (f2SerAdd (mulX y.1) (mulY y.2)))
      rw [serMul_add_right, serMul_mulX_left, serMul_mulY_left, serMul_mulX_right, serMul_mulY_right]
      funext i j
      dsimp only [f2SerAdd, f2SerZero]
      cases mulX (serMul x y.1) i j <;> cases mulY (serMul x y.2) i j <;> rfl
  | 0, _ + 2, _, _ => rfl
  | 1, k + 1, _, _ => by
      change (dcIJ.dv 0 (1 + (k + 1) + 1)).toFun (castObj dcIJ (rfl : 0 = 0) _ (dcIJ.obj 0 _).zero) =
        (dcIJ.obj 0 (1 + (k + 1) + 1)).add (dcIJ.obj 0 _).zero (castObj dcIJ (rfl : 0 = 0) _ (dcIJ.obj 0 _).zero)
      rw [castObj_zero, castObj_zero, abHom_map_zero, (dcIJ.obj 0 _).zero_add]
  | 2, q2, _, _ => by
      change (dcIJ.dv 0 (2 + q2 + 1)).toFun (castObj dcIJ (rfl : 0 = 0) _ (dcIJ.obj 0 _).zero) =
        (dcIJ.obj 0 (2 + q2 + 1)).add (dcIJ.obj 0 _).zero (castObj dcIJ (rfl : 0 = 0) _ (dcIJ.obj 0 _).zero)
      rw [castObj_zero, castObj_zero, abHom_map_zero, (dcIJ.obj 0 _).zero_add]
  | k + 3, q2, _, _ => by
      change (dcIJ.dv 0 (k + 3 + q2 + 1)).toFun (castObj dcIJ (rfl : 0 = 0) _ (dcIJ.obj 0 _).zero) =
        (dcIJ.obj 0 (k + 3 + q2 + 1)).add (dcIJ.obj 0 _).zero (castObj dcIJ (rfl : 0 = 0) _ (dcIJ.obj 0 _).zero)
      rw [castObj_zero, castObj_zero, abHom_map_zero, (dcIJ.obj 0 _).zero_add]

/-- Sign action is the identity on every object of `dcIJ` (characteristic 2). -/
private theorem dcIJ_signAct_id (p q m : Nat) (x : (dcIJ.obj p q).Carrier) :
    signAct (dcIJ.obj p q) m x = x := by
  dsimp only [signAct]
  split
  · rfl
  · cases p with
    | zero => cases q with | zero => rfl | succ q1 => cases q1 with | zero => rfl | succ q2 => cases q2 <;> rfl
    | succ p1 =>
        cases p1 with
        | zero => cases q with | zero => rfl | succ q1 => cases q1 with | zero => rfl | succ q2 => cases q2 <;> rfl
        | succ p2 =>
            cases p2 with
            | zero => cases q with | zero => rfl | succ q1 => cases q1 with | zero => rfl | succ q2 => cases q2 <;> rfl
            | succ _ => rfl

/-- Bilinear pairing `dcI × dcJ → dcIJ`. -/
private def pairingIJ : DoubleComplexPairing dcI dcJ dcIJ where
  mul := fun p1 q1 p2 q2 x y => match p1, p2, x, y with
    | 0, 0, x, y => koszulWedge q1 q2 x y
    | 1, 0, x, y => (koszulWedge q1 q2 x y, (koszulObj (q1 + q2)).zero)
    | 0, 1, x, y => ((koszulObj (q1 + q2)).zero, koszulWedge q1 q2 x y)
    | 1, 1, x, y => koszulWedge q1 q2 x y
    | p1, p2, _, _ => (dcIJ.obj (p1 + p2) (q1 + q2)).zero
  mulA := fun p1 p2 a b => match p1, p2, a, b with
    | 0, 0, a, b => a && b
    | 1, 0, a, b => (a && b, false)
    | 0, 1, a, b => (false, a && b)
    | 1, 1, a, b => a && b
    | p1, p2, _, _ => (dcIJ.leftEdge.obj (p1 + p2)).zero
  mulB := fun q1 q2 u v => match q1, q2, u, v with
    | 0, 0, u, v => qMul u v
    | 0, 1, u, v => (qMul u v.1, qMul u v.2)
    | 0, 2, u, v => qMul u v
    | 1, 0, u, v => (qMul u.1 v, qMul u.2 v)
    | 1, 1, u, v => qxyAb.add (qMul u.1 v.2) (qMul u.2 v.1)
    | 2, 0, u, v => qMul u v
    | q1, q2, _, _ => (dcIJ.rightEdge.obj (q1 + q2)).zero
  mul_add_left := fun p1 q1 p2 q2 x1 x2 y => by
    cases p1 with
    | zero =>
        cases p2 with
        | zero => exact koszulWedge_add_left q1 q2 x1 x2 y
        | succ p2' => cases p2' with
          | zero => exact Prod.ext ((koszulObj (q1 + q2)).zero_add _).symm (koszulWedge_add_left q1 q2 x1 x2 y)
          | succ p2'' => exact ((dcIJ.obj (0 + (p2'' + 2)) (q1 + q2)).zero_add _).symm
    | succ p1' =>
        cases p1' with
        | zero =>
            cases p2 with
            | zero => exact Prod.ext (koszulWedge_add_left q1 q2 x1 x2 y) ((koszulObj (q1 + q2)).zero_add _).symm
            | succ p2' => cases p2' with
              | zero => exact koszulWedge_add_left q1 q2 x1 x2 y
              | succ p2'' => exact ((dcIJ.obj (1 + (p2'' + 2)) (q1 + q2)).zero_add _).symm
        | succ p1'' => exact ((dcIJ.obj ((p1'' + 2) + p2) (q1 + q2)).zero_add _).symm
  mul_add_right := fun p1 q1 p2 q2 x y1 y2 => by
    cases p1 with
    | zero =>
        cases p2 with
        | zero => exact koszulWedge_add_right q1 q2 x y1 y2
        | succ p2' => cases p2' with
          | zero => exact Prod.ext ((koszulObj (q1 + q2)).zero_add _).symm (koszulWedge_add_right q1 q2 x y1 y2)
          | succ p2'' => exact ((dcIJ.obj (0 + (p2'' + 2)) (q1 + q2)).zero_add _).symm
    | succ p1' =>
        cases p1' with
        | zero =>
            cases p2 with
            | zero => exact Prod.ext (koszulWedge_add_right q1 q2 x y1 y2) ((koszulObj (q1 + q2)).zero_add _).symm
            | succ p2' => cases p2' with
              | zero => exact koszulWedge_add_right q1 q2 x y1 y2
              | succ p2'' => exact ((dcIJ.obj (1 + (p2'' + 2)) (q1 + q2)).zero_add _).symm
        | succ p1'' => exact ((dcIJ.obj ((p1'' + 2) + p2) (q1 + q2)).zero_add _).symm
  leibniz_dh_pos := fun p1 q1 p2 q2 x y => by
    rw [dcIJ_signAct_id]
    cases p1 with
    | zero =>
        cases p2 with
        | zero =>
            dsimp only [dcIJ, dcI, dcJ] at x y ⊢
            change ((koszulMul mulY2 mulY2_add (q1 + q2)).toFun (koszulWedge q1 q2 x y),
              (koszulMul mulX2 mulX2_add (q1 + q2)).toFun (koszulWedge q1 q2 x y)) =
              ((koszulObj (q1 + q2)).add (koszulObj (q1 + q2)).zero
                (koszulWedge q1 q2 x ((koszulMul mulY2 mulY2_add q2).toFun y)),
              (koszulObj (q1 + q2)).add (koszulWedge q1 q2 ((koszulMul mulX2 mulX2_add q1).toFun x) y)
                (koszulObj (q1 + q2)).zero)
            exact Prod.ext
              (by rw [koszulWedge_mulY2_right, (koszulObj (q1 + q2)).zero_add])
              (by rw [koszulWedge_mulX2_left, ab_add_zero])
        | succ p2' =>
            cases p2' with
            | zero =>
                dsimp only [dcIJ, dcI, dcJ] at x y ⊢
                change (koszulObj (q1 + q2)).zero =
                  (koszulObj (q1 + q2)).add (koszulObj (q1 + q2)).zero (koszulWedge q1 q2 x (koszulObj q2).zero)
                rw [(koszulObj (q1 + q2)).zero_add]
                exact (abHom_map_zero { toFun := fun b => koszulWedge q1 q2 x b, map_add := fun a b => koszulWedge_add_right q1 q2 x a b : AbHom (koszulObj q2) (koszulObj (q1 + q2)) }).symm
            | succ _ =>
                change (dcIJ.dh _ _).toFun (castObj dcIJ _ _ (dcIJ.obj _ _).zero) =
                  (dcIJ.obj _ _).add (dcIJ.obj _ _).zero (castObj dcIJ _ _ (dcIJ.obj _ _).zero)
                rw [castObj_zero, castObj_zero, abHom_map_zero, (dcIJ.obj _ _).zero_add]
    | succ p1' =>
        cases p1' with
        | zero =>
            cases p2 with
            | zero =>
                dsimp only [dcIJ, dcI, dcJ] at x y ⊢
                change (koszulObj (q1 + q2)).zero =
                  (koszulObj (q1 + q2)).add (koszulWedge q1 q2 (koszulObj q1).zero y) (koszulObj (q1 + q2)).zero
                rw [ab_add_zero]
                exact (abHom_map_zero { toFun := fun a => koszulWedge q1 q2 a y, map_add := fun a b => koszulWedge_add_left q1 q2 a b y : AbHom (koszulObj q1) (koszulObj (q1 + q2)) }).symm
            | succ _ =>
                change (dcIJ.dh _ _).toFun (castObj dcIJ _ _ (dcIJ.obj _ _).zero) =
                  (dcIJ.obj _ _).add (dcIJ.obj _ _).zero (castObj dcIJ _ _ (dcIJ.obj _ _).zero)
                rw [castObj_zero, castObj_zero, abHom_map_zero, (dcIJ.obj _ _).zero_add]
        | succ _ =>
            change (dcIJ.dh _ _).toFun (castObj dcIJ _ _ (dcIJ.obj _ _).zero) =
              (dcIJ.obj _ _).add (dcIJ.obj _ _).zero (castObj dcIJ _ _ (dcIJ.obj _ _).zero)
            rw [castObj_zero, castObj_zero, abHom_map_zero, (dcIJ.obj _ _).zero_add]
  leibniz_dh_zero_left := fun q1 p2 q2 x y => by
    rw [dcIJ_signAct_id]
    cases p2 with
    | zero =>
        dsimp only [dcIJ, dcI, dcJ] at x y ⊢
        change (koszulObj (q1 + q2)).add ((koszulMul mulX2 mulX2_add (q1 + q2)).toFun (koszulObj (q1 + q2)).zero)
          ((koszulMul mulY2 mulY2_add (q1 + q2)).toFun (koszulWedge q1 q2 x y)) =
          koszulWedge q1 q2 x ((koszulMul mulY2 mulY2_add q2).toFun y)
        rw [abHom_map_zero, (koszulObj (q1 + q2)).zero_add, koszulWedge_mulY2_right]
    | succ p2' =>
        cases p2' with
        | zero =>
            dsimp only [dcIJ, dcI, dcJ] at x y ⊢
            change ((koszulMul mulY2 mulY2_add (q1 + q2)).toFun (koszulObj (q1 + q2)).zero,
              (koszulMul mulX2 mulX2_add (q1 + q2)).toFun (koszulObj (q1 + q2)).zero) =
              ((koszulObj (q1 + q2)).zero, koszulWedge q1 q2 x (koszulObj q2).zero)
            exact Prod.ext (abHom_map_zero _) (by
              dsimp only
              rw [abHom_map_zero]
              exact (abHom_map_zero { toFun := fun b => koszulWedge q1 q2 x b, map_add := fun a b => koszulWedge_add_right q1 q2 x a b : AbHom (koszulObj q2) (koszulObj (q1 + q2)) }).symm)
        | succ _ =>
            change (dcIJ.dh _ _).toFun (castObj dcIJ _ _ (dcIJ.obj _ _).zero) = castObj dcIJ _ _ (dcIJ.obj _ _).zero
            rw [castObj_zero, castObj_zero, abHom_map_zero]
  leibniz_dh_zero_right := fun p1 q1 q2 x y => by
    cases p1 with
    | zero =>
        dsimp only [dcIJ, dcI, dcJ] at x y ⊢
        change (koszulObj (q1 + q2)).add ((koszulMul mulX2 mulX2_add (q1 + q2)).toFun (koszulWedge q1 q2 x y))
          ((koszulMul mulY2 mulY2_add (q1 + q2)).toFun (koszulObj (q1 + q2)).zero) =
          koszulWedge q1 q2 ((koszulMul mulX2 mulX2_add q1).toFun x) y
        rw [abHom_map_zero, ab_add_zero, koszulWedge_mulX2_left]
    | succ p1' =>
        cases p1' with
        | zero =>
            dsimp only [dcIJ, dcI, dcJ] at x y ⊢
            change ((koszulMul mulY2 mulY2_add (q1 + q2)).toFun (koszulObj (q1 + q2)).zero,
              (koszulMul mulX2 mulX2_add (q1 + q2)).toFun (koszulObj (q1 + q2)).zero) =
              (koszulWedge q1 q2 (koszulObj q1).zero y, (koszulObj (q1 + q2)).zero)
            exact Prod.ext (by
              dsimp only
              rw [abHom_map_zero]
              exact (abHom_map_zero { toFun := fun a => koszulWedge q1 q2 a y, map_add := fun a b => koszulWedge_add_left q1 q2 a b y : AbHom (koszulObj q1) (koszulObj (q1 + q2)) }).symm)
              (abHom_map_zero _)
        | succ _ =>
            change (dcIJ.dh _ _).toFun (dcIJ.obj _ _).zero = (dcIJ.obj _ _).zero
            exact abHom_map_zero _
  leibniz_dv_pos := fun p1 q1 p2 q2 x y => by
    rw [dcIJ_signAct_id]
    have hcast_prod : ∀ {a b : Nat} (h : a = b) (u : (koszulObj a).Carrier) (v : (koszulObj a).Carrier),
        castObj dcIJ (rfl : 1 = 1) h (u, v) = (castObj dcIJ (rfl : 0 = 0) h u, castObj dcIJ (rfl : 0 = 0) h v) := by
      intro a b h u v; subst h; rfl
    cases p1 with
    | zero =>
        cases p2 with
        | zero => exact koszulWedge_dv_pos q1 q2 x y
        | succ p2' => cases p2' with
          | zero =>
              have h1 := hcast_prod (by omega : (q1 + 1) + (q2 + 1) = q1 + q2 + 1 + 1)
                (koszulObj ((q1 + 1) + (q2 + 1))).zero (koszulWedge (q1 + 1) (q2 + 1) x y)
              have h2 := hcast_prod (by omega : q1 + 1 + q2 = q1 + q2 + 1)
                (koszulObj (q1 + 1 + q2)).zero (koszulWedge (q1 + 1) q2 x ((koszulD q2).toFun y))
              dsimp only [dcI, dcJ] at x y
              change ((koszulD (q1 + q2 + 1)).toFun (castObj dcIJ (rfl : 1 = 1) (by omega : (q1 + 1) + (q2 + 1) = q1 + q2 + 1 + 1)
                    ((koszulObj ((q1 + 1) + (q2 + 1))).zero, koszulWedge (q1 + 1) (q2 + 1) x y)).1,
                  (koszulD (q1 + q2 + 1)).toFun (castObj dcIJ (rfl : 1 = 1) (by omega : (q1 + 1) + (q2 + 1) = q1 + q2 + 1 + 1)
                    ((koszulObj ((q1 + 1) + (q2 + 1))).zero, koszulWedge (q1 + 1) (q2 + 1) x y)).2) =
                ((koszulObj (q1 + q2 + 1)).add (koszulObj (q1 + q2 + 1)).zero
                    (castObj dcIJ (rfl : 1 = 1) (by omega : q1 + 1 + q2 = q1 + q2 + 1)
                      ((koszulObj (q1 + 1 + q2)).zero, koszulWedge (q1 + 1) q2 x ((koszulD q2).toFun y))).1,
                  (koszulObj (q1 + q2 + 1)).add (koszulWedge q1 (q2 + 1) ((koszulD q1).toFun x) y)
                    (castObj dcIJ (rfl : 1 = 1) (by omega : q1 + 1 + q2 = q1 + q2 + 1)
                      ((koszulObj (q1 + 1 + q2)).zero, koszulWedge (q1 + 1) q2 x ((koszulD q2).toFun y))).2)
              rw [h1, h2]
              apply Prod.ext
              · change (dcIJ.dv 0 (q1 + q2 + 1)).toFun (castObj dcIJ (rfl : 0 = 0) _ (dcIJ.obj 0 _).zero) = (dcIJ.obj 0 (q1 + q2 + 1)).add (dcIJ.obj 0 _).zero (castObj dcIJ (rfl : 0 = 0) _ (dcIJ.obj 0 _).zero); rw [castObj_zero, castObj_zero, abHom_map_zero, (dcIJ.obj 0 _).zero_add]
              · exact koszulWedge_dv_pos q1 q2 x y
          | succ _ =>
              change (dcIJ.dv _ _).toFun (castObj dcIJ _ _ (dcIJ.obj _ _).zero) =
                (dcIJ.obj _ _).add (dcIJ.obj _ _).zero (castObj dcIJ _ _ (dcIJ.obj _ _).zero)
              rw [castObj_zero, castObj_zero, abHom_map_zero, (dcIJ.obj _ _).zero_add]
    | succ p1' =>
        cases p1' with
        | zero =>
            cases p2 with
            | zero =>
                have h1 := hcast_prod (by omega : (q1 + 1) + (q2 + 1) = q1 + q2 + 1 + 1)
                  (koszulWedge (q1 + 1) (q2 + 1) x y) (koszulObj ((q1 + 1) + (q2 + 1))).zero
                have h2 := hcast_prod (by omega : q1 + 1 + q2 = q1 + q2 + 1)
                  (koszulWedge (q1 + 1) q2 x ((koszulD q2).toFun y)) (koszulObj (q1 + 1 + q2)).zero
                dsimp only [dcI, dcJ] at x y
                change ((koszulD (q1 + q2 + 1)).toFun (castObj dcIJ (rfl : 1 = 1) (by omega : (q1 + 1) + (q2 + 1) = q1 + q2 + 1 + 1)
                      (koszulWedge (q1 + 1) (q2 + 1) x y, (koszulObj ((q1 + 1) + (q2 + 1))).zero)).1,
                    (koszulD (q1 + q2 + 1)).toFun (castObj dcIJ (rfl : 1 = 1) (by omega : (q1 + 1) + (q2 + 1) = q1 + q2 + 1 + 1)
                      (koszulWedge (q1 + 1) (q2 + 1) x y, (koszulObj ((q1 + 1) + (q2 + 1))).zero)).2) =
                  ((koszulObj (q1 + q2 + 1)).add (koszulWedge q1 (q2 + 1) ((koszulD q1).toFun x) y)
                      (castObj dcIJ (rfl : 1 = 1) (by omega : q1 + 1 + q2 = q1 + q2 + 1)
                        (koszulWedge (q1 + 1) q2 x ((koszulD q2).toFun y), (koszulObj (q1 + 1 + q2)).zero)).1,
                    (koszulObj (q1 + q2 + 1)).add (koszulObj (q1 + q2 + 1)).zero
                      (castObj dcIJ (rfl : 1 = 1) (by omega : q1 + 1 + q2 = q1 + q2 + 1)
                        (koszulWedge (q1 + 1) q2 x ((koszulD q2).toFun y), (koszulObj (q1 + 1 + q2)).zero)).2)
                rw [h1, h2]
                apply Prod.ext
                · exact koszulWedge_dv_pos q1 q2 x y
                · change (dcIJ.dv 0 (q1 + q2 + 1)).toFun (castObj dcIJ (rfl : 0 = 0) _ (dcIJ.obj 0 _).zero) = (dcIJ.obj 0 (q1 + q2 + 1)).add (dcIJ.obj 0 _).zero (castObj dcIJ (rfl : 0 = 0) _ (dcIJ.obj 0 _).zero); rw [castObj_zero, castObj_zero, abHom_map_zero, (dcIJ.obj 0 _).zero_add]
            | succ p2' => cases p2' with
              | zero => exact koszulWedge_dv_pos q1 q2 x y
              | succ _ =>
                  change (dcIJ.dv _ _).toFun (castObj dcIJ _ _ (dcIJ.obj _ _).zero) =
                    (dcIJ.obj _ _).add (dcIJ.obj _ _).zero (castObj dcIJ _ _ (dcIJ.obj _ _).zero)
                  rw [castObj_zero, castObj_zero, abHom_map_zero, (dcIJ.obj _ _).zero_add]
        | succ _ =>
            change (dcIJ.dv _ _).toFun (castObj dcIJ _ _ (dcIJ.obj _ _).zero) =
              (dcIJ.obj _ _).add (dcIJ.obj _ _).zero (castObj dcIJ _ _ (dcIJ.obj _ _).zero)
            rw [castObj_zero, castObj_zero, abHom_map_zero, (dcIJ.obj _ _).zero_add]
  leibniz_dv_zero_left := fun p1 p2 q2 x y => by
    rw [dcIJ_signAct_id]
    have hcast_prod : ∀ {a b : Nat} (h : a = b) (u : (koszulObj a).Carrier) (v : (koszulObj a).Carrier),
        castObj dcIJ (rfl : 1 = 1) h (u, v) = (castObj dcIJ (rfl : 0 = 0) h u, castObj dcIJ (rfl : 0 = 0) h v) := by
      intro a b h u v; subst h; rfl
    cases p1 with
    | zero =>
        cases p2 with
        | zero => exact koszulWedge_dv_zero_left q2 x y
        | succ p2' => cases p2' with
          | zero =>
              have h1 := hcast_prod (Nat.zero_add (q2 + 1)) (koszulObj (0 + (q2 + 1))).zero (koszulWedge 0 (q2 + 1) x y)
              have h2 := hcast_prod (Nat.zero_add q2) (koszulObj (0 + q2)).zero (koszulWedge 0 q2 x ((koszulD q2).toFun y))
              dsimp only [dcI, dcJ] at x y
              change ((koszulD q2).toFun (castObj dcIJ (rfl : 1 = 1) (Nat.zero_add (q2 + 1))
                    ((koszulObj (0 + (q2 + 1))).zero, koszulWedge 0 (q2 + 1) x y)).1,
                  (koszulD q2).toFun (castObj dcIJ (rfl : 1 = 1) (Nat.zero_add (q2 + 1))
                    ((koszulObj (0 + (q2 + 1))).zero, koszulWedge 0 (q2 + 1) x y)).2) =
                castObj dcIJ (rfl : 1 = 1) (Nat.zero_add q2) ((koszulObj (0 + q2)).zero, koszulWedge 0 q2 x ((koszulD q2).toFun y))
              rw [h1, h2]
              exact Prod.ext (by change (dcIJ.dv 0 q2).toFun (castObj dcIJ (rfl : 0 = 0) _ (dcIJ.obj 0 _).zero) = castObj dcIJ (rfl : 0 = 0) _ (dcIJ.obj 0 _).zero; rw [castObj_zero, castObj_zero, abHom_map_zero])
                (koszulWedge_dv_zero_left q2 x y)
          | succ _ =>
              change (dcIJ.dv _ _).toFun (castObj dcIJ _ _ (dcIJ.obj _ _).zero) = castObj dcIJ _ _ (dcIJ.obj _ _).zero
              rw [castObj_zero, castObj_zero, abHom_map_zero]
    | succ p1' =>
        cases p1' with
        | zero =>
            cases p2 with
            | zero =>
                have h1 := hcast_prod (Nat.zero_add (q2 + 1)) (koszulWedge 0 (q2 + 1) x y) (koszulObj (0 + (q2 + 1))).zero
                have h2 := hcast_prod (Nat.zero_add q2) (koszulWedge 0 q2 x ((koszulD q2).toFun y)) (koszulObj (0 + q2)).zero
                dsimp only [dcI, dcJ] at x y
                change ((koszulD q2).toFun (castObj dcIJ (rfl : 1 = 1) (Nat.zero_add (q2 + 1))
                      (koszulWedge 0 (q2 + 1) x y, (koszulObj (0 + (q2 + 1))).zero)).1,
                    (koszulD q2).toFun (castObj dcIJ (rfl : 1 = 1) (Nat.zero_add (q2 + 1))
                      (koszulWedge 0 (q2 + 1) x y, (koszulObj (0 + (q2 + 1))).zero)).2) =
                  castObj dcIJ (rfl : 1 = 1) (Nat.zero_add q2) (koszulWedge 0 q2 x ((koszulD q2).toFun y), (koszulObj (0 + q2)).zero)
                rw [h1, h2]
                exact Prod.ext (koszulWedge_dv_zero_left q2 x y)
                  (by change (dcIJ.dv 0 q2).toFun (castObj dcIJ (rfl : 0 = 0) _ (dcIJ.obj 0 _).zero) = castObj dcIJ (rfl : 0 = 0) _ (dcIJ.obj 0 _).zero; rw [castObj_zero, castObj_zero, abHom_map_zero])
            | succ p2' => cases p2' with
              | zero => exact koszulWedge_dv_zero_left q2 x y
              | succ _ =>
                  change (dcIJ.dv _ _).toFun (castObj dcIJ _ _ (dcIJ.obj _ _).zero) = castObj dcIJ _ _ (dcIJ.obj _ _).zero
                  rw [castObj_zero, castObj_zero, abHom_map_zero]
        | succ _ =>
            change (dcIJ.dv _ _).toFun (castObj dcIJ _ _ (dcIJ.obj _ _).zero) = castObj dcIJ _ _ (dcIJ.obj _ _).zero
            rw [castObj_zero, castObj_zero, abHom_map_zero]
  leibniz_dv_zero_right := fun p1 q1 p2 x y => by
    cases p1 with
    | zero =>
        cases p2 with
        | zero => exact koszulWedge_dv_zero_right q1 x y
        | succ p2' => cases p2' with
          | zero =>
              dsimp only [dcIJ, dcI, dcJ] at x y ⊢
              exact Prod.ext (abHom_map_zero (koszulD q1)) (koszulWedge_dv_zero_right q1 x y)
          | succ _ =>
              change (dcIJ.dv _ _).toFun (dcIJ.obj _ _).zero = (dcIJ.obj _ _).zero
              exact abHom_map_zero _
    | succ p1' =>
        cases p1' with
        | zero =>
            cases p2 with
            | zero =>
                dsimp only [dcIJ, dcI, dcJ] at x y ⊢
                exact Prod.ext (koszulWedge_dv_zero_right q1 x y) (abHom_map_zero (koszulD q1))
            | succ p2' => cases p2' with
              | zero => exact koszulWedge_dv_zero_right q1 x y
              | succ _ =>
                  change (dcIJ.dv _ _).toFun (dcIJ.obj _ _).zero = (dcIJ.obj _ _).zero
                  exact abHom_map_zero _
        | succ _ =>
            change (dcIJ.dv _ _).toFun (dcIJ.obj _ _).zero = (dcIJ.obj _ _).zero
            exact abHom_map_zero _
  augV_mul := fun p1 p2 x y => by
    have h00 : ∀ a b : F2Ser, serMul a b 0 0 = (a 0 0 && b 0 0) := fun a b => by
      dsimp only [serMul, xorSum]; simp
    cases p1 with
    | zero =>
        cases p2 with
        | zero => exact h00 x y
        | succ p2' => cases p2' with
          | zero => exact Prod.ext rfl (h00 x y)
          | succ _ => change (dcIJ.augV _).toFun (dcIJ.obj _ 0).zero = (dcIJ.leftEdge.obj _).zero; exact abHom_map_zero _
    | succ p1' =>
        cases p1' with
        | zero =>
            cases p2 with
            | zero => exact Prod.ext (h00 x y) rfl
            | succ p2' => cases p2' with
              | zero => exact h00 x y
              | succ _ => change (dcIJ.augV _).toFun (dcIJ.obj _ 0).zero = (dcIJ.leftEdge.obj _).zero; exact abHom_map_zero _
        | succ _ => change (dcIJ.augV _).toFun (dcIJ.obj _ 0).zero = (dcIJ.leftEdge.obj _).zero; exact abHom_map_zero _
  augH_mul := fun q1 q2 x y => by
    cases q1 with
    | zero =>
        cases q2 with
        | zero => exact (qMul_aug x y).symm
        | succ q2' => cases q2' with
          | zero => exact Prod.ext (qMul_aug x y.1).symm (qMul_aug x y.2).symm
          | succ q2'' => cases q2'' with
            | zero => exact (qMul_aug x y).symm
            | succ _ => change (dcIJ.augH _).toFun (dcIJ.obj 0 _).zero = (dcIJ.rightEdge.obj _).zero; exact abHom_map_zero _
    | succ q1' =>
        cases q1' with
        | zero =>
            cases q2 with
            | zero => exact Prod.ext (qMul_aug x.1 y).symm (qMul_aug x.2 y).symm
            | succ q2' => cases q2' with
              | zero =>
                  dsimp only [dcI, dcJ, koszulObj, prodAb, f2SerAb] at x y
                  change (fun (i j : Fin 2) => f2SerAdd (serMul x.1 y.2) (serMul x.2 y.1) i.val j.val) =
                    qxyAb.add (qMul (fun i j => x.1 i.val j) (fun i j => y.2 i j.val))
                      (qMul (fun i j => x.2 i.val j) (fun i j => y.1 i j.val))
                  funext i j
                  dsimp only [qxyAb, f2SerAdd]
                  rw [qMul_aug, qMul_aug]
              | succ _ => change (dcIJ.augH _).toFun (dcIJ.obj 0 _).zero = (dcIJ.rightEdge.obj _).zero; exact abHom_map_zero _
        | succ q1'' =>
            cases q1'' with
            | zero => cases q2 with
              | zero => exact (qMul_aug x y).symm
              | succ _ => change (dcIJ.augH _).toFun (dcIJ.obj 0 _).zero = (dcIJ.rightEdge.obj _).zero; exact abHom_map_zero _
            | succ _ => change (dcIJ.augH _).toFun (dcIJ.obj 0 _).zero = (dcIJ.rightEdge.obj _).zero; exact abHom_map_zero _

/-- Explicit power series `1`, `x`, `y` in `F_2[[x, y]]`. -/
private def serOne : F2Ser := fun i j => match i, j with | 0, 0 => true | _, _ => false
private def serX : F2Ser := mulX serOne
private def serY : F2Ser := mulY serOne

/-- Explicit degree-1 zig-zag in `dcI`: `z1_{1,0} = 1`, `z1_{0,1} = (x, 0)`. -/
private def zzI : ZigZag dcI 1 where
  entry := fun p q h => match p, q, h with
    | 0, 0, h => by omega
    | 1, 0, _ => serOne
    | 0, 1, _ => (serX, f2SerZero)
    | 1, 1, h => by omega
    | _ + 2, _, h => by omega
    | _, _ + 2, h => by omega
  zz_eq := fun p q h1 h2 => by
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst hp; subst hq
    funext i j
    cases i with
    | zero => cases j <;> rfl
    | succ i => cases i with
      | zero => cases j <;> rfl
      | succ i => cases i with
        | zero => cases j <;> rfl
        | succ _ => cases j <;> rfl

/-- Explicit degree-1 zig-zag in `dcJ`: `z2_{1,0} = 1`, `z2_{0,1} = (0, y)`. -/
private def zzJ : ZigZag dcJ 1 where
  entry := fun p q h => match p, q, h with
    | 0, 0, h => by omega
    | 1, 0, _ => serOne
    | 0, 1, _ => (f2SerZero, serY)
    | 1, 1, h => by omega
    | _ + 2, _, h => by omega
    | _, _ + 2, h => by omega
  zz_eq := fun p q h1 h2 => by
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst hp; subst hq
    funext i j
    cases j with
    | zero => cases i <;> rfl
    | succ j => cases j with
      | zero => cases i <;> rfl
      | succ j => cases j with
        | zero => cases i <;> rfl
        | succ _ => cases i <;> rfl

private theorem part4_witness :
    ∃ (D1 D2 D12 : AugDoubleComplex) (P : DoubleComplexPairing D1 D2 D12)
      (z1 : ZigZag D1 1) (z2 : ZigZag D2 1) (z12 : ZigZag D12 2)
      (hb1 : IsCycle D1.rightEdge 1 (rightEnd z1))
      (hb2 : IsCycle D2.rightEdge 1 (rightEnd z2))
      (hb12 : IsCycle D12.rightEdge 2 (rightEnd z12)),
      RowsExact D1 ∧ ColsExact D1 ∧ IsMinimal D1.leftEdge ∧
      RowsExact D2 ∧ ColsExact D2 ∧ IsMinimal D2.leftEdge ∧
      RowsExact D12 ∧ ColsExact D12 ∧ IsMinimal D12.leftEdge ∧
      leftEnd z12 = P.mulA 1 1 (leftEnd z1) (leftEnd z2) ∧
      rightEnd z12 = P.mulB 1 1 (rightEnd z1) (rightEnd z2) ∧
      mkHomology D1.rightEdge 1 ⟨rightEnd z1, hb1⟩ ≠ homologyZero D1.rightEdge 1 ∧
      mkHomology D2.rightEdge 1 ⟨rightEnd z2, hb2⟩ ≠ homologyZero D2.rightEdge 1 ∧
      mkHomology D12.rightEdge 2 ⟨rightEnd z12, hb12⟩ ≠ homologyZero D12.rightEdge 2 := by
  rcases part3_product pairingIJ 1 1 zzI zzJ with ⟨zzIJ, hLeftIJ, hRightIJ⟩
  have hb1 : IsCycle dcI.rightEdge 1 (rightEnd zzI) := rightEnd_isCycle zzI
  have hb2 : IsCycle dcJ.rightEdge 1 (rightEnd zzJ) := rightEnd_isCycle zzJ
  have hb12 : IsCycle dcIJ.rightEdge 2 (rightEnd zzIJ) := rightEnd_isCycle zzIJ
  refine ⟨dcI, dcJ, dcIJ, pairingIJ, zzI, zzJ, zzIJ, hb1, hb2, hb12,
    dcI_rowsExact, dcI_colsExact, leftEdge1_minimal,
    dcJ_rowsExact, dcJ_colsExact, leftEdge1_minimal,
    dcIJ_rowsExact, dcIJ_colsExact, leftEdge2_minimal,
    hLeftIJ, hRightIJ, ?_, ?_, ?_⟩
  · -- `[rightEnd zzI] ≠ 0` in `H_1(K_• ⊗ R/(x²))`
    intro heq
    rcases (mkHomology_eq_iff dcI.rightEdge 1 _ _).mp heq with ⟨c, hc⟩
    have h1 := congrFun (congrFun (congrArg Prod.fst hc) ⟨1, by decide⟩) 0
    dsimp only [dcI, rightEdgeI, mulY_qx, prodAb, qxAb, rightEnd, zzI, serX, mulX, serOne] at h1
    cases h1
  · -- `[rightEnd zzJ] ≠ 0` in `H_1(K_• ⊗ R/(y²))`
    intro heq
    rcases (mkHomology_eq_iff dcJ.rightEdge 1 _ _).mp heq with ⟨c, hc⟩
    have h1 := congrFun (congrFun (congrArg Prod.snd hc) 0) ⟨1, by decide⟩
    dsimp only [dcJ, rightEdgeJ, mulX_qy, prodAb, qyAb, rightEnd, zzJ, serY, mulY, serOne] at h1
    cases h1
  · -- `[rightEnd zzIJ] ≠ 0` in `H_2(K_• ⊗ R/(x², y²))`
    intro heq
    rcases (mkHomology_eq_iff dcIJ.rightEdge 2 _ _).mp heq with ⟨_, hc⟩
    dsimp only at hc
    rw [hRightIJ] at hc
    have h1 := congrFun (congrFun hc ⟨1, by decide⟩) ⟨1, by decide⟩
    dsimp only [dcIJ, rightEdgeIJ, pairingIJ, qxyAb, qMul, xorSum, rightEnd, zzI, zzJ,
      serX, serY, mulX, mulY, serOne, f2SerZero] at h1
    cases h1

end OMA.P_mo_389177

theorem OMA.solution : type_of% @OMA.S_mo_389177.main :=
  ⟨OMA.P_mo_389177.part1_balancing,
   OMA.P_mo_389177.part2_minimal,
   fun _ _ _ P m n z1 z2 => OMA.P_mo_389177.part3_product P m n z1 z2,
   OMA.P_mo_389177.part4_witness⟩
