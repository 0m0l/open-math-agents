import OMAStatements.S_mo_503893

namespace OMA.S_mo_503893

/-! ### Helper Lemmas on AbelianGrp -/

private lemma ab_add_zero (G : AbelianGrp) (a : G.carrier) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

private lemma ab_neg_add (G : AbelianGrp) (a : G.carrier) : G.add (G.neg a) a = G.zero := by
  rw [G.add_comm, G.add_neg_cancel]

private lemma ab_add_left_cancel (G : AbelianGrp) {a b c : G.carrier} (h : G.add a b = G.add a c) :
    b = c := by
  have h1 := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, ← G.add_assoc, ab_neg_add, G.zero_add, G.zero_add] at h1
  exact h1

private lemma ab_neg_zero (G : AbelianGrp) : G.neg G.zero = G.zero := by
  have h := G.add_neg_cancel G.zero
  rw [G.zero_add] at h
  exact h

private lemma ab_neg_add_dist (G : AbelianGrp) (a b : G.carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  apply ab_add_left_cancel G (a := G.add a b)
  rw [G.add_neg_cancel, G.add_assoc, ← G.add_assoc b, G.add_comm b (G.neg a),
      G.add_assoc (G.neg a), G.add_neg_cancel, ab_add_zero, G.add_neg_cancel]

private lemma zsmul_add (G : AbelianGrp) (r : Nat) (a b : G.carrier) :
    zsmul G r (G.add a b) = G.add (zsmul G r a) (zsmul G r b) := by
  induction r with
  | zero => simp only [zsmul, G.zero_add]
  | succ k ih =>
    simp only [zsmul, ih]
    rw [G.add_assoc, G.add_assoc]
    congr 1
    rw [← G.add_assoc, G.add_comm (zsmul G k b) a, G.add_assoc]

private lemma zsmul_neg (G : AbelianGrp) (r : Nat) (a : G.carrier) :
    zsmul G r (G.neg a) = G.neg (zsmul G r a) := by
  induction r with
  | zero => simp only [zsmul, ab_neg_zero]
  | succ k ih => simp only [zsmul, ih, ab_neg_add_dist]

/-! ### Pillar 1: Fiber Constancy, Surjectivity, and Albanese Universal Property -/

private lemma pillar1 (C : VarCat) (D : ModuliDetData C) :
    (∀ (A : C.Obj), C.IsAbelian A → ∀ (f : C.Hom D.M A) (x y : C.pt D.M),
      C.eval D.det x = C.eval D.det y → C.eval f x = C.eval f y) ∧
    (∀ p : C.pt D.P, ∃ x : C.pt D.M, C.eval D.det x = p) ∧
    IsAlbanese C D.det := by
  have hslice_const : ∀ (A : C.Obj), C.IsAbelian A → ∀ (f : C.Hom D.M A)
      (m : D.Jgrp.carrier) (e1 e2 : C.pt D.F),
      C.eval f (D.cover e1 m) = C.eval f (D.cover e2 m) := by
    intro A hA f m e1 e2
    rcases D.slice_hom m with ⟨s, hs⟩
    have h := C.ratConn_to_abelian_const D.F_ratConn hA (C.comp f s) e1 e2
    rw [C.eval_comp, C.eval_comp, hs, hs] at h
    exact h
  have hfiber : ∀ (A : C.Obj), C.IsAbelian A → ∀ (f : C.Hom D.M A) (x y : C.pt D.M),
      C.eval D.det x = C.eval D.det y → C.eval f x = C.eval f y := by
    intro A hA f x y hdet
    rcases D.cover_surj x with ⟨e1, m1, rfl⟩
    rcases D.cover_surj y with ⟨e2, m2, rfl⟩
    rw [D.det_cover, D.det_cover] at hdet
    have hz : zsmul D.Jgrp D.rank m1 = zsmul D.Jgrp D.rank m2 := by
      have h1 := congrArg D.shiftInv hdet
      rw [D.shift_left, D.shift_left] at h1
      exact h1
    let xi := D.Jgrp.add m2 (D.Jgrp.neg m1)
    have hxi : IsTorsion D.Jgrp D.rank xi := by
      dsimp only [IsTorsion, xi]
      rw [zsmul_add, zsmul_neg, hz, D.Jgrp.add_neg_cancel]
    have hm2 : D.Jgrp.add m1 xi = m2 := by
      dsimp only [xi]
      rw [D.Jgrp.add_comm m2 (D.Jgrp.neg m1), ← D.Jgrp.add_assoc,
          D.Jgrp.add_neg_cancel, D.Jgrp.zero_add]
    calc C.eval f (D.cover e1 m1)
        = C.eval f (D.cover (D.twistF xi e1) (D.Jgrp.add m1 xi)) := by
          rw [D.cover_torsion e1 m1 xi hxi]
      _ = C.eval f (D.cover (D.twistF xi e1) m2) := by rw [hm2]
      _ = C.eval f (D.cover e2 m2) := hslice_const A hA f m2 (D.twistF xi e1) e2
  have hsurj : ∀ p : C.pt D.P, ∃ x : C.pt D.M, C.eval D.det x = p := by
    intro p
    rcases D.divisible_r (D.shiftInv p) with ⟨m, hm⟩
    exact ⟨D.cover D.baseFiber m, by rw [D.det_cover, hm, D.shift_right]⟩
  refine ⟨hfiber, hsurj, D.P_abelian, ?_⟩
  intro A hA f
  constructor
  · have htors : ∀ (m xi : D.Jgrp.carrier), IsTorsion D.Jgrp D.rank xi →
        C.eval f (D.cover D.baseFiber (D.Jgrp.add m xi)) = C.eval f (D.cover D.baseFiber m) := by
      intro m xi hxi
      calc C.eval f (D.cover D.baseFiber (D.Jgrp.add m xi))
          = C.eval f (D.cover (D.twistF xi D.baseFiber) (D.Jgrp.add m xi)) :=
            hslice_const A hA f (D.Jgrp.add m xi) D.baseFiber (D.twistF xi D.baseFiber)
        _ = C.eval f (D.cover D.baseFiber m) := by rw [D.cover_torsion _ m xi hxi]
    rcases D.descend_isogeny A hA f (hslice_const A hA f) htors with ⟨g, hg⟩
    refine ⟨g, C.hom_ext (fun x => ?_)⟩
    rcases D.cover_surj x with ⟨e, m, rfl⟩
    rw [C.eval_comp, D.det_cover, hg m]
    exact hslice_const A hA f m D.baseFiber e
  · intro g1 g2 h1 h2
    apply C.hom_ext
    intro p
    rcases hsurj p with ⟨x, rfl⟩
    have h1' := congrArg (fun h => C.eval h x) h1
    have h2' := congrArg (fun h => C.eval h x) h2
    rw [C.eval_comp] at h1' h2'
    exact h1'.trans h2'.symm

/-! ### Pillar 2: Functorial Commutative Isomorphism Square & Albanese Uniqueness -/

private lemma comp_assoc (C : VarCat) {W X Y Z : C.Obj}
    (h : C.Hom Y Z) (g : C.Hom X Y) (f : C.Hom W X) :
    C.comp h (C.comp g f) = C.comp (C.comp h g) f := by
  apply C.hom_ext
  intro x
  rw [C.eval_comp, C.eval_comp, C.eval_comp, C.eval_comp]

private lemma comp_id_left (C : VarCat) {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (C.id Y) f = f := by
  apply C.hom_ext; intro x; rw [C.eval_comp, C.eval_id]

private lemma comp_id_right (C : VarCat) {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp f (C.id X) = f := by
  apply C.hom_ext; intro x; rw [C.eval_comp, C.eval_id]

private lemma pillar2a (C : VarCat) {M1 P1 M2 P2 : C.Obj}
    (phi1 : C.Hom M1 P1) (phi2 : C.Hom M2 P2) (Phi1 : C.Hom M1 M2)
    (h1 : IsAlbanese C phi1) (h2 : IsAlbanese C phi2) (hiso : IsIso C Phi1) :
    ∃ Phi2 : C.Hom P1 P2,
      C.comp Phi2 phi1 = C.comp phi2 Phi1 ∧
      IsIso C Phi2 ∧
      ∀ Phi2' : C.Hom P1 P2, C.comp Phi2' phi1 = C.comp phi2 Phi1 → Phi2' = Phi2 := by
  rcases h1.2 P2 h2.1 (C.comp phi2 Phi1) with ⟨⟨Phi2, hPhi2⟩, hPhi2_uniq⟩
  rcases hiso with ⟨Psi1, hPsi1_l, hPsi1_r⟩
  rcases h2.2 P1 h1.1 (C.comp phi1 Psi1) with ⟨⟨Psi2, hPsi2⟩, _⟩
  have hl : C.comp Psi2 Phi2 = C.id P1 := by
    apply (h1.2 P1 h1.1 phi1).2
    · rw [← comp_assoc, hPhi2, comp_assoc, hPsi2, ← comp_assoc, hPsi1_l, comp_id_right]
    · exact comp_id_left C phi1
  have hr : C.comp Phi2 Psi2 = C.id P2 := by
    apply (h2.2 P2 h2.1 phi2).2
    · rw [← comp_assoc, hPsi2, comp_assoc, hPhi2, ← comp_assoc, hPsi1_r, comp_id_right]
    · exact comp_id_left C phi2
  exact ⟨Phi2, hPhi2, ⟨Psi2, hl, hr⟩, fun Phi2' h' => hPhi2_uniq Phi2' Phi2 h' hPhi2⟩

private lemma pillar2b (C : VarCat) {M P1 P2 : C.Obj}
    (phi1 : C.Hom M P1) (phi2 : C.Hom M P2)
    (h1 : IsAlbanese C phi1) (h2 : IsAlbanese C phi2) :
    ∃ Phi : C.Hom P1 P2,
      C.comp Phi phi1 = phi2 ∧
      IsIso C Phi ∧
      ∀ Phi' : C.Hom P1 P2, C.comp Phi' phi1 = phi2 → Phi' = Phi := by
  have hiso : IsIso C (C.id M) := ⟨C.id M, comp_id_left C _, comp_id_left C _⟩
  rcases pillar2a C phi1 phi2 (C.id M) h1 h2 hiso with ⟨Phi, hsq, hPhi_iso, huniq⟩
  rw [comp_id_right] at hsq
  refine ⟨Phi, hsq, hPhi_iso, fun Phi' h' => huniq Phi' (by rw [comp_id_right]; exact h')⟩

/-! ### Pillar 3: Concrete Rank-2 Realization (Dyadic Q/Z) & Abelian-Fiber Counterexample -/

private def qZero : QModZ := ⟨0, by decide, by decide⟩

private def qHalf : QModZ := ⟨⟨1, 2, by decide, by decide⟩, by decide, by decide⟩

private def dyRel (x y : Int × Nat) : Prop :=
  ((2 : Int) ^ (x.2 + y.2)) ∣ (x.1 * (2 : Int) ^ y.2 - y.1 * (2 : Int) ^ x.2)

private lemma pow2_pos (k : Nat) : (0 : Int) < (2 : Int) ^ k := by
  induction k with
  | zero => decide
  | succ m ih =>
    rw [Int.pow_succ]
    omega

private lemma pow2_add (a b : Nat) : (2 : Int) ^ (a + b) = (2 : Int) ^ a * (2 : Int) ^ b :=
  Int.pow_add 2 a b

private lemma dyRel_refl (x : Int × Nat) : dyRel x x := by
  dsimp only [dyRel]
  rw [Int.sub_self]
  exact Int.dvd_zero _

private lemma dyRel_symm {x y : Int × Nat} (h : dyRel x y) : dyRel y x := by
  dsimp only [dyRel] at h ⊢
  rw [Nat.add_comm y.2 x.2]
  have h1 : y.1 * (2 : Int) ^ x.2 - x.1 * (2 : Int) ^ y.2 =
      -(x.1 * (2 : Int) ^ y.2 - y.1 * (2 : Int) ^ x.2) := by omega
  rw [h1]
  exact Int.dvd_neg.mpr h

private lemma dyRel_trans {x y z : Int × Nat} (h1 : dyRel x y) (h2 : dyRel y z) : dyRel x z := by
  dsimp only [dyRel] at h1 h2 ⊢
  rcases h1 with ⟨q1, hq1⟩
  rcases h2 with ⟨q2, hq2⟩
  refine ⟨q1 + q2, ?_⟩
  have hmul : (2 : Int) ^ y.2 * (x.1 * (2 : Int) ^ z.2 - z.1 * (2 : Int) ^ x.2) =
      (2 : Int) ^ y.2 * ((2 : Int) ^ (x.2 + z.2) * (q1 + q2)) := by
    have ha : (2 : Int) ^ z.2 * (x.1 * (2 : Int) ^ y.2 - y.1 * (2 : Int) ^ x.2) +
              (2 : Int) ^ x.2 * (y.1 * (2 : Int) ^ z.2 - z.1 * (2 : Int) ^ y.2) =
              (2 : Int) ^ y.2 * (x.1 * (2 : Int) ^ z.2 - z.1 * (2 : Int) ^ x.2) := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have t1 : (2 : Int) ^ z.2 * (x.1 * (2 : Int) ^ y.2) = (2 : Int) ^ y.2 * (x.1 * (2 : Int) ^ z.2) := by
        rw [← Int.mul_assoc, Int.mul_comm ((2 : Int) ^ z.2) x.1, Int.mul_assoc,
            Int.mul_comm ((2 : Int) ^ z.2) ((2 : Int) ^ y.2), ← Int.mul_assoc, Int.mul_comm x.1, Int.mul_assoc]
      have t2 : (2 : Int) ^ z.2 * (y.1 * (2 : Int) ^ x.2) = (2 : Int) ^ x.2 * (y.1 * (2 : Int) ^ z.2) := by
        rw [← Int.mul_assoc, Int.mul_comm ((2 : Int) ^ z.2) y.1, Int.mul_assoc,
            Int.mul_comm ((2 : Int) ^ z.2) ((2 : Int) ^ x.2), ← Int.mul_assoc, Int.mul_comm y.1, Int.mul_assoc]
      have t3 : (2 : Int) ^ x.2 * (z.1 * (2 : Int) ^ y.2) = (2 : Int) ^ y.2 * (z.1 * (2 : Int) ^ x.2) := by
        rw [← Int.mul_assoc, Int.mul_comm ((2 : Int) ^ x.2) z.1, Int.mul_assoc,
            Int.mul_comm ((2 : Int) ^ x.2) ((2 : Int) ^ y.2), ← Int.mul_assoc, Int.mul_comm z.1, Int.mul_assoc]
      omega
    rw [← ha, hq1, hq2, Int.mul_add, Int.mul_add]
    have p1 : (2 : Int) ^ z.2 * ((2 : Int) ^ (x.2 + y.2) * q1) =
        (2 : Int) ^ y.2 * ((2 : Int) ^ (x.2 + z.2) * q1) := by
      rw [← Int.mul_assoc, ← Int.mul_assoc, ← pow2_add, ← pow2_add]
      have : z.2 + (x.2 + y.2) = y.2 + (x.2 + z.2) := by omega
      rw [this]
    have p2 : (2 : Int) ^ x.2 * ((2 : Int) ^ (y.2 + z.2) * q2) =
        (2 : Int) ^ y.2 * ((2 : Int) ^ (x.2 + z.2) * q2) := by
      rw [← Int.mul_assoc, ← Int.mul_assoc, ← pow2_add, ← pow2_add]
      have : x.2 + (y.2 + z.2) = y.2 + (x.2 + z.2) := by omega
      rw [this]
    rw [p1, p2]
  exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (pow2_pos y.2)) hmul

private def Dyadic : Type := Quot dyRel

private def dyAddRaw (x y : Int × Nat) : Int × Nat :=
  (x.1 * (2 : Int) ^ y.2 + y.1 * (2 : Int) ^ x.2, x.2 + y.2)

private def dyNegRaw (x : Int × Nat) : Int × Nat := (-x.1, x.2)

private lemma dyRel_add_left {x1 x2 : Int × Nat} (y : Int × Nat) (h : dyRel x1 x2) :
    dyRel (dyAddRaw x1 y) (dyAddRaw x2 y) := by
  dsimp only [dyRel, dyAddRaw] at h ⊢
  rcases h with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  have h1 : (x1.1 * (2 : Int) ^ y.2 + y.1 * (2 : Int) ^ x1.2) * (2 : Int) ^ (x2.2 + y.2) -
      (x2.1 * (2 : Int) ^ y.2 + y.1 * (2 : Int) ^ x2.2) * (2 : Int) ^ (x1.2 + y.2) =
      (2 : Int) ^ (y.2 + y.2) * (x1.1 * (2 : Int) ^ x2.2 - x2.1 * (2 : Int) ^ x1.2) := by
    rw [Int.add_mul, Int.add_mul, Int.mul_sub, pow2_add, pow2_add, pow2_add]
    have t1 : x1.1 * (2 : Int) ^ y.2 * ((2 : Int) ^ x2.2 * (2 : Int) ^ y.2) =
        (2 : Int) ^ y.2 * (2 : Int) ^ y.2 * (x1.1 * (2 : Int) ^ x2.2) := by ac_rfl
    have t2 : x2.1 * (2 : Int) ^ y.2 * ((2 : Int) ^ x1.2 * (2 : Int) ^ y.2) =
        (2 : Int) ^ y.2 * (2 : Int) ^ y.2 * (x2.1 * (2 : Int) ^ x1.2) := by ac_rfl
    have t3 : y.1 * (2 : Int) ^ x1.2 * ((2 : Int) ^ x2.2 * (2 : Int) ^ y.2) =
        y.1 * (2 : Int) ^ x2.2 * ((2 : Int) ^ x1.2 * (2 : Int) ^ y.2) := by
      rw [Int.mul_assoc y.1, Int.mul_assoc y.1, ← Int.mul_assoc ((2 : Int) ^ x1.2),
          ← Int.mul_assoc ((2 : Int) ^ x2.2), Int.mul_comm ((2 : Int) ^ x1.2) ((2 : Int) ^ x2.2)]
    omega
  rw [h1, hq, ← Int.mul_assoc, ← pow2_add]
  have he : y.2 + y.2 + (x1.2 + x2.2) = x1.2 + y.2 + (x2.2 + y.2) := by omega
  rw [he]

private lemma dyAddRaw_comm (x y : Int × Nat) : dyRel (dyAddRaw x y) (dyAddRaw y x) := by
  dsimp only [dyRel, dyAddRaw]
  rw [Int.add_comm (x.1 * (2 : Int) ^ y.2), Nat.add_comm y.2 x.2, Int.sub_self]
  exact Int.dvd_zero _

private def dyAdd : Dyadic → Dyadic → Dyadic :=
  Quot.lift
    (fun x => Quot.lift (fun y => Quot.mk dyRel (dyAddRaw x y)) (fun y1 y2 hy => by
      apply Quot.sound
      exact dyRel_trans (dyAddRaw_comm x y1) (dyRel_trans (dyRel_add_left x hy) (dyAddRaw_comm y2 x))))
    (fun x1 x2 hx => funext fun y => by
      induction y using Quot.ind with
      | _ y => exact Quot.sound (dyRel_add_left y hx))

private def dyNeg : Dyadic → Dyadic :=
  Quot.lift (fun x => Quot.mk dyRel (dyNegRaw x)) (fun x1 x2 hx => by
    apply Quot.sound
    dsimp only [dyRel, dyNegRaw] at hx ⊢
    have h1 : -x1.1 * (2 : Int) ^ x2.2 - -x2.1 * (2 : Int) ^ x1.2 =
        -(x1.1 * (2 : Int) ^ x2.2 - x2.1 * (2 : Int) ^ x1.2) := by
      rw [Int.neg_mul, Int.neg_mul]; omega
    rw [h1]
    exact Int.dvd_neg.mpr hx)

private def dyadicGrp : AbelianGrp where
  carrier := Dyadic
  zero := Quot.mk dyRel (0, 0)
  add := dyAdd
  neg := dyNeg
  add_assoc := fun a b c => by
    induction a using Quot.ind with
    | _ x => induction b using Quot.ind with
      | _ y => induction c using Quot.ind with
        | _ z =>
          apply Quot.sound
          dsimp only [dyRel, dyAddRaw]
          have h1 : ((x.1 * (2 : Int) ^ y.2 + y.1 * (2 : Int) ^ x.2) * (2 : Int) ^ z.2 +
              z.1 * (2 : Int) ^ (x.2 + y.2)) * (2 : Int) ^ (x.2 + (y.2 + z.2)) =
              (x.1 * (2 : Int) ^ (y.2 + z.2) +
              (y.1 * (2 : Int) ^ z.2 + z.1 * (2 : Int) ^ y.2) * (2 : Int) ^ x.2) *
              (2 : Int) ^ (x.2 + y.2 + z.2) := by
            rw [Nat.add_assoc x.2 y.2 z.2]
            congr 1
            rw [Int.add_mul, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc,
                ← pow2_add, ← pow2_add, pow2_add x.2 y.2, pow2_add y.2 z.2, pow2_add x.2 z.2,
                Int.mul_comm ((2 : Int) ^ z.2) ((2 : Int) ^ x.2),
                Int.mul_comm ((2 : Int) ^ y.2) ((2 : Int) ^ x.2), Int.add_assoc]
          rw [h1, Int.sub_self]
          exact Int.dvd_zero _
  zero_add := fun a => by
    induction a using Quot.ind with
    | _ x =>
      apply Quot.sound
      dsimp only [dyRel, dyAddRaw]
      simp only [Int.zero_mul, Int.zero_add, Int.pow_zero, Int.mul_one, Nat.zero_add, Int.sub_self]
      exact Int.dvd_zero _
  add_neg_cancel := fun a => by
    induction a using Quot.ind with
    | _ x =>
      apply Quot.sound
      dsimp only [dyRel, dyAddRaw, dyNegRaw]
      rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul, Int.sub_self]
      exact Int.dvd_zero _
  add_comm := fun a b => by
    induction a using Quot.ind with
    | _ x => induction b using Quot.ind with
      | _ y => exact Quot.sound (dyAddRaw_comm x y)

private lemma dyadic_div2 (y : Dyadic) : ∃ m : Dyadic, zsmul dyadicGrp 2 m = y := by
  induction y using Quot.ind with
  | _ x =>
    let m : dyadicGrp.carrier := Quot.mk dyRel (x.1, x.2 + 1)
    refine ⟨m, ?_⟩
    change dyadicGrp.add (dyadicGrp.add dyadicGrp.zero m) m = _
    rw [dyadicGrp.zero_add m]
    apply Quot.sound
    dsimp only [dyRel, dyAddRaw]
    have h1 : (x.1 * (2 : Int) ^ (x.2 + 1) + x.1 * (2 : Int) ^ (x.2 + 1)) * (2 : Int) ^ x.2 =
        x.1 * (2 : Int) ^ (x.2 + 1 + (x.2 + 1)) := by
      rw [← Int.mul_add, Int.mul_assoc]
      congr 1
      rw [pow2_add (x.2 + 1) (x.2 + 1), Int.pow_succ 2 x.2]
      have t : (2 : Int) ^ x.2 * 2 + (2 : Int) ^ x.2 * 2 = ((2 : Int) ^ x.2 * 2) * 2 := by omega
      rw [t, Int.mul_assoc, Int.mul_comm 2 ((2 : Int) ^ x.2)]
    rw [h1, Int.sub_self]
    exact Int.dvd_zero _

private def concretePt : ConcreteObj → Type
  | .fiber => Bool
  | .jac => Dyadic
  | .pic _ => Dyadic
  | .mod _ => Bool × Dyadic

private def concreteIsAbelian : ConcreteObj → Prop
  | .jac => True
  | .pic _ => True
  | _ => False

private def concreteIsRatConn : ConcreteObj → Prop
  | .fiber => True
  | _ => False

private def concreteProj : (X : ConcreteObj) → concretePt X → Dyadic
  | .fiber, _ => dyadicGrp.zero
  | .jac, q => q
  | .pic _, q => q
  | .mod _, (_, q) => q

private def concreteHomPred {X Y : ConcreteObj} (f : concretePt X → concretePt Y) : Prop :=
  (∀ x1 x2 : concretePt X, concreteProj X x1 = concreteProj X x2 →
    concreteProj Y (f x1) = concreteProj Y (f x2)) ∧
  (concreteIsRatConn X → concreteIsAbelian Y → ∀ x y, f x = f y)

private def concreteCat : VarCat where
  Obj := ConcreteObj
  pt := concretePt
  Hom := fun X Y => { f : concretePt X → concretePt Y // concreteHomPred f }
  eval := fun f x => f.1 x
  id := fun X => ⟨fun x => x, fun _ _ h => h, fun h1 h2 => by
    cases X <;> simp [concreteIsRatConn, concreteIsAbelian] at h1 h2⟩
  comp := fun {X Y Z} g f => ⟨fun x => g.1 (f.1 x),
    fun x1 x2 h => g.2.1 _ _ (f.2.1 _ _ h),
    fun hX hZ x1 x2 => by
      have hp : concreteProj Z (g.1 (f.1 x1)) = concreteProj Z (g.1 (f.1 x2)) :=
        g.2.1 _ _ (f.2.1 _ _ (by cases X <;> simp [concreteIsRatConn] at hX; rfl))
      cases Z <;> simp [concreteIsAbelian] at hZ
      · exact hp
      · exact hp⟩
  eval_id := fun _ => rfl
  eval_comp := fun _ _ _ => rfl
  hom_ext := fun h => Subtype.ext (funext h)
  IsAbelian := concreteIsAbelian
  IsRatConn := concreteIsRatConn
  ratConn_to_abelian_const := fun hF hA f x y => f.2.2 hF hA x y

private def mkModuliData (d : QModZ) : ModuliDetData concreteCat where
  rank := 2
  M := .mod d
  P := .pic d
  F := .fiber
  J := .jac
  P_abelian := trivial
  F_ratConn := trivial
  baseFiber := false
  Jgrp := dyadicGrp
  J_carrier := rfl
  divisible_r := dyadic_div2
  shift := fun m => m
  shiftInv := fun p => p
  shift_left := fun _ => rfl
  shift_right := fun _ => rfl
  det := ⟨fun x => x.2, fun _ _ h => h, fun h _ => False.elim h⟩
  cover := fun b m => (b, zsmul dyadicGrp 2 m)
  cover_surj := fun ⟨b, q⟩ => by
    rcases dyadic_div2 q with ⟨m, hm⟩
    exact ⟨b, m, Prod.ext rfl hm⟩
  det_cover := fun _ _ => rfl
  twistF := fun _ b => b
  cover_torsion := fun b m xi hxi => by
    refine Prod.ext rfl ?_
    rw [zsmul_add, hxi, ab_add_zero]
  slice_hom := fun m => ⟨⟨fun b => (b, zsmul dyadicGrp 2 m), fun _ _ _ => rfl, fun _ hA => False.elim hA⟩, fun _ => rfl⟩
  descend_isogeny := fun _ _ f _ _ =>
    ⟨⟨fun p => f.1 (false, p), fun _ _ h => f.2.1 _ _ h, fun h _ => False.elim h⟩, fun _ => rfl⟩

private def prodCat : VarCat where
  Obj := ProdObj
  pt := fun X => match X with | .base => Bool | .total => Bool × Bool
  Hom := fun X Y =>
    (match X with | .base => Bool | .total => Bool × Bool) →
    (match Y with | .base => Bool | .total => Bool × Bool)
  eval := fun f x => f x
  id := fun _ x => x
  comp := fun g f x => g (f x)
  eval_id := fun _ => rfl
  eval_comp := fun _ _ _ => rfl
  hom_ext := fun h => funext h
  IsAbelian := fun _ => True
  IsRatConn := fun _ => False
  ratConn_to_abelian_const := fun h => False.elim h

private lemma dyRel_exact {x y : Int × Nat} (h : Quot.mk dyRel x = Quot.mk dyRel y) : dyRel x y := by
  let P : Dyadic → Prop := Quot.lift (fun z => dyRel x z) (fun a b hab =>
    propext ⟨fun hxa => dyRel_trans hxa hab, fun hxb => dyRel_trans hxb (dyRel_symm hab)⟩)
  exact (congrArg P h).mp (dyRel_refl x)

private lemma pillar3 :
    ((∃ (C : VarCat) (hObj : C.Obj = ConcreteObj)
        (d1 d2 : QModZ) (D1 D2 : ModuliDetData C),
        d1 ≠ d2 ∧
        D1.rank = 2 ∧ D2.rank = 2 ∧
        D1.M = hObj.symm ▸ ConcreteObj.mod d1 ∧
        D1.P = hObj.symm ▸ ConcreteObj.pic d1 ∧
        D2.M = hObj.symm ▸ ConcreteObj.mod d2 ∧
        D2.P = hObj.symm ▸ ConcreteObj.pic d2 ∧
        (∃ xi : D1.Jgrp.carrier, xi ≠ D1.Jgrp.zero ∧ IsTorsion D1.Jgrp 2 xi) ∧
        (∃ x1 x2 : C.pt D1.M, x1 ≠ x2 ∧ C.eval D1.det x1 = C.eval D1.det x2) ∧
        (∃ Phi1 : C.Hom D1.M D2.M, IsIso C Phi1) ∧
        IsAlbanese C D1.det ∧ IsAlbanese C D2.det) ∧
     (∃ (C : VarCat) (hObj : C.Obj = ProdObj)
        (pr2 : C.Hom (hObj.symm ▸ ProdObj.total) (hObj.symm ▸ ProdObj.base)),
        C.IsAbelian (hObj.symm ▸ ProdObj.base) ∧
        ¬ IsAlbanese C pr2)) := by
  constructor
  · refine ⟨concreteCat, rfl, qZero, qHalf, mkModuliData qZero, mkModuliData qHalf,
      ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_,
      (pillar1 concreteCat (mkModuliData qZero)).2.2,
      (pillar1 concreteCat (mkModuliData qHalf)).2.2⟩
    · intro h
      have hv : (0 : Int) = 1 := congrArg (fun q => q.val.num) h
      exact absurd hv (by decide)
    · let xi : dyadicGrp.carrier := Quot.mk dyRel (1, 1)
      refine ⟨xi, ?_, ?_⟩
      · intro h
        have hr := dyRel_exact h
        dsimp only [dyRel] at hr
        rcases hr with ⟨q, hq⟩
        omega
      · change dyadicGrp.add (dyadicGrp.add dyadicGrp.zero xi) xi = Quot.mk dyRel (0, 0)
        rw [dyadicGrp.zero_add xi]
        apply Quot.sound
        dsimp only [dyRel, dyAddRaw]
        exact ⟨1, by decide⟩
    · exact ⟨(false, dyadicGrp.zero), (true, dyadicGrp.zero),
        fun h => Bool.noConfusion (congrArg Prod.fst h), rfl⟩
    · exact ⟨⟨fun x => x, fun _ _ h => h, fun h _ => False.elim h⟩,
        ⟨⟨fun x => x, fun _ _ h => h, fun h _ => False.elim h⟩, rfl, rfl⟩⟩
  · refine ⟨prodCat, rfl, Prod.snd, trivial, ?_⟩
    intro halb
    rcases (halb.2 ProdObj.total trivial (prodCat.id ProdObj.total)).1 with ⟨g, hg⟩
    have h1 : g false = (false, false) := congrFun hg (false, false)
    have h2 : g false = (true, false) := congrFun hg (true, false)
    have h3 : (false, false) = (true, false) := h1.symm.trans h2
    exact absurd h3 (by decide)

end OMA.S_mo_503893

theorem OMA.solution : type_of% @OMA.S_mo_503893.main :=
  ⟨OMA.S_mo_503893.pillar1,
   fun C _ _ _ _ phi1 phi2 Phi1 h1 h2 hiso => OMA.S_mo_503893.pillar2a C phi1 phi2 Phi1 h1 h2 hiso,
   fun C _ _ _ phi1 phi2 h1 h2 => OMA.S_mo_503893.pillar2b C phi1 phi2 h1 h2,
   OMA.S_mo_503893.pillar3⟩
