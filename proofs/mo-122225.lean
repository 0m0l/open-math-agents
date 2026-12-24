import OMAStatements.S_mo_122225
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

-- Credit: @pankajarm

open OMA.S_mo_122225 PowerSeries
namespace OMA.P_mo_122225

def ringOf {R : Type} (r : CommRingData R) : CommRing R := by
  let ns := @nsmulRec R ⟨r.zero⟩ ⟨r.add⟩
  letI : AddCommGroup R :=
    { add := r.add, zero := r.zero, neg := r.neg, add_assoc := r.add_assoc,
      add_comm := r.add_comm, zero_add := r.zero_add,
      add_zero := fun a => (r.add_comm a r.zero).trans (r.zero_add a),
      neg_add_cancel := r.add_left_neg, nsmul := ns,
      zsmul := @zsmulRec R ⟨r.zero⟩ ⟨r.add⟩ ⟨r.neg⟩ ns }
  have hz (a : R) : r.mul a r.zero = r.zero := by
    have h : r.mul a r.zero = r.add (r.mul a r.zero) (r.mul a r.zero) := by
      simpa only [r.zero_add] using r.left_distrib a r.zero r.zero
    apply add_left_cancel (a := r.mul a r.zero)
    change r.add (r.mul a r.zero) (r.mul a r.zero) = r.add (r.mul a r.zero) r.zero
    rw [← h, r.add_comm (r.mul a r.zero) r.zero, r.zero_add]
  exact { (inferInstance : AddCommGroup R) with
    one := r.one, mul := r.mul, mul_assoc := r.mul_assoc, mul_comm := r.mul_comm,
    one_mul := r.one_mul, mul_one := fun a => (r.mul_comm a r.one).trans (r.one_mul a),
    mul_zero := hz, zero_mul := fun a => (r.mul_comm r.zero a).trans (hz a),
    left_distrib := r.left_distrib, right_distrib := fun a b c => by
      change r.mul (r.add a b) c = r.add (r.mul a c) (r.mul b c)
      rw [r.mul_comm (r.add a b), r.left_distrib, r.mul_comm c a, r.mul_comm c b] }

variable {R : Type} (r : CommRingData R)

@[local simp] theorem rops (a b : R) : letI := ringOf r
    r.zero = (0 : R) ∧ r.one = (1 : R) ∧ r.add a b = a + b ∧
      r.neg a = -a ∧ r.mul a b = a * b ∧ r.sub a b = a - b :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

@[local simp] theorem rz : letI := ringOf r; r.zero = (0 : R) := (rops r r.zero r.zero).1
@[local simp] theorem ri : letI := ringOf r; r.one = (1 : R) := (rops r r.zero r.zero).2.1
@[local simp] theorem ra (a b : R) : letI := ringOf r; r.add a b = a + b := rfl
@[local simp] theorem rn (a : R) : letI := ringOf r; r.neg a = -a := rfl
@[local simp] theorem rm (a b : R) : letI := ringOf r; r.mul a b = a * b := rfl
@[local simp] theorem rs (a b : R) : letI := ringOf r; r.sub a b = a - b := rfl

theorem rpow (a : R) (n : Nat) : letI := ringOf r; r.pow a n = a ^ n := by
  let _ := ringOf r
  induction n with
  | zero => rfl
  | succ n ih => simp only [CommRingData.pow, rm, ih, pow_succ']

theorem sumEq (n : Nat) (f : Nat → R) :
    letI := ringOf r; natSum r n f = ∑ j ∈ Finset.range n, f j := by
  let _ := ringOf r
  induction n with
  | zero => simp [natSum]
  | succ n ih => simp only [natSum, Finset.sum_range_succ, ra, ih]

theorem mkMul (f g : Nat → R) :
    letI := ringOf r; mk (polyMul r f g) = mk f * mk g := by
  let _ := ringOf r
  apply PowerSeries.ext
  intro n
  simp only [coeff_mk, polyMul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sumEq, rm]

theorem mkConst (a : R) :
    letI := ringOf r; mk (constPoly r a) = C a := by
  let _ := ringOf r
  apply PowerSeries.ext
  intro n
  cases n <;> simp [constPoly, coeff_mk, coeff_C]

theorem constPow (a : R) (n : Nat) :
    polyPow r (constPoly r a) n = constPoly r (r.pow a n) := by
  let _ := ringOf r
  induction n with
  | zero => funext i; cases i <;> rfl
  | succ n ih =>
    funext i
    have h := congrArg (coeff i) (mkMul r (constPoly r a) (constPoly r (r.pow a n)))
    rw [coeff_mk, mkConst, mkConst, ← map_mul, ← mkConst r, coeff_mk] at h
    simpa only [polyPow, ih, CommRingData.pow, rm] using h

theorem sectionData {k : Nat} (s : PagodaSection r k) :
    s.u = polyZero r ∧ s.v = polyZero r ∧ s.w = constPoly r (s.w 0) ∧
      s.wTilde = constPoly r (s.w 0) ∧ r.pow (s.w 0) k = r.zero := by
  let _ := ringOf r
  have H : s.w = constPoly r (s.w 0) := by
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      have h := s.w_match ((i + 1 : Nat) : Int)
      simp only [coeffPos, coeffNeg, if_pos (show 0 ≤ ((i + 1 : Nat) : Int) by omega),
        if_neg (show ¬ ((i + 1 : Nat) : Int) ≤ 0 by omega), Int.toNat_natCast] at h
      exact h
  have J : s.wTilde = constPoly r (s.w 0) := by
    funext i
    cases i with
    | zero => simpa [coeffPos, coeffNeg, constPoly] using (s.w_match 0).symm
    | succ i =>
      have h := (s.w_match (-(((i + 1 : Nat) : Int)))).symm
      simp only [coeffPos, coeffNeg, if_neg (show ¬ 0 ≤ -((i + 1 : Nat) : Int) by omega),
        if_pos (show -((i + 1 : Nat) : Int) ≤ 0 by omega), neg_neg, Int.toNat_natCast] at h
      exact h
  have V := s.v_match
  rw [H, constPow] at V
  have K : r.pow (s.w 0) k = r.zero := by
    simpa [coeffPos, coeffNeg, constPoly] using (V 1).symm
  rw [K] at V
  refine ⟨?_, ?_, H, J, K⟩
  · funext i
    have h := (V ((i : Int) + 2)).symm
    have e : (i : Int) + 2 - 1 = ((i + 1 : Nat) : Int) := by omega
    simpa [coeffNeg, coeffPos, polyZero, e, constPoly,
      show ¬ ((i : Int) + 2 ≤ 0) by omega] using h
  · funext i
    have h := V (-(i : Int))
    simp only [coeffNeg, coeffPos, if_pos (show -(i : Int) ≤ 0 by omega),
      if_neg (show ¬ 0 ≤ -(i : Int) - 2 by omega),
      if_neg (show ¬ 0 ≤ -(i : Int) - 1 by omega),
      neg_neg, Int.toNat_natCast, r.zero_add] at h
    exact h

theorem sectionMake {k : Nat} (a : R) (h : r.pow a k = r.zero) :
    ∃ s : PagodaSection r k, s.w 0 = a := by
  let _ := ringOf r
  refine ⟨⟨polyZero r, polyZero r, constPoly r a, constPoly r a, ?_, ?_⟩, rfl⟩
  · intro i
    rcases lt_trichotomy i 0 with hi | rfl | hi
    · have ht : (-i).toNat ≠ 0 := by omega
      cases e : (-i).toNat <;> simp_all [coeffPos, coeffNeg, constPoly, hi.le, not_le.mpr hi]
    · rfl
    · have ht : i.toNat ≠ 0 := by omega
      cases e : i.toNat <;> simp_all [coeffPos, coeffNeg, constPoly, hi.le, not_le.mpr hi]
  · intro i
    have hz : constPoly r r.zero = polyZero r := by funext n; cases n <;> rfl
    rw [constPow, h, hz]
    simp [coeffPos, coeffNeg, polyZero]

theorem unitSolve [CommRing R] {u i x z : R} (h : u * i = 1) :
    x * u = z ↔ x = z * i := by
  constructor <;> intro hh
  · linear_combination i * hh - x * h
  · linear_combination u * hh + z * h

theorem rr (d : Int) : (h0Line d : Int) - (h1Line d : Int) = d + 1 := by
  unfold h0Line h1Line
  split <;> split <;> omega

theorem mkAdd (f g : Nat → R) :
    letI := ringOf r; mk (polyAdd r f g) = mk f + mk g := by
  let _ := ringOf r
  apply PowerSeries.ext
  intro n
  simp [polyAdd, coeff_mk]

theorem matCheck (A B : Mat2 (Nat → R)) :
    let _ := ringOf r
    mk A.a11 * mk B.a11 + mk A.a12 * mk B.a21 = 1 →
    mk A.a11 * mk B.a12 + mk A.a12 * mk B.a22 = 0 →
    mk A.a21 * mk B.a11 + mk A.a22 * mk B.a21 = 0 →
    mk A.a21 * mk B.a12 + mk A.a22 * mk B.a22 = 1 →
    mat2PolyMul r A B = mat2PolyOne r := by
  let _ := ringOf r
  dsimp only
  intro h1 h2 h3 h4
  have bridge (f g j l : Nat → R) (n : Nat) :
      polyAdd r (polyMul r f g) (polyMul r j l) n =
        coeff n (mk f * mk g + mk j * mk l) := by
    rw [← mkMul r, ← mkMul r, ← mkAdd r, coeff_mk]
  simp only [mat2PolyMul, mat2PolyOne, Mat2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext n <;> cases n <;>
    simp [bridge, h1, h2, h3, h4, coeff_one, polyOne, polyZero]

theorem gauge (R : Type) (r : CommRingData R) :
    PagodaNormalEquivAtiyah r 1 ∧
      (r.one ≠ r.zero → ∀ k : Nat, k ≥ 2 → ¬ PagodaNormalEquivAtiyah r k) := by
  let _ := ringOf r
  let x : Nat → R := fun n => coeff n (X : PowerSeries R)
  let nx : Nat → R := fun n => coeff n (-(X : PowerSeries R))
  let nn := constPoly r (r.neg r.one)
  have mx : mk x = (X : PowerSeries R) := PowerSeries.ext (fun n => coeff_mk n _)
  have mnx : mk nx = -(X : PowerSeries R) := PowerSeries.ext (fun n => coeff_mk n _)
  constructor
  · refine ⟨⟨constPoly r r.zero, constPoly r r.one, constPoly r r.one, nx⟩,
      ⟨constPoly r r.one, constPoly r r.zero, x, nn⟩, ?_, ?_, ?_⟩
    · refine ⟨⟨x, constPoly r r.one, constPoly r r.one, constPoly r r.zero⟩, ?_, ?_⟩ <;>
        apply matCheck r <;> simp [mkConst, mx, mnx]
    · refine ⟨⟨constPoly r r.one, constPoly r r.zero, x, nn⟩, ?_, ?_⟩ <;>
        apply matCheck r <;> simp [mkConst, mx, nn]
    · intro m
      have kc (a : R) (n : Nat) : constPoly r a n = if n = 0 then a else 0 := by
        cases n <;> rfl
      simp only [if_pos rfl, coeffPos, coeffNeg, kc, x, nx, nn, map_neg, coeff_X, rz, ri, rn, ra]
      rcases (show m < 0 ∨ m = 0 ∨ m = 1 ∨ m = 2 ∨ 2 < m by omega) with h|h|h|h|h
      · simp [show ¬ 0 ≤ m - 2 by omega, show ¬ 0 ≤ m - 1 by omega, show ¬ 0 ≤ m by omega,
          show m - 1 ≤ 0 by omega, show (-(m - 1)).toNat ≠ 0 by omega,
          show (-(m - 1)).toNat ≠ 1 by omega, show ¬ 1 ≤ m by omega, show ¬ 2 ≤ m by omega,
          show (1 - m).toNat ≠ 1 by omega]
      · simp [h]
      · simp [h]
      · simp [h]
      · simp [show ¬ m - 1 ≤ 0 by omega, show 0 ≤ m - 2 by omega, show 0 ≤ m - 1 by omega,
          show 0 ≤ m by omega, show (m - 2).toNat ≠ 0 by omega,
          show (m - 1).toNat ≠ 0 by omega, show (m - 1).toNat ≠ 1 by omega,
          show m.toNat ≠ 0 by omega, show m.toNat ≠ 1 by omega,
          show m.toNat - 1 ≠ 0 by omega, show m.toNat ≠ 2 by omega]
  · intro hn k hk ⟨P,Q,⟨B,hB,_⟩,_,e⟩
    have hk' : k ≠ 1 := by omega
    have h11 : P.a11 0 = r.zero := by simpa [hk', coeffPos, coeffNeg] using (e 2).1
    have h12 : P.a12 0 = r.zero := by simpa [hk', coeffPos, coeffNeg] using (e 2).2.1
    have h := congrArg (fun M : Mat2 (Nat → R) => M.a11 0) hB
    apply hn
    simpa [mat2PolyMul, mat2PolyOne, polyOne, polyAdd, polyMul, natSum, h11, h12] using h.symm

noncomputable def view (m : Nat) (p : letI := ringOf r; PowerSeries R) : Fin m → R :=
  fun i => letI := ringOf r; coeff i.val p

theorem viewOnto (m : Nat) : Function.Surjective (view r m) := by
  let _ := ringOf r
  classical
  intro f
  refine ⟨mk (fun n => if h : n < m then f ⟨n,h⟩ else r.zero), ?_⟩
  funext i
  simp [view, coeff_mk, i.isLt]

theorem viewMul (m : Nat) :
    letI := ringOf r; ∀ f g : PowerSeries R, view r m (f * g) = truncMul r m (view r m f) (view r m g) := by
  let _ := ringOf r
  intro f g
  funext i
  simp only [view, coeff_mul, truncMul, sumEq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro j hj
  have h : j < m := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans_lt i.isLt
  simp [h]

theorem viewAdd (m : Nat) :
    letI := ringOf r; ∀ f g : PowerSeries R,
      view r m (f + g) = truncAdd r m (view r m f) (view r m g) := by
  let _ := ringOf r
  intro f g
  funext i
  simp [view, truncAdd]

theorem viewNeg (m : Nat) :
    letI := ringOf r; ∀ f : PowerSeries R, view r m (-f) = truncNeg r m (view r m f) := by
  let _ := ringOf r
  intro f
  funext i
  simp [view, truncNeg]

theorem viewZero (m : Nat) : letI := ringOf r; view r m 0 = truncZero r m := by
  let _ := ringOf r
  funext i
  simp [view, truncZero]

theorem viewOne (m : Nat) : letI := ringOf r; view r m 1 = truncOne r m := by
  let _ := ringOf r
  funext i
  simp [view, truncOne, coeff_one]

theorem someTrunc (m : Nat) : ∃ tr : CommRingData (Fin m → R), IsTruncPolyRing r m tr := by
  let _ := ringOf r
  have H := viewOnto r m
  refine ⟨⟨truncZero r m, truncOne r m, truncAdd r m, truncNeg r m, truncMul r m,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨rfl,rfl,rfl,rfl,rfl⟩⟩
  all_goals
    repeat' (intro a; obtain ⟨a,rfl⟩ := H a)
    simp only [← viewMul r, ← viewAdd r, ← viewNeg r, ← viewZero r, ← viewOne r]
    congr 1
    first | ring | simp

theorem viewPow {m : Nat} (tr : CommRingData (Fin m → R)) (h : IsTruncPolyRing r m tr) :
    letI := ringOf r; ∀ (p : PowerSeries R) (k : Nat),
      tr.pow (view r m p) k = view r m (p ^ k) := by
  let _ := ringOf r
  intro p k
  induction k with
  | zero => rw [CommRingData.pow, pow_zero, h.2.1, viewOne r]
  | succ n ih => rw [CommRingData.pow, pow_succ', h.2.2.2.2, ih, viewMul r]

theorem deformation (R : Type) (r : CommRingData R) :
    (∀ m : Nat, ∃ tr : CommRingData (Fin m → R), IsTruncPolyRing r m tr) ∧
      (r.one ≠ r.zero →
        (∀ tr2 : CommRingData (Fin 2 → R), IsTruncPolyRing r 2 tr2 →
          ∀ sec : PagodaSection tr2 1, sec.w 0 = tr2.zero) ∧
        (∀ (k : Nat) (hk : k ≥ 2),
          (∀ tr2 : CommRingData (Fin 2 → R), IsTruncPolyRing r 2 tr2 →
            ∃ sec : PagodaSection tr2 k, sec.w 0 = truncEps r 2 ∧ sec.w 0 ≠ tr2.zero) ∧
          (∀ trk : CommRingData (Fin (k + 1) → R), IsTruncPolyRing r (k + 1) trk →
            ¬ ∃ sec : PagodaSection trk k,
              (sec.w 0) ⟨0, Nat.zero_lt_succ k⟩ = r.zero ∧
              (sec.w 0) ⟨1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (Nat.le_trans (Nat.le_succ 1) hk))⟩ = r.one))) := by
  let _ := ringOf r
  refine ⟨someTrunc r, fun hn => ⟨?_, ?_⟩⟩
  · intro tr _ s
    have z := (sectionData tr s).2.2.2.2
    change tr.mul (s.w 0) tr.one = tr.zero at z
    rw [tr.mul_comm (s.w 0) tr.one, tr.one_mul] at z
    exact z
  · intro k hk
    constructor
    · intro tr h
      have E : view r 2 X = truncEps r 2 := by
        funext i
        simp [view, coeff_X, truncEps]
      have z : tr.pow (view r 2 X) k = tr.zero := by
        rw [viewPow r tr h, h.1]
        funext i
        simp [view, coeff_X_pow, truncZero, show i.val ≠ k by have := i.isLt; omega]
      obtain ⟨s,hs⟩ := sectionMake tr _ z
      refine ⟨s,hs.trans E,?_⟩
      intro he
      apply hn
      have := congrFun ((hs.trans E).symm.trans (he.trans h.1)) ⟨1,by decide⟩
      exact this
    · rintro tr h ⟨s,h0,h1⟩
      obtain ⟨p,hp⟩ := viewOnto r (k+1) (s.w 0)
      have c0 : constantCoeff p = 0 := by
        rw [← coeff_zero_eq_constantCoeff_apply]
        exact (congrFun hp ⟨0, Nat.zero_lt_succ k⟩).trans h0
      have c1 : coeff 1 p = 1 := (congrFun hp ⟨1,by omega⟩).trans h1
      have e := eq_X_mul_shift_add_const p
      rw [c0, map_zero, add_zero] at e
      let q := mk (fun n => coeff (n + 1) p)
      change p = X * q at e
      have hz := (sectionData tr s).2.2.2.2
      rw [← hp, viewPow r tr h, h.1] at hz
      have z := congrFun hz ⟨k, Nat.lt_succ_self k⟩
      change coeff k (p ^ k) = 0 at z
      rw [e, mul_pow, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
        coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply,
        coeff_mk, c1, one_pow] at z
      exact hn z

end OMA.P_mo_122225

open OMA.P_mo_122225

theorem OMA.solution : type_of% @OMA.S_mo_122225.main := by
  refine ⟨?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_⟩
  · intro d
    refine ⟨?_, rr d⟩
    unfold h0Line h1Line
    split <;> split <;> omega
  · intro g
    unfold cy3NormalDeg
    omega
  · intro a b h
    have ha := rr a
    have hb := rr b
    unfold h0Split h1Split
    have eq : h0Line a + h0Line b = h1Line a + h1Line b := by omega
    refine ⟨eq, ?_, ?_⟩
    · unfold h0Line
      split <;> split <;> omega
    · intro hp
      rw [← eq]
      have hn : ¬ 0 ≤ b := by omega
      simp [h0Line, hp, hn]
  · intro R r k hk
    let _ := ringOf r
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ⟨s,u,w⟩
      simp only [piPlus0, OnPagodaHypersurface, ra, rm]
      ring
    · intro ⟨t,v,w⟩
      simp only [piPlusInf, OnPagodaHypersurface, rs, ra, rm]
      ring
    · intro ⟨s,u,w⟩
      simp only [piMinus0, OnPagodaHypersurface, rs, ra, rm]
      ring
    · intro ⟨t,v,w⟩
      simp only [piMinusInf, OnPagodaHypersurface, ra, rm]
      ring
    · intro ⟨s,u,w⟩ t h
      change s * t = 1 at h
      simp only [transPlusInfTo0, transPlus0ToInf, transMinusInfTo0, transMinus0ToInf,
        piPlusInf, piPlus0, piMinusInf, piMinus0, ChartPoint.mk.injEq, Prod.mk.injEq, rs, ra, rm,
        true_and, and_true]
      refine ⟨?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩ <;>
        first | linear_combination (u * (s * t + 1) + t * r.pow w k) * h |
          linear_combination (u * (s * t + 1) - t * r.pow w k) * h |
          linear_combination (s * u + r.pow w k) * h |
          linear_combination (s * u - r.pow w k) * h
    · intro ⟨t,v,w⟩ s h
      change s * t = 1 at h
      simp only [transPlusInfTo0, transPlus0ToInf, transMinusInfTo0, transMinus0ToInf,
        ChartPoint.mk.injEq, rs, ra, rm, true_and, and_true]
      constructor
      · linear_combination (v * (s * t + 1) - s * r.pow w k) * h
      · linear_combination (v * (s * t + 1) + s * r.pow w k) * h
    · intro ⟨s,u,w⟩
      simp only [piPlus0, piPlusInf, piMinus0, piMinusInf, Prod.mk.injEq, rz, rm, ra, rs]
      have hz : r.pow (0 : R) k = 0 := by simpa [rpow] using (zero_pow (show k ≠ 0 by omega) : (0 : R) ^ k = 0)
      repeat' apply And.intro
      all_goals constructor
      all_goals first | (intro h; exact ⟨by tauto, by tauto⟩) |
        (rintro ⟨rfl,rfl⟩; simp [hz])
    · intro u v z w i hh hi
      change u * i = 1 at hi
      change u * v = z * (z + r.pow w k) at hh
      have a : (z * i) * u = z := (unitSolve hi).2 rfl
      have b : ((z + r.pow w k) * i) * u = z + r.pow w k := (unitSolve hi).2 rfl
      have c : v = (z * (z + r.pow w k)) * i := (unitSolve hi).1 (by rwa [mul_comm])
      constructor
      · refine ⟨⟨z*i,u,w⟩, ?_, ?_⟩
        · simp only [piPlus0, ra, rm, Prod.mk.injEq, true_and, and_true]
          refine ⟨?_, a⟩
          linear_combination z * i * a - c
        · rintro ⟨s,x,y⟩ h
          simp only [piPlus0, ra, rm, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _, h, rfl⟩
          rw [(unitSolve hi).1 h]
      · refine ⟨⟨(z+r.pow w k)*i,u,w⟩, ?_, ?_⟩
        · simp only [piMinus0, rs, rm, Prod.mk.injEq, true_and, and_true]
          constructor
          · linear_combination (z + r.pow w k) * i * b - c
          · linear_combination b
        · rintro ⟨s,x,y⟩ h
          simp only [piMinus0, rs, rm, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _, h, rfl⟩
          rw [(unitSolve hi).1 (show s * x = z + r.pow y k by linear_combination h)]
    · intro u v z w i hh hi
      change v * i = 1 at hi
      change u * v = z * (z + r.pow w k) at hh
      have b : ((z + r.pow w k) * i) * v = z + r.pow w k := (unitSolve hi).2 rfl
      have c : u = (z * (z + r.pow w k)) * i := (unitSolve hi).1 hh
      refine ⟨⟨(z+r.pow w k)*i,v,w⟩, ?_, ?_⟩
      · simp only [piPlusInf, rs, rm, Prod.mk.injEq, true_and, and_true]
        constructor
        · linear_combination (z + r.pow w k) * i * b - c
        · linear_combination b
      · rintro ⟨t,x,y⟩ h
        simp only [piPlusInf, rs, rm, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl, h, rfl⟩
        rw [(unitSolve hi).1 (show t * x = z + r.pow y k by linear_combination h)]
    · intro ⟨s,u,w⟩ i h
      change u * i = 1 at h
      simp only [flopMap0, flopMap0Inv, piMinus0, piPlus0, ChartPoint.mk.injEq, Prod.mk.injEq,
        rs, ra, rm, true_and, and_true]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · linear_combination (2*s + r.pow w k*i) * r.pow w k * h
      · linear_combination r.pow w k * h
      · ring
      · ring
  · exact gauge
  · intro R r k hk
    refine ⟨sectionData r, sectionMake r, ?_⟩
    intro h s
    obtain ⟨hu,hv,hw,ht,hk'⟩ := sectionData r s
    rw [h _ _ hk hk'] at hw ht
    have hz : constPoly r r.zero = polyZero r := by funext n; cases n <;> rfl
    exact ⟨hu,hv,hw.trans hz,ht.trans hz⟩
  · exact deformation
