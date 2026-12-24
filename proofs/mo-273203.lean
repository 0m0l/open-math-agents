import OMAStatements.S_mo_273203
import Mathlib

open OMA.S_mo_273203

namespace OMA.P_mo_273203

instance ringData (R : CommRingData) : CommRing R.carrier :=
  letI : Add R.carrier := ⟨R.add⟩
  letI : Mul R.carrier := ⟨R.mul⟩
  letI : Neg R.carrier := ⟨R.neg⟩
  letI : Zero R.carrier := ⟨R.zero⟩
  letI : One R.carrier := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg
    R.mul_assoc R.mul_comm R.one_mul R.left_distrib

end OMA.P_mo_273203

open OMA.P_mo_273203

@[local simp] lemma castAdd (R : CommRingData) (x y : R.carrier) : R.add x y = x + y := rfl
@[local simp] lemma castMul (R : CommRingData) (x y : R.carrier) : R.mul x y = x * y := rfl
@[local simp] lemma castNeg (R : CommRingData) (x : R.carrier) : R.neg x = -x := rfl
@[local simp] lemma castZero (R : CommRingData) : R.zero = (0 : R.carrier) := rfl
@[local simp] lemma castOne (R : CommRingData) : R.one = (1 : R.carrier) := rfl
@[local simp] lemma castSub (R : CommRingData) (x y : R.carrier) : ringSub R x y = x - y :=
  (sub_eq_add_neg x y).symm

namespace OMA.P_mo_273203

variable {R : CommRingData}

lemma detProduct (x y : Mat2 R) :
    matDet R (matMul R x y) = matDet R x * matDet R y := by
  simp [matDet, matMul]
  ring

lemma dfLeft (g u : SL2 R) (h v : Mat2 R) (hu : u.mat = matMul R h g.mat) :
    dfSL2 R u (matMul R h v) = matDet R h * dfSL2 R g v := by
  simp [dfSL2, hu, matMul, matDet]
  ring

lemma dfRight (g u : SL2 R) (h v : Mat2 R) (hu : u.mat = matMul R g.mat h) :
    dfSL2 R u (matMul R v h) = matDet R h * dfSL2 R g v := by
  simp [dfSL2, hu, matMul, matDet]
  ring

set_option maxHeartbeats 3000000 in
lemma detLeft (h a b c d : Mat2 R) :
    det4 R (matMul R h a) (matMul R h b) (matMul R h c) (matMul R h d) =
      matDet R h ^ 2 * det4 R a b c d := by
  simp [det4, det3, matMul, matDet]
  ring

set_option maxHeartbeats 3000000 in
lemma detRight (h a b c d : Mat2 R) :
    det4 R (matMul R a h) (matMul R b h) (matMul R c h) (matMul R d h) =
      matDet R h ^ 2 * det4 R a b c d := by
  simp [det4, det3, matMul, matDet]
  ring

set_option maxHeartbeats 3000000 in
lemma detRelation (g : SL2 R) (m n x y z : Mat2 R)
    (hx : IsTangentSL2 R g x) (hy : IsTangentSL2 R g y) (hz : IsTangentSL2 R g z) :
    dfSL2 R g m * det4 R n x y z = dfSL2 R g n * det4 R m x y z := by
  have h : dfSL2 R g m * det4 R n x y z - dfSL2 R g n * det4 R m x y z =
      -dfSL2 R g x * det4 R m n y z + dfSL2 R g y * det4 R m n x z -
        dfSL2 R g z * det4 R m n x y := by
    simp only [dfSL2, det4, det3, castSub, castAdd, castMul]
    ring
  unfold IsTangentSL2 at hx hy hz
  rw [hx, hy, hz] at h
  exact sub_eq_zero.mp (by simpa only [castZero, neg_zero, zero_mul, add_zero, sub_zero] using h)

lemma dfNormal (g : SL2 R) : dfSL2 R g (normalVecSL2 R g) = R.one := by
  simpa [dfSL2, normalVecSL2, matDet, mul_comm] using g.det_eq_one

lemma transverse (g : SL2 R) (n x y z : Mat2 R) (hn : dfSL2 R g n = R.one)
    (hx : IsTangentSL2 R g x) (hy : IsTangentSL2 R g y) (hz : IsTangentSL2 R g z) :
    det4 R n x y z = omegaSL2 R g x y z := by
  simpa [dfNormal, hn, omegaSL2] using detRelation g (normalVecSL2 R g) n x y z hx hy hz

instance abData (A : AbGroup) : AddGroup A.carrier :=
  letI : Add A.carrier := ⟨A.add⟩
  letI : Neg A.carrier := ⟨A.neg⟩
  letI : Zero A.carrier := ⟨A.zero⟩
  AddGroup.ofLeftAxioms A.add_assoc A.zero_add A.add_left_neg

def liftHom {A B : AbGroup} (f : AbHom A B) : A.carrier →+ B.carrier :=
  { toFun := f.toFun, map_zero' := f.map_zero, map_add' := f.map_add }

lemma deltaOnto (L : LocalCohomologyLES) (n : Nat) (hs : IsSteinCohomology L) :
    ∀ y, ∃ x, (L.delta n).toFun x = y :=
  fun y => (L.exact_HF n y).mp (hs (n+1) (by omega) _)

lemma zeroD {i j k : Int} (c : Cech1 R i j k)
    (hi : ¬ 0 ≤ i) (hj : ¬ 0 ≤ j) (hk : ¬ 0 ≤ k) : cechD1 R i j k c = R.zero := by
  simp [cechD1, c.h12 hk, c.h13 hj, c.h23 hi]

lemma chainD {i j k : Int} (c : Cech0 R i j k) :
    cechD1 R i j k (cechD0 R i j k c) = R.zero := by
  simp only [cechD1, cechD0, castSub, castAdd, castZero]
  ring

end OMA.P_mo_273203

open OMA.P_mo_273203

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_273203.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R
    refine ⟨?_, transverse, ?_, ?_, ?_, ?_⟩
    · intro g h
      refine ⟨by simp [detProduct, g.det_eq_one, h.det_eq_one], ?_, ?_, ?_⟩
      · simpa [matDet, matAdj, mul_comm] using g.det_eq_one
      · have hg := g.det_eq_one
        simp only [matDet, castSub, castMul, castOne] at hg
        congr 1 <;> simp [matMul, matAdj, matOne, mul_comm] <;> constructor <;> linear_combination hg
      · have hg := g.det_eq_one
        simp only [matDet, castSub, castMul, castOne] at hg
        congr 1 <;> simp [matMul, matAdj, matOne, mul_comm] <;> constructor <;> linear_combination hg
    · intro g h x y z hx hy hz u hu
      have hdf (v : Mat2 R) : dfSL2 R u (matMul R h.mat v) = dfSL2 R g v := by
        simp [dfLeft g u h.mat v hu, h.det_eq_one]
      rw [← transverse u (matMul R h.mat (normalVecSL2 R g)) _ _ _
        (by rw [hdf, dfNormal]) (by exact (hdf x).trans hx)
        (by exact (hdf y).trans hy) (by exact (hdf z).trans hz)]
      simp [detLeft, h.det_eq_one, omegaSL2]
    · intro g h x y z hx hy hz u hu
      have hdf (v : Mat2 R) : dfSL2 R u (matMul R v h.mat) = dfSL2 R g v := by
        simp [dfRight g u h.mat v hu, h.det_eq_one]
      rw [← transverse u (matMul R (normalVecSL2 R g) h.mat) _ _ _
        (by rw [hdf, dfNormal]) (by exact (hdf x).trans hx)
        (by exact (hdf y).trans hy) (by exact (hdf z).trans hz)]
      simp [detRight, h.det_eq_one, omegaSL2]
    · intro g
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [IsTangentSL2, dfSL2, matMul, sl2E, mul_comm]
      · simp [IsTangentSL2, dfSL2, matMul, sl2F, mul_comm]
      · simp only [IsTangentSL2, dfSL2, matMul, sl2H, castSub, castMul, castAdd, castZero,
          castOne, castNeg, mul_zero, mul_one, mul_neg, zero_add, add_zero, sub_zero]
        ring
      · have hg : matDet R g.mat ^ 2 = (1 : R.carrier) := by simp [g.det_eq_one]
        calc
          _ = -(matDet R g.mat ^ 2) := by
            simp [omegaSL2, det4, det3, normalVecSL2, matMul, sl2E, sl2F, sl2H, matDet]
            ring
          _ = _ := congrArg Neg.neg hg
      · exact fun h => R.one_ne_zero (neg_eq_zero.mp h)
    · intro g x y z hx hy hz
      have ha := detRelation g (normalVecSL2 R g) (⟨R.zero,R.zero,R.zero,R.one⟩ : Mat2 R)
        x y z hx hy hz
      have hd := detRelation g (normalVecSL2 R g) (⟨R.one,R.zero,R.zero,R.zero⟩ : Mat2 R)
        x y z hx hy hz
      rw [dfNormal] at ha hd
      exact ⟨by simpa [omegaSL2, det4, dfSL2] using ha.symm,
        by simpa [omegaSL2, det4, dfSL2] using hd.symm⟩
  · intro L hs
    refine ⟨hs 3 (by decide), ?_, deltaOnto L 0 hs, ?_, ?_⟩
    · intro hinj x
      apply L.iota0_inj
      apply hinj
      rw [((L.exact_HG 0 _).mpr ⟨x, rfl⟩), (L.iota 0).map_zero, (L.restr 0).map_zero]
    · intro q hq
      obtain ⟨n,rfl⟩ : ∃ n, q = n + 2 := ⟨q-2, by omega⟩
      change IsBijectiveHom (L.delta (n+1))
      refine ⟨?_, deltaOnto L (n+1) hs⟩
      intro x y heq
      have hz : (liftHom (L.delta (n+1))) (x - y) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr heq
      obtain ⟨a, ha⟩ := (L.exact_HU (n+1) (x-y)).mp hz
      rw [hs (n+1) (by omega) a, (L.restr (n+1)).map_zero] at ha
      exact sub_eq_zero.mp ha.symm
    · intro hu q hq y
      obtain ⟨n,rfl⟩ : ∃ n, q = n + 2 := ⟨q-2, by omega⟩
      obtain ⟨x, rfl⟩ := deltaOnto L (n+1) hs y
      rw [hu (n+1) (by omega) x, (L.delta (n+1)).map_zero]
  · intro R i j k
    refine ⟨chainD, ?_, ?_, ?_, ?_⟩
    · intro c hc
      have h12 := congrArg Cech1.g12 hc
      have h23 := congrArg Cech1.g23 hc
      change ringSub R c.f2 c.f1 = R.zero at h12
      change ringSub R c.f3 c.f2 = R.zero at h23
      have e12 : c.f1 = c.f2 := (sub_eq_zero.mp (by simpa using h12)).symm
      have e23 : c.f2 = c.f3 := (sub_eq_zero.mp (by simpa using h23)).symm
      refine ⟨e12, e23, fun h => ?_⟩
      by_cases hi : 0 ≤ i
      · exact c.h1 (fun hjk => h ⟨hi,hjk⟩)
      · exact e12.trans (c.h2 (fun hik => hi hik.1))
    · intro c
      constructor
      · intro hc
        have hz : c.g23 - c.g13 + c.g12 = (0 : R.carrier) := by simpa [cechD1] using hc
        by_cases hi : 0 ≤ i
        · refine ⟨⟨R.zero,c.g12,c.g13,fun _ => rfl,
              fun h => c.h12 (fun hk => h ⟨hi,hk⟩),
              fun h => c.h13 (fun hj => h ⟨hi,hj⟩)⟩, ?_⟩
          cases c
          congr 1 <;> simp_all [cechD0] <;> linear_combination -hz
        · have h23 : c.g23 = (0 : R.carrier) := c.h23 hi
          have he : c.g12 = c.g13 := by linear_combination hz - h23
          refine ⟨⟨-c.g12,R.zero,R.zero,fun h => ?_,fun _ => rfl,fun _ => rfl⟩, ?_⟩
          · by_cases hk : 0 ≤ k
            · rw [he, c.h13 (fun hj => h ⟨hj,hk⟩)]
              simp
            · rw [c.h12 hk]
              simp
          · cases c
            congr 1 <;> simp_all [cechD0] <;> assumption
      · rintro ⟨b,rfl⟩
        exact chainD b
    · constructor
      · intro h
        by_contra hn
        push_neg at hn
        obtain ⟨c,hc⟩ := h R.one
        exact R.one_ne_zero (hc.symm.trans
          (zeroD c (not_le.mpr hn.1) (not_le.mpr hn.2.1) (not_le.mpr hn.2.2)))
      · rintro (hi | hj | hk) r
        · exact ⟨⟨R.zero,R.zero,r,fun _ => rfl,fun _ => rfl,fun h => (h hi).elim⟩,
            by simp [cechD1]⟩
        · exact ⟨⟨R.zero,-r,R.zero,fun _ => rfl,fun h => (h hj).elim,fun _ => rfl⟩,
            by simp [cechD1]⟩
        · exact ⟨⟨r,R.zero,R.zero,fun h => (h hk).elim,fun _ => rfl,fun _ => rfl⟩,
            by simp [cechD1]⟩
    · rintro ⟨hi,hj,hk⟩
      have z (c : Cech1 R i j k) := zeroD c (not_le.mpr hi) (not_le.mpr hj) (not_le.mpr hk)
      exact ⟨z, fun ⟨c,hc⟩ => R.one_ne_zero (hc.symm.trans (z c))⟩
  · let R : CommRingData := ⟨Int,0,1,(·+·),Neg.neg,(·*·),add_assoc,zero_add,
        add_comm,neg_add_cancel,mul_assoc,one_mul,mul_comm,mul_add,by decide⟩
    exact ⟨R,⟨matOne R,rfl⟩,rfl⟩
