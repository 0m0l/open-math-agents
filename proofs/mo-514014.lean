import OMAStatements.S_mo_514014
import Mathlib

namespace OMA.Helper

open OMA.S_mo_514014

private theorem qiExt {z w : Qi} (hr : z.re = w.re) (hi : z.im = w.im) : z = w := by
  cases z
  cases w
  simp_all

local instance : DecidableEq Qi := fun z w =>
  decidable_of_iff (z.re = w.re ∧ z.im = w.im)
    ⟨fun h => qiExt h.1 h.2, fun h => by subst w; exact ⟨rfl, rfl⟩⟩

private def qiIntDec (z : Qi) : Decidable (isInt2 z) :=
  inferInstanceAs (Decidable (z.re.den % 2 = 1 ∧ z.im.den % 2 = 1))

local instance (z : Qi) : Decidable (isInt2 z) := qiIntDec z

local instance : CommRing Qi where
  zero := Qi.zero
  one := Qi.one
  add := Qi.add
  neg := Qi.neg
  mul := Qi.mul
  sub a b := Qi.add a (Qi.neg b)
  nsmul := @nsmulRec Qi ⟨Qi.zero⟩ ⟨Qi.add⟩
  zsmul := @zsmulRec Qi ⟨Qi.zero⟩ ⟨Qi.add⟩ ⟨Qi.neg⟩ (@nsmulRec Qi ⟨Qi.zero⟩ ⟨Qi.add⟩)
  sub_eq_add_neg _ _ := rfl
  add_assoc a b c := by
    change Qi.add (Qi.add a b) c = Qi.add a (Qi.add b c)
    apply qiExt <;> simp [Qi.add, add_assoc]
  zero_add a := by
    change Qi.add Qi.zero a = a
    apply qiExt <;> simp [Qi.add, Qi.zero]
  add_zero a := by
    change Qi.add a Qi.zero = a
    apply qiExt <;> simp [Qi.add, Qi.zero]
  neg_add_cancel a := by
    change Qi.add (Qi.neg a) a = Qi.zero
    apply qiExt <;> simp [Qi.add, Qi.neg, Qi.zero]
  add_comm a b := by
    change Qi.add a b = Qi.add b a
    apply qiExt <;> simp [Qi.add, add_comm]
  mul_assoc a b c := by
    change Qi.mul (Qi.mul a b) c = Qi.mul a (Qi.mul b c)
    apply qiExt <;> simp [Qi.mul] <;> ring
  one_mul a := by
    change Qi.mul Qi.one a = a
    apply qiExt <;> simp [Qi.mul, Qi.one]
  mul_one a := by
    change Qi.mul a Qi.one = a
    apply qiExt <;> simp [Qi.mul, Qi.one]
  left_distrib a b c := by
    change Qi.mul a (Qi.add b c) = Qi.add (Qi.mul a b) (Qi.mul a c)
    apply qiExt <;> simp [Qi.add, Qi.mul] <;> ring
  right_distrib a b c := by
    change Qi.mul (Qi.add a b) c = Qi.add (Qi.mul a c) (Qi.mul b c)
    apply qiExt <;> simp [Qi.add, Qi.mul] <;> ring
  zero_mul a := by
    change Qi.mul Qi.zero a = Qi.zero
    apply qiExt <;> simp [Qi.mul, Qi.zero]
  mul_zero a := by
    change Qi.mul a Qi.zero = Qi.zero
    apply qiExt <;> simp [Qi.mul, Qi.zero]
  mul_comm a b := by
    change Qi.mul a b = Qi.mul b a
    apply qiExt <;> simp [Qi.mul] <;> ring

private theorem odd_of_dvd {a b : ℕ} (h : a ∣ b) (hb : b % 2 = 1) : a % 2 = 1 := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.mul_mod] at hb
  by_contra h
  have ha : a % 2 = 0 := by omega
  simp [ha] at hb

private theorem ratAdd {p q : ℚ} (hp : isRatInt2 p) (hq : isRatInt2 q) :
    isRatInt2 (p + q) := by
  unfold isRatInt2 at *
  apply odd_of_dvd (Rat.add_den_dvd p q)
  rw [Nat.mul_mod, hp, hq]

private theorem ratMul {p q : ℚ} (hp : isRatInt2 p) (hq : isRatInt2 q) :
    isRatInt2 (p * q) := by
  unfold isRatInt2 at *
  apply odd_of_dvd (Rat.mul_den_dvd p q)
  rw [Nat.mul_mod, hp, hq]

private theorem ratNeg {p : ℚ} : isRatInt2 (-p) ↔ isRatInt2 p := by
  simp [isRatInt2, Rat.neg_den]

private theorem ratSub {p q : ℚ} (hp : isRatInt2 p) (hq : isRatInt2 q) :
    isRatInt2 (p - q) := by
  rw [sub_eq_add_neg]
  exact ratAdd hp (ratNeg.mpr hq)

private def integers : Subring Qi where
  carrier := {z | isInt2 z}
  zero_mem' := by change isInt2 Qi.zero; decide
  one_mem' := by change isInt2 Qi.one; decide
  add_mem' hz hw := ⟨ratAdd hz.1 hw.1, ratAdd hz.2 hw.2⟩
  mul_mem' hz hw := ⟨ratSub (ratMul hz.1 hw.1) (ratMul hz.2 hw.2),
    ratAdd (ratMul hz.1 hw.2) (ratMul hz.2 hw.1)⟩
  neg_mem' hz := ⟨hz.1, ratNeg.mpr hz.2⟩

local instance (z : Qi) : Decidable (z ∈ integers) := qiIntDec z

private theorem conjInt (z : Qi) : z.conj ∈ integers ↔ z ∈ integers := by
  change (isRatInt2 z.re ∧ isRatInt2 (-z.im)) ↔ _
  rw [ratNeg]
  rfl

private theorem no_common_prime {p : ℕ} (hp : p.Prime) (q : ℚ)
    (hn : (p : ℤ) ∣ q.num) (hd : p ∣ q.den) : False := by
  have hh : p ∣ Nat.gcd q.num.natAbs q.den :=
    Nat.dvd_gcd (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hn)) hd
  rw [q.reduced.gcd_eq_one] at hh
  exact hp.not_dvd_one hh

private theorem twoSquare {r s : ℚ} (hs : isRatInt2 s) (h : 2 * (r * r) = s) :
    isRatInt2 r := by
  unfold isRatInt2 at *
  by_contra hr
  have hd : 2 ∣ r.den := by omega
  have hn : ¬ (2 : ℤ) ∣ r.num := fun hh => no_common_prime Nat.prime_two r hh hd
  obtain ⟨k, hk⟩ := hd
  have he : (2 : ℤ) * r.num ^ 2 * (s.den : ℤ) = s.num * (r.den : ℤ) ^ 2 := by
    have hh := h
    conv at hh => lhs; rw [← r.num_div_den]
    conv at hh => rhs; rw [← s.num_div_den]
    have hrn : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
    have hsn : (s.den : ℚ) ≠ 0 := by exact_mod_cast s.den_nz
    field_simp [hrn, hsn] at hh
    exact_mod_cast (show (2 : ℚ) * (r.num : ℚ) ^ 2 * (s.den : ℚ) =
      (s.num : ℚ) * (r.den : ℚ) ^ 2 by nlinarith only [hh])
  rw [hk] at he
  push_cast at he
  have he' : r.num ^ 2 * (s.den : ℤ) = 2 * (s.num * (k : ℤ)^2) := by
    nlinarith only [he]
  have hz := congrArg (fun x : ℤ => (x : ZMod 2)) he'
  have hnz : (r.num : ZMod 2) ≠ 0 := by
    intro h0
    exact hn ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
  have hsz : (s.den : ZMod 2) ≠ 0 := by
    intro h0
    have := (ZMod.natCast_eq_zero_iff _ _).mp h0
    omega
  push_cast at hz
  have hz' : (r.num : ZMod 2)^2 * (s.den : ZMod 2) = 0 := by
    rw [hz, show (2 : ZMod 2) = 0 by decide +kernel, zero_mul]
  exact (mul_ne_zero (pow_ne_zero _ hnz) hsz) hz'

private abbrev invPi : Qi := ⟨1 / 2, -1 / 2⟩

private theorem dividePi {z : Qi} {q : ℚ} (hz : z ∈ integers) (hq : isRatInt2 q)
    (h : z.norm = 2 * q) : z * invPi ∈ integers := by
  change isRatInt2 (Qi.mul z invPi).re ∧ isRatInt2 (Qi.mul z invPi).im
  change z.re * z.re + z.im * z.im = 2 * q at h
  exact ⟨twoSquare (ratAdd hq (ratMul hz.1 hz.2)) (by simp [Qi.mul]; nlinarith only [h]),
    twoSquare (ratSub hq (ratMul hz.1 hz.2)) (by simp [Qi.mul]; nlinarith only [h])⟩

private theorem pi_inv : pi * invPi = 1 := by decide +kernel
private theorem piInt : pi ∈ integers := by decide +kernel
private theorem lamInvInt : lamInv ∈ integers := by decide +kernel

private theorem lamPi (z : Qi) : isInt2 (Qi.mul z lamInv) ↔ isInt2 (Qi.mul z pi) := by
  change z * lamInv ∈ integers ↔ z * pi ∈ integers
  have h1 : lamInv * (⟨0, -1⟩ : Qi) = pi := by decide +kernel
  have h2 : pi * (⟨0, 1⟩ : Qi) = lamInv := by decide +kernel
  have hi : (⟨0, 1⟩ : Qi) ∈ integers := by decide +kernel
  have hni : (⟨0, -1⟩ : Qi) ∈ integers := by decide +kernel
  exact ⟨fun h => by rw [← h1, ← mul_assoc]; exact integers.mul_mem h hni,
    fun h => by rw [← h2, ← mul_assoc]; exact integers.mul_mem h hi⟩

private abbrev M := Matrix (Fin 3) (Fin 3) Qi
private abbrev J : M := H_J
private abbrev ct (A : M) : M := matConjT A

private theorem mMul (A B : M) : matMul A B = A * B := by
  funext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  rfl

private theorem mId : matId = (1 : M) := by
  funext i j
  simp only [matId, Matrix.one_apply]
  rfl

private theorem mDet (A : M) : matDet A = A.det := by
  rw [Matrix.det_fin_three]
  change A 0 0 * (A 1 1 * A 2 2 + -(A 1 2 * A 2 1)) +
    A 0 1 * (A 1 2 * A 2 0 + -(A 1 0 * A 2 2)) +
    A 0 2 * (A 1 0 * A 2 1 + -(A 1 1 * A 2 0)) = _
  ring

private theorem mVec (A : M) (v : Vec3) : matVec A v = A.mulVec v := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rfl

private theorem conjMul (A B : M) : ct (A * B) = ct B * ct A := by
  rw [← mMul A B, ← mMul (ct B) (ct A)]
  funext i j
  apply qiExt <;> simp [ct, matConjT, matMul, Qi.conj, Qi.mul, Qi.add] <;> ring

private theorem conjConj (A : M) : matConjT (matConjT A) = A := by
  funext i j
  apply qiExt <;> simp [matConjT, Qi.conj]

private theorem jSquare : J * J = (1 : M) := by
  rw [← mMul J J, ← mId]
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem jConj : ct J = J := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem jDet : J.det = -(1 : Qi) := by
  rw [← mDet J]
  change matDet J = Qi.neg Qi.one
  decide +kernel

private theorem unitary {H g : M} : inU H g ↔ ct g * (H * g) = H := by
  unfold inU
  rw [mMul H g, mMul (ct g) (H * g)]
  rfl

private theorem special {H g : M} : inSU H g ↔ inU H g ∧ g.det = 1 := by
  simp only [inSU, mDet]
  rfl

private theorem intMul {A B : M} (hA : isIntMat A) (hB : isIntMat B) :
    isIntMat (A * B) := by
  intro i j
  change (A * B) i j ∈ integers
  rw [Matrix.mul_apply]
  exact integers.sum_mem fun k _ => integers.mul_mem (hA i k) (hB k j)

private theorem standardForward (A : M) :
    (∀ v, inStd v → inStd (A.mulVec v)) ↔ isIntMat A := by
  constructor
  · intro h i j
    have hcol : inStd (A.mulVec (@Pi.single (Fin 3) (fun _ => Qi) _ _ j 1)) :=
      h _ ⟨by change @Pi.single (Fin 3) (fun _ => Qi) _ _ j 1 0 ∈ integers; simp [Pi.single_apply, apply_ite],
           by change @Pi.single (Fin 3) (fun _ => Qi) _ _ j 1 1 ∈ integers; simp [Pi.single_apply, apply_ite],
           by change @Pi.single (Fin 3) (fun _ => Qi) _ _ j 1 2 ∈ integers; simp [Pi.single_apply, apply_ite]⟩
    rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul] at hcol
    fin_cases i
    · exact hcol.1
    · exact hcol.2.1
    · exact hcol.2.2
  · intro h v hv
    have hv' (i : Fin 3) : v i ∈ integers := by
      fin_cases i
      · exact hv.1
      · exact hv.2.1
      · exact hv.2.2
    have hi (i : Fin 3) : (A.mulVec v) i ∈ integers := by
      rw [Matrix.mulVec, dotProduct]
      exact integers.sum_mem fun j _ => integers.mul_mem (h i j) (hv' j)
    exact ⟨hi 0, hi 1, hi 2⟩


private theorem jEntries (i j : Fin 3) : J i j = if i.rev = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem jLeft (A : M) (i j : Fin 3) : (J * A) i j = A i.rev j := by
  simp [Matrix.mul_apply, jEntries, ite_mul]

private theorem jRight (A : M) (i j : Fin 3) : (A * J) i j = A i j.rev := by
  simp [Matrix.mul_apply, jEntries, Fin.rev_eq_iff, mul_ite]

private abbrev uInv (g : M) : M := J * (ct g * J)

private theorem uInvLeft {g : M} (h : inU J g) : uInv g * g = 1 := by
  have he := unitary.mp h
  calc
    uInv g * g = J * (ct g * (J * g)) := by simp only [uInv, Matrix.mul_assoc]
    _ = 1 := by rw [he, jSquare]

private theorem uInvRight {g : M} (h : inU J g) : g * uInv g = 1 :=
  mul_eq_one_comm.mp (uInvLeft h)

private theorem uInvEntry (g : M) (i j : Fin 3) :
    uInv g i j = (g j.rev i.rev).conj := by
  change (J * (ct g * J)) i j = _
  rw [jLeft, jRight]
  rfl

private theorem uInvUnitary {g : M} (h : inU J g) : inU J (uInv g) := by
  apply unitary.mpr
  have hh : g * (J * ct g) = J := by
    have hh := congrArg (fun A : M => A * J) (uInvRight h)
    simpa only [uInv, Matrix.mul_assoc, jSquare, Matrix.mul_one, Matrix.one_mul] using hh
  simp only [uInv, conjMul, jConj, conjConj, Matrix.mul_assoc]
  calc
    J * (g * (J * (J * (J * (ct g * J))))) = J * ((g * (J * ct g)) * J) := by
      simp only [← Matrix.mul_assoc, jSquare, Matrix.mul_one]
    _ = J := by rw [hh, jSquare, Matrix.mul_one]

private theorem inBasisForward {L : Vec3 → Prop} {D E g : M} (hDE : D * E = 1)
    (hED : E * D = 1) (hL : ∀ v, L v ↔ inStd (D.mulVec v)) :
    (∀ v, L v → L (g.mulVec v)) ↔ isIntMat (D * (g * E)) := by
  have hc (v : Vec3) : (D * (g * E)).mulVec v = D.mulVec (g.mulVec (E.mulVec v)) := by
    simp only [Matrix.mulVec_mulVec]
  rw [← standardForward]
  constructor
  · intro h v hv
    have hh : L (E.mulVec v) := (hL _).2 (by
      rwa [Matrix.mulVec_mulVec, hDE, Matrix.one_mulVec])
    rw [hc]
    exact (hL _).1 (h _ hh)
  · intro h v hv
    apply (hL _).2
    have hh := h _ ((hL _).1 hv)
    have he : E.mulVec (D.mulVec v) = v := by rw [Matrix.mulVec_mulVec, hED, Matrix.one_mulVec]
    rwa [hc, he] at hh

private theorem stabBasis {L : Vec3 → Prop} {D E g h : M} (hDE : D * E = 1)
    (hED : E * D = 1) (hL : ∀ v, L v ↔ inStd (D.mulVec v))
    (hgh : g * h = 1) (hhg : h * g = 1) :
    stabs L g ↔ isIntMat (D * (g * E)) ∧ isIntMat (D * (h * E)) := by
  have hg := inBasisForward (g := g) hDE hED hL
  have hh := inBasisForward (g := h) hDE hED hL
  constructor
  · intro hs
    refine ⟨hg.1 (fun v hv => by rw [← mVec g]; exact (hs v).1 hv), hh.1 ?_⟩
    intro v hv
    apply (hs (h.mulVec v)).2
    rwa [mVec g, Matrix.mulVec_mulVec, hgh, Matrix.one_mulVec]
  · rintro ⟨hg', hh'⟩ v
    rw [mVec g]
    refine ⟨hg.2 hg' v, fun hv => ?_⟩
    have ht := hh.2 hh' (g.mulVec v) hv
    rwa [Matrix.mulVec_mulVec, hhg, Matrix.one_mulVec] at ht

private abbrev d (a : Qi) : Fin 3 → Qi := fun i => if i = 1 then 1 else a
private abbrev D : M := Matrix.diagonal (d pi)
private abbrev E : M := Matrix.diagonal (d invPi)

private theorem de : D * E = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi : i = 1 <;> simp [d, hi, pi_inv]

private theorem ed : E * D = 1 := mul_eq_one_comm.mp de

private theorem basisL1 (v : Vec3) : inL1 v ↔ inStd (D.mulVec v) := by
  have h0 : D.mulVec v 0 = v 0 * pi := by
    rw [Matrix.mulVec_diagonal, mul_comm]
    rfl
  have h1 : D.mulVec v 1 = v 1 := by simp [Matrix.mulVec_diagonal, d]
  have h2 : D.mulVec v 2 = v 2 * pi := by
    rw [Matrix.mulVec_diagonal, mul_comm]
    rfl
  simp only [inL1, inStd, h0, h1, h2, lamPi]
  rfl

private theorem conjugatedEntry (g : M) (i j : Fin 3) :
    (D * (g * E)) i j = d pi i * (g i j * d invPi j) := by
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]

private theorem midIntegral {g : M} (h : isIntMat (D * (g * E))) (j : Fin 3) :
    isInt2 (g 1 j) := by
  have hh := h 1 j
  rw [conjugatedEntry] at hh
  change d pi 1 * (g 1 j * d invPi j) ∈ integers at hh
  have hj : d invPi j * d pi j = 1 := by
    by_cases hj : j = 1 <;> simp [d, hj, mul_comm invPi pi, pi_inv]
  have hd : d pi j ∈ integers := by
    by_cases hj : j = 1 <;> simp [d, hj, piInt]
  have ht := integers.mul_mem hh hd
  change (1 : Qi) * (g 1 j * d invPi j) * d pi j ∈ integers at ht
  change g 1 j ∈ integers
  simpa only [one_mul, mul_assoc, hj, mul_one] using ht

private theorem intFromL1 {g : M} (h : inU J g) (hs : stabs inL1 g) : isIntMat g := by
  obtain ⟨hg, hh⟩ := (stabBasis de ed basisL1 (uInvRight h) (uInvLeft h)).1 hs
  intro i j
  by_cases hi : i = 1
  · subst i
    exact midIntegral hg j
  by_cases hj : j = 1
  · subst j
    have ht := midIntegral hh i.rev
    rw [uInvEntry, Fin.rev_rev, show (1 : Fin 3).rev = 1 by decide +kernel] at ht
    exact (conjInt _).1 ht
  have ht := hg i j
  rw [conjugatedEntry] at ht
  simpa only [d, hi, hj, if_false, mul_left_comm pi, pi_inv, mul_one] using ht

private theorem dividedMiddle {g : M} (hu : inU J g) (hg : isIntMat g)
    (j : Fin 3) (hj : j ≠ 1) : g 1 j * invPi ∈ integers := by
  have he := congrFun (congrFun (unitary.mp hu) j) j
  have hz : J j j = 0 := by
    fin_cases j
    · decide +kernel
    · exact (hj rfl).elim
    · decide +kernel
  rw [hz, Matrix.mul_apply, Fin.sum_univ_three, jLeft, jLeft, jLeft] at he
  have hre := congrArg Qi.re he
  change (Qi.add (Qi.add (Qi.mul (g 0 j).conj (g 2 j))
    (Qi.mul (g 1 j).conj (g 1 j))) (Qi.mul (g 2 j).conj (g 0 j))).re = 0 at hre
  simp [Qi.add, Qi.mul, Qi.conj] at hre
  apply dividePi (hg 1 j)
    (ratNeg.mpr (ratAdd (ratMul (hg 0 j).1 (hg 2 j).1)
      (ratMul (hg 0 j).2 (hg 2 j).2)))
  unfold Qi.norm
  nlinarith only [hre]

private theorem conjugatedInt {g : M} (hu : inU J g) (hg : isIntMat g) :
    isIntMat (D * (g * E)) := by
  intro i j
  rw [conjugatedEntry]
  change d pi i * (g i j * d invPi j) ∈ integers
  by_cases hj : j = 1
  · have hd : d pi i ∈ integers := by
      by_cases hi : i = 1 <;> simp [d, hi, piInt]
    simpa only [d, hj, if_true, mul_one] using integers.mul_mem hd (hg i j)
  by_cases hi : i = 1
  · subst i
    simpa only [d, if_true, hj, if_false, one_mul] using dividedMiddle hu hg j hj
  have h := hg i j
  change g i j ∈ integers at h
  simpa only [d, hi, hj, if_false, mul_left_comm pi, pi_inv, mul_one] using h

private theorem stabL1 {g : M} (h : inU J g) : stabs inL1 g ↔ isIntMat g := by
  refine ⟨intFromL1 h, fun hg => ?_⟩
  apply (stabBasis de ed basisL1 (uInvRight h) (uInvLeft h)).2
  exact ⟨conjugatedInt h hg, conjugatedInt (uInvUnitary h) (fun i j => by
    rw [uInvEntry]
    exact (conjInt _).2 (hg j.rev i.rev))⟩

private abbrev K : M := H_diag

private def U : M := !![1, 1, 0; 0, -1, 1; 1, 1, -1]
private def V : M := !![0, 1, 1; 1, -1, -1; 1, 0, -1]

private theorem uDet : U.det = 1 := by rw [← mDet U]; decide +kernel

private theorem vDet : V.det = 1 := by rw [← mDet V]; decide +kernel

private theorem uv : U * V = 1 := by
  rw [← mMul U V, ← mId]
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem vu : V * U = 1 := mul_eq_one_comm.mp uv

private theorem uGram : ct U * (K * U) = J := by
  rw [← mMul K U, ← mMul (ct U) (matMul K U)]
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem vGram : ct V * (J * V) = K := by
  rw [← mMul J V, ← mMul (ct V) (matMul J V)]
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem uInt : isIntMat U := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem vInt : isIntMat V := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem transportSU {H H' P Q g : M} (hP : P.det = 1) (hQ : Q.det = 1)
    (hPH : ct P * (H' * P) = H) (hQH : ct Q * (H * Q) = H')
    (hg : inSU H g) : inSU H' (P * (g * Q)) := by
  obtain ⟨hg, hd⟩ := special.mp hg
  refine special.mpr ⟨unitary.mpr ?_, by rw [Matrix.det_mul, Matrix.det_mul, hP, hQ, hd, mul_one, mul_one]⟩
  calc
    ct (P * (g * Q)) * (H' * (P * (g * Q))) =
        ct Q * (ct g * ((ct P * (H' * P)) * (g * Q))) := by
      simp only [conjMul, Matrix.mul_assoc]
    _ = ct Q * ((ct g * (H * g)) * Q) := by rw [hPH, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = H' := by rw [unitary.mp hg, hQH]

private theorem part1 :
    Qi.add lam lam.conj = Qi.neg Qi.one ∧
      (∀ z : Qi, isInt2 (Qi.mul z lamInv) ↔ isInt2 (Qi.mul z pi)) ∧
      (∀ g : Mat3, inSU H_J g → (stabs inL1 g ↔ isIntMat g)) ∧
      (∃ U Uinv : Mat3,
        isIntMat U ∧ isIntMat Uinv ∧
        matDet U = Qi.one ∧
        matMul U Uinv = matId ∧ matMul Uinv U = matId ∧
        matMul (matConjT U) (matMul H_diag U) = H_J ∧
        ∀ g : Mat3,
          (inSU H_J g ∧ stabs inL1 g) ↔
            (inSU H_diag (matMul U (matMul g Uinv)) ∧
              isIntMat (matMul U (matMul g Uinv)))) := by
  refine ⟨by decide +kernel, lamPi, fun g hg => stabL1 hg.1, U, V, uInt, vInt,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact (mDet U).trans uDet
  · rw [mMul U V, mId, uv]
  · rw [mMul V U, mId, vu]
  · rw [mMul K U, mMul (ct U) (K * U)]
    exact uGram
  · intro g
    let A : M := g
    change (inSU J A ∧ stabs inL1 A) ↔
      (inSU K (matMul U (matMul A V)) ∧ isIntMat (matMul U (matMul A V)))
    rw [mMul A V, mMul U (A * V)]
    have hr : V * ((U * (A * V)) * U) = A := by
      calc
        V * ((U * (A * V)) * U) = (V * U) * (A * (V * U)) := by
          simp only [Matrix.mul_assoc]
        _ = A := by rw [vu, Matrix.mul_one, Matrix.one_mul]
    constructor
    · rintro ⟨hs, hl⟩
      exact ⟨transportSU uDet vDet uGram vGram hs,
        intMul uInt (intMul ((stabL1 hs.1).1 hl) vInt)⟩
    · rintro ⟨hs, hi⟩
      have hs' := transportSU vDet uDet vGram uGram hs
      have hi' := intMul vInt (intMul hi uInt)
      rw [hr] at hs' hi'
      exact ⟨hs', (stabL1 hs'.1).2 hi'⟩

private theorem jVec (v : Vec3) (i : Fin 3) : J.mulVec v i = v i.rev := by
  simp [Matrix.mulVec, dotProduct, jEntries, ite_mul]

private theorem l0Integral (v : Vec3) (hv : inL0 v) :
    isRatInt2 (hermForm H_J v v).re ∧ (hermForm H_J v v).im = 0 := by
  have hr : (0 : Fin 3).rev = 2 := by decide +kernel
  have hm : (1 : Fin 3).rev = 1 := by decide +kernel
  have hl : (2 : Fin 3).rev = 0 := by decide +kernel
  have hv0 : v 0 ∈ integers := hv.1
  have hx : (v 0).conj * (v 2 * lamInv) ∈ integers := by
    exact integers.mul_mem ((conjInt _).2 hv0) hv.2.2
  have hRe : (hermForm H_J v v).re =
      (v 1).norm - (Qi.mul (v 0).conj (Qi.mul (v 2) lamInv)).re +
        (Qi.mul (v 0).conj (Qi.mul (v 2) lamInv)).im := by
    simp only [hermForm, mVec J, jVec, hr, hm, hl, Qi.norm, Qi.mul, Qi.add, Qi.conj, lamInv]
    ring
  refine ⟨?_, ?_⟩
  · rw [hRe]
    exact ratAdd (ratSub (ratAdd (ratMul hv.2.1.1 hv.2.1.1) (ratMul hv.2.1.2 hv.2.1.2))
      hx.1) hx.2
  · simp only [hermForm, mVec J, jVec, hr, hm, hl, Qi.mul, Qi.add, Qi.conj]
    ring

private abbrev D0 : M := Matrix.diagonal ![1, 1, lamInv]
private abbrev E0 : M := Matrix.diagonal ![1, 1, lam]

private theorem de0 : D0 * E0 = 1 := by
  rw [← mMul D0 E0, ← mId]
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem basisL0 (v : Vec3) : inL0 v ↔ inStd (D0.mulVec v) := by
  have h0 : D0.mulVec v 0 = v 0 := by
    rw [Matrix.mulVec_diagonal]
    exact one_mul _
  have h1 : D0.mulVec v 1 = v 1 := by
    rw [Matrix.mulVec_diagonal]
    exact one_mul _
  have h2 : D0.mulVec v 2 = v 2 * lamInv := by
    rw [Matrix.mulVec_diagonal, mul_comm]
    rfl
  simp only [inL0, inStd, h0, h1, h2]
  rfl

private def lower : M := !![1, 0, 0; 1, 1, 0; lam, -1, 1]
private def swap : M := !![0, 0, -1; 0, -1, 0; -1, 0, 0]

private theorem lowerU : inU J lower := by
  unfold inU
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem swapU : inU J swap := by
  unfold inU
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem lowerL0 : stabs inL0 lower := by
  apply (stabBasis de0 (mul_eq_one_comm.mp de0) basisL0 (uInvRight lowerU) (uInvLeft lowerU)).2
  refine ⟨?_, ?_⟩
  · intro i j
    rw [← mMul lower E0, ← mMul D0 (matMul lower E0)]
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i j
    rw [← mMul (uInv lower) E0, ← mMul D0 (matMul (uInv lower) E0)]
    change isInt2 (matMul D0 (matMul (J * (ct lower * J)) E0) i j)
    rw [← mMul (ct lower) J, ← mMul J (matMul (ct lower) J)]
    fin_cases i <;> fin_cases j <;> decide +kernel

private theorem part2 :
    (∀ v : Vec3, inL0 v → isRatInt2 (hermForm H_J v v).re ∧ (hermForm H_J v v).im = 0) ∧
      (∀ v : Vec3, inStd v → inL0 v) ∧ (∃ v : Vec3, inL0 v ∧ ¬ inStd v) ∧
      (∀ v : Vec3, inL0 v → inL1 v) ∧ (∃ v : Vec3, inL1 v ∧ ¬ inL0 v) ∧
      (∃ g : Mat3, inSU H_J g ∧ stabs inL0 g ∧ ¬ stabs inL1 g) ∧
      (∃ g : Mat3, inSU H_J g ∧ stabs inL1 g ∧ ¬ stabs inL0 g) := by
  have hL : inL0 (![0, 0, lam] : Vec3) := by
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  refine ⟨l0Integral, ?_, ⟨![0, 0, lam], hL, ?_⟩, ?_, ⟨![invPi, 0, 0], ?_, ?_⟩,
    ⟨lower, ⟨lowerU, by decide +kernel⟩, lowerL0, ?_⟩,
    ⟨swap, ⟨swapU, by decide +kernel⟩, ?_, ?_⟩⟩
  · intro v h
    exact ⟨h.1, h.2.1, integers.mul_mem h.2.2 lamInvInt⟩
  · intro h
    exact (by decide +kernel : ¬ isInt2 lam) h.2.2
  · intro v h
    exact ⟨integers.mul_mem h.1 piInt, h.2⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro h
    exact (by decide +kernel : ¬ isInt2 invPi) h.1
  · intro h
    exact (by decide +kernel : ¬ isInt2 (lower 2 0)) ((stabL1 lowerU).1 h 2 0)
  · apply (stabL1 swapU).2
    intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro h
    have hh := (h _).1 hL
    exact (by decide +kernel : ¬ isInt2 (matVec swap ![0, 0, lam] 0)) hh.1

private abbrev real (q : ℚ) : Qi := ⟨q, 0⟩
private abbrev scaled (c : Qi) (g : M) : M := matScale c g

private theorem realMul (x y : ℚ) : real x * real y = real (x * y) := by
  change Qi.mul (real x) (real y) = _
  apply qiExt <;> simp [Qi.mul]

private theorem realPow (x : ℚ) (n : ℕ) : real x ^ n = real (x ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih => rw [pow_succ, pow_succ, ih, realMul]

private theorem conjugateNorm (z : Qi) : z.conj * z = real z.norm := by
  change Qi.mul z.conj z = _
  apply qiExt <;> simp [Qi.mul, Qi.conj, Qi.norm] <;> ring

private theorem normConj (z : Qi) : z.conj.norm = z.norm := by
  simp [Qi.conj, Qi.norm]

private theorem scaleSmul (c : Qi) (g : M) : scaled c g = c • g := rfl

private theorem conjScale (c : Qi) (g : M) : ct (scaled c g) = scaled c.conj (ct g) := by
  funext i j
  apply qiExt <;> simp [ct, scaled, matConjT, matScale, Qi.conj, Qi.mul] <;> ring

private theorem detConj (g : M) : (ct g).det = g.det.conj := by
  rw [← mDet (ct g), ← mDet g]
  apply qiExt <;> simp [ct, matConjT, matDet, Qi.conj, Qi.add, Qi.mul, Qi.neg] <;> ring

private theorem detScale (c : Qi) (g : M) : (scaled c g).det = c ^ 3 * g.det := by
  rw [scaleSmul, Matrix.det_smul, Fintype.card_fin]

private theorem scaleForm (c : Qi) (H g : M) :
    ct (scaled c g) * (H * scaled c g) = scaled (real c.norm) (ct g * (H * g)) := by
  rw [conjScale]
  simp only [scaleSmul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [mul_comm c c.conj, conjugateNorm]

private theorem scaleUnitary {g : M} (h : inU J g) (c : Qi) :
    inU J (scaled c g) ↔ c.norm = 1 := by
  rw [unitary, scaleForm, unitary.mp h]
  constructor
  · intro hh
    have he := congrArg Qi.re (congrFun (congrFun hh 1) 1)
    change (Qi.mul ⟨c.norm, 0⟩ Qi.one).re = Qi.one.re at he
    simpa [Qi.mul, Qi.one] using he
  · intro hh
    rw [hh, show real 1 = (1 : Qi) from rfl, scaleSmul, one_smul]

private theorem rescale (g : M) (μ : ℚ) (h : inGU J g μ) :
    ∃ c : Qi, c ≠ Qi.zero ∧ inU J (scaled c g) := by
  obtain ⟨hm, hg⟩ := h
  rw [mMul J g, mMul (ct g) (J * g)] at hg
  change ct g * (J * g) = scaled (real μ) J at hg
  have hd := congrArg Matrix.det hg
  simp only [Matrix.det_mul, detScale, detConj, jDet, neg_mul, mul_neg, mul_one,
    neg_inj, ← mul_assoc, conjugateNorm, realPow] at hd
  have hn : g.det.norm = μ ^ 3 := congrArg Qi.re hd
  let c : Qi := ⟨g.det.re / μ^2, -g.det.im / μ^2⟩
  have hc : c.norm = 1 / μ := by
    change g.det.re * g.det.re + g.det.im * g.det.im = μ ^ 3 at hn
    dsimp [c, Qi.norm]
    field_simp [hm]
    nlinarith only [hn]
  refine ⟨c, ?_, unitary.mpr ?_⟩
  · intro hz
    rw [hz] at hc
    exact (one_div_ne_zero hm) (by simpa [Qi.norm, Qi.zero] using hc.symm)
  · rw [scaleForm, hg, hc]
    simp only [scaleSmul, smul_smul, realMul, one_div_mul_cancel hm]
    exact one_smul Qi J

private theorem normCube (g : M) (c : Qi) (hg : inSU J g)
    (hid : matScale c g = matId) : c.norm = 1 ∧ Qi.mul (Qi.mul c c) c = Qi.one := by
  change scaled c g = matId at hid
  rw [mId] at hid
  have hi : inU J (1 : M) := by
    rw [unitary]
    have hc : ct (1 : M) = 1 := by
      rw [← mId]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [hc, Matrix.mul_one, Matrix.one_mul]
  have hc := (scaleUnitary hg.1 c).mp (hid ▸ hi)
  have he := congrArg Matrix.det hid
  rw [detScale, (special.mp hg).2, mul_one, Matrix.det_one] at he
  simp only [pow_succ, pow_zero, one_mul] at he
  exact ⟨hc, he⟩

private theorem cubeLift (g : M) (hg : inU J g) :
    (∃ c : Qi, inSU J (matScale c g)) ↔
      ∃ w : Qi, w.norm = 1 ∧ Qi.mul (Qi.mul w w) w = matDet g := by
  have hpow (z : Qi) (hz : z.norm = 1) : z.conj ^ 3 * z ^ 3 = 1 := by
    rw [← mul_pow, conjugateNorm, hz]
    exact one_pow 3
  constructor
  · rintro ⟨c, hc⟩
    have hcn := (scaleUnitary hg c).mp hc.1
    have hd := (special.mp hc).2
    change (scaled c g).det = 1 at hd
    rw [detScale] at hd
    refine ⟨c.conj, (normConj c).trans hcn, ?_⟩
    rw [mDet g]
    have he : c.conj ^ 3 = g.det := calc
      c.conj ^ 3 = c.conj ^ 3 * (c ^ 3 * g.det) := by rw [hd, mul_one]
      _ = g.det := by rw [← mul_assoc, hpow c hcn, one_mul]
    simp only [pow_succ, pow_zero, one_mul] at he
    exact he
  · rintro ⟨w, hw, hwd⟩
    refine ⟨w.conj, special.mpr ⟨(scaleUnitary hg w.conj).mpr ((normConj w).trans hw), ?_⟩⟩
    change (scaled w.conj g).det = 1
    rw [detScale]
    have he : w ^ 3 = g.det := by
      rw [← mDet g]
      simp only [pow_succ, pow_zero, one_mul]
      exact hwd
    rw [← he, hpow w hw]

private theorem noRationalRoot (t : ℚ) (ht : 5 * t^3 - 15 * t = 6) : False := by
  have he : 5 * t.num^3 - 15 * t.num * (t.den : ℤ)^2 = 6 * (t.den : ℤ)^3 := by
    conv at ht => lhs; rw [← t.num_div_den]
    have hn : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_nz
    field_simp [hn] at ht
    exact_mod_cast (show (5 : ℚ) * (t.num : ℚ)^3 - 15 * (t.num : ℚ) * (t.den : ℚ)^2 =
      6 * (t.den : ℚ)^3 by nlinarith only [ht])
  have hd : 5 ∣ t.den := by
    have hh := congrArg (fun x : ℤ => (x : ZMod 5)) he
    push_cast at hh
    rw [show (5 : ZMod 5) = 0 by decide +kernel,
      show (15 : ZMod 5) = 0 by decide +kernel] at hh
    have h6d : (6 : ZMod 5) * (t.den : ZMod 5)^3 = 0 := by linear_combination -hh
    have h6 : (6 : ZMod 5) ≠ 0 := by decide +kernel
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    by_contra hn
    exact (mul_ne_zero h6 (pow_ne_zero 3 hn)) h6d
  have hnum : (5 : ℤ) ∣ t.num := by
    obtain ⟨k, hk⟩ := hd
    rw [hk] at he
    push_cast at he
    have hh : t.num^3 = 5 * (15 * t.num * (k : ℤ)^2 + 30 * (k : ℤ)^3) := by
      nlinarith only [he]
    have hc := congrArg (fun x : ℤ => (x : ZMod 5)) hh
    push_cast at hc
    rw [show (5 : ZMod 5) = 0 by decide +kernel, zero_mul] at hc
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    by_contra hn
    exact (pow_ne_zero 3 hn) hc
  exact no_common_prime (by decide +kernel) t hnum hd

private abbrev alpha : Qi := ⟨3 / 5, 4 / 5⟩

private theorem alphaNotCube (w : Qi) (hn : w.norm = 1)
    (hc : Qi.mul (Qi.mul w w) w = alpha) : False := by
  apply noRationalRoot (2 * w.re)
  have he := congrArg Qi.re hc
  simp only [Qi.mul] at he
  unfold Qi.norm at hn
  nlinarith only [he, congrArg (fun q : ℚ => w.re * q) hn]

private def phase : M := Matrix.diagonal ![1, alpha, 1]

private theorem phaseU : inU J phase := by
  unfold inU
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem phaseInt : isIntMat phase := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem alphaInt (z : Qi) : isInt2 z ↔ isInt2 (alpha * z) := by
  change z ∈ integers ↔ alpha * z ∈ integers
  have ha : alpha ∈ integers := by decide +kernel
  have hb : alpha.conj ∈ integers := by decide +kernel
  have hc : alpha.conj * alpha = 1 := by decide +kernel
  refine ⟨integers.mul_mem ha, fun h => ?_⟩
  have he := integers.mul_mem hb h
  rwa [← mul_assoc, hc, one_mul] at he

private theorem part4 :
    ∃ g : Mat3,
      inU H_J g ∧ isIntMat g ∧ stabs inStd g ∧ stabs inL0 g ∧ stabs inL1 g ∧
      ∀ c : Qi, ¬ inSU H_J (matScale c g) := by
  have h0 (v : Vec3) : matVec phase v 0 = v 0 := by
    rw [mVec phase]
    unfold phase
    rw [Matrix.mulVec_diagonal]
    exact one_mul _
  have h1 (v : Vec3) : matVec phase v 1 = alpha * v 1 := by
    rw [mVec phase]
    unfold phase
    rw [Matrix.mulVec_diagonal]
    rfl
  have h2 (v : Vec3) : matVec phase v 2 = v 2 := by
    rw [mVec phase]
    unfold phase
    rw [Matrix.mulVec_diagonal]
    exact one_mul _
  refine ⟨phase, phaseU, phaseInt, ?_, ?_, (stabL1 phaseU).2 phaseInt, ?_⟩
  · intro v
    simp only [inStd, h0, h1, h2]
    rw [← alphaInt (v 1)]
  · intro v
    simp only [inL0, h0, h1, h2]
    rw [← alphaInt (v 1)]
  · intro c hc
    obtain ⟨w, hw, hd⟩ := (cubeLift phase phaseU).1 ⟨c, hc⟩
    have he : matDet phase = alpha := by decide +kernel
    rw [he] at hd
    exact alphaNotCube w hw hd

private abbrev imag : Qi := ⟨0, 1⟩
private def flip : Mat2 := !![Qi.zero, ⟨1 / 2, 1 / 2⟩; pi, Qi.zero]

private theorem imagInt (z : Qi) : isInt2 z ↔ isInt2 (imag * z) := by
  change z ∈ integers ↔ imag * z ∈ integers
  have hi : imag ∈ integers := by decide +kernel
  have hn : -imag ∈ integers := integers.neg_mem hi
  have h : (-imag) * imag = 1 := by decide +kernel
  refine ⟨integers.mul_mem hi, fun hz => ?_⟩
  have ht := integers.mul_mem hn hz
  rwa [← mul_assoc, h, one_mul] at ht

private theorem flipDet (c : Qi) (h : mat2Det (mat2Scale c flip) = Qi.one) :
    Qi.mul c c = imag := by
  have hr := congrArg Qi.re h
  have hi := congrArg Qi.im h
  apply qiExt
  · simp [mat2Det, mat2Scale, flip, pi, Qi.mul, Qi.neg, Qi.add, Qi.one, Qi.zero] at hi
    simp [Qi.mul]
    nlinarith only [hi]
  · simp [mat2Det, mat2Scale, flip, pi, Qi.mul, Qi.neg, Qi.add, Qi.one, Qi.zero] at hr
    simp [Qi.mul]
    nlinarith only [hr]

private theorem imagNotSquare (c : Qi) (h : Qi.mul c c = imag) : False := by
  have hr := congrArg Qi.re h
  have hi := congrArg Qi.im h
  change c.re * c.re - c.im * c.im = 0 at hr
  change c.re * c.im + c.im * c.re = 1 at hi
  have hz : (c.re - c.im) * (c.re + c.im) = 0 := by nlinarith only [hr]
  have he : c.re = c.im := by
    rcases mul_eq_zero.mp hz with h₀ | h₁
    · linarith
    · nlinarith only [hi, sq_nonneg (c.re - c.im), sq_nonneg (c.re + c.im), h₁,
        congrArg (fun q : ℚ => q^2) h₁]
  have hh : c.re * c.re = 1 / 2 := by rw [← he] at hi; linarith
  have hns : ¬ IsSquare (1 / 2 : ℚ) := by norm_num
  exact hns ⟨c.re, hh.symm⟩

private theorem part5 :
    ∃ g : Mat2,
      inU2 g ∧
      (∃ c : Qi, c.norm = 1 ∧ mat2Mul g g = mat2Scale c mat2Id) ∧
      stabs2 inIwahori2 g ∧
      ¬ stabs2 inStd2 g ∧
      ∀ c : Qi, ¬ inSU2 (mat2Scale c g) := by
  refine ⟨flip, ?_, ⟨imag, by decide +kernel, ?_⟩, ?_, ?_, ?_⟩
  · unfold inU2
    funext i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · funext i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro v
    have h0 : mat2Vec flip v 0 = imag * (v 1 * invPi) := by
      change mat2Vec flip v 0 = Qi.mul imag (Qi.mul (v 1) invPi)
      apply qiExt <;> simp [mat2Vec, flip, Qi.mul, Qi.add, Qi.zero] <;> ring
    have h1 : Qi.mul (mat2Vec flip v 1) invPi = v 0 := by
      apply qiExt <;> simp [mat2Vec, flip, pi, Qi.mul, Qi.add, Qi.zero] <;> ring
    unfold inIwahori2
    rw [h0, h1, ← imagInt (v 1 * invPi)]
    exact and_comm
  · intro hs
    let v : Vec2 := ![Qi.zero, Qi.one]
    have hv : inStd2 v := ⟨by decide +kernel, by decide +kernel⟩
    exact (by decide +kernel : ¬ isInt2 (mat2Vec flip ![Qi.zero, Qi.one] 0)) ((hs v).1 hv).1
  · rintro c ⟨_, h⟩
    exact imagNotSquare c (flipDet c h)

theorem allParts : type_of% @OMA.S_mo_514014.main :=
  ⟨part1, part2, ⟨fun g μ h => rescale g μ h, fun g c hg hid => normCube g c hg hid,
    fun g hg => cubeLift g hg⟩, part4, part5⟩

end OMA.Helper

theorem OMA.solution : type_of% @OMA.S_mo_514014.main := OMA.Helper.allParts
