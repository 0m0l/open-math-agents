import OMAStatements.S_mo_435816
import Mathlib

-- Problem: mo-435816
-- Upstream: https://mathoverflow.net/questions/435816
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_435816
namespace OMA.Aux_mo_435816

lemma qe {x y : Quat} (a : x.re = y.re) (b : x.i = y.i)
    (c : x.j = y.j) (d : x.k = y.k) : x = y := by
  cases x
  cases y
  simp_all

lemma normpos (x : Quat) (h : x ≠ qzero) : 0 < qnormSq x := by
  by_contra! hn
  unfold qnormSq at hn
  apply h
  apply qe <;> simp [qzero] <;> nlinarith [sq_nonneg x.re, sq_nonneg x.i,
    sq_nonneg x.j, sq_nonneg x.k]

def row (a b x y : Quat) := qadd (qmul a x) (qmul b y)

lemma comp (a b c d e f x y : Quat) :
    row (row a b c e) (row a b d f) x y =
      row a b (row c d x y) (row e f x y) := by
  apply qe <;> simp [row, qadd, qmul] <;> ring

lemma act (g : Mat2H) (D : ADHM1) (x y : Quat) :
    gram1 (confAct1 g D) x y =
      gram1 D (row g.1.1 g.1.2 x y) (row g.2.1 g.2.2 x y) := by
  unfold gram1 confAct1
  dsimp only
  unfold row at *
  have hc := comp
  unfold row at hc
  rw [hc, hc]

lemma preserve (g : Mat2H) (D : ADHM1) (hg : IsInv2H g) (hd : IsADHM1 D) :
    IsADHM1 (confAct1 g D) := by
  constructor
  · intro x y
    rw [act]
    apply hd.1
  intro x y h
  rw [act]
  apply hd.2
  obtain ⟨m, _, hm⟩ := hg
  by_contra! hz
  have hh : (row (mat2H_mul m g).1.1 (mat2H_mul m g).1.2 x y,
      row (mat2H_mul m g).2.1 (mat2H_mul m g).2.2 x y) = (qzero, qzero) := by
    change (row (row _ _ _ _) (row _ _ _ _) x y,
      row (row _ _ _ _) (row _ _ _ _) x y) = _
    rw [comp, comp, hz.1, hz.2]
    simp [row, qadd, qmul, qzero]
  rw [hm] at hh
  simp [mat2H_id, row, qadd, qmul, qone, qzero] at hh
  exact h.elim (fun hx => hx (qe hh.1.1 hh.1.2.1 hh.1.2.2.1 hh.1.2.2.2)) (fun hy => hy (qe hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2))

lemma standard : IsADHM1 stdInstanton1 := by
  have he (x y : Quat) : gram1 stdInstanton1 x y =
      ⟨qnormSq x + qnormSq y, 0, 0, 0⟩ := by
    apply qe <;> simp [gram1, stdInstanton1, qadd, qmul, qconj, qzero, qone, qnormSq] <;> ring
  constructor
  · intro x y
    rw [he]
    exact ⟨rfl,rfl,rfl⟩
  intro x y h
  rw [he]
  change 0 < qnormSq x + qnormSq y
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg (normpos x h) (by unfold qnormSq; positivity)
  · exact add_pos_of_nonneg_of_pos (by unfold qnormSq; positivity) (normpos y h)

lemma affine (l : Rat) (b : Quat) (hl : 0 < l) :
    ∃ g : Mat2H, IsInv2H g ∧ confAct1 g stdInstanton1 = affineInstanton1 l b := by
  refine ⟨((qone,qneg b),(qzero,⟨l,0,0,0⟩)),
    ⟨((qone,qsmul l⁻¹ b),(qzero,⟨l⁻¹,0,0,0⟩)), ?_, ?_⟩, ?_⟩ <;>
    simp [mat2H_mul, mat2H_id, confAct1, stdInstanton1, affineInstanton1,
      qadd, qneg, qsmul, qmul, qzero, qone, hl.ne'] <;>
    field_simp <;> simp

lemma entry (p : Rat) (x y : Quat) (r c : Fin 2) :
    gram2 (stdInstanton2 p) x y r c =
      ⟨phiStd2 p (nullConeMap x y) r c,0,0,0⟩ := by
  fin_cases r <;> fin_cases c <;> apply qe <;>
    simp [gram2, stdInstanton2, phiStd2, nullConeMap, qnormSq, qmul, qadd,
      qconj, qneg, qsmul, qI, qzero, qone] <;> ring

lemma cone (x y : Quat) : minkQ (nullConeMap x y) = 0 := by
  simp [minkQ, nullConeMap, qnormSq, qmul, qconj]
  ring

lemma detpos (p u v a b c d : Rat) (hp : p ≠ 0)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hn : 0 < u ∨ 0 < v)
    (he : u*v = a^2+b^2+c^2+d^2) :
    let s := u + (1+p^2/2)^2*v
    0 < s + 2*a ∧ 0 < (s+2*a)*(s-2*a)-(-p^2*b)^2 := by
  intro s
  have hs : 0 < s := by
    unfold s
    rcases hn with h | h <;> positivity
  have h1 : 0 < s^2 - 4*a^2 - p^4*b^2 := by
    by_cases hz : u*v = 0
    · have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg d]
      rw [hb]
      nlinarith [sq_pos_of_pos hs, sq_nonneg c, sq_nonneg d]
    have ht : 0 < 4*p^2*(u*v) :=
      mul_pos (by positivity) (lt_of_le_of_ne (by positivity) (Ne.symm hz))
    have hi : s^2 - 4*a^2 - p^4*b^2 =
        (u-(1+p^2/2)^2*v)^2 + 4*p^2*(u*v) +
        p^4*(a^2+c^2+d^2) + 4*(b^2+c^2+d^2) := by
      unfold s
      linear_combination (4+p^4)*he
    rw [hi]
    positivity
  constructor
  · by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ p^4 by positivity) (sq_nonneg b),
      mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ s-2*a by linarith)]
  · linarith

lemma valid (p : Rat) (hp : p ≠ 0) : IsADHM2 (stdInstanton2 p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y r c
    rw [entry]
    exact ⟨rfl,rfl,rfl⟩
  · intro x y
    rw [entry, entry]
    rfl
  intro x y h
  rw [entry, entry, entry]
  let w := qmul x (qconj y)
  exact detpos p (qnormSq x) (qnormSq y) w.re w.i w.j w.k hp
    (by unfold qnormSq; positivity) (by unfold qnormSq; positivity)
    (h.imp (normpos x) (normpos y)) (sub_eq_zero.mp (cone x y))

abbrev Sq := Matrix (Fin 3) (Fin 3) Rat
def mat (A : Mat3) : Sq := Matrix.of A

lemma mm (A B : Mat3) : mat (mat3Mul A B) = mat A * mat B := by
  ext i j
  simp [mat, mat3Mul, Matrix.mul_apply, Fin.sum_univ_three]

lemma invEq (A : Mat3) :
    confInv A = (mat mat3J * mat A).det / (mat mat3J * mat A).trace ^ 3 := by
  rw [← mm]
  unfold confInv
  congr 1
  · simp [Matrix.det_fin_three, mat, mat3Det]
    ring
  · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, mat, mat3Tr]

lemma invariant (M P : Mat3) (a : Rat) (h : IsO21 P) (ha : a ≠ 0) :
    confInv (mat3Smul a (mat3Mul (mat3T P) (mat3Mul M P))) = confInv M := by
  let J := mat mat3J
  let Q := J * mat (mat3T P) * J
  have jj : J * J = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, mat, Matrix.mul_apply, Fin.sum_univ_three, mat3J]
  have orth : mat (mat3T P) * (J * mat P) = J := by
    unfold J
    rw [← mm, ← mm, show mat3Mul (mat3T P) (mat3Mul mat3J P) = mat3J from h]
  have qp : Q * mat P = 1 := by
    unfold Q
    rw [mul_assoc, mul_assoc, orth, jj]
  have pq := mul_eq_one_comm.mp qp
  have sim (X : Sq) :
      (Q * X * mat P).det = X.det ∧ (Q * X * mat P).trace = X.trace := by
    constructor
    · rw [Matrix.det_mul, Matrix.det_mul, mul_comm Q.det, mul_assoc,
        ← Matrix.det_mul, qp, Matrix.det_one, mul_one]
    · rw [Matrix.trace_mul_comm, ← mul_assoc, pq, one_mul]
  have eq : J * mat (mat3Smul a (mat3Mul (mat3T P) (mat3Mul M P))) =
      a • (Q * (J * mat M) * mat P) := by
    change J * (a • mat (mat3Mul (mat3T P) (mat3Mul M P))) = _
    rw [mm, mm, Matrix.mul_smul]
    unfold Q
    simp only [← mul_assoc, show J * mat (mat3T P) * J * J = J * mat (mat3T P) by
      rw [mul_assoc _ J J, jj, mul_one]]
  rw [invEq, invEq, eq, Matrix.det_smul, Matrix.trace_smul, (sim _).1, (sim _).2,
    Fintype.card_fin, smul_eq_mul, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 3 ha)]

def F (t : Rat) := t^2 / (2*(t+4)^3)

lemma formula (p : Rat) :
    confInv (stdDetMat p) = p^4*(p^2+2)^2 / (2*(p^4+2*p^2+4)^3) := by
  simp [confInv, mat3Mul, mat3J, mat3Tr, mat3Det, stdDetMat]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

lemma reduced (p : Rat) : confInv (stdDetMat p) = F (p^2*(p^2+2)) := by
  rw [formula]
  unfold F
  ring

lemma bound (t : Rat) (h : 0 ≤ t) :
    F t ≤ 1/54 ∧ (F t = 1/54 ↔ t = 8) := by
  have hd : 0 < 2*(t+4)^3 := by positivity
  have e : 1*(2*(t+4)^3)-t^2*54 = 2*(t-8)^2*(t+1) := by ring
  unfold F
  rw [div_le_div_iff₀ hd (by norm_num), div_eq_div_iff hd.ne' (by norm_num),
    ← sub_nonneg, e, eq_comm, ← sub_eq_zero, e]
  exact ⟨by positivity, by simp [show t+1 ≠ 0 by positivity, sub_eq_zero]⟩

lemma increasing (x y : Rat) (hx : 0 < x) (h : x < y) (hy : y ≤ 8) : F x < F y := by
  have hy' := hx.trans h
  have h1 : 0 ≤ 8-y := by linarith
  have h2 : 0 < 8-x := by linarith
  have h3 : 0 < 64-x*y := by nlinarith
  unfold F
  rw [div_lt_div_iff₀ (by positivity) (by positivity), ← sub_pos]
  have h4 := sub_pos.mpr h
  rw [show y^2*(2*(x+4)^3)-x^2*(2*(y+4)^3) =
    2*(y-x)*(8*x*(8-y)+8*y*(8-x)+x*y*(64-x*y)) by ring]
  positivity

lemma dual (p : Rat) (hp : p ≠ 0) :
    confInv (stdDetMat (2/p)) = confInv (stdDetMat p) := by
  rw [formula, formula]
  field_simp
  ring

lemma kernel (p a b c : Rat) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    minkQ ⟨-((1+p^2/2)^2)*a,a,0,0,b,c⟩ < 0 := by
  have ht : 0 < (1+p^2/2)^2*a^2 + b^2 + c^2 := by
    rcases h with h | h | h <;> positivity
  simp only [minkQ]
  linarith

end OMA.Aux_mo_435816

open OMA.Aux_mo_435816

theorem OMA.solution : type_of% @OMA.S_mo_435816.main := by
  refine ⟨⟨standard, preserve, affine⟩, ?_, invariant, ?_, ?_⟩
  · intro p hp
    refine ⟨valid p hp, ?_, ?_, ?_, ?_⟩
    · intro x y r c
      rw [entry]
    · intro a b c
      refine ⟨?_, kernel p a b c⟩
      intro r s
      fin_cases r <;> fin_cases s <;> simp [phiStd2]
    · intro v x y
      constructor <;> simp [minkQ, phiStd2] <;> ring
    · dsimp
      ring
  · intro p hp
    refine ⟨formula p, ?_, ?_, dual p hp⟩
    · rw [reduced]
      exact (bound _ (by positivity)).1
    · rw [reduced, (bound _ (by positivity)).2]
      constructor
      · intro h
        exact sub_eq_zero.mp ((mul_eq_zero.mp (show (p^2-2)*(p^2+4) = 0 by linarith)).resolve_right (by positivity))
      · intro h
        rw [h]
        norm_num
  · intro p q hp h hq
    have lt : confInv (stdDetMat p) < confInv (stdDetMat q) := by
      rw [reduced, reduced]
      refine increasing _ _ (mul_pos hp (by positivity)) ?_ ?_
      · nlinarith
      · nlinarith [sq_nonneg q]
    refine ⟨lt, ?_⟩
    rintro ⟨P,a,hP,ha,he⟩
    have hi := invariant (stdDetMat p) P a hP ha
    rw [he] at hi
    exact lt.ne hi.symm
