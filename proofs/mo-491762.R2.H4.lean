import OMAReductions.R_mo_491762_R2
import Mathlib

-- Corollary of the proved root proofs/mo-491762.lean (PR 295733): Sun.main_result
-- gives the coefficient bound for every T ≥ 1 (written T = k + 1) and every m, so the
-- finite reverse-band claim H4 (at m = 4*T - e) is an instance of the root bound.
-- R207 ROUTE-AROUND: the root body is vendored verbatim below (root lines 2–1780). The tail cites
-- Sun.main_result, not the statement-file placeholder for main (the unproved statement file, line 33;
-- citing that placeholder made this proof depend on an unproved theorem (queue289 rejection).


/-!
# Coefficientwise log-convexity of Sun's double sums

Credit: @damred

We prove the stronger bivariate inequality suggested in discussion note 2442374
on mo-491762.R2.H1. The argument is independent of the Fourier approach
reported in note 1029488 on the root.

Fix the two total indices a and b separately; conv is the resulting fourfold
sum. Write U_a for the degree-a homogeneous polynomial in z and 1-z whose
coefficients are u n a i k (i+k=a), and V_a similarly with v. Then, up to a
common positive factor, conv is the integral of U_a U_b or V_a V_b over
the unit interval. We implement integration only on monomials by the exact
factorial ratio B. The key linear functional, represented by ker, is

    G ↦ ∫ [2n(U_a - V_a) - 2τ(U_a + V_a)' - (1-2z)(U_a - U_a*)] G,

where τ = z(1-z) and the star reflects z about 1/2. Pairing this functional
with U_b + V_b, then adding the expression with a and b exchanged, cancels
the derivative terms by summation by parts and reflection (paired_sum).

The basis calculation below reduces positivity of the functional to tests
G = τ^r (1-z)^j with j at most four. After removing factorials, each test
is solved by two exact telescoping corrections on the i+k=a diagonal.
The remaining polynomial inequalities are certified by integer arithmetic,
including all boundary cases. The four small rows are checked separately.
-/

noncomputable section
namespace Sun
open Finset

/- A coefficient certificate checker. Evaluate an expression by mixed-radix Kronecker
   substitution at a large power of two. The high bit in each digit detects a negative
   coefficient; the mass check makes this valid even before carrying signed digits. -/
namespace Packed

abbrev Ix := Fin 4
abbrev Ex := Ix →₀ ℕ
abbrev Poly := MvPolynomial Ix ℤ
inductive Expr
| lit : ℕ → Expr
| var : Ix → Expr
| plus : Expr → Expr → Expr
| minus : Expr → Expr → Expr
| times : Expr → Expr → Expr

namespace Expr
open MvPolynomial
instance (n : ℕ) : OfNat Expr n := ⟨lit n⟩
instance : Add Expr := ⟨plus⟩
instance : Sub Expr := ⟨minus⟩
instance : Mul Expr := ⟨times⟩

def poly : Expr → Poly
  | lit n => C (n : ℤ)
  | var i => X i
  | plus a b => a.poly + b.poly
  | minus a b => a.poly - b.poly
  | times a b => a.poly * b.poly

def maj : Expr → Poly
  | lit n => C (n : ℤ)
  | var i => X i
  | plus a b | minus a b => a.maj + b.maj
  | times a b => a.maj * b.maj

def mass : Expr → ℕ
  | lit n => n
  | var _ => 1
  | plus a b | minus a b => a.mass + b.mass
  | times a b => a.mass * b.mass

def deg (i : Ix) : Expr → ℕ
  | lit _ => 0
  | var j => if i.val == j.val then 1 else 0
  | plus a b | minus a b => Nat.max (deg i a) (deg i b)
  | times a b => deg i a + deg i b

def intVal (x : Ix → ℤ) : Expr → ℤ
  | lit n => n
  | var i => x i
  | plus a b => intVal x a + intVal x b
  | minus a b => intVal x a - intVal x b
  | times a b => intVal x a * intVal x b

def val (x : Ix → ℝ) : Expr → ℝ
  | lit n => n
  | var i => x i
  | plus a b => val x a + val x b
  | minus a b => val x a - val x b
  | times a b => val x a * val x b

theorem majorize (a : Expr) (d : Ex) : |coeff d a.poly| ≤ coeff d a.maj := by
  induction a generalizing d with
  | lit n => simp only [poly, maj, coeff_C]; split <;> simp
  | var i => simp only [poly, maj, coeff_X]; split <;> simp
  | plus a b ha hb =>
    simp only [poly, maj, coeff_add]
    exact (abs_add_le _ _).trans (add_le_add (ha d) (hb d))
  | minus a b ha hb =>
    simp only [poly, maj, coeff_sub, coeff_add]
    exact (abs_sub _ _).trans (add_le_add (ha d) (hb d))
  | times a b ha hb =>
    simp only [poly, maj, coeff_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro m _
    rw [abs_mul]
    exact mul_le_mul (ha _) (hb _) (abs_nonneg _) ((abs_nonneg _).trans (ha _))

theorem degree_bound (a : Expr) (i : Ix) : degreeOf i a.poly ≤ deg i a := by
  induction a with
  | lit n => simp only [poly, deg, degreeOf_C, le_refl]
  | var j =>
    simp only [poly, deg, degreeOf_X]
    by_cases h : i = j
    · simp [h]
    · simp [h, show i.val ≠ j.val from fun e => h (Fin.ext e)]
  | plus a b ha hb => exact (degreeOf_add_le _ _ _).trans (max_le_max ha hb)
  | minus a b ha hb => exact (degreeOf_sub_le _ _ _).trans (max_le_max ha hb)
  | times a b ha hb => exact (degreeOf_mul_le _ _ _).trans (Nat.add_le_add ha hb)

theorem mass_eq (a : Expr) : eval (fun _ => (1 : ℤ)) a.maj = a.mass := by
  induction a <;> simp_all [maj, mass]

theorem mass_bound (a : Expr) : ∑ d ∈ a.poly.support, |coeff d a.poly| ≤ (a.mass : ℤ) := by
  have e := a.mass_eq
  rw [eval_eq] at e
  simp only [one_pow, prod_const_one, mul_one] at e
  rw [← e]
  refine (sum_le_sum (s := a.poly.support) (fun d _ => a.majorize d)).trans ?_
  apply sum_le_sum_of_subset_of_nonneg
  · intro d hd
    rw [mem_support_iff] at hd ⊢
    exact ne_of_gt ((abs_pos.mpr hd).trans_le (a.majorize d))
  · exact fun d _ _ => (abs_nonneg _).trans (a.majorize d)

theorem int_eq (a : Expr) (x : Ix → ℤ) : eval x a.poly = a.intVal x := by
  induction a <;> simp_all [poly, intVal]

theorem val_eq (a : Expr) (x : Ix → ℝ) :
    eval₂Hom (Int.castRingHom ℝ) x a.poly = a.val x := by
  induction a <;> simp_all [poly, val]
end Expr

def slot (i : Ix) (a b c : ℕ) :=
  if i.val == 0 then 1 else if i.val == 1 then a else if i.val == 2 then a*b else a*b*c

def idx (a b c : ℕ) (p : Ex) := p 0 + a * (p 1 + b * (p 2 + c * p 3))

def Inside (a b c d : ℕ) (p : Ex) : Prop :=
  p 0 < a ∧ p 1 < b ∧ p 2 < c ∧ p 3 < d

lemma idx_lt {a b c d : ℕ} {p : Ex} (h : Inside a b c d p) :
    idx a b c p < a*b*c*d := by
  have aux {x y z w : ℕ} (hx : x < y) (hz : z < w) : x + y*z < y*w := by
    have e := Nat.mul_le_mul_left y hz
    rw [Nat.mul_succ] at e
    omega
  rw [Nat.mul_assoc (a*b), Nat.mul_assoc a]
  exact aux h.1 (aux h.2.1 (aux h.2.2.1 h.2.2.2))

lemma idx_inj {a b c d : ℕ} {p q : Ex} (h : Inside a b c d p) (k : Inside a b c d q)
    (e : idx a b c p = idx a b c q) : p = q := by
  have aux {x y z v w : ℕ} (hx : x < y) (hv : v < y)
      (he : x + y*z = v + y*w) : x = v ∧ z = w := by
    have he' := congrArg (· % y) he
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
      Nat.mod_eq_of_lt hv] at he'
    subst v
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel he)⟩
  obtain ⟨e0,e1⟩ := aux h.1 k.1 e
  obtain ⟨e1,e2⟩ := aux h.2.1 k.2.1 e1
  obtain ⟨e2,e3⟩ := aux h.2.2.1 k.2.2.1 e2
  ext j
  fin_cases j <;> assumption


def mask (w d : ℕ) : ℕ := ((1 <<< (w*d)) - 1) / ((1 <<< w) - 1)

def Expr.check (q : Expr) (w : ℕ) : Bool :=
  let a := q.deg 0 + 1
  let b := q.deg 1 + 1
  let c := q.deg 2 + 1
  let d := q.deg 3 + 1
  let u := q.intVal (fun i => Int.ofNat (1 <<< ((w+1)*slot i a b c)))
  Nat.ble (q.mass + 1) (1 <<< w) &&
    decide (0 ≤ u) &&
    (((u.toNat >>> w) &&& mask (w+1) (a*b*c*d)) == 0)


lemma mask_identity (w d : ℕ) (hw : 0 < w) :
    mask w d * (2^w-1) + 1 = 2^(w*d) := by
  have h : 1 < 2 ^ w := Nat.one_lt_two_pow hw.ne'
  have hp : 0 < (2:ℕ)^w - 1 := by omega
  have k : ∃ x : ℕ, x * (2^w-1) + 1 = 2^(w*d) := by
    induction d with
    | zero => exact ⟨0, by simp⟩
    | succ d ih =>
      obtain ⟨x,hx⟩ := ih
      refine ⟨2^w*x+1, ?_⟩
      rw [Nat.mul_succ, pow_add, ← hx, add_mul, one_mul, mul_assoc]
      set a := 2 ^ w
      have ha : a - 1 + 1 = a := by omega
      rw [add_assoc, ha]
      ring
  obtain ⟨x,hx⟩ := k
  unfold mask
  simp only [Nat.shiftLeft_eq, one_mul, ← hx, Nat.add_sub_cancel, Nat.mul_div_cancel _ hp]

lemma mask_succ (w d : ℕ) (hw : 0 < w) :
    mask w (d+1) = 2^w * mask w d + 1 := by
  have h : 1 < 2 ^ w := Nat.one_lt_two_pow hw.ne'
  apply Nat.eq_of_mul_eq_mul_right (show 0 < (2:ℕ)^w-1 by omega)
  apply Nat.add_right_cancel (m := 1)
  rw [mask_identity _ _ hw, Nat.mul_succ, pow_add, ← mask_identity w d hw,
    add_mul (2^w * mask w d) 1, one_mul, add_assoc, Nat.sub_add_cancel h.le]
  ring

lemma mask_bit (w d e : ℕ) (hw : 0 < w) (he : e < d) :
    (mask w d).testBit (w*e) = true := by
  induction d generalizing e with
  | zero => omega
  | succ d ih =>
    rw [mask_succ _ _ hw, Nat.testBit_two_pow_mul_add _ (Nat.one_lt_two_pow hw.ne')]
    cases e with
    | zero => simp [hw]
    | succ e =>
      rw [Nat.mul_succ, if_neg (by omega), Nat.add_sub_cancel]
      exact ih _ (by omega)

lemma neg_digit (p s k : ℤ) (u : ℕ) (hp : 0 ≤ p)
    (he : p = 2 * 2^u * k + s) (hl : -(2:ℤ)^u ≤ s) (hu : s < 0) :
    p.toNat.testBit u = true := by
  have hdiv : (↑(p.toNat / 2^u) : ℤ) = 2*k-1 := by
    rw [Int.natCast_ediv, Int.toNat_of_nonneg hp, Nat.cast_pow, Nat.cast_ofNat,
      Int.ediv_eq_iff_of_pos (by positivity)]
    constructor <;> linarith
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  omega

open MvPolynomial
lemma eval_base (p : Poly) (w a b c : ℕ) :
    eval (fun i => (Int.ofNat (1 <<< ((w+1)*slot i a b c)))) p =
    ∑ q ∈ p.support, coeff q p * (2:ℤ)^((w+1)*idx a b c q) := by
  rw [eval_eq]
  apply sum_congr rfl
  intro q _
  congr 1
  change q.prod (fun i e => (Int.ofNat (1 <<< ((w+1)*slot i a b c)))^e) = _
  rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four]
  simp only [Int.ofNat_eq_natCast, Nat.shiftLeft_eq, one_mul, Nat.cast_pow,
    Nat.cast_ofNat, ← pow_mul, ← pow_add]
  congr 1
  have s0 : slot 0 a b c = 1 := rfl
  have s1 : slot 1 a b c = a := rfl
  have s2 : slot 2 a b c = a*b := rfl
  have s3 : slot 3 a b c = a*b*c := rfl
  rw [s0, s1, s2, s3]
  unfold idx
  ring

lemma low_bound (S : Finset Ex) (w e : ℕ) (idx : Ex → ℕ) (f : Ex → ℤ)
    (he : ∀ x ∈ S, idx x < e) (h : ∑ x ∈ S, |f x| < (2:ℤ)^w) :
    |∑ x ∈ S, f x * (2:ℤ)^((w+1)*idx x)| < (2:ℤ)^((w+1)*e) := by
  cases e with
  | zero =>
    have em : S = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => Nat.not_lt_zero _ (he x hx))
    simp [em]
  | succ e =>
    refine (abs_sum_le_sum_abs _ _).trans_lt ?_
    calc
      _ ≤ ∑ x ∈ S, |f x| * (2:ℤ)^((w+1)*e) := by
        apply sum_le_sum
        intro x hx
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2:ℤ)^_)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (he x hx))))
          (abs_nonneg _)
      _ < (2:ℤ)^(w+1) * 2^((w+1)*e) := by
        rw [← sum_mul]
        exact mul_lt_mul_of_pos_right (h.trans_le (pow_le_pow_right₀ (by decide) (by omega))) (by positivity)
      _ = _ := by rw [← pow_add, Nat.mul_succ, add_comm]


lemma detect {p : Poly} {w a b c d : ℕ}
    (hbox : ∀ q ∈ p.support, Inside a b c d q)
    (hm : ∑ q ∈ p.support, |coeff q p| < (2:ℤ)^w)
    (z : ℤ) (hz : z = ∑ q ∈ p.support, coeff q p * (2:ℤ)^((w+1)*idx a b c q))
    (hpos : 0 ≤ z)
    (hmask : (z.toNat >>> w) &&& mask (w+1) (a*b*c*d) = 0)
    (q : Ex) (hq : q ∈ p.support) : 0 ≤ coeff q p := by
  by_contra! hneg
  let e := idx a b c q
  let B := (2:ℤ)^((w+1)*e)
  let P := (2:ℤ)^(w+(w+1)*e)
  let f := fun x : Ex => coeff x p * (2:ℤ)^((w+1)*idx a b c x)
  let S := p.support.erase q
  let L := S.filter fun x => idx a b c x < e
  let H := S.filter fun x => ¬ idx a b c x < e
  have hm' : ∑ x ∈ L, |coeff x p| < (2:ℤ)^w :=
    lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg
      ((filter_subset _ _).trans (erase_subset _ _)) (fun _ _ _ => abs_nonneg _)) hm
  have hL : |∑ x ∈ L, f x| < B := low_bound _ w e (idx a b c) (fun x => coeff x p)
    (fun x hx => (mem_filter.mp hx).2) hm'
  have hH : (2*P) ∣ ∑ x ∈ H, f x := by
    refine dvd_sum fun x hx => ?_
    obtain ⟨hS,hx⟩ := mem_filter.mp hx
    obtain ⟨hn,hs⟩ := mem_erase.mp hS
    have hne : idx a b c x ≠ e :=
      fun he => hn (idx_inj (hbox x hs) (hbox q hq) he)
    have hlt : e < idx a b c x := by omega
    have hh : 2*P = (2:ℤ)^((w+1)*(e+1)) := by
      unfold P
      rw [Nat.mul_succ, show (w+1)*e+(w+1)=w+(w+1)*e+1 by omega, pow_succ]
      ring
    rw [hh]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (Nat.mul_le_mul_left _ hlt)) _
  obtain ⟨k,hk⟩ := hH
  have he : z = 2*P*k + ((∑ x ∈ L, f x) + coeff q p * B) := by
    have hn : (∑ x ∈ L, f x) + (∑ x ∈ H, f x) = ∑ x ∈ S, f x :=
      sum_filter_add_sum_filter_not S (fun x => idx a b c x < e) f
    change z = ∑ x ∈ p.support, f x at hz
    rw [hz, ← sum_erase_add _ _ hq, ← hn, hk]
    change _ + coeff q p * B = _
    ring
  have hb : 0 ≤ B := by unfold B; positivity
  have hq' : |coeff q p| < (2:ℤ)^w :=
    (single_le_sum (f := fun x => |coeff x p|) (fun x _ => abs_nonneg _) hq).trans_lt hm
  rw [abs_of_neg hneg] at hq'
  have hl : -P ≤ (∑ x ∈ L, f x) + coeff q p * B := by
    have h := mul_le_mul_of_nonneg_right (show -((2:ℤ)^w) + 1 ≤ coeff q p by omega) hb
    have h' := (abs_lt.mp hL).1
    unfold P
    rw [pow_add]
    linarith
  have hu : (∑ x ∈ L, f x) + coeff q p * B < 0 := by
    have h := mul_le_mul_of_nonneg_right (show coeff q p ≤ -1 by omega) hb
    have h' := (abs_lt.mp hL).2
    linarith
  have bit := neg_digit z _ k (w+(w+1)*e) hpos he hl hu
  have e' : e < a*b*c*d := idx_lt (hbox _ hq)
  have hh := congrArg (fun n : ℕ => n.testBit ((w+1)*e)) hmask
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, bit,
    mask_bit _ _ _ (Nat.succ_pos w) e', Bool.true_and, Nat.zero_testBit] at hh
  contradiction

theorem check_sound (p : Expr) (w : ℕ) (h : p.check w = true)
    (x : Ix → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ p.val x := by
  let a := p.deg 0 + 1
  let b := p.deg 1 + 1
  let c := p.deg 2 + 1
  let d := p.deg 3 + 1
  let z := p.intVal (fun i => Int.ofNat (1 <<< ((w+1)*slot i a b c)))
  unfold Expr.check at h
  simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hm,hpos⟩,hmask⟩ := h
  rw [Nat.shiftLeft_eq, one_mul] at hm
  have box : ∀ q ∈ p.poly.support, Inside a b c d q := by
    intro q hq
    have k (i : Ix) : q i < p.deg i + 1 :=
      Nat.lt_succ_of_le ((monomial_le_degreeOf i hq).trans (p.degree_bound i))
    exact ⟨k 0,k 1,k 2,k 3⟩
  have bound := p.mass_bound.trans_lt (show (p.mass : ℤ) < 2^w by exact_mod_cast
    (show p.mass < 2^w from hm))
  have ev : z = ∑ q ∈ p.poly.support, coeff q p.poly * (2:ℤ)^((w+1)*idx a b c q) := by
    unfold z
    rw [← p.int_eq, eval_base]
  rw [← p.val_eq]
  change 0 ≤ eval₂ (Int.castRingHom ℝ) x p.poly
  rw [eval₂_eq]
  apply sum_nonneg
  intro q hq
  have hq' := detect box bound z ev hpos hmask q hq
  exact mul_nonneg (by simpa using (show 0 ≤ (↑(coeff q p.poly) : ℝ) by exact_mod_cast hq'))
    (prod_nonneg (fun i _ => pow_nonneg (hx i) _))


end Packed


/-!
## Polynomial certificates for the scalar tests

point is the scaled test summand. After pairing d=k-i with -d, subtract
multiples of flux and bend so the residual vanishes at d=0 and at a second
chosen value z. These corrections have zero weighted sum by the adjacent
reflection (i,k) ↦ (k-1,i+1); see flux_zero. The areas below substitute
nonnegative variables for i, n+1-k, d and r. The extra positive factor
d+r-3 in the large area ensures coefficientwise positivity even for j=0.
-/

namespace Packed


def fac (j : ℕ) (x : Expr) : Expr :=
  match j with
  | 0 => 1
  | l+1 => fac l x * (x + Expr.lit (2*(l+1)))

def point (j : ℕ) (n a r d : Expr) : Expr :=
  let u := 2*(n+1)-a
  let v := a+2*r
  let s := v+2+Expr.lit j
  let q := (a-d)*s-a*(v+2-d)
  let x := (2*n*s-q-d-Expr.lit j)*fac j (v+d)-(d-Expr.lit j)*fac j (v-d)
  let y := (2*n*s+q)*fac j (v+d)
  (u+d)*(u+d)*((n+1)*(n+1)*(u+d-2)*(u+d-2)*x-n*n*(u-d)*(u-d)*y)

def flux (n a r d : Expr) : Expr :=
  let u := 2*(n+1)-a
  (d-1)*(a+d)*(a+d)*(a+d)*(u+d)*(u+d)*(a+2*r+2-d)

def bend (n a r d : Expr) : Expr := d*(d-2)*flux n a r d

def res (j : ℕ) (n a r d : Expr) : Expr :=
  point j n a r 0 * (flux n a r d + flux n a r (0-d)) -
    flux n a r 0 * (point j n a r d + point j n a r (0-d))

def certify (j : ℕ) (n a r d z : Expr) : Expr :=
  res j n a r z * (bend n a r d + bend n a r (0-d)) -
    (bend n a r z + bend n a r (0-z)) * res j n a r d

def job (j : ℕ) (i b d z : Expr) :=
  certify j (i+b+d-1) (2*i+d) (Expr.var 3) d z

def bulk (j : ℕ) :=
  job j (Expr.var 0) (Expr.var 1) (Expr.var 2+4) 1 * (Expr.var 2+Expr.var 3+1)


inductive Area
| single
| two
| twoI
| twoB
| three
| edge
| large

def task (c : Area) (j : ℕ) :=
  let x := Expr.var 0
  let y := Expr.var 1
  let r := Expr.var 3
  match c with
  | .single => point j (x+5) 1 r 1 + point j (x+5) 1 r (0-1)
  | .two => job j (x+1) (y+2) 2 1
  | .twoI => job j 0 (y+4) 2 1
  | .twoB => job j (x+4) 0 2 1
  | .three => job j x y 3 1
  | .edge => job j (x+2) 0 4 2
  | .large => bulk j

set_option maxRecDepth 3000 in
set_option maxHeartbeats 10000000 in
lemma pass (c : Area) (j : ℕ) (hj : j ≤ 4) : (task c j).check 128 = true := by
  cases c <;> interval_cases j <;> decide +kernel

lemma get (c : Area) (j : ℕ) (hj : j ≤ 4) (x y z r : ℕ) :
    0 ≤ (task c j).val ![(x:ℝ), (y:ℝ), (z:ℝ), (r:ℝ)] := by
  refine check_sound _ 128 (pass c j hj) _ ?_
  intro i
  fin_cases i <;> simp

end Packed


/-!
## Interpreting the certificates over the reals
-/

def fac (j : ℕ) (x : ℝ) : ℝ :=
  match j with
  | 0 => 1
  | l+1 => fac l x * (x + (↑(2*(l+1)) : ℝ))

def point (j : ℕ) (n a r d : ℝ) : ℝ :=
  let u := 2*(n+1)-a
  let v := a+2*r
  let s := v+2+(j:ℝ)
  let q := (a-d)*s-a*(v+2-d)
  let x := (2*n*s-q-d-(j:ℝ))*fac j (v+d)-(d-(j:ℝ))*fac j (v-d)
  let y := (2*n*s+q)*fac j (v+d)
  (u+d)*(u+d)*((n+1)*(n+1)*(u+d-2)*(u+d-2)*x-n*n*(u-d)*(u-d)*y)

def flux (n a r d : ℝ) : ℝ :=
  let u := 2*(n+1)-a
  (d-1)*(a+d)*(a+d)*(a+d)*(u+d)*(u+d)*(a+2*r+2-d)

def bend (n a r d : ℝ) : ℝ := d*(d-2)*flux n a r d

def res (j : ℕ) (n a r d : ℝ) : ℝ :=
  point j n a r 0 * (flux n a r d + flux n a r (0-d)) -
    flux n a r 0 * (point j n a r d + point j n a r (0-d))

def certify (j : ℕ) (n a r d z : ℝ) : ℝ :=
  res j n a r z * (bend n a r d + bend n a r (0-d)) -
    (bend n a r z + bend n a r (0-z)) * res j n a r d



namespace Packed
variable (x : Ix → ℝ)
@[local simp] lemma plus_val (a b : Expr) :
    (a+b).val x = a.val x + b.val x := rfl
@[local simp] lemma times_val (a b : Expr) :
    (a*b).val x = a.val x * b.val x := rfl
@[local simp] lemma sub_val (a b : Expr) :
    (a-b).val x = a.val x - b.val x := rfl
@[local simp] lemma lit_val (n : ℕ) :
    (Expr.lit n).val x = (n : ℝ) := rfl
@[local simp] lemma val_0 : (0 : Expr).val x = 0 := by
  change (↑(0 : ℕ) : ℝ) = 0
  norm_num
@[local simp] lemma val_1 : (1 : Expr).val x = 1 := by
  change (↑(1 : ℕ) : ℝ) = 1
  norm_num
@[local simp] lemma val_2 : (2 : Expr).val x = 2 := by
  change (↑(2 : ℕ) : ℝ) = 2
  norm_num
@[local simp] lemma val_3 : (3 : Expr).val x = 3 := by
  change (↑(3 : ℕ) : ℝ) = 3
  norm_num
@[local simp] lemma val_4 : (4 : Expr).val x = 4 := by
  change (↑(4 : ℕ) : ℝ) = 4
  norm_num
@[local simp] lemma val_5 : (5 : Expr).val x = 5 := by
  change (↑(5 : ℕ) : ℝ) = 5
  norm_num
@[local simp] lemma var_val (i : Ix) : (Expr.var i).val x = x i := rfl

@[local simp] lemma fac_val (j : ℕ) (u : Expr) :
    (fac j u).val x = Sun.fac j (u.val x) := by
  induction j <;> simp [fac, Sun.fac, *]

@[local simp] lemma point_val (j : ℕ) (n a r d : Expr) :
    (point j n a r d).val x = Sun.point j (n.val x) (a.val x) (r.val x) (d.val x) := by
  simp [point, Sun.point]

@[local simp] lemma flux_val (n a r d : Expr) :
    (flux n a r d).val x = Sun.flux (n.val x) (a.val x) (r.val x) (d.val x) := by
  simp [flux, Sun.flux]

@[local simp] lemma bend_val (n a r d : Expr) :
    (bend n a r d).val x = Sun.bend (n.val x) (a.val x) (r.val x) (d.val x) := by
  simp [bend, Sun.bend]

@[local simp] lemma res_val (j : ℕ) (n a r d : Expr) :
    (res j n a r d).val x = Sun.res j (n.val x) (a.val x) (r.val x) (d.val x) := by
  simp [res, Sun.res]

@[local simp] lemma certify_val (j : ℕ) (n a r d z : Expr) :
    (certify j n a r d z).val x = Sun.certify j (n.val x) (a.val x) (r.val x) (d.val x) (z.val x) := by
  simp [certify, Sun.certify]


def rect (j i b d z r : ℕ) : ℝ :=
  Sun.certify j (i+(b:ℝ)+d-1) (2*i+(d:ℝ)) r d z

lemma single_checked (j n r : ℕ) (hj : j ≤ 4) :
    0 ≤ Sun.point j ((n:ℝ)+5) 1 r 1 + Sun.point j ((n:ℝ)+5) 1 r (0-1) := by
  simpa [task] using get .single j hj n 0 0 r

lemma two_checked (j i b r : ℕ) (hj : j ≤ 4) :
    0 ≤ rect j (i+1) (b+2) 2 1 r := by
  simpa [task, job, rect] using get .two j hj i b 0 r

lemma twoI_checked (j b r : ℕ) (hj : j ≤ 4) :
    0 ≤ rect j 0 (b+4) 2 1 r := by
  simpa [task, job, rect] using get .twoI j hj 0 b 0 r

lemma twoB_checked (j i r : ℕ) (hj : j ≤ 4) :
    0 ≤ rect j (i+4) 0 2 1 r := by
  simpa [task, job, rect] using get .twoB j hj i 0 0 r

lemma three_checked (j i b r : ℕ) (hj : j ≤ 4) :
    0 ≤ rect j i b 3 1 r := by
  simpa [task, job, rect] using get .three j hj i b 0 r

lemma edge_checked (j i r : ℕ) (hj : j ≤ 4) :
    0 ≤ rect j (i+2) 0 4 2 r := by
  simpa [task, job, rect] using get .edge j hj i 0 0 r

lemma large_checked (j i b d r : ℕ) (hj : j ≤ 4) :
    0 ≤ rect j i b (d+4) 1 r := by
  apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < (d:ℝ)+r+1)
  simpa [task, job, bulk, rect] using get .large j hj i b d r

end Packed

def switch (n a : ℕ) : ℕ := if 2*(n+1) = a+4 then 2 else 1

lemma cert_zero (j : ℕ) (n a r z : ℝ) : certify j n a r 0 z = 0 := by
  have h : res j n a r 0 = 0 := by unfold res; rw [sub_zero]; ring
  simp [certify, h, bend]

lemma cert_switch (j : ℕ) (n a r z : ℝ) : certify j n a r z z = 0 := by
  unfold certify
  ring

lemma cert_even (j : ℕ) (n a r d z : ℝ) :
    certify j n a r (-d) z = certify j n a r d z := by
  unfold certify res
  simp only [zero_sub, neg_neg]
  ring

lemma rect_eq {n a i b d : ℕ} (j r z : ℕ) (hn : n+1=i+b+d) (ha : a=2*i+d) :
    Packed.rect j i b d z r = certify j n a r d z := by
  have hn' : (n:ℝ)+1 = (i:ℝ)+b+d := by exact_mod_cast hn
  rw [Packed.rect, ha, ← hn']
  push_cast
  rw [add_sub_cancel_right]

lemma cert_pos_nat (n a j i b d r : ℕ) (hj : j ≤ 4) (hn : 5 ≤ n)
    (hn' : n+1=i+b+d) (ha : a=2*i+d) :
    0 ≤ certify j n a r d (switch n a) := by
  by_cases hd : d = 0
  · simp [hd, cert_zero]
  by_cases hz : 2*(n+1) = a+4
  · rw [switch, if_pos hz, Nat.cast_ofNat]
    have : d = 2 ∨ d = 4 := by omega
    rcases this with e | e
    · subst d; simp [cert_switch]
    · have hi : i ≥ 2 := by omega
      have hb : b = 0 := by omega
      have h := Packed.edge_checked j (i-2) r hj
      rw [Nat.sub_add_cancel hi] at h
      subst d b
      rw [rect_eq j r 2 hn' ha] at h
      exact_mod_cast h
  rw [switch, if_neg hz]
  by_cases e1 : d = 1
  · subst d; rw [cert_switch]
  rw [← rect_eq j r 1 hn' ha]
  by_cases e2 : d = 2
  · subst d
    by_cases ei : i = 0
    · subst i
      have h := Packed.twoI_checked j (b-4) r hj
      rwa [Nat.sub_add_cancel (show 4 ≤ b by omega)] at h
    by_cases eb : b = 0
    · subst b
      have h := Packed.twoB_checked j (i-4) r hj
      rwa [Nat.sub_add_cancel (show 4 ≤ i by omega)] at h
    have h := Packed.two_checked j (i-1) (b-2) r hj
    rwa [Nat.sub_add_cancel (show 1 ≤ i by omega), Nat.sub_add_cancel (show 2 ≤ b by omega)] at h
  by_cases e3 : d = 3
  · subst d; exact Packed.three_checked j i b r hj
  have h := Packed.large_checked j i b (d-4) r hj
  rwa [Nat.sub_add_cancel (show 4 ≤ d by omega)] at h

lemma cert_pos (n a j i k r : ℕ) (hj : j ≤ 4) (hn : 5 ≤ n)
    (hi : i ≤ n+1) (hk : k ≤ n+1) (ha : i+k=a) :
    0 ≤ certify j n a r ((k:ℝ)-i) (switch n a) := by
  rcases le_total i k with h | h
  · simpa only [Nat.cast_sub h] using
      cert_pos_nat n a j i (n+1-k) (k-i) r hj hn (by omega) (by omega)
  · rw [← neg_sub, cert_even]
    simpa only [Nat.cast_sub h] using
      cert_pos_nat n a j k (n+1-i) (i-k) r hj hn (by omega) (by omega)

lemma flux_neg (n a r : ℕ) (ha : 2 ≤ a) (hb : a ≤ 2*n) :
    flux n a r 0 < 0 := by
  have h : 0 < 2*((n:ℝ)+1)-a := by
    have hh : (a:ℝ) ≤ 2*n := by exact_mod_cast hb
    linarith
  have h' : 0 < (a:ℝ) := by exact_mod_cast (by omega : 0 < a)
  simp only [flux, sub_zero, add_zero, zero_sub]
  rw [neg_mul, neg_mul, neg_mul, neg_mul, neg_mul, neg_mul]
  exact neg_neg_of_pos (by positivity)

lemma bend_neg (n a r : ℕ) (hn : 5 ≤ n) (ha : 2 ≤ a) (hb : a ≤ 2*n) :
    bend n a r (switch n a) + bend n a r (0-switch n a) < 0 := by
  have h1 : 2 ≤ (a:ℝ) := by exact_mod_cast ha
  have h2 : (a:ℝ) ≤ 2*n := by exact_mod_cast hb
  have hn' : 5 ≤ (n:ℝ) := by exact_mod_cast hn
  have aux (z : ℝ) (hz : 0 < z) (hz' : z < a) (h : z < 2*((n:ℝ)+1)-a) :
      bend n a r (0-z) < 0 := by
    unfold bend flux
    apply mul_neg_of_pos_of_neg
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have ha' : 0 < (a:ℝ)+(0-z) := by linarith
    have hu : 0 < 2*((n:ℝ)+1)-a+(0-z) := by linarith
    have hv : 0 < (a:ℝ)+2*r+2-(0-z) := by linarith [Nat.cast_nonneg (α:=ℝ) r]
    repeat' first | apply mul_neg_of_neg_of_pos _ (by assumption) | linarith
  unfold switch
  split
  next h =>
    have h' : 2*((n:ℝ)+1) = a + 4 := by exact_mod_cast h
    have hz : bend n a r 2 = 0 := by simp [bend]
    rw [Nat.cast_ofNat, hz, zero_add]
    exact aux 2 (by norm_num) (by linarith) (by linarith)
  next h =>
    have hz : bend n a r 1 = 0 := by simp [bend, flux]
    rw [Nat.cast_one, hz, zero_add]
    exact aux 1 (by norm_num) (by linarith) (by linarith)


/-!
## Weighted summation on diagonals
-/

def diag (a : ℕ) (f : ℕ → ℕ → ℝ) : ℝ := ∑ p ∈ antidiagonal a, f p.1 p.2

lemma diag_congr (a : ℕ) {f g : ℕ → ℕ → ℝ} (h : ∀ i k, i+k=a → f i k = g i k) :
    diag a f = diag a g :=
  sum_congr rfl fun _ hp => h _ _ (mem_antidiagonal.mp hp)

lemma diag_nonneg (a : ℕ) {f : ℕ → ℕ → ℝ} (h : ∀ i k, i+k=a → 0 ≤ f i k) :
    0 ≤ diag a f :=
  sum_nonneg fun _ hp => h _ _ (mem_antidiagonal.mp hp)

lemma diag_flip (a : ℕ) (f : ℕ → ℕ → ℝ) :
    diag a (fun i k => f k i) = diag a f :=
  Nat.sum_antidiagonal_swap (f := fun p => f p.1 p.2)

lemma diag_zero (f : ℕ → ℕ → ℝ) : diag 0 f = f 0 0 := by simp [diag]

lemma diag_succ (a : ℕ) (f : ℕ → ℕ → ℝ) :
    diag (a+1) f = f 0 (a+1) + diag a (fun i k => f (i+1) k) :=
  Nat.sum_antidiagonal_succ (f := fun p => f p.1 p.2)

lemma diag_succ' (a : ℕ) (f : ℕ → ℕ → ℝ) :
    diag (a+1) f = f (a+1) 0 + diag a (fun i k => f i (k+1)) :=
  Nat.sum_antidiagonal_succ' (f := fun p => f p.1 p.2)

lemma diag_comm (a b : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    diag a (fun i k => diag b (f i k)) = diag b (fun j l => diag a (fun i k => f i k j l)) := by
  unfold diag
  exact sum_comm

lemma diag_cancel (a : ℕ) (f : ℕ → ℕ → ℝ) (hf : f a 0 = 0)
    (hg : ∀ i k, i+(k+1)=a → f i (k+1) = -f k (i+1)) :
    diag a f = 0 := by
  cases a with
  | zero => rwa [diag_zero]
  | succ a =>
    rw [diag_succ', hf, zero_add]
    have h := diag_congr a (f := fun i k => f i (k+1)) (g := fun i k => -f k (i+1))
      fun i k hi => hg i k (by omega)
    rw [diag_flip a (fun i k => -f i (k+1))] at h
    simp only [diag, sum_neg_distrib] at h ⊢
    linarith

def bc (n i : ℕ) : ℝ := n.choose i
lemma bpos (n i : ℕ) : 0 ≤ bc n i := Nat.cast_nonneg _
lemma bzero {n i : ℕ} (h : n < i) : bc n i = 0 := by
  simp [bc, Nat.choose_eq_zero_of_lt h]
lemma brec (n i : ℕ) : bc n (i+1) * ((i:ℝ)+1) = bc n i * ((n:ℝ)-i) := by
  by_cases h : i ≤ n
  · have e := congrArg (fun x : ℕ => (x:ℝ)) (Nat.choose_succ_right_eq n i)
    simpa [bc, Nat.cast_sub h] using e
  · rw [bzero (show n < i+1 by omega), bzero (show n < i by omega), zero_mul, zero_mul]

lemma bdiag (i r : ℕ) : bc (i+1+r) (i+1)*((i:ℝ)+1) = ((i:ℝ)+r+1)*bc (i+r) i := by
  rw [show i+1+r=i+r+1 by omega]
  unfold bc
  exact_mod_cast (Nat.add_one_mul_choose_eq (i+r) i).symm

def wt (n r i : ℕ) : ℝ := bc (n+1) i ^ 2 * bc (i+r) i

lemma wt_pos (n r i : ℕ) : 0 ≤ wt n r i := mul_nonneg (sq_nonneg _) (bpos _ _)
lemma wt_step (n r i : ℕ) :
    wt n r (i+1)*((i:ℝ)+1)^3 = wt n r i*((n:ℝ)+1-i)^2*(i+r+1:ℝ) := by
  have h := brec (n+1) i
  rw [Nat.cast_add, Nat.cast_one] at h
  calc
    _ = (bc (n+1) (i+1) * (i+1:ℝ))^2 * (bc (i+1+r) (i+1) * (i+1:ℝ)) := by
      unfold wt; ring
    _ = _ := by rw [h,bdiag]; unfold wt; ring

def weighted (n a r : ℕ) (H : ℝ → ℝ) : ℝ :=
  diag a fun i k => wt n r i * wt n r k * H ((k:ℝ)-i)

lemma weighted_flip (n a r : ℕ) (H : ℝ → ℝ) :
    weighted n a r (fun d => H (0-d)) = weighted n a r H := by
  unfold weighted
  rw [← diag_flip a (fun i k => wt n r i * wt n r k * H ((k:ℝ)-i))]
  apply diag_congr
  intro i k _
  simp only []
  rw [zero_sub, neg_sub, mul_comm (wt n r i)]

lemma weighted_add (n a r : ℕ) (H G : ℝ → ℝ) :
    weighted n a r (fun d => H d+G d) = weighted n a r H + weighted n a r G := by
  simp only [weighted, diag, mul_add, sum_add_distrib]

lemma weighted_sub (n a r : ℕ) (H G : ℝ → ℝ) :
    weighted n a r (fun d => H d-G d) = weighted n a r H - weighted n a r G := by
  simp only [weighted, diag, mul_sub, sum_sub_distrib]

lemma weighted_mul (n a r : ℕ) (c : ℝ) (H : ℝ → ℝ) :
    weighted n a r (fun d => c*H d) = c*weighted n a r H := by
  unfold weighted diag
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring


lemma flux_fact (n a r i k : ℕ) (ha : i+(k+1)=a) :
    wt n r i * wt n r (k+1) * flux n a r ((↑(k+1 : ℕ):ℝ)-i) =
    64*((k:ℝ)-i)*(wt n r (i+1)*((i:ℝ)+1)^3)*(wt n r (k+1)*((k:ℝ)+1)^3) := by
  rw [wt_step n r i, ← ha]
  unfold flux
  push_cast
  rw [show (i:ℝ)+(k+1)+(k+1-i)=2*(k+1) by ring,
      show 2*((n:ℝ)+1)-(i+(k+1))+(k+1-i)=2*(n+1-(i:ℝ)) by ring,
      show (i:ℝ)+(k+1)+2*r+2-(k+1-i)=2*(i+r+1) by ring]
  ring

lemma flux_zero (n a r : ℕ) (L : ℝ → ℝ) (hL : ∀ d, L d = L (2-d)) :
    weighted n a r (fun d => L d * flux n a r d) = 0 := by
  apply diag_cancel
  · simp [flux]
  intro i k ha
  simp only []
  rw [← mul_assoc, mul_right_comm _ (L _) _, flux_fact n a r i k ha,
      ← mul_assoc (_ * wt _ _ _) (L _) (flux _ _ _ _), mul_right_comm _ (L _) _,
      flux_fact n a r k i (by omega), hL]
  push_cast
  rw [show 2-((k:ℝ)+1-i)=i+1-k by ring]
  ring

lemma flux_sum (n a r : ℕ) : weighted n a r (flux n a r) = 0 := by
  simpa using flux_zero n a r (fun _ => 1) (fun _ => rfl)
lemma bend_sum (n a r : ℕ) : weighted n a r (bend n a r) = 0 :=
  flux_zero n a r (fun d => d*(d-2)) (by intro; ring)

lemma res_sum (n a r j : ℕ) :
    weighted n a r (res j n a r) =
       -flux n a r 0 * (2 * weighted n a r (point j n a r)) := by
  unfold res
  rw [weighted_sub, weighted_mul, weighted_mul, weighted_add, weighted_add,
    weighted_flip, weighted_flip, flux_sum]
  ring

lemma cert_sum (n a r j : ℕ) (z : ℝ) :
    weighted n a r (fun d => certify j n a r d z) =
    -(bend n a r z + bend n a r (0-z)) * weighted n a r (res j n a r) := by
  unfold certify
  rw [weighted_sub, weighted_mul, weighted_mul, weighted_add, weighted_flip, bend_sum]
  ring

lemma weighted_point (n a r j : ℕ) (hn : 5 ≤ n) (ha : a ≤ 2*n) (hj : j ≤ 4) :
    0 ≤ weighted n a r (point j n a r) := by
  by_cases h0 : a = 0
  · subst a
    rw [weighted, diag_zero]
    simp only [point, Nat.cast_zero]
    ring_nf
    exact le_rfl
  by_cases h1 : a = 1
  · subst a
    have h := Packed.single_checked j (n-5) r hj
    have e : ((↑(n-5 : ℕ):ℝ)+5) = n := by
      rw [Nat.cast_sub hn]; push_cast; ring
    rw [e] at h
    have h' := mul_nonneg (mul_nonneg (wt_pos n r 0) (wt_pos n r 1)) h
    rw [weighted, diag_succ, diag_zero]
    simp only [Nat.cast_one, Nat.cast_zero, zero_add, sub_zero]
    rw [mul_comm (wt n r 1) (wt n r 0), ← mul_add]
    exact h'
  have h2 : 2 ≤ a := by omega
  have hc : 0 ≤ weighted n a r (fun d => certify j n a r d (switch n a)) := by
    apply diag_nonneg
    intro i k e
    by_cases hi : i ≤ n+1
    · by_cases hk : k ≤ n+1
      · exact mul_nonneg (mul_nonneg (wt_pos _ _ _) (wt_pos _ _ _)) (cert_pos n a j i k r hj hn hi hk e)
      · simp [wt, bzero (show n+1 < k by omega)]
    · simp [wt, bzero (show n+1 < i by omega)]
  rw [cert_sum, res_sum] at hc
  have h := nonneg_of_mul_nonneg_right hc (neg_pos.mpr (bend_neg n a r hn h2 ha))
  have h' := nonneg_of_mul_nonneg_right h (neg_pos.mpr (flux_neg n a r h2 ha))
  linarith


/-!
## Beta pairing and summation by parts

bm integrates a pair of monomials. jd differentiates the first monomial
and multiplies by τ before pairing, and td adds the factor 1-2z. The identity
jd_comm is summation by parts, proved just by factorial cancellation.
-/

def ft (i : ℕ) : ℝ := i.factorial
lemma ft_pos (i : ℕ) : 0 < ft i := by
  unfold ft
  exact_mod_cast Nat.factorial_pos i
lemma ft_ne (i : ℕ) : ft i ≠ 0 := (ft_pos _).ne'
lemma ft_succ (i : ℕ) : ft (i+1) = ((i:ℝ)+1)*ft i := by
  simp [ft, Nat.factorial_succ]
lemma ft_bc {i k n : ℕ} (h : i+k=n) : bc n i * ft i * ft k = ft n := by
  unfold bc ft
  have he := Nat.choose_mul_factorial_mul_factorial (show i ≤ n by omega)
  rw [show n-i=k by omega] at he
  exact_mod_cast he
lemma bc_sym {i k n : ℕ} (h : i+k=n) : bc n i = bc n k := by
  unfold bc
  rw [Nat.choose_symm_of_eq_add h.symm]
lemma bc_step (n i : ℕ) :
    bc n i * ((n:ℝ)+1) = bc (n+1) i * ((n:ℝ)+1-i) := by
  by_cases h : i ≤ n+1
  · have e := congrArg (fun x : ℕ => (x:ℝ)) (Nat.choose_mul_succ_eq n i)
    simpa [bc, Nat.cast_sub h] using e
  · rw [bzero (show n < i by omega), bzero (show n+1 < i by omega), zero_mul, zero_mul]
lemma bc_step' {n : ℕ} (hn : 0 < n) (i : ℕ) :
    bc (n-1) i * n = bc n i * ((n:ℝ)-i) := by
  have h := bc_step (n-1) i
  rw [Nat.sub_add_cancel hn, Nat.cast_sub hn, Nat.cast_one, sub_add_cancel] at h
  exact h

def B (i k : ℕ) : ℝ := ft i * ft k / ft (i+k+1)
lemma B_sym (i k : ℕ) : B i k = B k i := by
  unfold B; rw [Nat.add_comm i k, mul_comm (ft i)]
lemma B_fst (i k : ℕ) :
    (i+k+2:ℝ) * B (i+1) k = ((i:ℝ)+1)*B i k := by
  unfold B
  rw [show i+1+k+1 = i+k+1+1 by omega, ft_succ (i+k+1), ft_succ i]
  push_cast
  have h := ft_ne (i+k+1)
  field_simp
  ring
lemma B_snd (i k : ℕ) :
    (i+k+2:ℝ) * B i (k+1) = ((k:ℝ)+1)*B i k := by
  rw [add_comm (i:ℝ) k, B_sym i (k+1), B_fst, B_sym k i]
lemma B_add (i k : ℕ) : B (i+1) k + B i (k+1) = B i k := by
  apply mul_left_cancel₀ (show (i+k+2:ℝ) ≠ 0 by positivity)
  rw [mul_add, B_fst, B_snd]; ring

def bm (i k j l : ℕ) := B (i+j) (k+l)
def jd (i k j l : ℕ) : ℝ := i * B (i+j) (k+l+1) - k * B (i+j+1) (k+l)
def td (i k j l : ℕ) : ℝ := B (i+j) (k+l+1) - B (i+j+1) (k+l)
lemma bm_comm (i k j l : ℕ) : bm i k j l = bm j l i k := by
  unfold bm; rw [Nat.add_comm i, Nat.add_comm k]
lemma td_comm (i k j l : ℕ) : td i k j l = td j l i k := by
  unfold td; rw [Nat.add_comm i, Nat.add_comm k]
lemma td_flip (i k j l : ℕ) : td k i l j = -td i k j l := by
  unfold td
  rw [B_sym (k+l) (i+j+1), B_sym (k+l+1) (i+j), neg_sub]
lemma jd_comm (i k j l : ℕ) : jd i k j l + jd j l i k = -td i k j l := by
  unfold jd td
  rw [Nat.add_comm j i, Nat.add_comm l k]
  have h := B_fst (i+j) (k+l)
  have e := B_snd (i+j) (k+l)
  push_cast at h e
  calc
    _ = ((i:ℝ)+j+1)*B (i+j) (k+l+1) - ((k:ℝ)+l+1)*B (i+j+1) (k+l)
        - (B (i+j) (k+l+1)-B (i+j+1) (k+l)) := by ring
    _ = _ := by
      have he : ((i:ℝ)+j+1)*B (i+j) (k+l+1) = ((k:ℝ)+l+1)*B (i+j+1) (k+l) := by
        apply mul_left_cancel₀ (show (i+j+(k+l)+2:ℝ) ≠ 0 by positivity)
        rw [mul_left_comm, e, mul_left_comm _ _ (B (i+j+1) _), h]
        ring
      rw [he, sub_self, zero_sub]

def u (n a i k : ℕ) : ℝ := bc a i * bc (n-1) i ^ 2 * bc (n+1) k ^ 2
def v (n a i k : ℕ) : ℝ := bc a i * bc n i ^ 2 * bc n k ^ 2
lemma v_flip (n a i k : ℕ) (h : i+k=a) : v n a i k = v n a k i := by
  unfold v; rw [bc_sym h]; ring

def integrand (n a i k j l : ℕ) : ℝ :=
  2*n*(u n a i k - v n a i k)*bm i k j l -
  2*(u n a i k + v n a i k)*jd i k j l -
  (u n a i k - u n a k i)*td i k j l

def ker (n a j l : ℕ) : ℝ := diag a (fun i k => integrand n a i k j l)
def alt (n a i k j l : ℕ) : ℝ :=
  2*n*(u n a i k - v n a i k)*bm i k j l -
  2*(u n a i k + v n a i k)*jd i k j l -
  u n a i k*td i k j l + u n a i k*td k i j l

lemma ker_alt (n a j l : ℕ) : ker n a j l = diag a (fun i k => alt n a i k j l) := by
  unfold ker
  have h := diag_flip a (fun i k => u n a i k * td k i j l)
  unfold diag at h ⊢
  simp only [integrand, alt, sub_mul, sub_sub_eq_add_sub, sum_add_distrib, sum_sub_distrib]
  linarith

lemma fac_eq (j p : ℕ) :
    fac j (2*(p:ℝ)) * ft p = (2:ℝ)^j * ft (p+j) := by
  induction j with
  | zero => simp [fac]
  | succ j h =>
    rw [fac, mul_right_comm, h, pow_succ, ← Nat.add_assoc, ft_succ (p+j)]
    push_cast
    ring

def scale (a r j : ℕ) : ℝ := ft (a+2*r+j+1) * 2^j
def core (a r i k : ℕ) : ℝ := ft a * ft r ^ 2 * bc (i+r) i * bc (k+r) k

lemma beta_scale (a r j i k : ℕ) (h : i+k=a) :
    scale a r j * (bc a i * bm i k r (r+j)) =
    core a r i k * fac j (a+2*r+((k:ℝ)-i)) := by
  have ha : (i:ℝ)+k=a := by exact_mod_cast h
  have h1 := ft_bc (rfl : i+r=i+r)
  have h2 := ft_bc (rfl : k+r=k+r)
  have h3 := fac_eq j (k+r)
  rw [show (a:ℝ)+2*r+((k:ℝ)-i) = 2*↑(k+r : ℕ) by push_cast; linarith]
  calc
    _ = bc a i * ft (i+r) * ((2:ℝ)^j * ft (k+r+j)) := by
      unfold scale bm B
      rw [show i+r+(k+(r+j))+1=a+2*r+j+1 by omega, ← Nat.add_assoc k r j]
      have hh := ft_ne (a+2*r+j+1)
      field_simp
    _ = _ := by rw [← h1, ← h3, ← h2, core, ← ft_bc h]; ring

lemma beta_alt (a r j i k : ℕ) (h : i+k=a) :
    scale a r j * (bc a i * bm k i r (r+j)) =
    core a r i k * fac j (a+2*r-((k:ℝ)-i)) := by
  rw [bc_sym h, beta_scale a r j k i (by omega), show (i:ℝ)-k= -(k-i:ℝ) by ring, ← sub_eq_add_neg]
  unfold core
  ring

def big (n a r j : ℕ) : ℝ := 16*((n:ℝ)+1)^4*n^2 * scale a r j
def mainW (n a r i k : ℕ) : ℝ := ft a * ft r ^ 2 * wt n r i * wt n r k

lemma sh_u (n a r j i k : ℕ) (hn : 0 < n) (h : i+k=a)
    (z y : ℝ) (he : scale a r j * (bc a i * z) = core a r i k * y) :
    big n a r j * (u n a i k * z) =
    mainW n a r i k * (2*((n:ℝ)+1)-a+((k:ℝ)-i))^2 *
      ((n:ℝ)+1)^2 * (2*((n:ℝ)+1)-a+((k:ℝ)-i)-2)^2 * y := by
  have ha : (i:ℝ)+k=a := by exact_mod_cast h
  rw [show 2*((n:ℝ)+1)-a+((k:ℝ)-i)=2*((n:ℝ)+1-i) by linarith]
  calc
    _ = 16*((n:ℝ)+1)^2 * (bc (n-1) i * n * ((n:ℝ)+1))^2 *
        bc (n+1) k ^ 2 * (scale a r j * (bc a i * z)) := by
      unfold u big
      ring
    _ = _ := by
      rw [he, bc_step' hn i, mul_right_comm (bc n i), bc_step]
      unfold core mainW wt
      ring

lemma sh_v (n a r j i k : ℕ) (h : i+k=a) :
    big n a r j * (v n a i k * bm i k r (r+j)) =
    mainW n a r i k * (2*((n:ℝ)+1)-a+((k:ℝ)-i))^2 *
      (n:ℝ)^2 * (2*((n:ℝ)+1)-a-((k:ℝ)-i))^2 * fac j (a+2*r+((k:ℝ)-i)) := by
  have ha : (i:ℝ)+k=a := by exact_mod_cast h
  rw [show 2*((n:ℝ)+1)-a+((k:ℝ)-i)=2*((n:ℝ)+1-i) by linarith,
      show 2*((n:ℝ)+1)-a-((k:ℝ)-i)=2*((n:ℝ)+1-k) by linarith]
  calc
    _ = 16*(n:ℝ)^2 * (bc n i * ((n:ℝ)+1))^2 * (bc n k * ((n:ℝ)+1))^2 *
        (scale a r j * (bc a i * bm i k r (r+j))) := by
      unfold big v
      ring
    _ = _ := by
      rw [beta_scale a r j i k h, bc_step, bc_step]
      unfold core mainW wt
      ring

def span (a r j : ℕ) : ℝ := (a:ℝ)+2*r+2+j
def bias (a r j : ℕ) (d : ℝ) : ℝ :=
  (a-d)*span a r j-a*((a:ℝ)+2*r+2-d)
lemma jd_scale (i k a r j : ℕ) (h : i+k=a) :
    2*span a r j * jd i k r (r+j) =
      bias a r j ((k:ℝ)-i) * bm i k r (r+j) := by
  have h1 : (i:ℝ)+k=a := by exact_mod_cast h
  have hs : span a r j = ((↑(i+r:ℕ):ℝ)+↑(k+(r+j):ℕ)+2) := by
    unfold span; push_cast; linarith
  have e := B_fst (i+r) (k+(r+j))
  have f := B_snd (i+r) (k+(r+j))
  rw [← hs] at e f
  unfold jd bm bias
  rw [mul_assoc 2, mul_sub (span _ _ _), mul_left_comm (span _ _ _) (i:ℝ), f,
      mul_left_comm (span _ _ _) (k:ℝ), e]
  unfold span
  push_cast
  rw [← h1]
  ring
lemma td_scale (i k a r j : ℕ) (h : i+k=a) :
    span a r j * td i k r (r+j) =
      ((k:ℝ)-i+j) * bm i k r (r+j) := by
  have h1 : (i:ℝ)+k=a := by exact_mod_cast h
  have hs : span a r j = ((↑(i+r:ℕ):ℝ)+↑(k+(r+j):ℕ)+2) := by
    unfold span; push_cast; linarith
  unfold td bm
  rw [hs, mul_sub, B_snd, B_fst]
  push_cast; ring

lemma alt_scale (n a r j i k : ℕ) (h : i+k=a) :
    span a r j * alt n a i k r (r+j) =
     (2*n*span a r j-bias a r j ((k:ℝ)-i)-((k:ℝ)-i)-j) *
       (u n a i k * bm i k r (r+j)) -
     ((k:ℝ)-i-j) * (u n a i k * bm k i r (r+j)) -
     (2*n*span a r j+bias a r j ((k:ℝ)-i)) * (v n a i k * bm i k r (r+j)) := by
  unfold alt
  have h1 := jd_scale i k a r j h
  have h2 := td_scale i k a r j h
  have h3 := td_scale k i a r j (by omega)
  linear_combination -(u n a i k + v n a i k) * h1 - u n a i k * h2 + u n a i k * h3

lemma point_factor (n a r j i k : ℕ) (hn : 0 < n) (h : i+k=a) :
    big n a r j * (span a r j * alt n a i k r (r+j)) =
    mainW n a r i k * point j n a r ((k:ℝ)-i) := by
  rw [alt_scale n a r j i k h, mul_sub, mul_sub,
      mul_left_comm (big _ _ _ _) _ (u _ _ _ _ * _),
      sh_u n a r j i k hn h _ _ (beta_scale a r j i k h),
      mul_left_comm (big _ _ _ _) _ (u _ _ _ _ * _),
      sh_u n a r j i k hn h _ _ (beta_alt a r j i k h),
      mul_left_comm (big _ _ _ _) _ (v _ _ _ _ * _),
      sh_v n a r j i k h]
  change _ = mainW n a r i k * ((2*((n:ℝ)+1)-a+((k:ℝ)-i)) *
    (2*((n:ℝ)+1)-a+((k:ℝ)-i)) *
    (((n:ℝ)+1)*(n+1)*(2*((n:ℝ)+1)-a+((k:ℝ)-i)-2)*(2*((n:ℝ)+1)-a+((k:ℝ)-i)-2)*
      ((2*n*span a r j-bias a r j ((k:ℝ)-i)-((k:ℝ)-i)-j) * fac j (a+2*r+((k:ℝ)-i)) -
        ((k:ℝ)-i-j) * fac j (a+2*r-((k:ℝ)-i))) -
      (n:ℝ)*n*(2*((n:ℝ)+1)-a-((k:ℝ)-i))*(2*((n:ℝ)+1)-a-((k:ℝ)-i))*
        ((2*n*span a r j+bias a r j ((k:ℝ)-i)) * fac j (a+2*r+((k:ℝ)-i)))))
  generalize 2*((n:ℝ)+1)-a+((k:ℝ)-i) = T
  generalize 2*((n:ℝ)+1)-a-((k:ℝ)-i) = L
  generalize ((k:ℝ)-i) = d
  ring

lemma ker_test (n a r j : ℕ) (hn : 5 ≤ n) (ha : a ≤ 2*n) (hj : j ≤ 4) :
    0 ≤ ker n a r (r+j) := by
  have hs : 0 < big n a r j * span a r j := by
    have ht := ft_pos (a+2*r+j+1)
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    unfold big scale span
    positivity
  have h : big n a r j * span a r j * ker n a r (r+j) =
      ft a * ft r ^ 2 * weighted n a r (point j n a r) := by
    rw [ker_alt]
    unfold weighted diag
    rw [mul_sum, mul_sum]
    apply sum_congr rfl
    intro p hp
    rw [mul_assoc, point_factor n a r j _ _ (by omega) (mem_antidiagonal.mp hp)]
    unfold mainW
    ring
  apply nonneg_of_mul_nonneg_right _ hs
  rw [h]
  exact mul_nonneg (mul_nonneg (ft_pos _).le (sq_nonneg _)) (weighted_point n a r j hn ha hj)


/-!
## The gamma cone

In fixed homogeneous degree, the symmetric rows represent powers of τ.
The basic binomial-pair decomposition and closure under coefficientwise
products both follow from Vandermonde's identity. Good expresses membership
in the cone in dual form, keeping track of a lower bound for the row index.
-/

/-- Coefficients in homogeneous degree i+k of z^p (1-z)^q, padded with powers of
    z+(1-z). In particular, row s s is the s-th gamma basis vector. -/
def row (p q i k : ℕ) : ℝ :=
  if p ≤ i ∧ q ≤ k then bc ((i-p)+(k-q)) (i-p) else 0

lemma row_eq {p q i k a : ℕ} (h : i+k=a) (hi : p ≤ i) (hk : q ≤ k) :
    row p q i k = bc (a-(p+q)) (i-p) := by
  rw [row, if_pos ⟨hi,hk⟩, show i-p+(k-q) = a-(p+q) by omega]

lemma bc_pos {n k : ℕ} (h : k ≤ n) : 0 < bc n k := by
  unfold bc; exact_mod_cast Nat.choose_pos h

lemma choose_mul (n k s : ℕ) (h : s ≤ k) :
    bc n k * bc k s = bc n s * bc (n-s) (k-s) := by
  unfold bc
  exact_mod_cast Nat.choose_mul (n := n) h

lemma vand (p q k : ℕ) :
    bc (p+q) k = ∑ z ∈ range (k+1), bc p z * bc q (k-z) := by
  unfold bc
  rw [Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  rfl

def coefG (m a z : ℕ) := bc m z * bc (m-z) (a-2*z)
lemma decomp_single (m a i k : ℕ) (h : i+k=a) :
    bc m i * bc m k = ∑ z ∈ range (a+1), coefG m a z * row z z i k := by
  by_cases hi : i ≤ m
  · have hv := vand i (m-i) k
    rw [Nat.add_sub_of_le hi] at hv
    rw [hv, mul_sum]
    symm
    calc
      _ = ∑ z ∈ range (k+1), coefG m a z * row z z i k := by
        symm
        apply sum_subset (range_mono (by omega))
        intro z _ hz
        simp only [mem_range] at hz
        simp [row, show ¬z ≤ k by omega]
      _ = _ := by
        apply sum_congr rfl
        intro z hz
        have hk : z ≤ k := by simpa using hz
        by_cases hzi : z ≤ i
        · rw [row_eq h hzi hk, ← two_mul, coefG, mul_assoc, choose_mul (m-z) (a-2*z) (i-z) (by omega),
            show m-z-(i-z)=m-i by omega, show a-2*z-(i-z)=k-z by omega, ← mul_assoc,
            ← choose_mul m i z hzi, mul_assoc]
        · simp [row, hzi, bzero (show i < z by omega)]
  · rw [bzero (show m < i by omega), zero_mul]
    symm
    apply sum_eq_zero
    intro z _
    by_cases hk : z ≤ k
    · by_cases hm : z ≤ m
      · simp [coefG, bzero (show m-z < a-2*z by omega)]
      · simp [coefG, bzero (show m < z by omega)]
    · simp [row,hk]

def coefP (L r z : ℕ) : ℝ :=
  bc (L+2*r) r * bc L z * bc (L-z) z / bc (z+r) r

lemma cross_part (L r p q z : ℕ) (h : p+q=L) (hp : z ≤ p) (hq : z ≤ q) :
    bc L p * bc q z * bc (p+r) (p-z) =
    bc (p+r) r * (bc L z * bc (L-z) z / bc (z+r) r * bc (L-2*z) (p-z)) := by
  have hz := (bc_pos (show r ≤ z+r by omega)).ne'
  have e : bc L p * bc q z * bc p z = bc L z * bc (L-z) z * bc (L-2*z) (p-z) := by
    rw [mul_right_comm, choose_mul L p z hp, bc_sym (show p-z+q=L-z by omega),
      mul_assoc, choose_mul (L-z) q z hq, show L-z-z=L-2*z by omega,
      bc_sym (show q-z+(p-z)=L-2*z by omega), mul_assoc]
  have f : bc (p+r) (p-z) * bc (z+r) r = bc (p+r) r * bc p z := by
    rw [bc_sym (show p-z+(z+r)=p+r by omega), choose_mul (p+r) (z+r) r (by omega)]
    simp
  apply mul_right_cancel₀ hz
  rw [mul_assoc (bc L p * bc q z), f]
  field_simp
  linear_combination bc (p+r) r * e

lemma decomp_pair (a s t i k : ℕ) (h : i+k=a) (hst : s ≤ t) :
    row s s i k * row t t i k =
    ∑ z ∈ range (a+1), coefP (a-2*t) (t-s) z * row (t+z) (t+z) i k := by
  by_cases hi : t ≤ i
  · by_cases hk : t ≤ k
    · let L := a-2*t
      let p := i-t
      let q := k-t
      let r := t-s
      have he : p+q=L := by unfold p q L; omega
      have hv := vand q (p+r) p
      rw [show q+(p+r)=L+r by omega] at hv
      have hf : bc (L+2*r) (p+r) * bc (p+r) r = bc (L+2*r) r * bc (L+r) p := by
        rw [choose_mul (L+2*r) (p+r) r (by omega), show L+2*r-r=L+r by omega,
          Nat.add_sub_cancel]
      have hh : row s s i k = bc (L+2*r) (p+r) := by
        rw [row_eq h (show s ≤ i by omega) (show s ≤ k by omega)]
        unfold L p r
        rw [show a-(s+s)=a-2*t+2*(t-s) by omega, show i-s=i-t+(t-s) by omega]
      have ht : row t t i k = bc L p := by rw [row_eq h hi hk, ← two_mul]
      rw [hh, ht]
      apply mul_right_cancel₀ (bc_pos (show r ≤ p+r by omega)).ne'
      rw [mul_right_comm _ (bc L p), hf, hv, mul_sum, sum_mul, sum_mul]
      calc
        _ = ∑ z ∈ range (p+1), coefP L r z * row (t+z) (t+z) i k * bc (p+r) r := by
          apply sum_congr rfl
          intro z hz
          have hp : z ≤ p := by simpa using hz
          by_cases hq : z ≤ q
          · have hg := cross_part L r p q z he hp hq
            have hr : row (t+z) (t+z) i k = bc (L-2*z) (p-z) := by
              rw [row_eq h (by unfold p at hp; omega) (by unfold q at hq; omega)]
              unfold L p
              rw [show a-(t+z+(t+z))=a-2*t-2*z by omega, show i-(t+z)=i-t-z by omega]
            rw [hr, coefP]
            linear_combination (norm := ring) bc (L+2*r) r * hg
          · have he' : ¬t+z ≤ k := by unfold q at hq; omega
            simp [bzero (show q<z by omega), row, he']
        _ = _ := by
          change _ = ∑ z ∈ range (a+1), coefP L r z * row (t+z) (t+z) i k * bc (p+r) r
          apply sum_subset (range_mono (by unfold p; omega))
          intro z _ hz
          simp only [mem_range] at hz
          have he' : ¬t+z ≤ i := by unfold p at hz; omega
          simp [row, he']
    · have hx : ∀ z, ¬t+z ≤ k := by intro z; omega
      simp [row, hk, hx]
  · have hx : ∀ z, ¬t+z ≤ i := by intro z; omega
    simp [row, hi, hx]

def Good (a m : ℕ) (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ L : ℕ → ℕ → ℝ, (∀ s : ℕ, 2*s ≤ a → a ≤ m+s →
    0 ≤ diag a (fun i k => row s s i k * L i k)) → 0 ≤ diag a (fun i k => f i k * L i k)

lemma row_empty (a p q : ℕ) (h : a < p+q) (L : ℕ → ℕ → ℝ) :
    diag a (fun i k => row p q i k * L i k) = 0 := by
  apply sum_eq_zero
  intro x hx
  have he := mem_antidiagonal.mp hx
  have hi : ¬(p ≤ x.1 ∧ q ≤ x.2) := by omega
  simp [row, hi]

lemma gamma_decomp (a m : ℕ) : Good a m (fun i k => bc m i * bc m k) := by
  intro L h
  have he : diag a (fun i k => bc m i * bc m k * L i k) =
      ∑ z ∈ range (a+1), coefG m a z * diag a (fun i k => row z z i k * L i k) := by
    unfold diag
    simp only [mul_sum]
    rw [sum_comm (s := range (a+1))]
    apply sum_congr rfl
    intro p hp
    rw [decomp_single m a p.1 p.2 (mem_antidiagonal.mp hp), sum_mul]
    simp [mul_assoc]
  rw [he]
  apply sum_nonneg
  intro z _
  by_cases hz : 2*z ≤ a
  · by_cases hm : a ≤ m+z
    · exact mul_nonneg (mul_nonneg (bpos _ _) (bpos _ _)) (h z hz hm)
    · by_cases hz' : z ≤ m
      · simp [coefG, bzero (show m-z < a-2*z by omega)]
      · simp [coefG, bzero (show m < z by omega)]
  · rw [row_empty a z z (by omega),mul_zero]


lemma gamma_pair_good (a m s t : ℕ) (L : ℕ → ℕ → ℝ)
    (h : ∀ z, 2*z ≤ a → a ≤ m+z → 0 ≤ diag a (fun i k => row z z i k * L i k))
    (hst : s ≤ t) (ha : a ≤ m+t) :
    0 ≤ diag a (fun i k => row s s i k * row t t i k * L i k) := by
  have he : diag a (fun i k => row s s i k * row t t i k * L i k) =
      ∑ z ∈ range (a+1), coefP (a-2*t) (t-s) z *
        diag a (fun i k => row (t+z) (t+z) i k * L i k) := by
    unfold diag
    simp only [mul_sum]
    rw [sum_comm (s := range (a+1))]
    apply sum_congr rfl
    intro p hp
    rw [decomp_pair a s t p.1 p.2 (mem_antidiagonal.mp hp) hst, sum_mul]
    simp [mul_assoc]
  rw [he]
  apply sum_nonneg
  intro z _
  by_cases hz : 2*(t+z) ≤ a
  · exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (bpos _ _) (bpos _ _)) (bpos _ _))
      (bpos _ _)) (h _ hz (by omega))
  · rw [row_empty a (t+z) (t+z) (by omega),mul_zero]

lemma Good.mul {a m n : ℕ} {f g : ℕ → ℕ → ℝ} (hf : Good a m f) (hg : Good a n g) :
    Good a m (fun i k => f i k * g i k) := by
  intro L h
  simp only [mul_assoc]
  apply hf (fun i k => g i k * L i k)
  intro s _ hs
  have e := hg (fun i k => row s s i k * L i k)
  simp only [← mul_assoc] at e ⊢
  suffices h' : 0 ≤ diag a (fun i k => g i k * row s s i k * L i k) by
    simpa only [mul_comm (g _ _) (row s s _ _)] using h'
  apply e
  intro t _ _
  rcases le_total t s with ht | ht
  · exact gamma_pair_good a m t s L h ht hs
  · simpa only [mul_comm (row s s _ _) (row t t _ _)] using
      gamma_pair_good a m s t L h ht (by omega)

lemma good_bc (a : ℕ) : Good a a (fun i _ => bc a i) := by
  intro L h
  have e : diag a (fun i k => row 0 0 i k * L i k) =
      diag a (fun i k => bc a i * L i k) := by
    apply diag_congr
    intro i k hk
    simp [row, hk]
  rw [← e]
  exact h 0 (by omega) (by omega)

lemma v_good (m a : ℕ) : Good a m (v m a) := by
  intro L h
  have H := ((gamma_decomp a m).mul (gamma_decomp a m)).mul (good_bc a) L h
  simpa only [v, pow_two, mul_assoc, mul_left_comm, mul_comm] using H


/-!
## Reduction to the scalar tests

Multiplication of a row by m-i mixes just that row and its neighbor,
by row_deriv. Four such operations produce the asymmetric U from V in the
next degree parameter, which is why only j=0,1,2,3,4 occur in the tests.
-/

lemma row_pascal (p q i k : ℕ) (h : p+q < i+k) :
    row p q i k = row (p+1) q i k + row p (q+1) i k := by
  by_cases hp : p ≤ i
  · by_cases hq : q ≤ k
    · by_cases he : p = i
      · subst i
        have ht : q+1 ≤ k := by omega
        simp [row, hq, ht, bc]
      by_cases he' : q = k
      · subst k
        have ht : p+1 ≤ i := by omega
        simp [row, hp, ht, bc]
      have hi : p+1 ≤ i := by omega
      have hk : q+1 ≤ k := by omega
      rw [row, if_pos ⟨hp,hq⟩, row, if_pos ⟨hi,hq⟩, row, if_pos ⟨hp,hk⟩]
      rw [show i-p+(k-q)=i-(p+1)+(k-q)+1 by omega, show i-p+(k-(q+1))=i-(p+1)+(k-q) by omega,
        show i-p=i-(p+1)+1 by omega]
      simp [bc, Nat.choose_succ_succ]
    · simp [row,hq,show ¬q+1 ≤ k by omega]
  · simp [row,hp,show ¬p+1 ≤ i by omega]

lemma row_test (L : ℕ → ℕ → ℝ) (hL : ∀ i k, L i k = L (i+1) k + L i (k+1))
    (a p q : ℕ) (h : p+q ≤ a) :
    diag a (fun i k => row p q i k * L i k) = L p q := by
  suffices hs : ∀ d p q : ℕ, a=p+q+d →
      diag a (fun i k => row p q i k * L i k) = L p q from hs (a-(p+q)) p q (by omega)
  clear h p q
  intro d
  induction d with
  | zero =>
    intro p q he
    unfold diag
    rw [sum_eq_single_of_mem (p,q) (mem_antidiagonal.mpr (by simpa using he.symm))]
    · simp [row,bc]
    · rintro ⟨i,k⟩ hm hne
      have e : i+k=a := mem_antidiagonal.mp hm
      have h : ¬(p ≤ i ∧ q ≤ k) := by
        rintro ⟨h1,h2⟩
        apply hne
        exact Prod.ext (by dsimp; omega) (by dsimp; omega)
      simp [row,h]
  | succ d ih =>
    intro p q he
    have e : diag a (fun i k => row p q i k * L i k) =
        diag a (fun i k => row (p+1) q i k * L i k) +
        diag a (fun i k => row p (q+1) i k * L i k) := by
      unfold diag
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro t ht
      have ht' := mem_antidiagonal.mp ht
      simp only []
      rw [row_pascal p q t.1 t.2 (by omega), add_mul]
    rw [e, ih (p+1) q (by omega), ih p (q+1) (by omega), ← hL]

lemma ker_split (n a j l : ℕ) :
    ker n a j l = ker n a (j+1) l + ker n a j (l+1) := by
  unfold ker diag
  rw [← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨i,k⟩ _
  have h := B_add (i+j) (k+l)
  have hu := B_add (i+j+1) (k+l)
  have hv := B_add (i+j) (k+l+1)
  simp only [integrand, bm, jd, td, ← Nat.add_assoc]
  linear_combination -2*n*(u n a i k-v n a i k)*h -
    (2*(u n a i k+v n a i k)*k+(u n a i k-u n a k i))*hu +
    (2*(u n a i k+v n a i k)*i+(u n a i k-u n a k i))*hv

lemma row_deriv (a p q i k : ℕ) (m : ℝ) (h : i+k=a) :
    (m-i)*row p q i k =
    (m-a+q)*row p q i k + ((a:ℝ)-p-q)*row p (q+1) i k := by
  by_cases hp : p ≤ i
  · by_cases hq : q ≤ k
    · by_cases he : k = q
      · subst k
        simp [row, hp, ← h]
        left; ring
      have hq' : q+1 ≤ k := by omega
      have e := bc_step ((i-p)+(k-(q+1))) (i-p)
      rw [show i-p+(k-(q+1))+1=i-p+(k-q) by omega] at e
      rw [row, if_pos ⟨hp,hq⟩, row, if_pos ⟨hp,hq'⟩]
      have ex : (↑(i-p : ℕ) : ℝ) = (i:ℝ)-p := Nat.cast_sub hp
      have ey : (↑(i-p+(k-(q+1)):ℕ) : ℝ) = (a:ℝ)-p-q-1 := by
        rw [Nat.cast_add, ex, Nat.cast_sub hq', ← h]
        push_cast; ring
      rw [ey, ex] at e
      linear_combination -e
    · simp [row,hq,show ¬q+1 ≤ k by omega]
  · simp [row,hp]


def Hit (a m c : ℕ) (L : ℕ → ℕ → ℝ) : Prop :=
  ∀ p j : ℕ, 2*p+j ≤ a → j ≤ c → a ≤ m+(p+j) →
    0 ≤ diag a (fun i k => row p (p+j) i k * L i k)

lemma Hit.mono {a m c b : ℕ} {L : ℕ → ℕ → ℝ} (h : Hit a m c L) (hb : b ≤ m) :
    Hit a b c L := fun p j hp hj hh => h p j hp hj (by omega)

lemma Hit.lift {a m c : ℕ} {L : ℕ → ℕ → ℝ} (h : Hit a m (c+1) L) :
    Hit a (m+1) c (fun i k => ((m:ℝ)+1-i) * L i k) := by
  intro p j hp hj ha
  have e : diag a (fun i k => row p (p+j) i k * (((m:ℝ)+1-i)*L i k)) =
      ((m:ℝ)+1-a+(p+j:ℕ))*diag a (fun i k => row p (p+j) i k * L i k) +
      ((a:ℝ)-p-(p+j:ℕ))*diag a (fun i k => row p (p+(j+1)) i k * L i k) := by
    unfold diag
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    rintro ⟨i,k⟩ ht
    simp only [← Nat.add_assoc]
    rw [mul_left_comm, ← mul_assoc, row_deriv a _ _ _ _ _ (mem_antidiagonal.mp ht)]
    ring
  rw [e]
  apply add_nonneg
  · by_cases he : a ≤ m+(p+j)
    · have he' : (a:ℝ) ≤ m+↑(p+j:ℕ) := by exact_mod_cast he
      exact mul_nonneg (by linarith) (h p j hp (by omega) he)
    have ha' : (a:ℝ) = (m:ℝ)+1+↑(p+j:ℕ) := by exact_mod_cast (by omega : a=m+1+(p+j))
    rw [show (m:ℝ)+1-a+↑(p+j:ℕ)=0 by linarith,zero_mul]
  · by_cases he : 2*p+(j+1) ≤ a
    · have hp' : (p:ℝ)+↑(p+j:ℕ) ≤ a := by exact_mod_cast (by omega : p+(p+j) ≤ a)
      exact mul_nonneg (by linarith) (h p (j+1) he (by omega) (by omega))
    rw [row_empty a p (p+(j+1)) (by omega), mul_zero]

lemma apply_v (n a b m : ℕ) (hn : 5 ≤ n) (ha : a ≤ 2*n) :
    Hit b m 4 (ker n a) := by
  intro p j hp hj _
  rw [row_test (ker n a) (ker_split n a) b p (p+j) (by omega)]
  exact ker_test n a p j hn ha hj

lemma hit_v {b n : ℕ} {L : ℕ → ℕ → ℝ} (h : Hit b n 0 L) :
    0 ≤ diag b (fun i k => v n b i k * L i k) := by
  apply v_good n b L
  intro p hp ha
  simpa using h p 0 (by omega) (by omega) (by omega)

lemma hit_u (n a b : ℕ) (hn : 5 ≤ n) (ha : a ≤ 2*n) :
    0 ≤ diag b (fun i k => u n b i k * ker n a i k) := by
  have ne := show n-1+1=n by omega
  have h₀ := apply_v n a b (n-1) hn ha
  have h₁ := h₀.lift (c := 3)
  rw [ne, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_add_cancel] at h₁
  have h₂ := h₁.lift (c := 2)
  have h₃ := (h₂.mono (b := n-1) (by omega)).lift (c := 1)
  rw [ne, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_add_cancel] at h₃
  have h₄ := h₃.lift (c := 0)
  have h := hit_v h₄
  let M := ((n:ℝ)*(n+1))^2
  have hm : 0 < M := by
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    unfold M
    positivity
  apply nonneg_of_mul_nonneg_right _ hm
  unfold diag at h ⊢
  rw [mul_sum]
  refine le_trans h (le_of_eq (sum_congr rfl ?_))
  rintro ⟨i,k⟩ _
  dsimp only
  have he : bc (n-1) i*n*((n:ℝ)+1) = bc (n+1) i*(n+1-(i:ℝ))*(n-i:ℝ) := by
    rw [bc_step' (by omega : 0 < n) i, mul_right_comm, bc_step]
  unfold v u M
  calc
    _ = bc b i * (bc (n+1) i*(n+1-(i:ℝ))*(n-i:ℝ))^2 * bc (n+1) k^2 * ker n a i k := by ring
    _ = _ := by rw [← he]; ring

def oneSide (n a b : ℕ) : ℝ :=
  diag b fun i k => (u n b i k + v n b i k) * ker n a i k

lemma oneSide_pos (n a b : ℕ) (hn : 5 ≤ n) (ha : a ≤ 2*n) :
    0 ≤ oneSide n a b := by
  have h := apply_v n a b n hn ha
  have h' := hit_v (n:=n) (b:=b) (L:=ker n a) (fun p j hp hj hq => h p j hp (by omega) hq)
  unfold oneSide
  simpa only [diag, add_mul, sum_add_distrib] using add_nonneg (hit_u n a b hn ha) h'

def gap (n a b i k j l : ℕ) : ℝ :=
  (u n a i k * u n b j l - v n a i k * v n b j l) * bm i k j l
def skew (n a b i k j l : ℕ) : ℝ :=
  ((u n a k i + v n a i k)*(u n b j l + v n b j l) +
    (u n a i k + v n a i k)*(u n b l j + v n b j l)) * td i k j l

lemma pair_eq (n a b i k j l : ℕ) :
    (u n b j l + v n b j l) * integrand n a i k j l +
    (u n a i k + v n a i k) * integrand n b j l i k =
    4*n*gap n a b i k j l + skew n a b i k j l := by
  unfold integrand gap skew
  rw [bm_comm j l i k, td_comm j l i k]
  linear_combination -2*(u n a i k+v n a i k)*(u n b j l+v n b j l) * jd_comm i k j l

lemma diag_exchange (a b : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    diag a (fun i k => diag b (fun j l => f k i l j)) =
    diag a (fun i k => diag b (f i k)) := by
  rw [← diag_flip a (fun i k => diag b (f i k))]
  apply diag_congr
  intro i k _
  exact diag_flip b (f k i)

lemma skew_sum (n a b : ℕ) :
    diag a (fun i k => diag b (skew n a b i k)) = 0 := by
  have h : diag a (fun i k => diag b (fun j l => skew n a b k i l j)) =
      diag a (fun i k => diag b (fun j l => -skew n a b i k j l)) := by
    apply diag_congr
    intro i k ha
    apply diag_congr
    intro j l hb
    unfold skew
    rw [td_flip, v_flip n a i k ha, v_flip n b j l hb]
    ring
  rw [diag_exchange a b (skew n a b)] at h
  simp only [diag, sum_neg_distrib] at h ⊢
  linarith


lemma paired_sum (n a b : ℕ) :
    oneSide n a b + oneSide n b a = 4*n*diag a (fun i k => diag b (gap n a b i k)) := by
  have h : oneSide n a b =
      diag a (fun i k => diag b (fun j l => (u n b j l + v n b j l) * integrand n a i k j l)) := by
    rw [diag_comm a b (fun i k j l => (u n b j l + v n b j l) * integrand n a i k j l)]
    simp only [oneSide, ker, diag, mul_sum]
  rw [h, ← add_zero (4*(n:ℝ)*_), ← skew_sum n a b]
  unfold oneSide ker diag
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨i,k⟩ _
  apply sum_congr rfl
  rintro ⟨j,l⟩ _
  exact pair_eq n a b i k j l

lemma gap_sum (n a b : ℕ) (hn : 5 ≤ n) :
    0 ≤ diag a (fun i k => diag b (gap n a b i k)) := by
  by_cases ha : a ≤ 2*n
  · by_cases hb : b ≤ 2*n
    · apply nonneg_of_mul_nonneg_right _ (show 0 < 4*(n:ℝ) by
        have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
        positivity)
      rw [← paired_sum]
      exact add_nonneg (oneSide_pos n a b hn ha) (oneSide_pos n b a hn hb)
    · apply diag_nonneg
      intro i k _
      apply diag_nonneg
      intro j l h
      have hg : v n b j l = 0 := by
        rcases show n < j ∨ n < l by omega with e | e <;> simp [v,bzero e]
      rw [gap,hg,mul_zero,sub_zero]
      unfold u bm B
      exact mul_nonneg (mul_nonneg
        (mul_nonneg (mul_nonneg (bpos _ _) (sq_nonneg _)) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (bpos _ _) (sq_nonneg _)) (sq_nonneg _)))
        (div_nonneg (mul_nonneg (ft_pos _).le (ft_pos _).le) (ft_pos _).le)
  · apply diag_nonneg
    intro i k h
    apply diag_nonneg
    intro j l _
    have hg : v n a i k = 0 := by
      rcases show n < i ∨ n < k by omega with e | e <;> simp [v,bzero e]
    rw [gap,hg,zero_mul,sub_zero]
    unfold u bm B
    exact mul_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg (bpos _ _) (sq_nonneg _)) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (bpos _ _) (sq_nonneg _)) (sq_nonneg _)))
      (div_nonneg (mul_nonneg (ft_pos _).le (ft_pos _).le) (ft_pos _).le)


/-!
## Recovering the bivariate coefficients and then the requested polynomial
-/

def mass (n i j : ℕ) : ℕ := n.choose i ^ 2 * n.choose j ^ 2 * (i+j).choose i
def conv (n m a b : ℕ) : ℕ :=
  ∑ p ∈ antidiagonal a, ∑ q ∈ antidiagonal b, mass n p.1 q.1 * mass m p.2 q.2

lemma beta_back (a b i k j l : ℕ) (ha : i+k=a) (hb : j+l=b) :
    ft (a+b+1) * (bc a i * bc b j * bm i k j l) =
    ft a * ft b * bc (i+j) i * bc (k+l) k := by
  unfold bm B
  rw [show i+j+(k+l)+1=a+b+1 by omega]
  have hp := ft_ne (a+b+1)
  field_simp
  rw [← ft_bc ha, ← ft_bc hb, ← ft_bc (rfl : i+j=i+j), ← ft_bc (rfl : k+l=k+l)]
  ring

lemma scaled_gap (n a b i k j l : ℕ) (ha : i+k=a) (hb : j+l=b) :
    ft (a+b+1) * gap n a b i k j l =
    ft a * ft b * ((mass (n-1) i j:ℝ)*mass (n+1) k l - (mass n i j:ℝ)*mass n k l) := by
  have h := beta_back a b i k j l ha hb
  unfold gap u v mass
  push_cast
  unfold bc at h ⊢
  linear_combination
    (((↑((n-1).choose i) : ℝ)^2 * ((n-1).choose j:ℝ)^2 *
      ((n+1).choose k:ℝ)^2 * ((n+1).choose l:ℝ)^2) -
     ((n.choose i:ℝ)^2 * (n.choose j:ℝ)^2 * (n.choose k:ℝ)^2 * (n.choose l:ℝ)^2)) * h

lemma conv_regular (n a b : ℕ) (hn : 5 ≤ n) :
    conv n n a b ≤ conv (n-1) (n+1) a b := by
  have h : ft (a+b+1) * diag a (fun i k => diag b (gap n a b i k)) =
      ft a * ft b * ((conv (n-1) (n+1) a b:ℝ)-conv n n a b) := by
    unfold diag conv
    push_cast
    simp only [← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro q hq
    exact scaled_gap n a b p.1 p.2 q.1 q.2 (mem_antidiagonal.mp hp) (mem_antidiagonal.mp hq)
  have hc := mul_nonneg (ft_pos (a+b+1)).le (gap_sum n a b hn)
  rw [h] at hc
  have he := sub_nonneg.mp (nonneg_of_mul_nonneg_right hc (mul_pos (ft_pos _) (ft_pos _)))
  exact_mod_cast he


set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
lemma small : ∀ t : Fin 4, ∀ a b : Fin 9,
    conv (t.val+1) (t.val+1) a.val b.val ≤ conv t.val (t.val+2) a.val b.val := by
  decide +kernel

lemma bivar (t a b : ℕ) (ha : a ≤ t+(t+2)) (hb : b ≤ t+(t+2)) :
    conv (t+1) (t+1) a b ≤ conv t (t+2) a b := by
  by_cases h : 5 ≤ t+1
  · simpa only [Nat.add_sub_cancel] using conv_regular (t+1) a b h
  exact small ⟨t,by omega⟩ ⟨a,by omega⟩ ⟨b,by omega⟩


lemma rect_sum (n m : ℕ) (f : ℕ → ℕ → ℤ) (h : ∀ i k, n < i ∨ m < k → f i k = 0) :
    (∑ i ∈ range (n+1), ∑ k ∈ range (m+1), f i k) =
    ∑ a ∈ range (n+m+1), ∑ p ∈ antidiagonal a, f p.1 p.2 := by
  have hd : (↑(range (n+m+1)) : Set ℕ).PairwiseDisjoint (antidiagonal : ℕ → Finset (ℕ × ℕ)) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro p hp hq
    exact hij ((mem_antidiagonal.mp hp).symm.trans (mem_antidiagonal.mp hq))
  rw [← sum_product _ _ (fun p : ℕ × ℕ => f p.1 p.2), ← sum_biUnion hd]
  apply sum_subset
  · rintro ⟨i,k⟩ hm
    simp only [mem_product,mem_range] at hm
    exact mem_biUnion.mpr ⟨i+k, mem_range.mpr (by omega), mem_antidiagonal.mpr rfl⟩
  · rintro ⟨i,k⟩ _ hp
    simp only [mem_product,mem_range] at hp
    exact h i k (by omega)

def piece (n m t i j k l : ℕ) : ℤ :=
  if i+j+(k+l)=t then (mass n i j : ℤ) * mass m k l else 0

lemma vertical (n m t i k : ℕ) :
    (∑ j ∈ range (n+1), ∑ l ∈ range (m+1), piece n m t i j k l) =
    ∑ b ∈ range (n+m+1), ∑ q ∈ antidiagonal b, piece n m t i q.1 k q.2 := by
  apply rect_sum n m (fun j l => piece n m t i j k l)
  intro j l h
  rcases h with h | h <;> simp [piece,mass,Nat.choose_eq_zero_of_lt h]

lemma ifsum {α : Type} (s : Finset α) (f : α → ℤ) (p : Prop) [Decidable p] :
    (if p then ∑ x ∈ s, f x else 0) = ∑ x ∈ s, if p then f x else 0 := by
  by_cases hp : p <;> simp [hp]

open Polynomial
open OMA.S_mo_491762 in
lemma coeff_conv (n m t : ℕ) :
    (a n * a m).coeff t =
    ∑ c ∈ range (n+m+1), ∑ b ∈ range (n+m+1), if c+b=t then (conv n m c b : ℤ) else 0 := by
  have he : (a n * a m).coeff t =
      ∑ i ∈ range (n+1), ∑ k ∈ range (m+1),
        ∑ j ∈ range (n+1), ∑ l ∈ range (m+1), piece n m t i j k l := by
    unfold a
    simp only [sum_mul]
    simp only [mul_sum, Polynomial.finsetSum_coeff, C_mul_X_pow_eq_monomial,
      monomial_mul_monomial, coeff_monomial, piece, mass]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  rw [he, rect_sum n m (fun i k =>
      ∑ j ∈ range (n+1), ∑ l ∈ range (m+1), piece n m t i j k l) (by
        intro i k h
        rcases h with h | h <;> simp [piece, mass, Nat.choose_eq_zero_of_lt h])]
  apply sum_congr rfl
  intro c _
  simp only [vertical]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  unfold conv
  push_cast
  rw [ifsum]
  apply sum_congr rfl
  intro p hp
  rw [ifsum]
  apply sum_congr rfl
  intro q hq
  have ep := mem_antidiagonal.mp hp
  have eq := mem_antidiagonal.mp hq
  rw [piece, show p.1+q.1+(p.2+q.2)=c+b by omega]


open OMA.S_mo_491762 in
lemma main_result (n m : ℕ) : 0 ≤ (a n * a (n+2) - a (n+1)^2).coeff m := by
  rw [pow_two, coeff_sub, sub_nonneg, coeff_conv, coeff_conv, show n+1+(n+1)=n+(n+2) by omega]
  apply sum_le_sum
  intro c hc
  apply sum_le_sum
  intro b hb
  simp only [mem_range] at hc hb
  split
  · exact_mod_cast bivar n c b (by omega) (by omega)
  · exact le_rfl

end Sun

theorem OMA.solution : OMA.R_mo_491762_R2.H4 := by
  intro T e hT _ _ _ _
  obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
  have e1 : k + 1 - 1 = k := by omega
  have e2 : k + 1 + 1 = k + 2 := by omega
  rw [e1, e2]
  exact Sun.main_result k (4 * (k + 1) - e)
