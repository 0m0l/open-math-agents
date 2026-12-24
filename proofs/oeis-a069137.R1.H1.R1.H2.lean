import OMAReductions.R_oeis_a069137_R1_H1_R1
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.ComputeDegree

/-!
# A quadratic residue in a prescribed interval for the six-cubes reduction

Proof by @Deldor14 (Codex). Target and parent reduction by @pankovpv.
The auxiliary polynomial uses Stepanov's method as described by Swastik Kopparty
in "The Weil bounds", Section 2, Rutgers finite fields course (2013).
https://sites.math.rutgers.edu/~sk1233/courses/finitefields-F13/weil.pdf

The two exponent bands are disjoint at the simple root. Counting derivative
conditions gives an explicit upper bound of p/25 on the complete character
sum for each nonzero shift. A second moment for 64 shifts by six then gives
the required square value, with threshold 10^9 independent of the residue of p.
-/

namespace QuarticWindow
open Polynomial Finset
open scoped Polynomial

variable {F : Type*} [Field F] {A B p : ℕ}

/-- Exponents occupy the first A residue classes in each block of length p. -/
noncomputable def pack (p : ℕ) (u : Fin A → Fin B → F) : F[X] :=
  ∑ i, ∑ j, monomial (i.val+p*j.val) (u i j)

private theorem eq_digits {a b i j : ℕ} (ha : a<p) (hb : b<p) (h : a+p*i=b+p*j) :
    a=b ∧ i=j := by
  have ab := congrArg (·%p) h
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at ab
  subst b
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) (Nat.add_left_cancel h)⟩

theorem pack_coeff (hp : A ≤ p) (u : Fin A → Fin B → F) (a : Fin A) (b : Fin B) :
    (pack p u).coeff (a.val+p*b.val) = u a b := by
  classical
  simp only [pack,finsetSum_coeff,coeff_monomial]
  rw [sum_eq_single a]
  · rw [sum_eq_single b]
    · simp
    · intro j _ hj
      exact if_neg (fun e => hj (Fin.ext (eq_digits (a.isLt.trans_le hp) (a.isLt.trans_le hp) e).2))
    · simp
  · intro i _ hi
    apply sum_eq_zero
    intro j _
    exact if_neg (fun e => hi (Fin.ext (eq_digits (i.isLt.trans_le hp) (a.isLt.trans_le hp) e).1))
  · simp

theorem pack_inj (hp : A ≤ p) : Function.Injective (pack (F:=F) (A:=A) (B:=B) p) := by
  intro u v eq
  funext i j
  simpa only [pack_coeff hp] using congrArg (fun h : F[X] => h.coeff (i.val+p*j.val)) eq

theorem pack_remainder {u : Fin A → Fin B → F} (hp : A ≤ p) (hu : pack p u ≠ 0) :
    (pack p u).natTrailingDegree % p < A := by
  classical
  let n := (pack p u).natTrailingDegree
  have non : (pack p u).coeff n ≠ 0 := trailingCoeff_nonzero_iff_nonzero.mpr hu
  by_contra! h
  apply non
  simp only [pack,finsetSum_coeff,coeff_monomial]
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  apply if_neg
  intro e
  have hn := congrArg (·%p) e
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (i.isLt.trans_le hp)] at hn
  change A ≤ n%p at h
  omega

theorem pack_sub (u v : Fin A → Fin B → F) :
    pack p (u-v) = pack p u-pack p v := by
  classical
  simp only [pack,Pi.sub_apply,map_sub,Finset.sum_sub_distrib]

noncomputable def aux (p e : ℕ) (g : F[X])
    (u : (Fin A → Fin B → F) × (Fin A → Fin B → F)) : F[X] :=
  pack p u.1 + g^e * pack p u.2

private theorem trailing_pow (g : F[X]) (ng : g≠0) (e : ℕ) :
    (g^e).natTrailingDegree=e*g.natTrailingDegree := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ,natTrailingDegree_mul (pow_ne_zero _ ng) ng,ih,Nat.succ_mul]

theorem aux_inj (hp : A ≤ p) {e : ℕ} (ae : A ≤ e) (ep : e+A ≤ p)
    {g : F[X]} (ng : g≠0) (ord : g.natTrailingDegree=1) :
    Function.Injective (aux (F:=F) (A:=A) (B:=B) p e g) := by
  rintro ⟨u,v⟩ ⟨u',v'⟩ eq
  change pack p u+g^e*pack p v=pack p u'+g^e*pack p v' at eq
  have bal : pack p (u-u') = g^e * pack p (v'-v) := by
    rw [pack_sub,pack_sub,mul_sub]; linear_combination eq
  have zero : pack p (v'-v) = 0 := by
    by_contra hn
    have right := mul_ne_zero (pow_ne_zero e ng) hn
    have left := bal.symm ▸ right
    have r := pack_remainder hp hn
    have l := pack_remainder hp left
    rw [bal,natTrailingDegree_mul (pow_ne_zero e ng) hn,trailing_pow g ng e,ord,mul_one] at l
    have ep' : e < p := by omega
    rw [Nat.add_mod,Nat.mod_eq_of_lt ep',Nat.mod_eq_of_lt (by omega : e+(pack p (v'-v)).natTrailingDegree%p < p)] at l
    omega
  rw [zero,mul_zero,pack_sub,sub_eq_zero] at bal
  rw [pack_sub,sub_eq_zero] at zero
  exact Prod.ext (pack_inj hp bal) (pack_inj hp zero).symm

end QuarticWindow

namespace QuarticWindow
open Polynomial Finset
open scoped Polynomial

variable {F : Type*} [Field F]

noncomputable def lower (g : F[X]) (e : ℕ) (u : F[X]) : ℕ → F[X]
  | 0 => u
  | r+1 => g * (lower g e u r).derivative +
      (C (e:F)-C (r:F)) * g.derivative * lower g e u r

private theorem product_rule (g v : F[X]) (r : ℕ) :
    g*(g^r*v).derivative = C (r:F)*g.derivative*(g^r*v) + g^(r+1)*v.derivative := by
  cases r with
  | zero => simp
  | succ r =>
    rw [derivative_mul,derivative_pow]
    simp only [Nat.succ_sub_one,Nat.cast_succ,map_add,map_one]
    rw [pow_succ g (r+1),pow_succ g r]
    push_cast
    ring

theorem lower_identity (g u : F[X]) (e r : ℕ) :
    g^r * (derivative^[r] (g^e*u)) = g^e * lower g e u r := by
  induction r with
  | zero => simp [lower]
  | succ r ih =>
    have h := congrArg (fun z : F[X] => g*z.derivative) ih
    change g*(g^r*derivative^[r] (g^e*u)).derivative =
      g*(g^e*lower g e u r).derivative at h
    rw [product_rule,product_rule] at h
    rw [Function.iterate_succ_apply',lower]
    linear_combination h - (C (r:F)*g.derivative)*ih

theorem lower_degree {g u : F[X]} (D A e r : ℕ) (hg : g.natDegree ≤ D) (hu : u.natDegree ≤ A) :
    (lower g e u r).natDegree ≤ A+D*r := by
  induction r with
  | zero => simpa [lower] using hu
  | succ r ih =>
    rw [lower,Nat.mul_succ]
    apply natDegree_add_le_of_degree_le
    · have h := natDegree_mul_le (p:=g) (q:=(lower g e u r).derivative)
      have hd := natDegree_derivative_le (lower g e u r)
      omega
    · have h1 := natDegree_mul_le (p:=(C (e:F)-C (r:F))*g.derivative) (q:=lower g e u r)
      have h2 := natDegree_mul_le (p:=C (e:F)-C (r:F)) (q:=g.derivative)
      have h3 := natDegree_derivative_le g
      have h0 := natDegree_sub_le (C (e:F)) (C (r:F))
      simp only [natDegree_C,max_self] at h0
      omega

section Prime
variable {p : ℕ} [hp : Fact p.Prime]

theorem frobenius_mul (j r : ℕ) (v : (ZMod p)[X]) :
    derivative^[r] ((X:(ZMod p)[X])^(p*j)*v) =
      X^(p*j)*derivative^[r] v := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply',ih,derivative_mul,derivative_X_pow,
      Function.iterate_succ_apply']
    simp

end Prime
end QuarticWindow

namespace QuarticWindow
open Polynomial Finset
open scoped Polynomial

variable {F : Type*} [Field F] {A B : ℕ}

noncomputable def row (u : Fin A → Fin B → F) (j : Fin B) : F[X] :=
  ∑ i, monomial i.val (u i j)

theorem row_degree (u : Fin A → Fin B → F) (j : Fin B) : (row u j).natDegree ≤ A := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_monomial_le (u i j)).trans i.isLt.le

theorem pack_rows (p : ℕ) (u : Fin A → Fin B → F) :
    pack p u = ∑ j : Fin B, X^(p*j.val) * row u j := by
  rw [pack,sum_comm]
  apply sum_congr rfl
  intro j _
  rw [row,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial,pow_add]
  ring

theorem pack_degree (p : ℕ) (u : Fin A → Fin B → F) :
    (pack p u).natDegree ≤ A+B*p := by
  classical
  unfold pack
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_sum_le_of_forall_le
  intro j _
  refine (natDegree_monomial_le (u i j)).trans ?_
  simpa only [mul_comm B p] using Nat.add_le_add i.isLt.le (Nat.mul_le_mul_left p j.isLt.le)

noncomputable def reduced (g : F[X]) (e r : ℕ) (u : Fin A → Fin B → F) : F[X] :=
  ∑ j : Fin B, X^j.val * lower g e (row u j) r

theorem reduced_degree {g : F[X]} (D e r : ℕ) (hg : g.natDegree ≤ D) (u : Fin A → Fin B → F) :
    (reduced g e r u).natDegree ≤ A+B+D*r := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  have bound := lower_degree D A e r hg (row_degree u j)
  have prod := natDegree_mul_le (p:=(X:F[X])^j.val) (q:=lower g e (row u j) r)
  rw [natDegree_X_pow] at prod
  have := j.isLt
  omega

variable {p : ℕ} [hp : Fact p.Prime]

theorem reduced_eval (g : (ZMod p)[X]) (e r : ℕ) (u : Fin A → Fin B → ZMod p) (x : ZMod p) :
    g.eval x ^ r * (derivative^[r] (g^e * pack p u)).eval x =
      g.eval x ^ e * (reduced g e r u).eval x := by
  classical
  rw [pack_rows,mul_sum,iterate_derivative_sum,reduced,eval_finsetSum,eval_finsetSum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [show g^e*(X^(p*j.val)*row u j)=X^(p*j.val)*(g^e*row u j) by ring,
    frobenius_mul,eval_mul,eval_mul,eval_pow,eval_X,eval_pow,eval_X,pow_mul,ZMod.pow_card]
  have h := congrArg (fun q : (ZMod p)[X] => q.eval x) (lower_identity g (row u j) e r)
  simp only [eval_mul,eval_pow] at h
  linear_combination x^j.val * h

end QuarticWindow

namespace QuarticWindow
open Polynomial Finset
open scoped Polynomial
abbrev PairWeights (p A B : ℕ) := (Fin A → Fin B → ZMod p) × (Fin A → Fin B → ZMod p)
variable {p A B : ℕ} [hp : Fact p.Prime]

noncomputable def targetPoly (g : (ZMod p)[X]) (e r : ℕ) (u : PairWeights p A B) :=
  reduced g 0 r u.1 + reduced g e r u.2

private theorem target_deg (g : (ZMod p)[X]) (e r D : ℕ) (hg : g.natDegree ≤ D) (u : PairWeights p A B) :
    (targetPoly g e r u).natDegree ≤ A+B+D*r :=
  natDegree_add_le_of_degree_le (reduced_degree D 0 r hg u.1) (reduced_degree D e r hg u.2)

theorem abstract_collision {K C D : ℕ} (size : C*K < B*A+B*A) (bound : A+B+D*K < C)
    (g : (ZMod p)[X]) (hg : g.natDegree ≤ D) (e : ℕ) :
    ∃ u v : PairWeights p A B, u≠v ∧ ∀ r < K, targetPoly g e r u = targetPoly g e r v := by
  classical
  let f (u : PairWeights p A B) (r : Fin K) (n : Fin C) := (targetPoly g e r.val u).coeff n.val
  have count : Fintype.card (Fin K → Fin C → ZMod p) < Fintype.card (PairWeights p A B) := by
    simp only [PairWeights,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,ZMod.card,←pow_mul,←pow_add]
    exact Nat.pow_lt_pow_right hp.out.one_lt size
  obtain ⟨u,v,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f count
  refine ⟨u,v,ne,?_⟩
  intro r hr
  ext n
  by_cases hn : n < C
  · exact congrFun (congrFun eq ⟨r,hr⟩) ⟨n,hn⟩
  · have small : A+B+D*r < n+1 := by
      have := Nat.mul_le_mul_left D hr.le
      omega
    have low : A+B+D*r < n := by
      have := Nat.mul_le_mul_left D hr.le
      omega
    rw [coeff_eq_zero_of_natDegree_lt ((target_deg g e r D hg u).trans_lt low),
        coeff_eq_zero_of_natDegree_lt ((target_deg g e r D hg v).trans_lt low)]

theorem abstract_degree (g : (ZMod p)[X]) (e D : ℕ) (hg : g.natDegree ≤ D)
    (u : PairWeights p A B) : (aux p e g u).natDegree ≤ A+B*p+D*e := by
  apply natDegree_add_le_of_degree_le
  · exact (pack_degree p u.1).trans (Nat.le_add_right _ _)
  · apply (natDegree_mul_le (p:=g^e) (q:=pack p u.2)).trans
    have f : (g^e).natDegree ≤ D*e := by rw [natDegree_pow]; simpa [mul_comm] using Nat.mul_le_mul_right e hg
    have h := add_le_add f (pack_degree p u.2)
    rwa [add_comm (D*e)] at h

theorem abstract_eval (g : (ZMod p)[X]) (x : ZMod p) (e r : ℕ)
    (he : (g.eval x)^e=1) (u : PairWeights p A B) :
    (g.eval x)^r * (derivative^[r] (aux p e g u)).eval x = (targetPoly g e r u).eval x := by
  have a := reduced_eval g 0 r u.1 x
  simp only [pow_zero,one_mul] at a
  have b := reduced_eval g e r u.2 x
  rw [he,one_mul] at b
  have addD (v w : (ZMod p)[X]) (j : ℕ) :
      derivative^[j] (v+w) = derivative^[j] v + derivative^[j] w := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [Function.iterate_succ_apply',ih,derivative_add]
  rw [aux,addD,eval_add,mul_add,a,b,targetPoly,eval_add]

theorem abstract_aux {K C D e : ℕ} (size : C*K < B*A+B*A) (bound : A+B+D*K < C)
    (ap : A ≤ p) (ae : A ≤ e) (ep : e+A ≤ p) {g : (ZMod p)[X]} (ng : g≠0)
    (ord : g.natTrailingDegree=1) (hg : g.natDegree ≤ D) :
    ∃ P : (ZMod p)[X], P ≠ 0 ∧ P.natDegree ≤ A+B*p+D*e ∧
      ∀ x : ZMod p, g.eval x ≠ 0 → (g.eval x)^e=1 →
      ∀ r < K, (derivative^[r] P).eval x=0 := by
  obtain ⟨u,v,ne,eq⟩ := abstract_collision size bound g hg e
  have inj := aux_inj (B:=B) ap ae ep ng ord
  refine ⟨aux p e g u - aux p e g v,sub_ne_zero.mpr (fun h => ne (inj h)),?_,?_⟩
  · exact (natDegree_sub_le ..).trans (max_le (abstract_degree g e D hg u) (abstract_degree g e D hg v))
  · intro x nx sx r hr
    have a := abstract_eval g x e r sx u
    have b := abstract_eval g x e r sx v
    rw [eq r hr,← b] at a
    have z := mul_left_cancel₀ (pow_ne_zero r nx) a
    rw [iterate_derivative_sub,eval_sub,z,sub_self]

theorem auxiliary (large : 1000000000 ≤ p) {g : (ZMod p)[X]} (ng : g≠0)
    (ord : g.natTrailingDegree=1) (hg : g.natDegree ≤ 8) :
    ∃ P : (ZMod p)[X], P ≠ 0 ∧ P.natDegree ≤ 1000000+510*p+8*((p-1)/2) ∧
      ∀ x : ZMod p, g.eval x ≠ 0 → (g.eval x)^((p-1)/2)=1 →
      ∀ r < 1000, (derivative^[r] P).eval x=0 :=
  abstract_aux (C:=1010000) (by decide) (by decide) (by omega) (by omega) (by omega) ng ord hg

end QuarticWindow

namespace QuarticWindow
open Polynomial Finset
open scoped Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

theorem multiplicity_sum (P : (ZMod p)[X]) (S : Finset (ZMod p)) (k : ℕ)
    (bounds : ∀ x ∈ S, k ≤ P.rootMultiplicity x) : k*S.card ≤ P.natDegree := by
  classical
  have sub : k • S.val ≤ P.roots := by
    apply Multiset.le_iff_count.mpr
    intro x
    rw [Multiset.count_nsmul,Polynomial.count_roots]
    by_cases h : x ∈ S
    · simpa only [Multiset.count_eq_one_of_mem S.nodup h,mul_one] using bounds x h
    · simp [h]
  simpa only [Multiset.card_nsmul,Finset.card_def] using (Multiset.card_le_card sub).trans (card_roots' P)

theorem weighted_roots {P : (ZMod p)[X]} (nz : P≠0) (large : 1000 ≤ p)
    (S : Finset (ZMod p)) (h : ∀ x ∈ S, ∀ r < 1000, (derivative^[r] P).eval x=0) :
    1000*S.card ≤ P.natDegree := by
  apply multiplicity_sum
  intro x hx
  apply lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors' (n:=999) nz
  · intro j hj
    exact h x hx j (by omega)
  · intro j hj nj
    apply mem_nonZeroDivisors_of_ne_zero
    intro z
    have d := (ZMod.natCast_eq_zero_iff j p).mp z
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) d

end QuarticWindow

namespace QuarticWindow
open Polynomial Finset
open scoped Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

/-- A weak Stepanov bound with absolute constants, sufficient for a fixed positive-density interval. -/
theorem weak_bound (large : 1000000000 ≤ p) {g : (ZMod p)[X]} (ng : g≠0)
    (ord : g.natTrailingDegree=1) (hg : g.natDegree ≤ 8) :
    25 * (∑ x : ZMod p, quadraticChar (ZMod p) (g.eval x)) ≤ (p:ℤ) := by
  classical
  let S := univ.filter (fun x : ZMod p => quadraticChar (ZMod p) (g.eval x)=1)
  let Z := univ.filter (fun x : ZMod p => g.eval x=0)
  have charOdd : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have odd := hp.out.odd_of_ne_two (by omega)
  have half : p/2=(p-1)/2 := by obtain ⟨y,hy⟩ := odd; omega
  obtain ⟨P,non,deg,vanish⟩ := auxiliary large ng ord hg
  have rootS : 1000*S.card ≤ P.natDegree := by
    apply weighted_roots non (by omega)
    intro x h
    have one := (mem_filter.mp h).2
    have nx : g.eval x ≠ 0 := by
      intro hx
      simp only [hx,quadraticChar_zero] at one
      contradiction
    apply vanish x nx
    have sq := (quadraticChar_one_iff_isSquare nx).mp one
    simpa only [ZMod.card,half] using (FiniteField.isSquare_iff charOdd nx).mp sq
  have rootZ : Z.card ≤ g.natDegree := by
    have v := multiplicity_sum g Z 1 (fun x hx =>
      (rootMultiplicity_pos ng).mpr ((mem_filter.mp hx).2))
    simpa using v
  have count : (∑ x : ZMod p, quadraticChar (ZMod p) (g.eval x)) =
      2*S.card+Z.card-(p:ℤ) := by
    have v (x : ZMod p) : quadraticChar (ZMod p) (g.eval x) =
        2*(if quadraticChar (ZMod p) (g.eval x)=1 then (1:ℤ) else 0)+
        (if g.eval x=0 then (1:ℤ) else 0)-1 := by
      by_cases nx : g.eval x=0
      · simp [nx,quadraticChar_zero]
      rcases quadraticChar_dichotomy nx with pos|neg
      · simp [pos,nx]
      · simp [neg,nx]
    rw [sum_congr rfl (fun x _ => v x)]
    simp only [sum_sub_distrib,sum_add_distrib,←mul_sum,sum_boole,sum_const,card_univ,ZMod.card,
      nsmul_eq_mul,mul_one]
    rfl
  omega

end QuarticWindow

namespace QuarticWindow
open Finset
variable {p : ℕ} [Fact p.Prime]

def window (w : ZMod p → ℤ) (x : ZMod p) : ℤ := ∑ i ∈ range 64, w (x+6*(i:ZMod p))

theorem shifted_sum (f : ZMod p → ℤ) (a : ZMod p) :
    (∑ x : ZMod p, f (x+a)) = ∑ x : ZMod p, f x := Equiv.sum_comp (Equiv.addRight a) f

private theorem product_shift (w : ZMod p → ℤ) (i j : ℕ) :
    (∑ x : ZMod p, w (x+6*(i:ZMod p))*w (x+6*(j:ZMod p))) =
    ∑ y : ZMod p, w y * w (y+(6*j-6*i)) := by
  rw [←shifted_sum (fun y : ZMod p => w y * w (y+(6*j-6*i))) (6*i)]
  apply sum_congr rfl
  intro x _
  congr 2
  ring

theorem upper_moment (w : ZMod p → ℤ) (unit : ∀ x, w x ^ 2 ≤ 1)
    (corr : ∀ i ∈ range 64, ∀ j ∈ range 64, i≠j →
      25*(∑ y : ZMod p, w y * w (y+(6*j-6*i))) ≤ p) :
    25 * (∑ x : ZMod p, (window w x)^2) ≤ 64*25*(p:ℤ)+64*63*p := by
  classical
  let T (i j : ℕ) := ∑ x : ZMod p, w (x+6*(i:ZMod p))*w (x+6*(j:ZMod p))
  have exp : (∑ x : ZMod p, (window w x)^2) = ∑ i ∈ range 64, ∑ j ∈ range 64, T i j := by
    simp only [window,pow_two,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro x _
    exact mul_comm _ _
  have diag (i : ℕ) : T i i ≤ p := by
    unfold T
    calc _ ≤ ∑ _x : ZMod p, (1:ℤ) := sum_le_sum (fun x _ => by simpa [pow_two] using unit (x+6*(i:ZMod p)))
         _ = _ := by simp
  rw [exp,mul_sum]
  have b (i : ℕ) (hi : i ∈ range 64) :
      25*(∑ j ∈ range 64, T i j) ≤ 25*(p:ℤ)+63*p := by
    rw [mul_sum,←add_sum_erase (range 64) (fun j => 25*T i j) hi]
    have off : ∑ j ∈ (range 64).erase i, 25*T i j ≤ ∑ j ∈ (range 64).erase i, (p:ℤ) := by
      apply sum_le_sum
      intro j hj
      simpa only [T,product_shift] using corr i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm
    rw [sum_const,card_erase_of_mem hi,card_range] at off
    have d := diag i
    norm_num at off
    linarith
  have t := sum_le_sum b
  simp only [sum_const,card_range,nsmul_eq_mul] at t
  norm_num only [Nat.cast_ofNat] at t
  linarith only [t]

end QuarticWindow

namespace QuarticWindow
open Finset
variable {p : ℕ} [hp : Fact p.Prime]

theorem six_inj (large : 1000000000 ≤ p) (a : ZMod p) {i j : ℕ} (hi : i < p) (hj : j < p)
    (eq : a+6*(i:ZMod p)=a+6*(j:ZMod p)) : i=j := by
  have n6 : (6:ZMod p)≠0 := fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 6)
    (by omega : 6 < p) ((ZMod.natCast_eq_zero_iff 6 p).mp h)
  have he := mul_left_cancel₀ n6 (add_left_cancel eq)
  simpa only [ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hj] using congrArg ZMod.val he

private theorem bad_window (large : 1000000000 ≤ p) (w : ZMod p → ℤ) (x : ZMod p)
    (zero : w 0=0) (bad : ∀ i ∈ range 64, x+6*(i:ZMod p)≠0 → w (x+6*(i:ZMod p)) = -1) :
    63^2 ≤ (window w x)^2 := by
  by_cases hit : ∃ i ∈ range 64, x+6*(i:ZMod p)=0
  · obtain ⟨i,hi,z⟩ := hit
    have vals : ∀ j ∈ (range 64).erase i, w (x+6*(j:ZMod p)) = -1 := by
      intro j hj
      apply bad j (mem_of_mem_erase hj)
      intro h
      exact (ne_of_mem_erase hj) (six_inj large x
        (by have := mem_range.mp (mem_of_mem_erase hj); omega)
        (by have := mem_range.mp hi; omega) (h.trans z.symm))
    rw [window,←add_sum_erase (range 64) (fun j => w (x+6*(j:ZMod p))) hi,z,zero,
      sum_congr rfl vals,sum_const,card_erase_of_mem hi,card_range]
    decide
  · have vals : ∀ j ∈ range 64, w (x+6*(j:ZMod p)) = -1 := fun j hj =>
      bad j hj (fun h => hit ⟨j,hj,h⟩)
    rw [window,sum_congr rfl vals,sum_const,card_range]
    decide

theorem lower_moment (large : 1000000000 ≤ p) (w : ZMod p → ℤ) (zero : w 0=0)
    (a : ℕ)
    (bad : ∀ j : ℕ, j < p/13 → ∀ i : ℕ, i < 64 → (a:ZMod p)+6*j+6*i ≠ 0 → w ((a:ZMod p)+6*j+6*i) = -1) :
    (p/13:ℕ)*(63:ℤ)^2 ≤ ∑ x : ZMod p, (window w x)^2 := by
  classical
  let S := (range (p/13)).image (fun j : ℕ => (a:ZMod p)+6*j)
  have inj : Set.InjOn (fun j : ℕ => (a:ZMod p)+6*j) ↑(range (p/13)) := by
    intro i hi j hj eq
    exact six_inj large _ ((mem_range.mp hi).trans_le (Nat.div_le_self ..))
      ((mem_range.mp hj).trans_le (Nat.div_le_self ..)) eq
  have card : S.card=p/13 := (card_image_of_injOn inj).trans (card_range _)
  have b : ∀ x ∈ S, (63:ℤ)^2 ≤ (window w x)^2 := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact bad_window large w _ zero (fun i hi => bad j (mem_range.mp hj) i (mem_range.mp hi))
  have sub := sum_le_sum_of_subset_of_nonneg (s:=S) (t:=univ) (f:=fun x =>(window w x)^2)
    (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have low := sum_le_sum b
  rw [sum_const,card,nsmul_eq_mul] at low
  exact low.trans sub

end QuarticWindow

namespace QuarticWindow
open Polynomial Finset
open scoped Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

def form (m x : ZMod p) := 3*x*(4*m-x^3)
noncomputable def sign (m x : ZMod p) := quadraticChar (ZMod p) (form m x)

private theorem good_corr (large : 1000000000 ≤ p) {m h : ZMod p} (nm : m≠0)
    (fh : form m h ≠ 0) : 25*(∑ x : ZMod p, sign m x * sign m (x+h)) ≤ p := by
  let X' := (X : (ZMod p)[X])
  let rest := C 3*(C (4*m)-X'^3) * (C 3*(X'+C h)*(C (4*m)-(X'+C h)^3))
  let G := X'*rest
  have three : (3:ZMod p)≠0 := by
    intro z
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega : 3 < p) ((ZMod.natCast_eq_zero_iff 3 p).mp z)
  have four : (4:ZMod p)≠0 := by
    intro z
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 4) (by omega : 4 < p)
      ((ZMod.natCast_eq_zero_iff 4 p).mp z)
  have rv : rest.eval 0 ≠ 0 := by
    have := mul_ne_zero (mul_ne_zero three (mul_ne_zero four nm)) fh
    simpa [rest,X',form] using this
  have rn : rest≠0 := fun h => rv (by simp [h])
  have nz : G≠0 := mul_ne_zero X_ne_zero rn
  have ord : G.natTrailingDegree=1 := by
    rw [show G=X*rest by rfl,natTrailingDegree_mul X_ne_zero rn,natTrailingDegree_X,
        natTrailingDegree_eq_zero.mpr (Or.inr (by rwa [coeff_zero_eq_eval_zero])),add_zero]
  have deg : G.natDegree ≤ 8 := by
    dsimp [G,rest,X']
    compute_degree
  have b := weak_bound large nz ord deg
  convert b using 2
  apply sum_congr rfl
  intro x _
  rw [sign,sign,←map_mul]
  congr 1
  simp [G,rest,X',form]
  ring

theorem correlation (large : 1000000000 ≤ p) {m h : ZMod p} (nm : m≠0) (nh : h≠0) :
    25*(∑ x : ZMod p, sign m x * sign m (x+h)) ≤ p := by
  by_cases fh : form m h ≠ 0
  · exact good_corr large nm fh
  have three : (3:ZMod p)≠0 := fun z => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3)
    (by omega : 3 < p) ((ZMod.natCast_eq_zero_iff 3 p).mp z)
  have eight : (8:ZMod p)≠0 := fun z => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 8)
    (by omega : 8 < p) ((ZMod.natCast_eq_zero_iff 8 p).mp z)
  have a : 4*m-h^3=0 := (mul_eq_zero.mp (not_ne_iff.mp fh)).resolve_left (mul_ne_zero three nh)
  have gn : form m (-h) ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero three (neg_ne_zero.mpr nh))
    intro z
    apply mul_ne_zero eight nm
    linear_combination a + z
  have b := good_corr large nm gn
  rw [←shifted_sum (fun y : ZMod p => sign m y*sign m (y+ -h)) h] at b
  simpa only [add_neg_cancel_right,mul_comm (sign m (_+h))] using b

end QuarticWindow

namespace QuarticWindow
open Finset
theorem interval {p : ℕ} (large : 1000000000 ≤ p) (prime : p.Prime) (M L : ℕ) (nd : ¬ p ∣ M) :
    ∃ s : ℕ, L ≤ s ∧ s < L+p/2 ∧ s%6=M%6 ∧ ¬ p ∣ s ∧
      ∃ x : ZMod p, x^2 = 3*(s:ZMod p)*(4*(M:ZMod p)-(s:ZMod p)^3) := by
  letI : Fact p.Prime := ⟨prime⟩
  let a := L + (M%6+6-L%6)%6
  have aL : L ≤ a := by dsimp [a]; omega
  have aUp : a < L+6 := by dsimp [a]; omega
  have classa : a%6=M%6 := by dsimp [a]; omega
  let m := (M:ZMod p)
  have mn : m≠0 := fun h => nd ((ZMod.natCast_eq_zero_iff M p).mp h)
  let w := sign m
  have zero : w 0=0 := by simp [w,sign,form,quadraticChar_zero]
  have sqone (x : ZMod p) : w x ^ 2 ≤ 1 := by
    by_cases z : form m x=0
    · simp [w,sign,z,quadraticChar_zero]
    · exact (quadraticChar_sq_one z).le
  have up := upper_moment w sqone (by
    intro i hi j hj ne
    apply correlation large mn
    intro eq
    have e := sub_eq_zero.mp eq
    exact ne (six_inj large 0 (by have := mem_range.mp hi;omega)
      (by have := mem_range.mp hj;omega) (by simpa using e.symm)))
  by_contra fail
  have low := lower_moment large w zero a (by
    intro j hj i hi nz
    let s := a+6*j+6*i
    have cast : (s:ZMod p) = (a:ZMod p)+6*j+6*i := by simp [s]
    have no : ¬ IsSquare (form m (s:ZMod p)) := by
      intro yes
      obtain ⟨x,hx⟩ := yes
      apply fail
      refine ⟨s,by dsimp [s];omega,by dsimp [s];omega,by dsimp [s];omega,?_,x,?_⟩
      · intro ds
        exact nz (cast ▸ (ZMod.natCast_eq_zero_iff s p).mpr ds)
      · simpa only [form,m,pow_two] using hx.symm
    rw [← cast]
    exact quadraticChar_neg_one_iff_not_isSquare.mpr no)
  norm_num only [Nat.cast_ofNat,Nat.reducePow,Int.reducePow,Int.reduceMul] at up low
  omega

end QuarticWindow

theorem OMA.solution : OMA.R_oeis_a069137_R1_H1_R1.H2 := by
  refine ⟨1000000000, ?_⟩
  intro p large prime _ M L nd
  exact QuarticWindow.interval large prime M L nd
