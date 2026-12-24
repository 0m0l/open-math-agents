import OMAReductions.R_OeisA224_conjecture_R1_H2_R1_H2_R1
import Mathlib

/-!
A multiplicity-sensitive bound for the quotient in Thomas Ordowski's
conjecture on distinct squares modulo an integer (OEIS A000224).
Credit: @ECqwq with Codex. The imported reduction, CRT and local
square counts are by @HudZah and the authors credited in its dependencies.
The simple-prime divisor argument follows @Hennyrick's #5709. The
fixed-support height work in #260911 uses the same small-square injection.

Let r be the number of prime divisors, s the number occurring once, and t the
number occurring repeatedly. For a counterexample, B=4^r is a strict dividing
line. When k<B the least simple prime p satisfies (p-1)(B-k)<2sk. When k>B
the least repeated prime satisfies (p-1)(k-B)<2tB. The latter is ordinary
with exactly one candidate exponent per parity, or p^2 divides k-4 and the
three valuation alternatives apply. The three residual exclusions are open.

Source: https://oeis.org/A000224
Source: https://github.com/lefttosolve2/open-math-agents/pull/1064
Source: https://github.com/lefttosolve2/open-math-agents/pull/5709
Source: https://github.com/lefttosolve2/open-math-agents/pull/260911
-/

namespace OrdowskiCofactorRoot
theorem reconstruct {m p x A d C c k : ℕ} (xp : 0<x) (cp : 0<C)
    (bd : 1≤A*d) (big : C≤A*c) (localCount : C*d=p*x+c)
    (E : (m*x)^2=k*(A*d)*(A*d-1)+1) :
    let D := (C*m)^2-k*(A*p)^2
    let L := k*A*p*(2*A*c-C)
    let F := k*A*c*(A*c-C)+C^2
    0<D ∧ D*x^2=L*x+F ∧
    (L^2+4*D*F).sqrt^2=L^2+4*D*F ∧ L+(L^2+4*D*F).sqrt=2*D*x ∧
    x=(L+(L^2+4*D*F).sqrt)/(2*D) := by
  let D := (C*m)^2-k*(A*p)^2
  let L := k*A*p*(2*A*c-C)
  let F := k*A*c*(A*c-C)+C^2
  change 0<D ∧ D*x^2=L*x+F ∧ _ ∧ _
  have ef : (m*x)^2+k*(A*d)=k*(A*d)^2+1 := by
    nlinarith only [E,congrArg (fun z : ℕ => k*(A*d)*z) (Nat.sub_add_cancel bd)]
  have clear : (C*m)^2*x^2+k*A*C*(p*x+c)=k*A^2*(p*x+c)^2+C^2 := by
    rw [←localCount]
    linear_combination C^2*ef
  have hc : C≤2*A*c := by nlinarith only [big,Nat.zero_le (A*c)]
  have pre : (C*m)^2*x^2=k*(A*p)^2*x^2+L*x+F := by
    dsimp [L,F]
    zify [big,hc] at clear ⊢
    linarith only [clear]
  have fp : 0<F := by dsimp [F]; positivity
  have gap : k*(A*p)^2<(C*m)^2 := by
    by_contra! h
    have bad := Nat.mul_le_mul_right (x^2) h
    omega
  have dq : D*x^2=L*x+F := by
    have dg : D+k*(A*p)^2=(C*m)^2 := Nat.sub_add_cancel gap.le
    nlinarith only [pre,congrArg (fun z : ℕ => z*x^2) dg]
  have dp : 0<D := Nat.sub_pos_of_lt gap
  have gx : L≤D*x := by
    by_contra! small
    have more := Nat.mul_lt_mul_of_pos_right small xp
    nlinarith only [more,dq,fp]
  have pos : L≤2*D*x := by nlinarith only [gx,Nat.zero_le (D*x)]
  have delta : (2*D*x-L)^2=L^2+4*D*F := by
    zify [pos] at dq ⊢
    linear_combination 4*(D:ℤ)*dq
  have root : (L^2+4*D*F).sqrt=2*D*x-L := by rw [←delta,pow_two,Nat.sqrt_eq]
  refine ⟨dp,dq,by rw [root,delta],by rw [root,Nat.add_sub_of_le pos],?_⟩
  change x=(L+(L^2+4*D*F).sqrt)/(2*D)
  rw [root,Nat.add_sub_of_le pos,Nat.mul_div_cancel_left _ (by positivity)]

theorem quotient_floor {p e m A d c k : ℕ} (p3 : 3≤p) (he : 2≤e)
    (b4 : 4≤A*d) (cm : c≤2*p+1) (kp : 0<k)
    (hf : 2*(p+1)*d=p*p^e+c) (E : (m*p^e)^2=k*(A*d)*(A*d-1)+1) :
    4*m^2<k*A^2 := by
  have big := Nat.pow_le_pow_right (show 0<p by omega) he
  have clt : c<p^e := by nlinarith only [big,cm,Nat.mul_le_mul_right p p3,p3]
  have small : 2*d<p^e := by
    by_contra! h
    have := Nat.mul_le_mul_left (p+1) h
    nlinarith only [this,clt,hf]
  have E' : (m*p^e)^2<k*(A*d)^2 := by
    have eq := congrArg (fun z : ℕ => k*(A*d)*z) (Nat.sub_add_cancel (show 1≤A*d by omega))
    nlinarith only [E,eq,Nat.mul_le_mul_left (A*d) kp,b4]
  apply Nat.lt_of_mul_lt_mul_right (a:=d^2)
  nlinarith only [E',Nat.mul_le_mul_left (m^2) (Nat.pow_le_pow_left small.le 2)]


end OrdowskiCofactorRoot

/- Recover the exponent from valuations of the quadratic coefficients. -/
namespace OrdowskiCofactorRoot

private theorem val_difference {a b c p : ℕ} (pr : p.Prime)
    (ap : 0<a) (bp : 0<b) (cp : 0<c) (eq : a=b+c) :
    let v := a.factorization p
    let w := b.factorization p
    min v w ≤ c.factorization p ∧ (v≠w → c.factorization p=min v w) := by
  let v := a.factorization p
  let w := b.factorization p
  have ad (t : ℕ) : p^t∣a ↔ t≤v := pr.pow_dvd_iff_le_factorization ap.ne'
  have bd (t : ℕ) : p^t∣b ↔ t≤w := pr.pow_dvd_iff_le_factorization bp.ne'
  have cd (t : ℕ) : p^t∣c ↔ t≤c.factorization p := pr.pow_dvd_iff_le_factorization cp.ne'
  have base := (ad _).mpr (min_le_left v w)
  rw [eq] at base
  have lo := (cd _).mp ((Nat.dvd_add_right ((bd _).mpr (min_le_right v w))).mp base)
  refine ⟨lo,fun ne => le_antisymm ?_ lo⟩
  by_contra! lt
  change min v w<c.factorization p at lt
  have vc := (cd (min v w+1)).mpr (by omega)
  rcases lt_or_gt_of_ne ne with small|small
  · have d := dvd_add ((bd _).mpr (show min v w+1≤w by omega)) vc
    rw [←eq] at d
    have := (ad _).mp d
    omega
  · have d := (ad _).mpr (show min v w+1≤v by omega)
    rw [eq] at d
    have := (bd _).mp ((Nat.dvd_add_left vc).mp d)
    omega

/-- The two slopes give at most two exponents. If f ≤ 2v there is at most one. -/
theorem valuation_branches {p D L F e : ℕ} (pr : p.Prime)
    (dp : 0<D) (lp : 0<L) (fp : 0<F) (unit : ¬p∣D)
    (eq : D*(p^e)^2=L*p^e+F) :
    let v := L.factorization p
    let f := F.factorization p
    (e<v → f=2*e) ∧ (v<e → f=v+e) ∧ (e=v → 2*e≤f) ∧
    (f≤2*v → e=f/2) ∧ (2*v<f → e=v ∨ e=f-v) := by
  have xp := pow_pos pr.pos e
  have h := val_difference pr (Nat.mul_pos dp (pow_pos xp 2)) (Nat.mul_pos lp xp) fp eq
  have q1 : (D*(p^e)^2).factorization p=2*e := by
    rw [Nat.factorization_mul dp.ne' (pow_ne_zero _ xp.ne'),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd unit,zero_add,←pow_mul,Nat.factorization_pow_self pr]
    omega
  have q2 : (L*p^e).factorization p=L.factorization p+e := by
    rw [Nat.factorization_mul lp.ne' xp.ne',Finsupp.add_apply,Nat.factorization_pow_self pr]
  dsimp only at h ⊢
  rw [q1,q2] at h
  obtain ⟨lo,ex⟩ := h
  by_cases small : e<L.factorization p
  · have exactVal := ex (by omega)
    omega
  · by_cases big : L.factorization p<e
    · have exactVal := ex (by omega)
      omega
    · omega

theorem leading_unit {p k A m : ℕ} (pr : p.Prime) (po : Odd p) (cop : m.Coprime p)
    (gt : k*(A*p)^2<(2*(p+1)*m)^2) : ¬p∣(2*(p+1)*m)^2-k*(A*p)^2 := by
  intro divides
  have d2 : p∣k*(A*p)^2 := dvd_mul_of_dvd_right
    ((dvd_mul_left p A).trans (dvd_pow_self _ (by decide : 2≠0))) _
  have full := dvd_add divides d2
  rw [Nat.sub_add_cancel gt.le] at full
  have d := pr.dvd_of_dvd_pow full
  rcases pr.dvd_mul.mp d with h|mdiv
  · rcases pr.dvd_mul.mp h with two|succ
    · have eq := (Nat.dvd_prime_two_le Nat.prime_two pr.two_le).mp two
      subst p; norm_num at po
    · exact pr.not_dvd_one (by simpa using Nat.dvd_sub succ (dvd_refl p))
  · exact pr.coprime_iff_not_dvd.mp cop.symm mdiv

theorem unit_quotient {m p e k b : ℕ} (pr : p.Prime) (ep : 0<e)
    (E : (m*p^e)^2=k*b*(b-1)+1) : ¬p∣k*b := by
  intro dv
  have n := (dvd_mul_of_dvd_right (dvd_pow_self p ep.ne') m).trans (dvd_pow_self _ (by decide : 2≠0))
  rw [E] at n
  exact pr.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left dv _)).mp n)

end OrdowskiCofactorRoot

/- Exponent recovery from the valuations of the Pell parameter and the constant coefficient. -/
namespace OrdowskiCofactorRoot

private theorem min_eq_from_tests {a b cut : ℕ}
    (tests : ∀ j ≤ cut, j ≤ a ↔ j ≤ b) : min a cut = min b cut := by
  have l := tests (min a cut) (min_le_right ..)
  have r := tests (min b cut) (min_le_right ..)
  omega

private theorem pell_precision {p e m b k : ℕ} (pr : p.Prime)
    (unit : p.Coprime k) (bp : 1 ≤ b) (kp : 4 < k)
    (E : (m*p^e)^2=k*b*(b-1)+1) :
    min ((k-4).factorization p) (2*e) = min (2*((2*b-1).factorization p)) (2*e) := by
  have eq : 4*(m*p^e)^2+(k-4)=k*(2*b-1)^2 := by
    zify [bp,show 4≤k by omega,show 1≤2*b by omega] at E ⊢
    linear_combination 4*E
  have zp : 0 < 2*b-1 := by omega
  have sp : 0 < (2*b-1)^2 := pow_pos zp _
  have factor : ((2*b-1)^2).factorization p=2*((2*b-1).factorization p) := by
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  apply min_eq_from_tests
  intro j bound
  have dj : p^j ∣ 4*(m*p^e)^2 := by
    apply dvd_mul_of_dvd_right _ _
    rw [mul_pow,←pow_mul]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
  have iff : p^j ∣ k-4 ↔ p^j ∣ (2*b-1)^2 := by
    conv_rhs => rw [←(unit.pow_left j).dvd_mul_left,←eq,Nat.dvd_add_right dj]
  rw [pr.pow_dvd_iff_le_factorization (by omega : k-4≠0),
      pr.pow_dvd_iff_le_factorization sp.ne',factor] at iff
  exact iff

private theorem coefficient_precision {p e A d C c : ℕ} (pr : p.Prime)
    (unit : p.Coprime C) (bp : 1≤A*d) (cp : 0<C) (big : C≤A*c)
    (count : C*d=p*p^e+c) :
    min ((2*A*c-C).factorization p) (e+1) =
    min ((2*(A*d)-1).factorization p) (e+1) := by
  have hc : C≤2*A*c := by nlinarith only [big,Nat.zero_le (A*c)]
  have tp : 0 < 2*A*c-C := by nlinarith only [big,cp,Nat.sub_add_cancel hc]
  have zp : 0 < 2*(A*d)-1 := by omega
  have eq : C*(2*(A*d)-1)=(2*A*c-C)+2*A*p*p^e := by
    zify [hc,show 1≤2*(A*d) by omega] at count ⊢
    linear_combination 2*(A:ℤ)*count
  apply min_eq_from_tests
  intro j bound
  have dj : p^j ∣ 2*A*p*p^e := by
    rw [show 2*A*p*p^e=2*A*p^(e+1) by rw [pow_succ]; ring]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ bound) _
  have iff : p^j ∣ 2*A*c-C ↔ p^j ∣ 2*(A*d)-1 := by
    conv_rhs => rw [←(unit.pow_left j).dvd_mul_left,eq,Nat.dvd_add_left dj]
  rwa [pr.pow_dvd_iff_le_factorization tp.ne',pr.pow_dvd_iff_le_factorization zp.ne'] at iff

/-- Write g=v_p(k-4) and f=v_p(F). Away from the equality g=2(e-1),
the exponent is recovered directly. In the equality case f may jump. -/
theorem pell_exponent {p e m A d C c k D : ℕ} (pr : p.Prime)
    (he : 2 ≤ e) (ap : 0 < A) (bp : 1≤A*d) (cp : 0<C) (big : C≤A*c) (kp : 4<k)
    (uc : p.Coprime C) (ud : ¬p∣D) (dp : 0<D)
    (count : C*d=p*p^e+c) (E : (m*p^e)^2=k*(A*d)*(A*d-1)+1)
    (Q : D*(p^e)^2=(k*A*p*(2*A*c-C))*p^e+(k*A*c*(A*c-C)+C^2)) :
    let g := (k-4).factorization p
    let f := (k*A*c*(A*c-C)+C^2).factorization p
    (g<2*(e-1) → g%2=0 ∧ f=e+1+g/2) ∧
    (g=2*(e-1) → 2*e≤f) ∧
    (2*(e-1)<g → 2*e≤g ∧ f=2*e) := by
  let T := 2*A*c-C
  let F := k*A*c*(A*c-C)+C^2
  have x := unit_quotient pr (by omega) E
  have u : ¬p∣k*A := fun h => x (by rw [←mul_assoc]; exact dvd_mul_of_dvd_left h d)
  have uk : ¬p∣k := fun h => u (dvd_mul_of_dvd_left h A)
  have a := pell_precision pr (pr.coprime_iff_not_dvd.mpr uk) bp kp E
  have b := coefficient_precision pr uc bp cp big count
  have hc : C≤2*A*c := by nlinarith only [big,Nat.zero_le (A*c)]
  have tp : 0<T := by dsimp [T]; nlinarith only [big,cp,Nat.sub_add_cancel hc]
  have ka : 0<k*A := Nat.mul_pos (by omega) ap
  have lp : 0<k*A*p*T := Nat.mul_pos (Nat.mul_pos ka pr.pos) tp
  have fp : 0<F := by dsimp [F]; positivity
  have vl : (k*A*p*T).factorization p=1+T.factorization p := by
    rw [Nat.factorization_mul (Nat.mul_pos ka pr.pos).ne' tp.ne',Finsupp.add_apply,
      Nat.factorization_mul ka.ne' pr.ne_zero,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd u,pr.factorization_self,zero_add]
  have slope := valuation_branches pr dp lp fp ud Q
  dsimp only at slope ⊢
  rw [vl] at slope
  change min (T.factorization p) (e+1)=_ at b
  change (_ → _ ∧ F.factorization p=_) ∧ (_ → _≤F.factorization p) ∧ (_ → _ ∧ F.factorization p=_) 
  obtain ⟨left,right,tie,_,_⟩ := slope
  constructor
  · intro low
    have eq : (k-4).factorization p=2*T.factorization p := by omega
    have val := right (by omega)
    omega
  constructor
  · intro same
    apply tie
    omega
  · intro high
    have val := left (by omega)
    omega

end OrdowskiCofactorRoot

/- The Pell valuation criterion for an actual solution of the square-count congruence. -/
namespace OrdowskiCofactorRoot
open OeisA224

theorem solution_exponent {m p e k : ℕ} (hm : 1 < m) (pr : p.Prime) (cop : m.Coprime p)
    (he : 2 ≤ e) (odd : Odd (m*p^e))
    (E : (m*p^e)^2 = k*a (m*p^e)*(a (m*p^e)-1)+1) :
    let A := a m
    let C := 2*(p+1)
    let c := if Even e then p+2 else 2*p+1
    let F := k*A*c*(A*c-C)+C^2
    let g := (k-4).factorization p
    let f := F.factorization p
    4 < k ∧
    (g<2*(e-1) → g%2=0 ∧ e=f-1-g/2) ∧
    (g=2*(e-1) → 2*e≤f) ∧
    (2*(e-1)<g → 2*e≤g ∧ f=2*e) ∧
    (¬p∣k-4 → e=f-1) ∧ (p∣k-4 → p^2≤k-4) ∧
    (g%2=1 → f=2*e ∧ 2*e<g) := by
  let A := a m
  let d := a (p^e)
  let C := 2*(p+1)
  let c := if Even e then p+2 else 2*p+1
  let D := (C*m)^2-k*(A*p)^2
  let F := k*A*c*(A*c-C)+C^2
  let g := (k-4).factorization p
  let f := F.factorization p
  have ap : 2≤A := OMA.R_OeisA224_conjecture_R1.two_le_a m hm
  have ep : 0<e := by omega
  have pwe : 2≤p^e := pr.two_le.trans (Nat.le_pow ep)
  have dp : 2≤d := OMA.R_OeisA224_conjecture_R1.two_le_a _ pwe
  have po := Odd.of_dvd_nat odd (dvd_mul_of_dvd_right (dvd_pow_self p ep.ne') m)
  have p3 : 3≤p := by have := pr.two_le; obtain ⟨j,h⟩ := po; omega
  have b4 : 4≤A*d := by have := Nat.mul_le_mul ap dp; omega
  have M : a (m*p^e)=A*d := OMA.R_OeisA224_conjecture_R1_H2_R1.count_coprime
    (by omega) (pow_pos pr.pos _) (cop.pow_right _)
  rw [M] at E
  have n2 : 2 ≤ m*p^e := by have := Nat.mul_le_mul hm pwe; omega
  have kp : 0<k := by
    by_contra! bad
    rw [show k=0 by omega,zero_mul,zero_mul] at E
    nlinarith only [E,Nat.pow_le_pow_left n2 2]
  have hf : C*d=p*p^e+c := OMA.RoughSquares.cleared p e pr po
  have big : C≤A*c := by
    have low : p+1≤c := by dsimp [c]; split <;> omega
    exact Nat.mul_le_mul ap low
  have cm : c≤2*p+1 := by dsimp [c]; split <;> omega
  obtain ⟨gap,quad,_,_,_⟩ := reconstruct (pow_pos pr.pos e)
    (show 0<C by dsimp [C]; omega) (show 1≤A*d by omega) big hf E
  have lower := quotient_floor p3 he b4 cm kp hf E
  have ale : A ≤ m := by
    dsimp [A,a]
    rw [if_neg (by omega)]
    exact Finset.card_image_le.trans (Finset.card_range _).le
  have kbig : 4<k := by
    by_contra! hk
    nlinarith only [lower,Nat.mul_le_mul hk (Nat.pow_le_pow_left ale 2)]
  have uc : p.Coprime C := by
    apply pr.coprime_iff_not_dvd.mpr
    intro h
    rcases pr.dvd_mul.mp h with two|succ
    · have := (Nat.dvd_prime_two_le Nat.prime_two pr.two_le).mp two; omega
    · exact pr.not_dvd_one (by simpa using Nat.dvd_sub succ (dvd_refl p))
  have ud := leading_unit pr po cop (Nat.sub_pos_iff_lt.mp gap)
  have branches := pell_exponent pr he (by omega : 0<A) (by omega : 1≤A*d)
    (by dsimp [C]; omega : 0<C) big kbig uc ud gap hf E quad
  change (g<_ → _ ∧ f=_) ∧ (g=_ → _≤f) ∧ (_<g → _≤g ∧ f=_) at branches
  obtain ⟨lo,tie,hi⟩ := branches
  change 4<k ∧ (g<2*(e-1) → g%2=0 ∧ e=f-1-g/2) ∧
    (g=2*(e-1) → 2*e≤f) ∧ (2*(e-1)<g → 2*e≤g ∧ f=2*e) ∧
    (¬p∣k-4 → e=f-1) ∧ (p∣k-4 → p^2≤k-4) ∧ (g%2=1 → f=2*e ∧ 2*e<g)
  refine ⟨kbig,fun h => ⟨(lo h).1,by have := (lo h).2; omega⟩,tie,hi,?_,?_,?_⟩
  · intro unit
    have gz : g=0 := Nat.factorization_eq_zero_of_not_dvd unit
    have val := lo (by omega)
    change e=f-1
    omega
  · intro dv
    have pos : 1 ≤ g := (pr.pow_dvd_iff_le_factorization (by omega : k-4≠0)).mp
      (show p^1∣k-4 by simpa using dv)
    have more : 2≤g := by
      by_contra! small
      have eq := (lo (by omega)).1
      omega
    exact Nat.le_of_dvd (by omega) ((pr.pow_dvd_iff_le_factorization (by omega : k-4≠0)).mpr more)
  · intro oddg
    change g%2=1 at oddg
    have bigg : 2*(e-1)<g := by
      by_contra! bad
      have : g<2*(e-1) := by omega
      have := (lo this).1
      omega
    have val := hi bigg
    exact ⟨val.2,by omega⟩

end OrdowskiCofactorRoot

/- Telescoping products for separated odd primes and the global square-count margin. -/
namespace OrdowskiSupport
open Finset OeisA224

private theorem packing_list (l : List ℕ) (J : ℕ) (ord : l.Pairwise (·<·))
    (valid : ∀ p∈l, Odd p ∧ J+1≤p) :
    J*(l.map (·+1)).prod^2 ≤ (J+2*l.length)*l.prod^2 := by
  induction l generalizing J with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    obtain ⟨po,low⟩ := valid p (by simp)
    have sub := ih (J+2) tail (by
      intro q hq
      obtain ⟨qo,_⟩ := valid q (List.mem_cons_of_mem _ hq)
      have lt := first q hq
      exact ⟨qo,by obtain ⟨i,hi⟩ := po; obtain ⟨j,hj⟩ := qo; omega⟩)
    have loc : J*(p+1)^2 ≤ (J+2)*p^2 := by
      nlinarith only [Nat.mul_le_mul_right (2*p+1) low]
    have t := Nat.mul_le_mul loc sub
    apply Nat.le_of_mul_le_mul_right (c:=J+2) _ (by omega)
    simp only [List.map_cons,List.prod_cons,List.length_cons]
    nlinarith only [t]

theorem packing (s : Finset ℕ) (J : ℕ) (valid : ∀ p∈s, Odd p ∧ J+1≤p) :
    J*(∏ p∈s,(p+1))^2 ≤ (J+2*s.card)*(∏ p∈s,p)^2 := by
  let l := s.sort (·≤·)
  have yes := packing_list l J s.sortedLT_sort.pairwise (fun p h => valid p ((Finset.mem_sort _).mp h))
  have eq (f : ℕ → ℕ) : (l.map f).prod=∏ p∈s,f p :=
    ((s.sort_perm_toList (·≤·)).map f).prod_eq.trans (Finset.prod_map_toList s f)
  have pe : l.prod=∏ p∈s,p := by simpa using eq id
  rwa [eq,pe,show l.length=s.card from Finset.length_sort _] at yes

private theorem prod_pos (l : List ℕ) (h : ∀ d∈l, 2≤d) : 0<l.prod := by
  induction l with
  | nil => decide
  | cons d ds ih =>
    exact Nat.mul_pos (by have := h d (by simp); omega)
      (ih (fun _ mem => h _ (List.mem_cons_of_mem _ mem)))

private theorem prod_scaled (l : List ℕ) :
    (l.map (fun d => 2*d-1)).prod ≤ 2^l.length*l.prod := by
  induction l with
  | nil => simp
  | cons d ds ih =>
    simpa [pow_succ',mul_assoc,mul_comm,mul_left_comm] using
      Nat.mul_le_mul (Nat.sub_le (2*d) 1) ih

theorem product_margin (l : List ℕ) (h : ∀ d∈l, 2≤d) (len : 2≤l.length) :
    (l.map (fun d => 2*d-1)).prod ≤ 2^l.length*(l.prod-1) := by
  match l with
  | [] => simp at len
  | [a] => simp at len
  | a::b::ds =>
    have ap := h a (by simp)
    have bp := h b (by simp)
    have pp := prod_pos ds (fun d hh => h d (by simp [hh]))
    let ts := b::ds
    have tp : 2≤ts.prod := (Nat.mul_le_mul bp pp : 2*1≤b*ds.prod)
    have rest := prod_scaled ts
    have bound := Nat.mul_le_mul_left (2*a-1) rest
    change (2*a-1)*(ts.map (fun d => 2*d-1)).prod ≤ 2^(ts.length+1)*(a*ts.prod-1)
    rw [pow_succ']
    have mulpos : 1≤a*ts.prod := by have := Nat.mul_le_mul ap tp; omega
    have one : 1≤2*a := by omega
    have step : (2*a-1)*ts.prod ≤ 2*(a*ts.prod-1) := by
      zify [one,mulpos]
      nlinarith only [tp]
    exact bound.trans (by simpa [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul_left (2^ts.length) step)

theorem transfer {J K P H x y : ℕ} (pp : 0<P) (pr : x*P≤y*H)
    (pack : J*H^2≤K*P^2) : J*x^2≤K*y^2 := by
  apply Nat.le_of_mul_le_mul_right (c:=P^2) _ (pow_pos pp _)
  calc
    _ = J*(x*P)^2 := by ring
    _ ≤ J*(y*H)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left pr _)
    _ = y^2*(J*H^2) := by ring
    _ ≤ y^2*(K*P^2) := Nat.mul_le_mul_left _ pack
    _ = _ := by ring

end OrdowskiSupport

/- Quotient bands separating multiplicity-one and repeated prime divisors. -/
namespace OrdowskiSupport
open Finset OeisA224

private theorem factors_count (n : ℕ) (nz : n ≠ 0) :
    a n = ∏ p∈n.primeFactors,a (p^(n.factorization p)) := by
  apply Nat.multiplicative_factorization a _ a_1 nz
  intro x y hc
  by_cases hx : x=0
  · subst x; have hy : y=1 := by simpa using hc
    simp [hy,a_1]
  by_cases hy : y=0
  · subst y; have hx : x=1 := by simpa using hc
    simp [hx,a_1]
  exact OMA.R_OeisA224_conjecture_R1_H2_R1.count_coprime (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy) hc

private theorem atom {p e : ℕ} (pr : p.Prime) (odd : Odd p) (ep : 0<e) :
    2*a (p^e)*(if e=1 then p else 1) ≤ p^e*(if e=1 then p+1 else 1) ∧
    p^e*(if e≠1 then p else 1) ≤ (2*a (p^e)-1)*(if e≠1 then p+1 else 1) := by
  have p3 : 3≤p := by have := pr.two_le; obtain ⟨i,h⟩ := odd; omega
  by_cases simple : e=1
  · subst e
    have val := OMA.R_OeisA224_conjecture_R1.card_squares_prime p pr (by omega)
    have parity := Nat.odd_iff.mp odd
    have eq : 2*a p=p+1 := by omega
    simp [eq,mul_comm]
  · simp only [ne_eq,simple,not_false_eq_true,if_true,if_false,mul_one]
    have he : 2≤e := by omega
    have count := OMA.RoughSquares.cleared p e pr odd
    have low : p+1≤(if Even e then p+2 else 2*p+1) := by split <;> omega
    have large := Nat.pow_le_pow_right pr.pos he
    have cap : (if Even e then p+2 else 2*p+1) < p^e := by
      split <;> nlinarith only [large,Nat.mul_le_mul_right p p3,p3]
    have pos := OMA.R_OeisA224_conjecture_R1.two_le_a _ (pr.two_le.trans (Nat.le_pow ep))
    constructor
    · by_contra! h
      have h2 := Nat.mul_le_mul_left (p+1) h.le
      nlinarith only [h2,count,cap]
    · zify [show 1≤2*a (p^e) by omega]
      nlinarith only [count,low]

theorem quotient_bands {n k U V : ℕ} (odd : Odd n) (rank : 2≤n.primeFactors.card)
    (u : 0<U) (v : 0<V)
    (small : ∀ p∈n.primeFactors,n.factorization p=1 → U+1≤p)
    (repeated : ∀ p∈n.primeFactors,n.factorization p≠1 → V+1≤p)
    (E : n^2=a n*(a n-1)*k+1) :
    let r := n.primeFactors.card
    let s := (n.primeFactors.filter (fun p => n.factorization p=1)).card
    let t := (n.primeFactors.filter (fun p => n.factorization p≠1)).card
    U*4^r < (U+2*s)*k ∧ V*k < (V+2*t)*4^r := by
  let S := n.primeFactors
  let X (p : ℕ) := p^(n.factorization p)
  let Y (p : ℕ) := a (X p)
  let I := S.filter (fun p => n.factorization p=1)
  let R := S.filter (fun p => n.factorization p≠1)
  have hn : 1<n := by by_contra! low; interval_cases n <;> simp at rank
  have pp (p : ℕ) (h : p∈S) := Nat.prime_of_mem_primeFactors h
  have po (p : ℕ) (h : p∈S) := Odd.of_dvd_nat odd (Nat.dvd_of_mem_primeFactors h)
  have ep (p : ℕ) (h : p∈S) := (pp p h).factorization_pos_of_dvd hn.ne_zero (Nat.dvd_of_mem_primeFactors h)
  have yp (p : ℕ) (h : p∈S) : 2≤Y p := OMA.R_OeisA224_conjecture_R1.two_le_a _
    ((pp p h).two_le.trans (Nat.le_pow (ep p h)))
  have px : (∏ p∈S,X p)=n := (Nat.prod_primeFactors_pow_factorization hn.ne_zero).symm
  have py : (∏ p∈S,Y p)=a n := (factors_count n hn.ne_zero).symm
  have low := Finset.prod_le_prod' (s:=S) (fun p h => (atom (pp p h) (po p h) (ep p h)).1)
  have high := Finset.prod_le_prod' (s:=S) (fun p h => (atom (pp p h) (po p h) (ep p h)).2)
  change (∏ p∈S,(2*Y p*(if n.factorization p=1 then p else 1))) ≤
    ∏ p∈S,(X p*(if n.factorization p=1 then p+1 else 1)) at low
  change (∏ p∈S,(X p*(if n.factorization p≠1 then p else 1))) ≤
    ∏ p∈S,((2*Y p-1)*(if n.factorization p≠1 then p+1 else 1)) at high
  simp only [Finset.prod_mul_distrib,Finset.prod_const,py,px,←Finset.prod_filter] at low high
  have ipos : 0 < ∏ p∈I,p := Finset.prod_pos (fun p h => (pp p (Finset.mem_filter.mp h).1).pos)
  have rpos : 0 < ∏ p∈R,p := Finset.prod_pos (fun p h => (pp p (Finset.mem_filter.mp h).1).pos)
  have lo := transfer ipos low (packing I U (fun p h =>
    ⟨po p (Finset.mem_filter.mp h).1,small p (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2⟩))
  have hi := transfer rpos high (packing R V (fun p h =>
    ⟨po p (Finset.mem_filter.mp h).1,repeated p (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2⟩))
  let ys := S.toList.map Y
  have margin := product_margin ys (by
    intro d hd; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hd
    exact yp p (Finset.mem_toList.mp hp)) (by simpa [ys,S] using rank)
  have eq : (ys.map (fun d => 2*d-1)).prod=(∏ p∈S,(2*Y p-1)) := by
    simpa [ys,List.map_map,Function.comp_def] using (Finset.prod_map_toList S (fun p => 2*Y p-1))
  have yprod : ys.prod=a n := (Finset.prod_map_toList S Y).trans py
  have len : ys.length=S.card := by simp [ys]
  rw [eq,yprod,len] at margin
  have hhi := hi.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left margin 2))
  have ap := OMA.R_OeisA224_conjecture_R1.two_le_a n hn
  have kp : 0<k := by
    by_contra! h; simp [show k=0 by omega] at E
    have := Nat.one_lt_pow (by decide : 2≠0) hn; omega
  have strict : n^2<k*(a n)^2 := by
    nlinarith only [E,congrArg (fun z : ℕ => k*a n*z) (Nat.sub_add_cancel (show 1≤a n by omega)),
      Nat.mul_le_mul kp ap]
  have less : k*(a n-1)^2<n^2 := by
    nlinarith only [E,congrArg (fun z : ℕ => k*(a n-1)*z) (Nat.sub_add_cancel (show 1≤a n by omega)),
      Nat.zero_le (k*(a n-1))]
  have two : (2^S.card)^2=4^S.card := by rw [←pow_mul,mul_comm,pow_mul]; rfl
  change U*4^S.card < (U+2*I.card)*k ∧ V*k < (V+2*R.card)*4^S.card
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a:=(a n)^2)
    have t := lo.trans_lt (Nat.mul_lt_mul_of_pos_left strict (show 0<U+2*I.card by omega))
    simpa only [mul_pow,two,mul_assoc,mul_comm,mul_left_comm] using t
  · apply Nat.lt_of_mul_lt_mul_right (a:=(a n-1)^2)
    have t := (Nat.mul_lt_mul_of_pos_left less v).trans_le hhi
    simpa only [mul_pow,two,mul_assoc,mul_comm,mul_left_comm] using t

end OrdowskiSupport

/- On each side of 4^r the small prime witness has a prescribed multiplicity. -/
namespace OrdowskiSupport
open Finset OeisA224

theorem signed_witness {n k : ℕ} (odd : Odd n) (rank : 2≤n.primeFactors.card)
    (E : n^2=a n*(a n-1)*k+1) :
    let S := n.primeFactors
    let r := S.card
    let I := S.filter (fun p => n.factorization p=1)
    let R := S.filter (fun p => n.factorization p≠1)
    (k<4^r → ∃ p∈I, (∀ q∈I,p≤q) ∧ (p-1)*(4^r-k)<2*I.card*k) ∧
    (4^r<k → ∃ p∈R, (∀ q∈R,p≤q) ∧ (p-1)*(k-4^r)<2*R.card*4^r) := by
  let S := n.primeFactors
  let I := S.filter (fun p => n.factorization p=1)
  let R := S.filter (fun p => n.factorization p≠1)
  let B := 4^S.card
  have any (p : ℕ) (h : p∈S) : 2+1≤p := by
    have pr := (Nat.prime_of_mem_primeFactors h).two_le
    obtain ⟨i,hi⟩ := Odd.of_dvd_nat odd (Nat.dvd_of_mem_primeFactors h)
    omega
  have base := quotient_bands odd rank (by decide : 0<2) (by decide : 0<2)
    (fun p h _ => any p h) (fun p h _ => any p h) E
  change 2*B<(2+2*I.card)*k ∧ 2*k<(2+2*R.card)*B at base
  change (k<B → ∃ p∈I, _ ∧ (p-1)*(B-k)<2*I.card*k) ∧
    (B<k → ∃ p∈R, _ ∧ (p-1)*(k-B)<2*R.card*B)
  constructor
  · intro low
    have ne : I.Nonempty := by
      by_contra h
      have z : I.card=0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h)
      simp [z] at base
      omega
    let p := I.min' ne
    have mem : p∈I := Finset.min'_mem I ne
    have pp := any p (Finset.mem_filter.mp mem).1
    have least (q : ℕ) (h : q∈I) : p≤q := Finset.min'_le _ _ h
    have bounds := quotient_bands odd rank (by omega : 0<p-1) (by decide : 0<2)
      (fun q h e => by have := least q (Finset.mem_filter.mpr ⟨h,e⟩); omega) (fun q h _ => any q h) E
    have hb : (p-1)*B<(p-1+2*I.card)*k := bounds.1
    refine ⟨p,mem,least,?_⟩
    nlinarith only [hb,congrArg (fun z : ℕ => (p-1)*z) (Nat.sub_add_cancel low.le)]
  · intro high
    have ne : R.Nonempty := by
      by_contra h
      have z : R.card=0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h)
      simp [z] at base
      omega
    let p := R.min' ne
    have mem : p∈R := Finset.min'_mem R ne
    have pp := any p (Finset.mem_filter.mp mem).1
    have least (q : ℕ) (h : q∈R) : p≤q := Finset.min'_le _ _ h
    have bounds := quotient_bands odd rank (by decide : 0<2) (by omega : 0<p-1)
      (fun q h _ => any q h) (fun q h e => by have := least q (Finset.mem_filter.mpr ⟨h,e⟩); omega) E
    have hb : (p-1)*k<(p-1+2*R.card)*B := bounds.2
    refine ⟨p,mem,least,?_⟩
    nlinarith only [hb,congrArg (fun z : ℕ => (p-1)*z) (Nat.sub_add_cancel high.le)]

end OrdowskiSupport

/- Size and nonsquareness of the integer quotient and extraction of a prime power. -/
namespace OrdowskiSupport
open Finset OeisA224

-- The small-square argument is also used in the fixed-support height proof, PR #260911.
private theorem count_square_ge (n : ℕ) (hn : 0 < n) : n ≤ (a n)^2 := by
  by_contra! h
  let f (i : ℕ) := i^2
  have inj : Function.Injective f := by
    intro i j he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)).ne he
    · exact (Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)).ne he.symm
  have sub : ((range (a n+1)).image f) ⊆ (range n).image (fun k : ℕ => k^2 % n) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have hle : i ≤ a n := Nat.le_of_lt_succ (mem_range.mp hi)
    have hisq := (Nat.pow_le_pow_left hle 2).trans_lt h
    have hin : i < n := (Nat.le_pow (by decide : 0 < 2)).trans_lt hisq
    exact mem_image.mpr ⟨i, mem_range.mpr hin, Nat.mod_eq_of_lt hisq⟩
  have count := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj, Finset.card_range] at count
  have eq : ((range n).image (fun k : ℕ => k^2 % n)).card = a n := by rw [a, if_neg hn.ne']
  rw [eq] at count
  omega

private theorem rank_gap {r : ℕ} (hr : 2≤r) : 4*(1+r)≤4^r := by
  induction r,hr using Nat.le_induction with
  | base => decide
  | succ r h ih =>
    rw [pow_succ]
    omega

theorem quotient_data {n : ℕ} (odd : Odd n) (hr : 2≤n.primeFactors.card)
    (cong : n^2 ≡ 1 [MOD a n*(a n-1)]) :
    ∃ k : ℕ, 4<k ∧ k<2*n ∧ ¬IsSquare k ∧ n^2=a n*(a n-1)*k+1 := by
  have hn : 1<n := by by_contra! low; interval_cases n <;> simp at hr
  have ap := OMA.R_OeisA224_conjecture_R1.two_le_a n hn
  have npos : 1≤n^2 := Nat.one_le_pow 2 n (by omega)
  obtain ⟨k,h⟩ := (Nat.modEq_iff_dvd' npos).mp cong.symm
  change n^2-1=a n*(a n-1)*k at h
  have eqn : n^2=a n*(a n-1)*k+1 := by omega
  have base (p : ℕ) (hp : p∈n.primeFactors) : 2+1≤p := by
    obtain ⟨i,hi⟩ := Odd.of_dvd_nat odd (Nat.dvd_of_mem_primeFactors hp)
    have pr := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have low := (quotient_bands odd hr (by decide : 0<2) (by decide : 0<2)
    (fun p h _ => base p h) (fun p h _ => base p h) eqn).1
  let s := (n.primeFactors.filter (fun p => n.factorization p=1)).card
  have sl : s≤n.primeFactors.card := Finset.card_filter_le ..
  change 2*4^n.primeFactors.card < (2+2*s)*k at low
  have kbig : 4<k := by
    by_contra! small
    nlinarith only [Nat.mul_le_mul (show 2+2*s≤2+2*n.primeFactors.card by omega) small,rank_gap hr,low]
  have doubled : (a n)^2 ≤ 2*(a n*(a n-1)) := by
    have hm := Nat.mul_le_mul_left (a n) (show a n ≤ 2*(a n-1) by omega)
    rw [pow_two, ← mul_left_comm (a n) 2 (a n-1)]
    exact hm
  have size := Nat.mul_le_mul_right k ((count_square_ge n (by omega)).trans doubled)
  have kn : k < 2*n := by
    apply (Nat.mul_lt_mul_left (by omega : 0<n)).mp
    nlinarith only [size,eqn]
  refine ⟨k,kbig,kn,?_,eqn⟩
  rintro ⟨t, he⟩
  exact OMA.RoughSquares.impossible_square (by omega) (by omega) (by simpa [pow_two] using he.symm)
    kbig (by omega) eqn

theorem split_power {n p : ℕ} (hr : 2≤n.primeFactors.card) (hp : p∈n.primeFactors) :
    ∃ m : ℕ, 1 < m ∧ m.Coprime p ∧ m*p^(n.factorization p)=n := by
  have nz : n≠0 := by rintro rfl; simp at hr
  have pr := Nat.prime_of_mem_primeFactors hp
  have ep := pr.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hp)
  let m := ordCompl[p] n
  have mp : 0 < m := Nat.ordCompl_pos p nz
  have eq : m*p^(n.factorization p)=n := by rw [mul_comm]; exact Nat.ordProj_mul_ordCompl_eq_self n p
  refine ⟨m,?_,(Nat.coprime_ordCompl pr nz).symm,eq⟩
  by_contra! small
  have ev : n=p^(n.factorization p) := by simpa [show m=1 by omega] using eq.symm
  conv at hr => rhs; rw [ev,Nat.primeFactors_prime_pow ep.ne' pr]
  simp at hr

end OrdowskiSupport

/- Classify every possible counterexample by the sign of the quotient deviation. -/
namespace OMA.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H2_R2
open OeisA224 OrdowskiSupport

/-- Below the central value, enumerate only simple primes from divisors of the cofactor norm. -/
def H1 : Prop :=
  ∀ m p k : ℕ, let n := m*p
    let r := n.primeFactors.card
    let I := n.primeFactors.filter (fun q => n.factorization q=1)
    1 < m → p.Prime → m.Coprime p → Odd n → 5≤r → (∀ q∈I,p≤q) →
    4<k → k<4^r → ¬IsSquare k → (p-1)*(4^r-k)<2*I.card*k →
    a p ∣ m^2-1 → n^2≠a n*(a n-1)*k+1

/-- Above the central value, a nonsingular repeated prime has just one candidate exponent per parity. -/
def H2 : Prop :=
  ∀ m p e k : ℕ, let n := m*p^e
    let r := n.primeFactors.card
    let R := n.primeFactors.filter (fun q => n.factorization q≠1)
    let c := if Even e then p+2 else 2*p+1
    let C := 2*(p+1)
    let A := a m
    let f := (k*A*c*(A*c-C)+C^2).factorization p
    1 < m → p.Prime → m.Coprime p → 2≤e → Odd n → 5≤r → (∀ q∈R,p≤q) →
    4^r<k → k<2*n → ¬IsSquare k → (p-1)*(k-4^r)<2*R.card*4^r →
    ¬p∣k-4 → e=f-1 → n^2≠a n*(a n-1)*k+1

/-- The exceptional repeated prime is square-divisible in k-4 and its valuation fixes the slopes. -/
def H3 : Prop :=
  ∀ m p e k : ℕ, let n := m*p^e
    let r := n.primeFactors.card
    let R := n.primeFactors.filter (fun q => n.factorization q≠1)
    let c := if Even e then p+2 else 2*p+1
    let C := 2*(p+1)
    let A := a m
    let f := (k*A*c*(A*c-C)+C^2).factorization p
    let g := (k-4).factorization p
    1 < m → p.Prime → m.Coprime p → 2≤e → Odd n → 5≤r → (∀ q∈R,p≤q) →
    4^r<k → k<2*n → ¬IsSquare k → (p-1)*(k-4^r)<2*R.card*4^r →
    p^2∣k-4 → (g<2*(e-1) → g%2=0 ∧ e=f-1-g/2) →
    (g=2*(e-1) → 2*e≤f) → (2*(e-1)<g → 2*e≤g ∧ f=2*e) →
    n^2≠a n*(a n-1)*k+1

private theorem simple_divisor {m p : ℕ} (hm : 1 < m) (pr : p.Prime)
    (cop : m.Coprime p) (odd : Odd (m*p))
    (test : (m*p)^2 ≡ 1 [MOD a (m*p)*(a (m*p)-1)]) : a p ∣ m^2-1 := by
  have po := Odd.of_dvd_nat odd (dvd_mul_left p m)
  have p3 : 3≤p := by obtain ⟨j,h⟩ := po; have := pr.two_le; omega
  have formula := OMA.R_OeisA224_conjecture_R1.card_squares_prime p pr (by omega)
  have h1 : 2*a p=p+1 := by have := Nat.odd_iff.mp po; omega
  have crt := OMA.R_OeisA224_conjecture_R1_H2_R1.count_coprime (by omega : 0 < m) pr.pos cop
  have localTest := test.of_mul_right (a (m*p)-1)
  rw [crt] at localTest
  have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (localTest.of_mul_left (a m))
  have h2 := congrArg (fun z : ℕ => (z : ZMod (a p))) h1
  push_cast at hh h2
  rw [ZMod.natCast_self,mul_zero] at h2
  rw [show (p : ZMod (a p)) = -1 from eq_neg_of_add_eq_zero_left h2.symm] at hh
  apply Nat.ModEq.dvd'
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  calc
    (1 : ZMod (a p)) = ((m : ZMod (a p))* -1)^2 := hh.symm
    _ = (m : ZMod (a p))^2 := by ring

theorem main : H1 → H2 → H3 → OMA.R_OeisA224_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro below ordinary singular n odd rank _ test
  obtain ⟨k,kbig,kn,ns,E⟩ := quotient_data odd (by omega) test
  obtain ⟨lo,hi⟩ := signed_witness odd (by omega) E
  have distinct : k≠4^n.primeFactors.card := by
    intro h
    apply ns
    refine ⟨2^n.primeFactors.card,?_⟩
    rw [h,←mul_pow]
    rfl
  rcases lt_or_gt_of_ne distinct with low|high
  · obtain ⟨p,mem,least,cap⟩ := lo low
    obtain ⟨member,exp⟩ := Finset.mem_filter.mp mem
    have pr := Nat.prime_of_mem_primeFactors member
    obtain ⟨m,hm,cop,value⟩ := split_power (by omega) member
    rw [exp,pow_one] at value
    have dv := simple_divisor hm pr cop (value ▸ odd) (value ▸ test)
    have use := below m p k
    dsimp only at use
    rw [value] at use
    exact use hm pr cop odd rank least kbig low ns cap dv E
  · obtain ⟨p,mem,least,cap⟩ := hi high
    obtain ⟨member,non⟩ := Finset.mem_filter.mp mem
    have pr := Nat.prime_of_mem_primeFactors member
    have nz : n≠0 := by rintro rfl; simp at rank
    let e := n.factorization p
    have ep : 0<e := pr.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors member)
    have he : 2≤e := by dsimp [e] at *; omega
    obtain ⟨m,hm,cop,value⟩ := split_power (by omega) member
    change m*p^e=n at value
    have orig : (m*p^e)^2=k*a (m*p^e)*(a (m*p^e)-1)+1 := by rw [value,E]; ring
    have criterion := OrdowskiCofactorRoot.solution_exponent hm pr cop he (value ▸ odd) orig
    obtain ⟨_,left,tie,right,one,_,_⟩ := criterion
    by_cases d : p∣k-4
    · have gp : 1≤(k-4).factorization p := pr.factorization_pos_of_dvd (by omega) d
      have g2 : 2≤(k-4).factorization p := by
        by_contra! small
        have := (left (by omega)).1
        omega
      have dv := (pr.pow_dvd_iff_le_factorization (by omega : k-4≠0)).mpr g2
      have use := singular m p e k
      dsimp only at use
      rw [value] at use
      exact use hm pr cop he odd rank least high kn ns cap dv left tie right E
    · have use := ordinary m p e k
      dsimp only at use
      rw [value] at use
      exact use hm pr cop he odd rank least high kn ns cap d (one d) E

end OMA.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H2_R2
