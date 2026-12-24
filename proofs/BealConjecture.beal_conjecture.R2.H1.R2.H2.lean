import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R2
import Mathlib

namespace BealLayers.PadicMotion
open Polynomial

variable {p:ℕ} [Fact p.Prime]

/-- The Hensel neighborhood on one marked power layer, including points
where the residue characteristic divides the exponent. -/
theorem lift_power_layer (a t:ℤ_[p]) (r:ℕ)
    (close : ‖a^r-t‖ < ‖(r:ℤ_[p])*a^(r-1)‖^2) :
    ∃! x:ℤ_[p], x^r=t ∧ ‖x-a‖ < ‖(r:ℤ_[p])*a^(r-1)‖ := by
  let F : (ℤ_[p])[X] := X^r-C t
  have ev (x:ℤ_[p]) : F.aeval x=x^r-t := by simp [F]
  have der (x:ℤ_[p]) : F.derivative.aeval x=(r:ℤ_[p])*x^(r-1) := by
    simp [F,Polynomial.derivative_X_pow]
  obtain ⟨x,h,dist,_,unique⟩ := hensels_lemma (F:=F) (a:=a) (by rwa [ev,der])
  refine ⟨x,⟨sub_eq_zero.mp ((ev x).symm.trans h),by rwa [der] at dist⟩,?_⟩
  rintro y ⟨e,d⟩
  exact unique y (by rw [ev,e,sub_self]) (by rwa [der])

/-- At finitely many primes at once, one unbounded family of *integer* input
pairs has genuine p-adic output roots, even at primes dividing the exponent. -/
theorem local_output_at_marked_prime {A i j r:ℕ} (ip:0 < i) (rp:0 < r)
    (mult:p*r^2∣A) :
    ∃! z:ℤ_[p], z^r=(A:ℤ_[p])^i+(((A+1)^r:ℕ):ℤ_[p])^j ∧
      ‖z-((A+1:ℕ):ℤ_[p])^j‖ < ‖(r:ℤ_[p])‖ := by
  have pA : p∣A := (dvd_mul_right ..).trans mult
  have pnext : ¬p∣A+1 := by
    intro d
    exact (Fact.out (p:=p.Prime)).not_dvd_one ((Nat.dvd_add_iff_right pA).mpr d)
  have next : ‖((A+1:ℕ):ℤ_[p])‖=1 := PadicInt.norm_natCast_eq_one_iff.mpr
    ((Fact.out (p:=p.Prime)).coprime_iff_not_dvd.mpr pnext)
  have rn : 0<‖(r:ℤ_[p])‖^2 := pow_pos (norm_pos_iff.mpr (by exact_mod_cast rp.ne')) _
  obtain ⟨k,hk⟩:=mult
  have bound : ‖(A:ℤ_[p])‖ < ‖(r:ℤ_[p])‖^2 := calc
    _ = ‖(p:ℤ_[p])‖*‖(r:ℤ_[p])‖^2*‖(k:ℤ_[p])‖ := by rw [hk]; push_cast; simp [norm_mul]
    _ ≤ ‖(p:ℤ_[p])‖*‖(r:ℤ_[p])‖^2*1 := by gcongr; apply PadicInt.norm_le_one
    _ < _ := by
      rw [mul_one]
      exact mul_lt_of_lt_one_left rn (PadicInt.norm_natCast_lt_one_iff.mpr dvd_rfl)
  have powbd : ‖(A:ℤ_[p])^i‖ < ‖(r:ℤ_[p])‖^2 := by
    rw [norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) (PadicInt.norm_le_one _) ip.ne').trans_lt bound
  let v:=((A+1:ℕ):ℤ_[p])^j
  let T:=(A:ℤ_[p])^i+(((A+1)^r:ℕ):ℤ_[p])^j
  have der : ‖(r:ℤ_[p])*v^(r-1)‖=‖(r:ℤ_[p])‖ := by simp only [v,norm_mul,norm_pow,next,one_pow,mul_one]
  have close : ‖v^r-T‖ < ‖(r:ℤ_[p])*v^(r-1)‖^2 := by
    rw [der]
    have eq : v^r-T= -(A:ℤ_[p])^i := by dsimp [v,T]; push_cast; rw [←pow_mul,←pow_mul,mul_comm j r]; ring
    rwa [eq,norm_neg]
  simpa only [der,v,T] using lift_power_layer v T r close

theorem finite_prime_sets_admit_layers (S:Finset ℕ) (i j r N:ℕ)
    (ip:0 < i) (jp:0 < j) (rp:0 < r) (primes:∀p∈S,p.Prime) :
    ∃ A B:ℕ, N<A ∧ N<B ∧ A.Coprime B ∧ ∀p∈S, ∀ _hp:Fact p.Prime,
      ∃ C:ℤ_[p], C≠0 ∧ C≠1 ∧ (A:ℤ_[p])^i+(B:ℤ_[p])^j=C^r := by
  let A:=(∏p∈S,p)*r^2*(N+2)
  let B:=(A+1)^r
  have pp:0<∏p∈S,p := Finset.prod_pos fun q h => (primes q h).pos
  have rr:0<r^2 := pow_pos rp _
  have na:N<A := by
    have b:=Nat.mul_le_mul_right (N+2) (show 1≤(∏p∈S,p)*r^2 from Nat.mul_pos pp rr)
    dsimp [A]; omega
  have ab:A<B := by dsimp [B]; exact (Nat.lt_succ_self A).trans_le (Nat.le_self_pow rp.ne' _)
  refine ⟨A,B,na,na.trans ab,(Nat.coprime_self_add_right.mpr (by simp)).pow_right r,?_⟩
  intro q h fact
  letI:Fact q.Prime:=fact
  have dv:q*r^2∣A := (mul_dvd_mul (Finset.dvd_prod_of_mem (fun n:ℕ => n) h) (dvd_refl (r^2))).trans (dvd_mul_right ..)
  obtain ⟨z,⟨e,_⟩,_⟩ := local_output_at_marked_prime (p:=q) (j:=j) ip rp dv
  change z^r=(A:ℤ_[q])^i+(B:ℤ_[q])^j at e
  have a1 : 1≤A^i := pow_pos (by omega : 0<A) _
  have b1 : 1≤B^j := pow_pos (by omega : 0<B) _
  refine ⟨z,?_,?_,e.symm⟩
  · intro h; rw [h,zero_pow rp.ne'] at e
    have : (0:ℕ)=A^i+B^j := by exact_mod_cast e
    omega
  · intro h; rw [h,one_pow] at e
    have : (1:ℕ)=A^i+B^j := by exact_mod_cast e
    omega

end BealLayers.PadicMotion

/- Positive integer powers detected on the finite prime support of their value. -/

namespace BealLayers.LocalGlobal

/-- The candidate root obtained by dividing every prime exponent by the target exponent. -/
def rootCandidate (N r : ℕ) : ℕ := ∏ p ∈ N.primeFactors, p ^ (N.factorization p / r)

theorem candidate_pow {N r : ℕ} (hN : 0 < N)
    (marks : ∀ p ∈ N.primeFactors, r ∣ N.factorization p) :
    N = (rootCandidate N r)^r := by
  calc
    N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := Nat.prod_primeFactors_pow_factorization hN.ne'
    _ = ∏ p ∈ N.primeFactors, (p ^ (N.factorization p / r))^r := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [← pow_mul, Nat.div_mul_cancel (marks p hp)]
    _ = _ := Finset.prod_pow .. 

theorem power_iff_factorization {N r : ℕ} (hN : 0 < N) :
    (∃ c : ℕ, N = c^r) ↔ ∀ p ∈ N.primeFactors, r ∣ N.factorization p := by
  constructor
  · rintro ⟨c, rfl⟩ p _
    simp [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  · exact fun marks => ⟨_, candidate_pow hN marks⟩

theorem multiplicity_of_local_root {N r p : ℕ} [hp : Fact p.Prime]
    {z : ℤ_[p]} (eq : (N : ℤ_[p]) = z^r) : N.factorization p = r * z.valuation := by
  rw [Nat.factorization_def N hp.out]
  have ord : ((N : ℤ_[p])).valuation = padicValNat p N := by
    apply Int.ofNat_inj.mp
    rw [← PadicInt.valuation_coe, PadicInt.coe_natCast, Padic.valuation_natCast]
  rw [← ord, eq, PadicInt.valuation_pow]

theorem power_iff_support_roots {N r : ℕ} (hN : 0 < N) :
    (∃ c : ℕ, N = c^r) ↔ ∀ p ∈ N.primeFactors, ∀ _hp : Fact p.Prime,
      ∃ z : ℤ_[p], (N : ℤ_[p]) = z^r := by
  constructor
  · rintro ⟨c, rfl⟩ p _ _
    exact ⟨c, Nat.cast_pow ..⟩
  · intro roots
    apply (power_iff_factorization hN).2
    intro p hp
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    obtain ⟨z, hz⟩ := roots p hp inferInstance
    exact ⟨z.valuation, multiplicity_of_local_root hz⟩

theorem unique_root_on_support {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    (roots : ∀ p ∈ N.primeFactors, ∀ _hp : Fact p.Prime, ∃ z : ℤ_[p], (N : ℤ_[p]) = z^r) :
    ∃! c : ℕ, N = c^r := by
  obtain ⟨c, hc⟩ := (power_iff_support_roots hN).2 roots
  exact ⟨c, hc, fun d hd => (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) hr.ne').mp (hd.symm.trans hc)⟩

theorem power_sum_iff_support_roots {A B i j r : ℕ} (hA : 0 < A) :
    (∃ C : ℕ, A^i+B^j = C^r) ↔ ∀ p ∈ (A^i+B^j).primeFactors, ∀ _hp : Fact p.Prime,
      ∃ z : ℤ_[p], (A : ℤ_[p])^i + (B : ℤ_[p])^j = z^r := by
  simpa only [Nat.cast_add, Nat.cast_pow] using
    (power_iff_support_roots (r := r) (show 0 < A^i+B^j by positivity))

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

/-- One digit beyond the order of the output determines the exact order of any
integer representative of a local power root. -/
theorem multiplicity_of_root_congruence {N p r x : ℕ} (hN : 0 < N) (hp : p.Prime)
    (hx : x^r ≡ N [MOD p^(N.factorization p + 1)]) :
    N.factorization p = r * x.factorization p := by
  let e := N.factorization p
  have cut : ¬ p^(e+1) ∣ x^r := fun dv => Nat.pow_succ_factorization_not_dvd hN.ne' hp ((hx.dvd_iff dvd_rfl).mp dv)
  have xnz : x^r ≠ 0 := fun hz => cut (hz ▸ dvd_zero _)
  have low : e ≤ (x^r).factorization p :=
    (hp.pow_dvd_iff_le_factorization xnz).mp ((hx.dvd_iff (pow_dvd_pow p (Nat.le_succ e))).mpr
      ((hp.pow_dvd_iff_le_factorization hN.ne').mpr le_rfl))
  have high : ¬ e+1 ≤ (x^r).factorization p :=
    fun h => cut ((hp.pow_dvd_iff_le_factorization xnz).mpr h)
  have eq : e = (x^r).factorization p := by omega
  simpa only [e, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] using eq

theorem power_iff_precision_roots {N r : ℕ} (hN : 0 < N) :
    (∃ c : ℕ, N = c^r) ↔ ∀ p ∈ N.primeFactors,
       ∃ x : ℕ, x^r ≡ N [MOD p^(N.factorization p + 1)] := by
  constructor
  · rintro ⟨c, rfl⟩ p _
    exact ⟨c, Nat.ModEq.refl _⟩
  · intro roots
    apply (power_iff_factorization hN).2
    intro p hp
    obtain ⟨x,hx⟩ := roots p hp
    exact ⟨x.factorization p, multiplicity_of_root_congruence hN (Nat.prime_of_mem_primeFactors hp) hx⟩

/-- At every lower precision the zero residue passes, even at a prime whose
order rules out an integer root. -/
theorem zero_root_below_output_order {N p r k : ℕ} (hN : 0 < N) (hp : p.Prime)
    (hr : 0 < r) (hk : k ≤ N.factorization p) : 0^r ≡ N [MOD p^k] := by
  rw [zero_pow hr.ne']
  exact ((hp.pow_dvd_iff_le_factorization hN.ne').mpr hk).zero_modEq_nat

theorem nonpower_has_precision_witness {N r : ℕ} (hN : 0 < N) (no : ¬∃ c : ℕ, N = c^r) :
    ∃ p ∈ N.primeFactors, ¬ r ∣ N.factorization p ∧
      ∀ x : ℕ, ¬ x^r ≡ N [MOD p^(N.factorization p+1)] := by
  have hm := mt (power_iff_factorization hN).2 no
  push_neg at hm
  obtain ⟨p,hp,mark⟩ := hm
  exact ⟨p,hp,mark,fun x hx => mark ⟨x.factorization p,
    multiplicity_of_root_congruence hN (Nat.prime_of_mem_primeFactors hp) hx⟩⟩

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

variable {q : ℕ} [hq : Fact q.Prime]

private theorem contact_nat_val (n : ℕ) : (n:ℤ_[q]).valuation=n.factorization q := by
  apply Int.ofNat_inj.mp
  rw [←PadicInt.valuation_coe,PadicInt.coe_natCast,Padic.valuation_natCast,
    Nat.factorization_def n hq.out]

/-- Inside the strict Hensel ball the derivative determines the exact
norm of a power difference. The quadratic remainder is strictly smaller. -/
theorem power_contact_norm (z c : ℤ_[q]) (r : ℕ)
    (small : ‖z-c‖<‖(r:ℤ_[q])*c^(r-1)‖) :
    ‖z^r-c^r‖=‖(r:ℤ_[q])*c^(r-1)‖*‖z-c‖ := by
  let h := z-c
  let D := (r:ℤ_[q])*c^(r-1)
  obtain ⟨t,ht⟩ := (Polynomial.X^r : Polynomial ℤ_[q]).binomExpansion c h
  have form : z^r-c^r=(D+t*h)*h := by
    simp only [Polynomial.eval_pow,Polynomial.eval_X,Polynomial.derivative_X_pow,
      Polynomial.eval_mul,Polynomial.eval_C] at ht
    rw [show c+h=z by dsimp [h]; abel] at ht
    dsimp only [D]
    linear_combination ht
  have tiny : ‖t*h‖<‖D‖ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans_lt small
  rw [form,norm_mul,PadicInt.norm_add_eq_max_of_ne (ne_of_gt tiny),max_eq_left tiny.le]

/-- If q divides the first input and the valuation of its summand exceeds
twice the valuation of the output exponent, the other summand has a unique
local root in the Hensel ball at C. Its separation from C is exact. -/
theorem mixed_input_contact {A B C i j r : ℕ} (ap : 0<A) (rp : 0<r)
    (ac : A.Coprime C) (qa : q∣A) (eq : A^i+B^j=C^r)
    (margin : 2*r.factorization q < i*A.factorization q) :
    ∃! z : ℤ_[q], z^r=(B:ℤ_[q])^j ∧
      z≠(C:ℤ_[q]) ∧ (z-(C:ℤ_[q])).valuation+r.factorization q=i*A.factorization q := by
  have rn : (r:ℤ_[q])≠0 := by exact_mod_cast rp.ne'
  have an : (A:ℤ_[q])≠0 := by exact_mod_cast ap.ne'
  have qc : ¬q∣C := fun h => (Nat.not_coprime_of_dvd_of_dvd hq.out.one_lt qa h) ac
  have cunit : ‖(C:ℤ_[q])‖=1 := PadicInt.norm_natCast_eq_one_iff.mpr
    (hq.out.coprime_iff_not_dvd.mpr qc)
  have eqz : (A:ℤ_[q])^i+(B:ℤ_[q])^j=(C:ℤ_[q])^r := by exact_mod_cast eq
  have diff : (C:ℤ_[q])^r-(B:ℤ_[q])^j=(A:ℤ_[q])^i := by linear_combination -eqz
  have der : ‖(r:ℤ_[q])*(C:ℤ_[q])^(r-1)‖=‖(r:ℤ_[q])‖ := by simp [norm_mul,norm_pow,cunit]
  have base : 1<(q:ℝ) := by exact_mod_cast hq.out.one_lt
  have normnat {a : ℕ} (nz : (a:ℤ_[q])≠0) :
      ‖(a:ℤ_[q])‖=(q:ℝ)^(-(a.factorization q:ℤ)) := by
    rw [PadicInt.norm_eq_zpow_neg_valuation nz,contact_nat_val]
  have valpow : ‖(A:ℤ_[q])^i‖=(q:ℝ)^(-(i*A.factorization q:ℕ):ℤ) := by
    rw [PadicInt.norm_eq_zpow_neg_valuation (pow_ne_zero _ an),PadicInt.valuation_pow,contact_nat_val]
  have close : ‖(C:ℤ_[q])^r-(B:ℤ_[q])^j‖<‖(r:ℤ_[q])*(C:ℤ_[q])^(r-1)‖^2 := by
    rw [diff,der,valpow,normnat rn,←zpow_natCast,←zpow_mul]
    apply (zpow_lt_zpow_iff_right₀ base).mpr
    omega
  obtain ⟨z,⟨root,small⟩,unique⟩ := BealLayers.PadicMotion.lift_power_layer _ _ _ close
  have nz : z≠(C:ℤ_[q]) := by
    rintro rfl
    rw [root,sub_self] at diff
    exact pow_ne_zero _ an diff.symm
  have precise : (z-(C:ℤ_[q])).valuation+r.factorization q=i*A.factorization q := by
    have n := power_contact_norm z C r small
    rw [root,norm_sub_rev ((B:ℤ_[q])^j) ((C:ℤ_[q])^r),diff,der,valpow,normnat rn,
      PadicInt.norm_eq_zpow_neg_valuation (sub_ne_zero.mpr nz),←zpow_add₀ (ne_of_gt (lt_trans zero_lt_one base))] at n
    have exponent := (zpow_right_inj₀ (zero_lt_one.trans base) (ne_of_gt base)).mp n
    omega
  refine ⟨z,⟨root,nz,precise⟩,?_⟩
  rintro w ⟨wr,wn,wv⟩
  apply unique w ⟨wr,?_⟩
  rw [der,normnat rn,PadicInt.norm_eq_zpow_neg_valuation (sub_ne_zero.mpr wn)]
  apply (zpow_lt_zpow_iff_right₀ base).mpr
  omega

/-- With prime output exponent the strict margin holds at every prime of
the first input as soon as its exponent is at least three. -/
theorem mixed_prime_input_contact {A B C i j r : ℕ} (ap : 0 < A) (ig : 3 ≤ i)
    (rr : r.Prime) (ac : A.Coprime C) (qa : q∣A) (eq : A^i+B^j=C^r) :
    ∃! z : ℤ_[q], z^r=(B:ℤ_[q])^j ∧ z ≠ (C : ℤ_[q]) ∧
      (z-(C:ℤ_[q])).valuation+r.factorization q=i*A.factorization q := by
  apply mixed_input_contact ap rr.pos ac qa eq
  have aq := hq.out.factorization_pos_of_dvd ap.ne' qa
  have low : r.factorization q≤1 := by
    by_cases h : r=q
    · subst r; simp [hq.out.factorization_self]
    · rw [Nat.factorization_eq_zero_of_not_dvd (fun d => h (((Nat.prime_dvd_prime_iff_eq hq.out rr).mp d).symm))]
      omega
  nlinarith [Nat.mul_le_mul ig aq]

end BealLayers.LocalGlobal

namespace BealLayers.CommonOrders
open Finset

def chordFactor (a b:ℤ) (p:ℕ) := ∑ i ∈ range p, a^i*b^(p-1-i)

theorem chord_factorization (a b:ℤ) (p:ℕ) :
    chordFactor a b p*(a-b)=a^p-b^p := geom_sum₂_mul a b p

private theorem prime_chord_factor {a b:ℤ} {p:ℕ} (pP:p.Prime) (po:Odd p)
    (co:IsCoprime a b) (big:p<(chordFactor a b p).natAbs) :
    ∃ q:ℕ, q.Prime ∧ (q:ℤ)∣chordFactor a b p ∧ ¬(q:ℤ)∣a-b := by
  let F := chordFactor a b p
  have unitA {q:ℕ} (qq:q.Prime) (d:(q:ℤ)∣a-b) : ¬(q:ℤ)∣a := by
    intro da
    have db : (q:ℤ)∣b := (dvd_sub_right da).mp d
    exact (Nat.prime_iff_prime_int.mp qq).not_unit (co.isRelPrime da db)
  have only {q:ℕ} (qq:q.Prime) (d:(q:ℤ)∣a-b) (f:(q:ℤ)∣F) : q=p := by
    by_contra ne
    have np : ¬(q:ℤ)∣(p:ℤ) := by exact_mod_cast (fun (h:q∣p) => ne ((Nat.prime_dvd_prime_iff_eq qq pP).mp h))
    exact not_dvd_geom_sum₂ (Nat.prime_iff_prime_int.mp qq) d (unitA qq d) np f
  by_contra! fail
  have linear {q:ℕ} (qq:q.Prime) (d:q∣F.natAbs) : (q:ℤ)∣a-b :=
    fail q qq (Int.natAbs_dvd_natAbs.mp (by simpa using d))
  obtain ⟨q,qq,dq⟩ := Nat.exists_prime_and_dvd (show F.natAbs≠1 by have := pP.one_lt; change p<F.natAbs at big; omega)
  have dqp := only qq (linear qq dq) (Int.natAbs_dvd_natAbs.mp (by simpa using dq))
  subst q
  have dib := linear qq dq
  obtain ⟨k,ek⟩ := dq
  have loop : k≠1 := by intro one; rw [one,mul_one] at ek; exact (Nat.ne_of_lt big) ek.symm
  obtain ⟨r,rr,dr⟩ := Nat.exists_prime_and_dvd loop
  have rad : r∣F.natAbs := ek ▸ dvd_mul_of_dvd_right dr _
  have rs := only rr (linear rr rad) (Int.natAbs_dvd_natAbs.mp (by simpa using rad))
  subst r
  have f2 : (p:ℤ)^2∣F := Int.natAbs_dvd_natAbs.mp (by
    rw [Int.natAbs_pow,Int.natAbs_natCast,ek,pow_two]
    exact Nat.mul_dvd_mul_left p dr)
  obtain ⟨l,el⟩ := dib
  have ab : a=b+p*l := by linarith
  have e := odd_sq_dvd_geom_sum₂_sub b l po
  rw [←ab] at e
  have fp : (p:ℤ)^2∣(p:ℤ)*b^(p-1) := (dvd_sub_right f2).mp e
  rw [sq] at fp
  have pb := (Nat.prime_iff_prime_int.mp pP).dvd_of_dvd_pow
    ((mul_dvd_mul_iff_left (by exact_mod_cast pP.ne_zero : (p:ℤ)≠0)).mp fp)
  exact unitA pP ⟨l,el⟩ (ab ▸ dvd_add pb (dvd_mul_right ..))

theorem primitive_order_from_factor {x y:ℤ} {p k:ℕ} (pP:p.Prime) (po:Odd p)
    (co:IsCoprime x y) (big:p<(chordFactor (x^(p^k)) (y^(p^k)) p).natAbs) :
    ∃ q:ℕ, q.Prime ∧ (q:ℤ)∣x^(p^(k+1))-y^(p^(k+1)) ∧
      ¬(q:ℤ)∣y ∧ orderOf ((x:ZMod q)*(y:ZMod q)⁻¹)=p^(k+1) ∧ 2*p^(k+1)∣q-1 := by
  let a:=x^(p^k)
  let b:=y^(p^k)
  obtain ⟨q,qq,f,nz⟩ := prime_chord_factor pP po ((co.pow_left (m:=p^k)).pow_right (n:=p^k)) big
  letI : Fact q.Prime := ⟨qq⟩
  letI : Fact p.Prime := ⟨pP⟩
  have e : (q:ℤ)∣a^p-b^p := (chord_factorization a b p) ▸ dvd_mul_of_dvd_left f _
  have eq : (q:ℤ)∣x^(p^(k+1))-y^(p^(k+1)) := by simpa [a,b,pow_succ p k,pow_mul] using e
  have red := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr eq
  push_cast at red
  have no : ¬(q:ℤ)∣y := by
    intro d
    have zz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
    rw [zz,zero_pow (pow_ne_zero _ pP.ne_zero),sub_zero] at red
    have xd : (q:ℤ)∣x := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (eq_zero_of_pow_eq_zero red)
    exact (Nat.prime_iff_prime_int.mp qq).not_unit (co.isRelPrime xd d)
  have ny : (y:ZMod q)≠0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp no
  let r := (x:ZMod q)/(y:ZMod q)
  have fin : r^(p^(k+1))=1 := (div_pow ..).trans ((div_eq_one_iff_eq (pow_ne_zero _ ny)).mpr (sub_eq_zero.mp red))
  have non : r^(p^k)≠1 := by
    intro h
    have same := (div_eq_one_iff_eq (pow_ne_zero _ ny)).mp ((div_pow ..).symm.trans h)
    apply nz
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact sub_eq_zero.mpr same
  have order := orderOf_eq_prime_pow non fin
  have rn : r≠0 := by intro z; rw [z,zero_pow (pow_ne_zero _ pP.ne_zero)] at fin; exact zero_ne_one fin
  have dv : p^(k+1)∣q-1 := order ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one rn)
  have q2 : q≠2 := by rintro rfl; have h := Nat.dvd_one.mp dv; simp [pP.ne_one,Nat.succ_ne_zero] at h
  have tq : 2∣q-1 := by obtain ⟨j,hj⟩ := qq.odd_of_ne_two q2; exact ⟨j,by omega⟩
  exact ⟨q,qq,eq,no,by simpa only [r,div_eq_mul_inv] using order,
    ((Nat.prime_two.coprime_iff_not_dvd.mpr po.not_two_dvd_nat).pow_right _).mul_dvd_of_dvd_of_dvd tq dv⟩

private theorem large_index {a p:ℕ} (ha:2≤a) (p5:5≤p) : 2*p<a^(p-1) := by
  have bound (k:ℕ) : 2*(k+5)<2^(k+4) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show k+1+4=(k+4)+1 by omega,pow_succ]
      omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le p5
  have h := bound k
  rw [show 5+k-1=k+4 by omega]
  exact (by simpa [add_comm] using h : 2*(5+k)<2^(k+4)).trans_le (Nat.pow_le_pow_left ha _)

theorem large_signed_factors {a b p:ℕ} (bpos:0<b) (ab:b<a) (p5:5≤p) (po:Odd p) :
    p<(chordFactor a b p).natAbs ∧ p<(chordFactor a (-(b:ℤ)) p).natAbs := by
  have a2 : 2≤a := by omega
  have ib := large_index a2 p5
  have bp : b^(p-1)≤a^(p-1) := Nat.pow_le_pow_left ab.le _
  have step : p=p-1+1 := by omega
  have ep : a^p=a^(p-1)*a := by conv_lhs => rw [step,pow_succ]
  have eb : b^p=b^(p-1)*b := by conv_lhs => rw [step,pow_succ]
  have bp' : (b:ℤ)^p≤(a:ℤ)^(p-1)*b := by exact_mod_cast (show b^p≤a^(p-1)*b by rw [eb]; gcongr)
  have ep' : (a:ℤ)^p=(a:ℤ)^(p-1)*a := by exact_mod_cast ep
  have ib' : 2*(p:ℤ)<(a:ℤ)^(p-1) := by exact_mod_cast ib
  have ab' : (b:ℤ)<a := by exact_mod_cast ab
  have nonneg : 0≤(b:ℤ)^p := by positivity
  have ap : 0<(a:ℤ) := by omega
  constructor
  · have id := chord_factorization (a:ℤ) (b:ℤ) p
    have gt : (p:ℤ)<chordFactor a b p := by
      apply lt_of_mul_lt_mul_right (a:=(a:ℤ)-b) _ (by positivity)
      rw [id,ep']
      nlinarith only [bp',mul_pos (show (p:ℤ)<(a:ℤ)^(p-1) by omega |> sub_pos.mpr) (sub_pos.mpr ab')]
    apply Int.ofNat_lt.mp
    rw [Int.natCast_natAbs]
    exact gt.trans_le (le_abs_self _)
  · have id := chord_factorization (a:ℤ) (-(b:ℤ)) p
    rw [po.neg_pow,sub_neg_eq_add,sub_neg_eq_add] at id
    have gt : (p:ℤ)<chordFactor a (-(b:ℤ)) p := by
      apply lt_of_mul_lt_mul_right (a:=(a:ℤ)+b) _ (by positivity)
      rw [id,ep']
      nlinarith only [nonneg,mul_pos (sub_pos.mpr ib') ap,mul_nonneg (show 0≤(p:ℤ) by positivity) (sub_nonneg.mpr ab'.le)]
    apply Int.ofNat_lt.mp
    rw [Int.natCast_natAbs]
    exact gt.trans_le (le_abs_self _)

def signedEndpoint (plus : Bool) (b : ℕ) : ℤ := if plus then -(b:ℤ) else b

/-- The same rational ratio modulo each prime records the full prime-power
index, for a sum with odd index and for a difference with arbitrary index. -/
theorem signed_common_order {x y n p k:ℕ} (yp:0<y) (yx:y<x) (xy:x.Coprime y)
    (pp:p.Prime) (p5:5≤p) (dv:p^(k+1)∣n) (plus:Bool) :
    ∃ q:ℕ, q.Prime ∧ (q:ℤ)∣(x:ℤ)^n-(signedEndpoint plus y)^n ∧
      ¬(q:ℤ)∣signedEndpoint plus y ∧
      orderOf ((x:ZMod q)*((signedEndpoint plus y:ℤ):ZMod q)⁻¹)=p^(k+1) ∧ 2*p^(k+1)∣q-1 := by
  have po := pp.odd_of_ne_two (by omega)
  let j:=p^k
  have bj : 0<y^j := pow_pos yp _
  have lj : y^j<x^j := Nat.pow_lt_pow_left yx (pow_ne_zero _ pp.ne_zero)
  have marks := large_signed_factors bj lj p5 po
  have big : p<(chordFactor ((x:ℤ)^j) ((signedEndpoint plus y)^j) p).natAbs := by
    cases plus
    · exact_mod_cast marks.1
    · let oj : Odd j := po.pow
      change p<(chordFactor ((x:ℤ)^j) ((-(y:ℤ))^j) p).natAbs
      rw [oj.neg_pow]
      exact_mod_cast marks.2
  have c : IsCoprime (x:ℤ) (signedEndpoint plus y) := by
    cases plus
    · exact xy.cast (R:=ℤ)
    · exact (xy.cast (R:=ℤ)).neg_right
  obtain ⟨q,qq,dq,ny,order,last⟩ := primitive_order_from_factor pp po c big
  refine ⟨q,qq,?_,ny,by simpa only [Int.cast_natCast] using order,last⟩
  obtain ⟨m,hm⟩ := dv
  rw [hm,pow_mul,pow_mul]
  exact dq.trans (sub_dvd_pow_sub_pow ..)

theorem plus_prime_marks {x y z n m p k:ℕ} (yp:0<y) (yx:y<x) (xy:x.Coprime y)
    (pp:p.Prime) (p5:5≤p) (dv:p^(k+1)∣n) (odd:Odd n)
    (eq:x^n+y^n=z^m) :
    ∃ r q:ℕ, r.Prime ∧ r∣z ∧ r∣x+y ∧ q.Prime ∧ q∣z ∧ 2*p^(k+1)∣q-1 ∧ r≠q := by
  obtain ⟨q,qq,d,ny,order,last⟩ := signed_common_order yp yx xy pp p5 dv true
  simp only [signedEndpoint,if_true,odd.neg_pow,sub_neg_eq_add] at d
  have qz := qq.dvd_of_dvd_pow (show q∣z^m by rw [←eq]; exact_mod_cast d)
  obtain ⟨r,rr,rd⟩ := Nat.exists_prime_and_dvd (show x+y≠1 by omega)
  have rz := rr.dvd_of_dvd_pow (show r∣z^m by rw [←eq]; exact rd.trans (odd.nat_add_dvd_pow_add_pow x y))
  refine ⟨r,q,rr,rz,rd,qq,qz,last,?_⟩
  rintro rfl
  letI : Fact r.Prime := ⟨rr⟩
  have mod := (ZMod.natCast_eq_zero_iff _ _).mpr rd
  push_cast at mod
  have nz : (-(y:ZMod r))≠0 := by
    intro h
    exact ny ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa [signedEndpoint] using h))
  have rat : (x:ZMod r)*((signedEndpoint true y:ℤ):ZMod r)⁻¹=1 := by
    simp only [signedEndpoint,if_true,Int.cast_neg,Int.cast_natCast]
    rw [show (x:ZMod r)= -y by linear_combination mod]
    exact mul_inv_cancel₀ nz
  have impossible : p^(k+1)=1 := order.symm.trans (by rw [rat,orderOf_one])
  simpa [pp.ne_one] using impossible

theorem gap_prime_marks {x y z n m p k:ℕ} (yp:0<y) (yx:y<x) (xy:x.Coprime y)
    (pp:p.Prime) (p5:5≤p) (dv:p^(k+1)∣n) (eq:y^n+z^m=x^n) :
    ∃ q:ℕ, q.Prime ∧ q∣z ∧ 2*p^(k+1)∣q-1 ∧ ¬q∣x-y := by
  obtain ⟨q,qq,d,ny,order,last⟩ := signed_common_order yp yx xy pp p5 dv false
  have eqZ : (x:ℤ)^n-(y:ℤ)^n=(z:ℤ)^m := by
    have ht : (y:ℤ)^n+(z:ℤ)^m=(x:ℤ)^n := by exact_mod_cast eq
    linear_combination -ht
  change (q:ℤ)∣(x:ℤ)^n-(y:ℤ)^n at d
  rw [eqZ] at d
  have qz := qq.dvd_of_dvd_pow (show q∣z^m by exact_mod_cast d)
  refine ⟨q,qq,qz,last,?_⟩
  intro diff
  letI : Fact q.Prime := ⟨qq⟩
  have e := (ZMod.natCast_eq_zero_iff _ _).mpr diff
  rw [Nat.cast_sub yx.le] at e
  have ny' : (y:ZMod q)≠0 := fun h => ny ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa [signedEndpoint] using h))
  have rat : (x:ZMod q)*((signedEndpoint false y:ℤ):ZMod q)⁻¹=1 := by
    simp only [signedEndpoint,Bool.false_eq_true,if_false,Int.cast_natCast,sub_eq_zero.mp e,mul_inv_cancel₀ ny']
  have impossible : 1=p^(k+1) := by simpa only [rat,orderOf_one] using order
  simpa [pp.ne_one] using impossible.symm

end BealLayers.CommonOrders

namespace BealLayers.ChordSupport

open BealLayers.CommonOrders

/-- At each odd prime step the chord acquires a prime outside its old support. -/
theorem fresh_chord_prime {z x p : ℕ} (hx : 0 < x) (hlt : x < z)
    (hc : z.Coprime x) (hp : p.Prime) (ho : Odd p) :
    ∃ q : ℕ, q.Prime ∧ q ∣ z^p - x^p ∧ ¬ q ∣ z-x ∧ 2*p ∣ q-1 := by
  have hz : 0 < z := by omega
  have hg := Finset.sum_lt_sum (s := Finset.range p) (f := fun _ => (1:ℕ))
    (g := fun i => z^i * x^(p-1-i))
    (fun i _ => Nat.mul_pos (Nat.pow_pos hz) (Nat.pow_pos hx))
    (show ∃ i ∈ Finset.range p, 1 < z^i*x^(p-1-i) from by
      refine ⟨1, Finset.mem_range.mpr hp.one_lt, ?_⟩
      have h : 0 < x^(p-1-1) := by positivity
      rw [pow_one]
      nlinarith)
  have hg' : p < ∑ i ∈ Finset.range p, z^i * x^(p-1-i) := by simpa using hg
  have habs : (chordFactor (z:ℤ) (x:ℤ) p).natAbs =
      ∑ i ∈ Finset.range p, z^i * x^(p-1-i) := by
    unfold chordFactor
    norm_cast
  have big : p < (chordFactor ((z:ℤ)^(p^0)) ((x:ℤ)^(p^0)) p).natAbs := by
    simpa only [pow_zero,pow_one,habs] using hg'
  obtain ⟨q,qq,div,unit,order,cong⟩ := primitive_order_from_factor hp ho (hc.cast (R:=ℤ)) big
  simp only [Nat.zero_add,pow_one,Int.cast_natCast] at div unit order cong
  have le := Nat.pow_le_pow_left hlt.le p
  have qdiv : q ∣ z^p-x^p := by
    rw [← Int.natCast_dvd_natCast,Int.natCast_sub le]
    exact_mod_cast div
  refine ⟨q,qq,qdiv,?_,cong⟩
  intro old
  let : Fact q.Prime := ⟨qq⟩
  have equal := (ZMod.natCast_eq_zero_iff (z-x) q).mpr old
  rw [Nat.cast_sub hlt.le,sub_eq_zero] at equal
  have nx : (x:ZMod q) ≠ 0 := by
    intro zero
    have qx := (ZMod.natCast_eq_zero_iff x q).mp zero
    exact unit (by exact_mod_cast qx)
  rw [equal,mul_inv_cancel₀ nx,orderOf_one] at order
  exact hp.ne_one order.symm

/-- The count includes multiplicities in the exponent, and distinct primes in the chord. -/
theorem odd_chord_support_bound {z x d : ℕ} (hx : 0 < x) (hlt : x < z)
    (hc : z.Coprime x) (ho : Odd d) :
    (z-x).primeFactors.card + ArithmeticFunction.cardFactors d ≤
      (z^d-x^d).primeFactors.card := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases one : d = 1
    · simp [one]
    have dp := ho.pos
    let p := d.minFac
    have hp : p.Prime := Nat.minFac_prime one
    obtain ⟨k,hk⟩ := Nat.minFac_dvd d
    change d = p*k at hk
    have pk := hp.one_lt
    have kp : 0 < k := by by_contra! h; simp [Nat.le_zero.mp h] at hk; omega
    have klt : k < d := by nlinarith
    have od : Odd (p*k) := hk ▸ ho
    obtain ⟨po,ko⟩ := Nat.odd_mul.mp od
    have prior := ih k klt ko
    have hlt' := Nat.pow_lt_pow_left hlt kp.ne'
    have hr := fresh_chord_prime (Nat.pow_pos hx) hlt' ((hc.pow_left k).pow_right k) hp po
    obtain ⟨q,qq,dq,old,_⟩ := hr
    have h0 := (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hlt' hp.ne_zero)).ne'
    have mul := geom_sum₂_mul_of_ge hlt'.le p
    have incl := Nat.primeFactors_mono (show z^k-x^k ∣ (z^k)^p-(x^k)^p from
      mul ▸ dvd_mul_left _ _) h0
    have strict := Finset.ssubset_iff_subset_ne.mpr ⟨incl,by
      intro eq
      have mem := (Nat.mem_primeFactors.mpr ⟨qq,dq,h0⟩)
      rw [←eq] at mem
      exact old (Nat.mem_primeFactors.mp mem).2.1⟩
    have bound := Finset.card_lt_card strict
    rw [hk,Nat.mul_comm p k,pow_mul,pow_mul,ArithmeticFunction.cardFactors_mul kp.ne' hp.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hp]
    omega

/-- A common odd mark on opposite sides of the equation is paid for by
distinct prime factors of the remaining base. -/
theorem odd_chord_power_support {z x b d r : ℕ} (hx : 0 < x) (hlt : x < z)
    (hc : z.Coprime x) (ho : Odd d) (hr : 0 < r) (he : x^d+b^r=z^d) :
    (z-x).primeFactors.card + ArithmeticFunction.cardFactors d ≤ b.primeFactors.card := by
  have bound := odd_chord_support_bound hx hlt hc ho
  rw [show z^d-x^d=b^r by omega,Nat.primeFactors_pow b hr.ne'] at bound
  exact bound

end BealLayers.ChordSupport

namespace BealLayers.LocalGlobal

private theorem power_gap_height {C D r : ℕ} (dp : 0 < D) (dc : D < C) (rg : 2 ≤ r) :
    r*(C-D) < C^r-D^r := by
  have cp : 0 < C := by omega
  have gain := Finset.sum_lt_sum (s := Finset.range r) (f := fun _ => (1:ℕ))
    (g := fun j => C^j*D^(r-1-j))
    (fun j _ => Nat.mul_pos (pow_pos cp _) (pow_pos dp _))
    (show ∃ j ∈ Finset.range r, 1 < C^j*D^(r-1-j) from by
      refine ⟨1,Finset.mem_range.mpr (by omega),?_⟩
      rw [pow_one]
      have := pow_pos dp (r-1-1)
      nlinarith)
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul,mul_one] at gain
  rw [←geom_sum₂_mul_of_ge dc.le r]
  exact Nat.mul_lt_mul_of_pos_right gain (by omega)

/-- The product of the required local contact moduli already separates
every positive ordinary root of the other input from C. -/
theorem mixed_contact_no_integer_residue {A B C i j r : ℕ} (ap : 0 < A)
    (rg : 2 ≤ r) (eq : A^i+B^j=C^r) :
    ¬ ∃ D : ℕ, 0 < D ∧ D^r=B^j ∧ ∀ q ∈ A.primeFactors,
      D ≡ C [MOD q^(i*A.factorization q-r.factorization q)] := by
  rintro ⟨D,dp,root,res⟩
  have ai := pow_pos ap i
  have small : D^r < C^r := by omega
  have dc : D < C := lt_of_not_ge fun h => small.not_ge (Nat.pow_le_pow_left h r)
  have diff : C^r-D^r=A^i := by omega
  have rp : 0 < r := by omega
  have gap := Nat.sub_pos_of_lt dc
  have div : A^i ∣ r*(C-D) := (Nat.factorization_le_iff_dvd ai.ne' (Nat.mul_pos rp gap).ne').mp (by
    intro q
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    by_cases hit : q ∈ A.primeFactors
    · have qq := Nat.prime_of_mem_primeFactors hit
      have h := (qq.pow_dvd_iff_le_factorization gap.ne').mp
        ((Nat.modEq_iff_dvd' dc.le).mp (res q hit))
      rw [Nat.factorization_mul rp.ne' gap.ne',Finsupp.add_apply]
      omega
    · have zero : A.factorization q=0 := Finsupp.notMem_support_iff.mp (by simpa using hit)
      simp [zero])
  have upper := power_gap_height dp dc rg
  rw [diff] at upper
  exact upper.not_ge (Nat.le_of_dvd (Nat.mul_pos rp gap) div)

/-- For odd prime output degree, if the other summand has an ordinary
root, one input prime already separates that root from C modulo q. -/
theorem mixed_integer_root_fresh_chord {A B C D i j r : ℕ} (ap : 0 < A)
    (dp : 0 < D) (rr : r.Prime) (od : Odd r) (ac : A.Coprime C)
    (eq : A^i+B^j=C^r) (root : D^r=B^j) :
    ∃ q ∈ A.primeFactors, 2*r ∣ q-1 ∧ ¬ D ≡ C [MOD q] := by
  have ai := pow_pos ap i
  have small : D^r < C^r := by omega
  have dc : D < C := lt_of_not_ge fun h => small.not_ge (Nat.pow_le_pow_left h r)
  have diff : C^r-D^r=A^i := by omega
  have cd : C.Coprime D := by
    by_contra h
    obtain ⟨q,qq,qc,qd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have qa : q ∣ A^i := diff ▸ Nat.dvd_sub (qc.trans (dvd_pow_self C rr.ne_zero))
      (qd.trans (dvd_pow_self D rr.ne_zero))
    exact (Nat.not_coprime_of_dvd_of_dvd qq.one_lt (qq.dvd_of_dvd_pow qa) qc) ac
  obtain ⟨q,qq,hit,old,per⟩ := BealLayers.ChordSupport.fresh_chord_prime dp dc cd rr od
  rw [diff] at hit
  exact ⟨q,qq.mem_primeFactors (qq.dvd_of_dvd_pow hit) ap.ne',per,
    fun h => old ((Nat.modEq_iff_dvd' dc.le).mp h)⟩

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

private theorem digits_at_contact {q C : ℕ} [Fact q.Prime] {z : ℤ_[q]}
    (nz : z ≠ (C : ℤ_[q])) (k : ℕ) :
    PadicInt.toZModPow k z = (C : ZMod (q^k)) ↔ k ≤ (z-(C:ℤ_[q])).valuation := by
  rw [← map_natCast (PadicInt.toZModPow k), ← sub_eq_zero, ← map_sub,
    ← RingHom.mem_ker, PadicInt.ker_toZModPow]
  exact PadicInt.mem_span_pow_iff_le_valuation _ (sub_ne_zero.mpr nz) _

/-- The local root at C has precisely the stated common initial digits
with C. The next digit separates them. -/
theorem mixed_input_exact_digits {q A B C i j r : ℕ} [Fact q.Prime] (ap : 0 < A)
    (rp : 0 < r) (ac : A.Coprime C) (qa : q ∣ A) (eq : A^i+B^j=C^r)
    (margin : 2*r.factorization q < i*A.factorization q) :
    ∃! z : ℤ_[q], z^r=(B:ℤ_[q])^j ∧ ∀ k : ℕ,
      (PadicInt.toZModPow k z = (C : ZMod (q^k)) ↔ k ≤ i*A.factorization q-r.factorization q) := by
  obtain ⟨z,⟨root,nz,depth⟩,uniq⟩ := mixed_input_contact ap rp ac qa eq margin
  refine ⟨z,⟨root,fun k => (digits_at_contact nz k).trans (by omega)⟩,?_⟩
  rintro w ⟨wr,wd⟩
  have wn : w ≠ (C : ℤ_[q]) := by
    rintro rfl
    have bad := (wd (i*A.factorization q-r.factorization q+1)).mp (map_natCast _ _)
    omega
  have cut := fun k => ((digits_at_contact wn k).symm.trans (wd k))
  have h₁ := (cut (w-(C:ℤ_[q])).valuation).mp le_rfl
  have h₂ := (cut (i*A.factorization q-r.factorization q)).mpr le_rfl
  exact uniq w ⟨wr,wn,by omega⟩

/-- Every positive ordinary root fails one surviving input-prime
residue. At that prime the canonical p-adic root matches C and differs
from the ordinary root already at the specified finite precision. -/
theorem mixed_root_fails_contact_digits {A B C D i j r : ℕ} (ap : 0 < A)
    (dp : 0 < D) (ig : 3 ≤ i) (rr : r.Prime) (ac : A.Coprime C)
    (eq : A^i+B^j=C^r) (root : D^r=B^j) :
    ∃ q ∈ A.primeFactors, ∀ (_hq : Fact q.Prime),
      ∃ z : ℤ_[q], z^r=(B:ℤ_[q])^j ∧
        let k := i*A.factorization q-r.factorization q
        PadicInt.toZModPow k z = (C : ZMod (q^k)) ∧
        PadicInt.toZModPow k z ≠ (D : ZMod (q^k)) := by
  have fail : ¬ ∀ q ∈ A.primeFactors, D ≡ C [MOD q^(i*A.factorization q-r.factorization q)] :=
    fun h => mixed_contact_no_integer_residue ap rr.two_le eq ⟨D,dp,root,h⟩
  push Not at fail
  obtain ⟨q,hit,miss⟩ := fail
  refine ⟨q,hit,?_⟩
  intro hq
  obtain ⟨z,⟨zr,nz,depth⟩,_⟩ := mixed_prime_input_contact ap ig rr ac (Nat.dvd_of_mem_primeFactors hit) eq
  have matchC := (digits_at_contact nz (i*A.factorization q-r.factorization q)).mpr (by omega)
  exact ⟨z,zr,matchC,fun equal => miss (ZMod.natCast_eq_natCast_iff _ _ _ |>.mp (equal.symm.trans matchC))⟩

end BealLayers.LocalGlobal

namespace BealLayers.RootGluing

private theorem compatible_powers_injective {K : Type*} [CommGroupWithZero K] {a b : K}
    {j r : ℕ} (rp : 0<r) (co : j.Coprime r) (hr : a^r=b^r) (hj : a^j=b^j) :
    a=b := by
  by_cases zero : b=0
  · rw [zero,zero_pow rp.ne'] at hr
    exact (pow_eq_zero_iff rp.ne').mp hr |>.trans zero.symm
  · apply (div_eq_one_iff_eq zero).mp
    apply (pow_eq_one_iff_of_coprime co).mp
    exact ⟨by rw [div_pow,hj,div_self (pow_ne_zero _ zero)],
      by rw [div_pow,hr,div_self (pow_ne_zero _ zero)]⟩

/-- Compatible coprime powers in the p-adic integers have a unique common
base. The field Bézout root is integral since its positive r-th power is. -/
theorem padic_coprime_untwist {q j r : ℕ} [Fact q.Prime] {b z : ℤ_[q]}
    (rp : 0<r) (co : j.Coprime r) (eq : z^r=b^j) :
    ∃! w : ℤ_[q], w^r=b ∧ w^j=z := by
  have e : (b:ℚ_[q])^j=(z:ℚ_[q])^r := congrArg (fun x:ℤ_[q] => (x:ℚ_[q])) eq.symm
  obtain ⟨t,bp,zp⟩ := (pow_eq_pow_iff_of_coprime co).mp e
  have small : ‖t‖≤1 := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg t) zero_le_one rp.ne').mp
    simpa only [←norm_pow,←bp,one_pow] using (b.property : ‖(b:ℚ_[q])‖≤1)
  let w : ℤ_[q] := ⟨t,small⟩
  have wr : w^r=b := Subtype.ext bp.symm
  have wj : w^j=z := Subtype.ext zp.symm
  refine ⟨w,⟨wr,wj⟩,?_⟩
  rintro v ⟨vr,vj⟩
  apply Subtype.ext
  exact compatible_powers_injective rp co
    (congrArg (fun x:ℤ_[q] => (x:ℚ_[q])) (vr.trans wr.symm))
    (congrArg (fun x:ℤ_[q] => (x:ℚ_[q])) (vj.trans wj.symm))

/-- For a prescribed eleventh root of a fifth power the recovered root
satisfies the explicit Bézout identity w b⁴ = z⁹. -/
theorem padic_fifth_eleventh_untwist {q : ℕ} [Fact q.Prime] {b z : ℤ_[q]}
    (eq : z^11=b^5) : ∃! w : ℤ_[q], w^11=b ∧ w^5=z ∧ w*b^4=z^9 := by
  obtain ⟨w,⟨wr,wj⟩,unique⟩ := padic_coprime_untwist (by decide) (by decide) eq
  refine ⟨w,⟨wr,wj,?_⟩,fun v hv => unique v ⟨hv.1,hv.2.1⟩⟩
  rw [←wr,←wj]; ring

/-- For a prescribed eleventh root of a cube the explicit identity is w b = z⁴. -/
theorem padic_third_eleventh_untwist {q : ℕ} [Fact q.Prime] {b z : ℤ_[q]}
    (eq : z^11=b^3) : ∃! w : ℤ_[q], w^11=b ∧ w^3=z ∧ w*b=z^4 := by
  obtain ⟨w,⟨wr,wj⟩,unique⟩ := padic_coprime_untwist (by decide) (by decide) eq
  refine ⟨w,⟨wr,wj,?_⟩,fun v hv => unique v ⟨hv.1,hv.2.1⟩⟩
  rw [←wr,←wj]; ring

end BealLayers.RootGluing

namespace BealLayers.LocalGlobal

open BealLayers.RootGluing

private theorem untwist_contact_predicate {q j r : ℕ} [Fact q.Prime] {b : ℤ_[q]}
    (P : ℤ_[q] → Prop) (rp : 0<r) (co : j.Coprime r)
    (contact : ∃! z : ℤ_[q], z^r=b^j ∧ P z) :
    ∃! w : ℤ_[q], w^r=b ∧ P (w^j) := by
  obtain ⟨z,⟨zp,zpP⟩,hz⟩ := contact
  obtain ⟨w,⟨wr,wj⟩,hw⟩ := padic_coprime_untwist rp co zp
  refine ⟨w,⟨wr,wj ▸ zpP⟩,?_⟩
  rintro v ⟨vr,vp⟩
  exact hw v ⟨vr,hz (v^j) ⟨by rw [pow_right_comm,vr],vp⟩⟩

/-- A mixed power relation singles out a local r-th root of the input
base through the exact valuation of its j-th power's displacement from C. -/
theorem mixed_input_untwisted_contact {q A B C i j r : ℕ} [Fact q.Prime]
    (ap : 0<A) (rp : 0<r) (co : j.Coprime r) (ac : A.Coprime C) (qa : q∣A)
    (eq : A^i+B^j=C^r) (margin : 2*r.factorization q < i*A.factorization q) :
    ∃! w : ℤ_[q], w^r=(B:ℤ_[q]) ∧ w^j ≠ (C:ℤ_[q]) ∧
      (w^j-(C:ℤ_[q])).valuation+r.factorization q=i*A.factorization q := by
  exact untwist_contact_predicate _ rp co (mixed_input_contact ap rp ac qa eq margin)

/-- With prime output exponent, contact and its unique untwisting hold
at every prime of the first input. -/
theorem mixed_prime_input_untwisted_contact {q A B C i j r : ℕ} [Fact q.Prime]
    (ap : 0<A) (ig : 3 ≤ i) (rr : r.Prime) (co : j.Coprime r) (ac : A.Coprime C)
    (qa : q∣A) (eq : A^i+B^j=C^r) :
    ∃! w : ℤ_[q], w^r=(B:ℤ_[q]) ∧ w^j ≠ (C:ℤ_[q]) ∧
      (w^j-(C:ℤ_[q])).valuation+r.factorization q=i*A.factorization q := by
  exact untwist_contact_predicate _ rr.pos co (mixed_prime_input_contact ap ig rr ac qa eq)

/-- Both orientations for the mixed signature (3,5,11), including the
place 11. These are exact local roots of B and A respectively. -/
theorem cube_fifth_eleventh_untwisted_contacts {q A B C : ℕ} [Fact q.Prime]
    (ap : 0<A) (bp : 0<B) (ac : A.Coprime C) (bc : B.Coprime C) (eq : A^3+B^5=C^11) :
    (q∣A → ∃! w : ℤ_[q], w^11=(B:ℤ_[q]) ∧ w^5≠(C:ℤ_[q]) ∧
      (w^5-(C:ℤ_[q])).valuation+Nat.factorization 11 q=3*A.factorization q) ∧
    (q∣B → ∃! w : ℤ_[q], w^11=(A:ℤ_[q]) ∧ w^3≠(C:ℤ_[q]) ∧
      (w^3-(C:ℤ_[q])).valuation+Nat.factorization 11 q=5*B.factorization q) := by
  exact ⟨fun qa => mixed_prime_input_untwisted_contact ap (by decide) (by decide) (by decide) ac qa eq,
    fun qb => mixed_prime_input_untwisted_contact bp (by decide) (by decide) (by decide) bc qb
      ((Nat.add_comm _ _).trans eq)⟩

end BealLayers.LocalGlobal

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H1_R2.H2 := by
  classical
  intro A B C ap bp cp ac eq
  have bc : B.Coprime C := by
    apply Nat.coprime_of_dvd'
    intro q qq qb qc
    have div : q∣C^11-B^5 := Nat.dvd_sub
      (dvd_pow qc (by decide : 11≠0)) (dvd_pow qb (by decide : 5≠0))
    rw [←eq,Nat.add_sub_cancel] at div
    exact ((Nat.not_coprime_of_dvd_of_dvd qq.one_lt (qq.dvd_of_dvd_pow div) qc) ac).elim
  have rev : B^5+A^3=C^11 := (Nat.add_comm _ _).trans eq
  have orderle {q:ℕ} (qq:q.Prime) : (11:ℕ).factorization q≤1 := by
    by_cases h : q=11
    · subst q; simp [(by decide : Nat.Prime 11).factorization_self]
    · rw [Nat.factorization_eq_zero_of_not_dvd (fun d => h ((Nat.prime_dvd_prime_iff_eq qq
        (by decide : Nat.Prime 11)).mp d))]
      omega
  constructor
  · refine ⟨?_,BealLayers.LocalGlobal.mixed_contact_no_integer_residue ap (by decide : 2≤11) eq,?_⟩
    · intro q hit hq
      have qa := Nat.dvd_of_mem_primeFactors hit
      have ord := hq.out.factorization_pos_of_dvd ap.ne' qa
      have low := orderle hq.out
      exact ⟨BealLayers.LocalGlobal.mixed_input_exact_digits ap (by decide : 0<11) ac qa eq (by omega),
        BealLayers.LocalGlobal.mixed_prime_input_untwisted_contact ap (by decide : 3≤3)
          (by decide : Nat.Prime 11) (by decide : Nat.Coprime 5 11) ac qa eq⟩
    · intro D dp root
      exact BealLayers.LocalGlobal.mixed_integer_root_fresh_chord ap dp
        (by decide : Nat.Prime 11) (by decide : Odd 11) ac eq root
  · refine ⟨?_,BealLayers.LocalGlobal.mixed_contact_no_integer_residue bp (by decide : 2≤11) rev,?_⟩
    · intro q hit hq
      have qb := Nat.dvd_of_mem_primeFactors hit
      have ord := hq.out.factorization_pos_of_dvd bp.ne' qb
      have low := orderle hq.out
      exact ⟨BealLayers.LocalGlobal.mixed_input_exact_digits bp (by decide : 0<11) bc qb rev (by omega),
        BealLayers.LocalGlobal.mixed_prime_input_untwisted_contact bp (by decide : 3≤5)
          (by decide : Nat.Prime 11) (by decide : Nat.Coprime 3 11) bc qb rev⟩
    · intro D dp root
      exact BealLayers.LocalGlobal.mixed_integer_root_fresh_chord bp dp
        (by decide : Nat.Prime 11) (by decide : Odd 11) bc rev root
