import OMAReductions.R_Erdos288_erdos_288_variants_i2_card_eq_1_R3
import Mathlib.NumberTheory.Chebyshev
import Mathlib

/-! Exact upper-prime square congruences for the Erdős 288 endpoint criterion.
Credit: @ordinarybob. The merged parent supplies the original harmonic residue.
The proof here removes that sum, confines candidate denominators to one residue
class modulo P squared, and identifies the finite initial passing endpoints. -/
/-! An exact prime-square congruence formulation for the Erdős 288 endpoint filter. -/
open Finset
namespace OMA.HarmonicEndpoint

theorem divides_lcm {j b : ℕ} (h : j ∈ Finset.Icc 1 b) : j ∣ Nat.lcmUpto b :=
  Finset.dvd_lcm h

theorem upper_prime_exact {p b : ℕ} (hp : p.Prime) (hi : b/2 < p) (hb : p ≤ b) :
    p ∣ Nat.lcmUpto b ∧ ¬p ∣ Nat.lcmUpto b / p := by
  have pd := divides_lcm (Finset.mem_Icc.mpr ⟨hp.one_le,hb⟩)
  refine ⟨pd,?_⟩
  intro bad
  have p2 : p^2 ∣ Nat.lcmUpto b := by
    simpa [sq] using (Nat.dvd_div_iff_mul_dvd pd).mp bad
  have fac := (hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero b)).mp p2
  rw [Nat.factorization_lcmUpto b hp] at fac
  have log1 : p.log b=1 := Nat.log_eq_of_pow_le_of_lt_pow (by simpa using hb) (by
    have h2 := hp.two_le
    have lt : b < 2*p := by omega
    simpa only [one_add_one_eq_two,sq] using lt.trans_le (Nat.mul_le_mul_right p h2))
  omega

theorem harmonic_mod {p b : ℕ} (hp : p.Prime) (hi : b/2 < p) (hb : p ≤ b) :
    (∑ j ∈ Finset.Icc 1 b, Nat.lcmUpto b / j) ≡ Nat.lcmUpto b / p [MOD p] := by
  have old := (upper_prime_exact hp hi hb).1
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_sum]
  apply Finset.sum_eq_single_of_mem p (Finset.mem_Icc.mpr ⟨hp.one_le,hb⟩)
  intro j hj ne
  have jd := divides_lcm hj
  have pj : ¬ p ∣ j := by
    rintro ⟨k,eq⟩
    have bounds := Finset.mem_Icc.mp hj
    by_cases one : k=1
    · simp [one] at eq; exact ne eq
    · have two : 2 ≤ k := by
        by_contra! low
        have zero : k=0 := by omega
        simp [zero] at eq; omega
      have ge := Nat.mul_le_mul_left p two
      omega
  have divs : p ∣ (Nat.lcmUpto b / j)*j := by rw [Nat.div_mul_cancel jd]; exact old
  exact (ZMod.natCast_eq_zero_iff _ _).mpr ((hp.dvd_mul.mp divs).resolve_right pj)

theorem squares_iff_single {p L d v : ℕ} (hp : p.Prime) (one : p ∣ L) (exact1 : ¬ p ∣ L/p)
    (prod : L=v*d) : p ∣ v+L/p ↔ p^2 ∣ d+p := by
  constructor
  · intro sum
    have nv : ¬p ∣ v := by
      intro pv
      apply exact1
      exact (Nat.dvd_add_iff_right pv).mpr sum
    have divd : p ∣ d := (hp.dvd_mul.mp (prod ▸ one)).resolve_left nv
    obtain ⟨k,hk⟩ := divd
    have lform : L = v*k*p := by rw [prod,hk]; ring
    have divL : L/p=v*k := by rw [lform,Nat.mul_div_cancel _ hp.pos]
    rw [divL] at sum
    have fact : p ∣ v*(k+1) := by simpa [Nat.mul_add,add_comm] using sum
    obtain ⟨w,hw⟩ := (hp.dvd_mul.mp fact).resolve_left nv
    refine ⟨w,?_⟩
    calc d+p=p*(k+1) := by rw [hk]; ring
         _ = p^2*w := by rw [hw]; ring
  · rintro ⟨w,hw⟩
    have pk : p ∣ d+p := ⟨p*w,by rw [hw]; ring⟩
    obtain ⟨k,hk⟩ := (Nat.dvd_add_iff_left (dvd_refl p)).mpr pk
    have eq : p*(k+1)=p*(p*w) := by calc
      p*(k+1)=d+p := by rw [hk]; ring
      _ = p*(p*w) := by rw [hw]; ring
    have kw := Nat.eq_of_mul_eq_mul_left hp.pos eq
    have lform : L=v*k*p := by rw [prod,hk]; ring
    have divL : L/p=v*k := by rw [lform,Nat.mul_div_cancel _ hp.pos]
    refine ⟨v*w,?_⟩
    rw [divL]
    calc v+v*k=v*(k+1) := by ring
         _ = p*(v*w) := by rw [kw]; ring

theorem prod_primes_dvd (T : Finset ℕ) {a : ℕ}
    (prime : ∀ p ∈ T, p.Prime) (all : ∀ p ∈ T, p ∣ a) : (∏ p ∈ T,p) ∣ a := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    rw [Finset.prod_insert hp]
    have old (q : ℕ) (hq : q ∈ T) := prime q (Finset.mem_insert_of_mem hq)
    have pp := prime p (Finset.mem_insert_self _ _)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes pp (old q hq)).mpr (by rintro rfl; exact hp hq)
    · exact all p (Finset.mem_insert_self _ _)
    · exact ih old (fun q hq => all q (Finset.mem_insert_of_mem hq))

theorem divisor_criterion (b U : ℕ) (T : Finset ℕ)
    (top : ∀ p ∈ T, p.Prime ∧ b/2 < p ∧ p ≤ b) :
    let L := Nat.lcmUpto b
    let P := ∏ p ∈ T,p
    let A := ∑ j ∈ Finset.Icc 1 b, L/j
    let s := ((P-1)*A)%P
    (0 < s ∧ s ∣ L ∧ U*s ≤ L) ↔
      ∃ d : ℕ, d ∣ L ∧ U ≤ d ∧ L < P*d ∧ ∀ p ∈ T, p^2 ∣ d+p := by
  let L := Nat.lcmUpto b
  let P := ∏ p ∈ T,p
  let A := ∑ j ∈ Finset.Icc 1 b,L/j
  let s := ((P-1)*A)%P
  change (0 < s ∧ s ∣ L ∧ U*s ≤ L) ↔ ∃ d : ℕ, d ∣ L ∧ U ≤ d ∧ L < P*d ∧ ∀ p ∈ T, p^2 ∣ d+p
  have Lpos : 0 < L := Nat.lcmUpto_pos b
  have Ppos : 0 < P := Finset.prod_pos (fun p h => (top p h).1.pos)
  have sSmall : s < P := Nat.mod_lt _ Ppos
  have eq : (P-1)*A+A=P*A := by
    calc (P-1)*A+A=((P-1)+1)*A := by ring
         _ = P*A := by rw [show P-1+1=P by omega]
  have total : P ∣ s+A := by
    apply Nat.modEq_zero_iff_dvd.mp
    calc s+A ≡ (P-1)*A+A [MOD P] := (Nat.mod_modEq _ P).add_right A
         _ = P*A := eq
         _ ≡ 0 [MOD P] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have equiv (v d : ℕ) (h : L=v*d) (p : ℕ) (mem : p ∈ T) : p ∣ v+A ↔ p^2 ∣ d+p := by
    obtain ⟨pp,hi,le⟩ := top p mem
    obtain ⟨one,exact1⟩ := upper_prime_exact pp hi le
    have modA : A ≡ L/p [MOD p] := harmonic_mod pp hi le
    have zm := modA.add_left v
    have same : p ∣ v+A ↔ p ∣ v+L/p := by
      rw [←Nat.modEq_zero_iff_dvd,←Nat.modEq_zero_iff_dvd]
      exact ⟨fun a => zm.symm.trans a,fun a => zm.trans a⟩
    exact same.trans (squares_iff_single pp one exact1 h)
  constructor
  · rintro ⟨pos,⟨d,h⟩,size⟩
    have dp : 0 < d := by by_contra! z; simp [show d=0 by omega] at h; omega
    refine ⟨d,⟨s,by rw [h,mul_comm]⟩,?_,?_,fun p hp => (equiv s d h p hp).mp ?_⟩
    · rw [h,mul_comm s d] at size
      exact Nat.le_of_mul_le_mul_right size pos
    · rw [h]; exact Nat.mul_lt_mul_of_pos_right sSmall dp
    · exact (Finset.dvd_prod_of_mem (fun q : ℕ => q) hp).trans total
  · rintro ⟨d,⟨v,h'⟩,ud,small,cgs⟩
    have h : L=v*d := by rw [h',mul_comm]
    have vp : 0 < v := by by_contra! z; simp [show v=0 by omega] at h; omega
    have vl : v < P := by rw [h] at small; exact Nat.lt_of_mul_lt_mul_right small
    have all : P ∣ v+A := prod_primes_dvd T (fun p hp => (top p hp).1)
      (fun p hp => (equiv v d h p hp).mpr (cgs p hp))
    have con : v ≡ s [MOD P] := Nat.ModEq.add_right_cancel' A
      ((Nat.modEq_zero_iff_dvd.mpr all).trans (Nat.modEq_zero_iff_dvd.mpr total).symm)
    have vs : v=s := (Nat.mod_eq_of_lt vl).symm.trans (con.trans (Nat.mod_eq_of_lt sSmall))
    refine ⟨vs ▸ vp,⟨d,vs ▸ h⟩,?_⟩
    rw [←vs,h,mul_comm v d]
    exact Nat.mul_le_mul_right v ud
end OMA.HarmonicEndpoint

open Finset
namespace OMA.HarmonicEndpoint

theorem derivative_mod (T : Finset ℕ) (pr : ∀ p ∈ T,p.Prime) {p : ℕ} (hp : p ∈ T) :
    let P := ∏ q ∈ T,q
    (∑ q ∈ T,P/q) ≡ P/p [MOD p] := by
  let P := ∏ q ∈ T,q
  have pd : p ∣ P := Finset.dvd_prod_of_mem (fun q : ℕ => q) hp
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_sum]
  apply Finset.sum_eq_single_of_mem p hp
  intro q hq neq
  have qd : q ∣ P := Finset.dvd_prod_of_mem (fun a : ℕ => a) hq
  have pq : ¬p ∣ q := (pr p hp).coprime_iff_not_dvd.mp
    ((Nat.coprime_primes (pr p hp) (pr q hq)).mpr neq.symm)
  have divs : p ∣ (P/q)*q := by rw [Nat.div_mul_cancel qd]; exact pd
  exact (ZMod.natCast_eq_zero_iff _ _).mpr (((pr p hp).dvd_mul.mp divs).resolve_right pq)

theorem denominator_form (T : Finset ℕ) (pr : ∀ p ∈ T,p.Prime) (d : ℕ) :
    let P := ∏ q ∈ T,q
    let D := ∑ q ∈ T,P/q
    (∀ p ∈ T,p^2 ∣ d+p) ↔ ∃ h : ℕ, d=P*h ∧ P ∣ 1+h*D := by
  let P := ∏ q ∈ T,q
  let D := ∑ q ∈ T,P/q
  change (∀ p ∈ T,p^2 ∣ d+p) ↔ ∃ h : ℕ, d=P*h ∧ P ∣ 1+h*D
  have localEquiv (h : ℕ) (dh : d=P*h) (p : ℕ) (hp : p ∈ T) :
      p^2 ∣ d+p ↔ p ∣ 1+h*D := by
    have pd : p ∣ P := Finset.dvd_prod_of_mem (fun q : ℕ => q) hp
    have eq : d+p=p*(1+h*(P/p)) := by
      rw [dh, mul_add, mul_one]
      calc P*h+p=(P/p*p)*h+p := by rw [Nat.div_mul_cancel pd]
           _ = _ := by ring
    have near : p^2 ∣ d+p ↔ p ∣ 1+h*(P/p) := by
      rw [eq,sq,Nat.mul_dvd_mul_iff_left (pr p hp).pos]
    have hd : D ≡ P/p [MOD p] := derivative_mod T pr hp
    have congr := (hd.mul_left h).add_left 1
    rw [near,←Nat.modEq_zero_iff_dvd,←Nat.modEq_zero_iff_dvd]
    exact ⟨fun e => congr.trans e, fun e => congr.symm.trans e⟩
  constructor
  · intro squares
    have product : P ∣ d := prod_primes_dvd T pr (fun p hp => by
      have divs : p ∣ d+p := (dvd_pow_self p (by decide : 2 ≠ 0)).trans (squares p hp)
      exact (Nat.dvd_add_iff_left (dvd_refl p)).mpr divs)
    obtain ⟨h,dh⟩ := product
    exact ⟨h,dh,prod_primes_dvd T pr (fun p hp => (localEquiv h dh p hp).mp (squares p hp))⟩
  · rintro ⟨h,dh,all⟩ p hp
    exact (localEquiv h dh p hp).mpr ((Finset.dvd_prod_of_mem (fun q : ℕ => q) hp).trans all)

theorem square_residue_unique (T : Finset ℕ) (pr : ∀ p ∈ T,p.Prime) (d f : ℕ)
    (hd : ∀ p ∈ T,p^2 ∣ d+p) (hf : ∀ p ∈ T,p^2 ∣ f+p) :
    d ≡ f [MOD (∏ p ∈ T,p)^2] := by
  have forward {x y : ℕ} (xy : x ≤ y)
      (xx : ∀ p ∈ T,p^2 ∣ x+p) (yy : ∀ p ∈ T,p^2 ∣ y+p) :
      x ≡ y [MOD (∏ p ∈ T,p)^2] := by
    apply (Nat.modEq_iff_dvd' xy).mpr
    have all (p : ℕ) (hp : p ∈ T) : p^2 ∣ y-x := by
      simpa [Nat.add_sub_add_right] using Nat.dvd_sub (yy p hp) (xx p hp)
    have prod (S : Finset ℕ) (sub : S ⊆ T) : (∏ p ∈ S,p)^2 ∣ y-x := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert p S ne ih =>
        have ps := sub (Finset.mem_insert_self p S)
        have st : S ⊆ T := fun _ h => sub (Finset.mem_insert_of_mem h)
        rw [Finset.prod_insert ne,mul_pow]
        apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (all p ps) (ih st)
        apply Nat.Coprime.pow
        apply Nat.coprime_prod_right_iff.mpr
        intro q hq
        exact (Nat.coprime_primes (pr p ps) (pr q (st hq))).mpr (by rintro rfl; exact ne hq)
    exact prod T Finset.Subset.rfl
  rcases le_total d f with df|fd
  · exact forward df hd hf
  · exact (forward fd hf hd).symm
end OMA.HarmonicEndpoint

open Finset
namespace OMA.HarmonicEndpoint
theorem verified_initial_endpoints : ∀ z : Fin 97,
    let b := z.val
    (let L := Nat.lcmUpto b
      let P := ∏ p ∈ (Finset.Ioc (b/2) b).filter Nat.Prime,p
      let U := ∏ p ∈ (Finset.Ioc (b/3) b).filter Nat.Prime,p
      let A := ∑ j ∈ Finset.Icc 1 b,L/j
      let s := ((P-1)*A)%P
      0 < s ∧ s ∣ L ∧ U*s ≤ L) ↔ b ∈ ({2,3,4,6,10,14,15,16} : Finset ℕ) := by
  decide +kernel
end OMA.HarmonicEndpoint


namespace OMA.R_Erdos288_erdos_288_variants_i2_card_eq_1_R3_H2_R1
open Finset

/-- When L is smaller than P squared, at most one denominator in [1,L] can pass.
The multiplier h is then strictly smaller than P. -/
def H1 : Prop :=
  ∃ K : ℕ+, ∀ b : ℕ+, 96 < (b:ℕ) →
    let z : ℕ := b
    let L := Nat.lcmUpto z
    let T := (Finset.Ioc (z/2) z).filter Nat.Prime
    let P := ∏ p ∈ T,p
    let U := ∏ p ∈ (Finset.Ioc (z/3) z).filter Nat.Prime,p
    let D := ∑ p ∈ T,P/p
    L < P^2 → ∀ h : ℕ, 0 < h → h < P → P*h ∣ L → U ≤ P*h → L < P*(P*h) → P ∣ 1+h*D → b ≤ K

/-- For larger L, potential denominators remain in a single class modulo P squared. -/
def H2 : Prop :=
  ∃ K : ℕ+, ∀ b : ℕ+, 96 < (b:ℕ) →
    let z : ℕ := b
    let L := Nat.lcmUpto z
    let T := (Finset.Ioc (z/2) z).filter Nat.Prime
    let P := ∏ p ∈ T,p
    let U := ∏ p ∈ (Finset.Ioc (z/3) z).filter Nat.Prime,p
    let D := ∑ p ∈ T,P/p
    P^2 ≤ L → ∀ h : ℕ, 0 < h → P*h ∣ L → U ≤ P*h → L < P*(P*h) → P ∣ 1+h*D → b ≤ K

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_variants_i2_card_eq_1_R3.H2 := by
  rintro ⟨K1,one⟩ ⟨K2,two⟩
  refine ⟨max 96 (max K1 K2),?_⟩
  intro b
  let z : ℕ := b
  let L := Nat.lcmUpto z
  let T := (Finset.Ioc (z/2) z).filter Nat.Prime
  let P := ∏ p ∈ T,p
  let U := ∏ p ∈ (Finset.Ioc (z/3) z).filter Nat.Prime,p
  let A := ∑ j ∈ Finset.Icc 1 z,L/j
  let D := ∑ p ∈ T,P/p
  let s := ((P-1)*A)%P
  change 0 < s → s ∣ L → U*s ≤ L → _
  intro hs dv small
  by_cases early : (b:ℕ) ≤ 96
  · exact (show b ≤ (96:ℕ+) from early).trans (le_max_left _ _)
  have late : 96 < (b:ℕ) := by omega
  have top (p : ℕ) (hp : p ∈ T) : p.Prime ∧ z/2 < p ∧ p ≤ z := by
    obtain ⟨bounds,prime⟩ := Finset.mem_filter.mp hp
    exact ⟨prime,Finset.mem_Ioc.mp bounds⟩
  obtain ⟨d,ld,ud,up,cgs⟩ :=
    (OMA.HarmonicEndpoint.divisor_criterion z U T top).mp ⟨hs,dv,small⟩
  obtain ⟨h,dh,con⟩ :=
    (OMA.HarmonicEndpoint.denominator_form T (fun p hp => (top p hp).1) d).mp cgs
  change d=P*h at dh
  change P ∣ 1+h*D at con
  change d ∣ L at ld
  change L < P*d at up
  subst d
  have pp : 0 < P := Finset.prod_pos (fun p hp => (top p hp).1.pos)
  have lp : 0 < L := Nat.lcmUpto_pos z
  have pos : 0 < h := by by_contra! bad; simp [show h=0 by omega] at up
  by_cases case1 : L < P^2
  · have lt : P*h < P*P := (Nat.le_of_dvd lp ld).trans_lt (by simpa [sq] using case1)
    have hh : h < P := Nat.lt_of_mul_lt_mul_left lt
    have bound := one b late case1 h pos hh ld ud up con
    exact bound.trans ((le_max_left _ _).trans (le_max_right _ _))
  · have bound := two b late (le_of_not_gt case1) h pos ld ud up con
    exact bound.trans ((le_max_right _ _).trans (le_max_right _ _))
end OMA.R_Erdos288_erdos_288_variants_i2_card_eq_1_R3_H2_R1
