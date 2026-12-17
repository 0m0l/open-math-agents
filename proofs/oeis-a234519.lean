import OMAStatements.S_oeis_a234519
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.List.Dedup
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic

namespace SigmaRootEnumAudit

def rootLoop (r u : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f+1, lo, hi =>
    if lo+1 ≥ hi then lo
    else
      let m := (lo+hi)/2
      if m^r ≤ u then rootLoop r u f m hi else rootLoop r u f lo m

def root (r u X : Nat) : Nat := rootLoop r u (Nat.log2 (X+1)+2) 0 (X+1)

def smooth : List Nat → Nat → List Nat
  | [], B => if 1 ≤ B then [1] else []
  | p::ps, B =>
    (List.range (Nat.log p B+1)).flatMap fun i =>
      let a := p^i
      (smooth ps (B/a)).map (a*·)

def phi (q l : Nat) : Nat := (List.range (l-1)).foldl (fun c _ => c*q+1) 1

theorem rootLoop_spec {q r u} (h₀ : q^r ≤ u) (h₁ : u < (q+1)^r) :
    ∀ f lo hi, lo ≤ q → q < hi → hi-lo ≤ 2^f → rootLoop r u f lo hi = q := by
  intro f
  induction f with
  | zero =>
    intro lo hi hL hH hW
    simp [rootLoop] at *
    omega
  | succ f ih =>
    intro lo hi hL hH hW
    rw [rootLoop]
    split
    · omega
    · dsimp
      have hwidth : hi-lo ≤ 2^f*2 := by simpa [pow_succ] using hW
      let m := (lo+hi)/2
      change (if m^r ≤ u then rootLoop r u f m hi else rootLoop r u f lo m) = q
      have hML : m-lo ≤ 2^f := by dsimp [m]; omega
      have hMH : hi-m ≤ 2^f := by dsimp [m]; omega
      split
      · rename_i hm
        apply ih _ _ _ hH hMH
        by_contra! h
        have HH := Nat.pow_le_pow_left (show q+1 ≤ m by omega) r
        omega
      · rename_i hm
        apply ih _ _ hL _ hML
        by_contra! h
        have HH := Nat.pow_le_pow_left h r
        omega

theorem root_spec {q r u X : Nat} (hX : q ≤ X)
    (h₀ : q^r ≤ u) (h₁ : u < (q+1)^r) : root r u X = q := by
  unfold root
  apply rootLoop_spec h₀ h₁ _ _ _ (Nat.zero_le _) (by omega)
  have hm := Nat.lt_pow_succ_log_self (b:=2) (by decide) (X+1)
  rw [← Nat.log2_eq_log_two] at hm
  rw [Nat.sub_zero]
  exact hm.le.trans (Nat.pow_le_pow_right (by decide) (by omega))

def powerProduct (a : Nat→Nat) (ps : List Nat) : Nat := (ps.map fun p => p^(a p)).prod

private theorem powerProduct_pos (a : Nat→Nat) (ps : List Nat)
    (hps : ∀ p ∈ ps, 1 < p) : 0 < powerProduct a ps := by
  induction ps with
  | nil => simp [powerProduct]
  | cons p ps ih =>
    have hp : 0 < p := Nat.zero_lt_one.trans (hps p (by simp))
    exact Nat.mul_pos (Nat.pow_pos hp) (ih (by intro q hq; exact hps q (by simp [hq])))

theorem mem_smooth_of_powerProduct (a : Nat→Nat) (ps : List Nat) (B : Nat)
    (hps : ∀ p ∈ ps, 1 < p) (hB : powerProduct a ps ≤ B) : powerProduct a ps ∈ smooth ps B := by
  induction ps generalizing B with
  | nil =>
    have h : 1 ≤ B := hB
    simp [smooth,powerProduct,h]
  | cons p ps ih =>
    have hp : 1 < p := hps p (by simp)
    have htail : ∀ q ∈ ps, 1 < q := by
      intro q hq
      exact hps q (by simp [hq])
    have ht := powerProduct_pos a ps htail
    have hn : p^(a p) * powerProduct a ps ≤ B := hB
    have hpb : p^(a p) ≤ B := by
      exact (Nat.le_mul_of_pos_right _ ht).trans hn
    have hi := Nat.le_log_of_pow_le hp hpb
    have hts : powerProduct a ps ≤ B/(p^(a p)) := by
      exact (Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.zero_lt_one.trans hp))).2
        (by simpa [Nat.mul_comm] using hn)
    have he := ih _ htail hts
    simp only [smooth,List.mem_flatMap,List.mem_range,List.mem_map]
    refine ⟨a p, by omega, powerProduct a ps, he, rfl⟩

theorem phi_succ (q l : Nat) (h : 0 < l) : phi q (l+1) = phi q l*q+1 := by
  have e : l+1-1=(l-1)+1 := by omega
  unfold phi
  rw [e,List.range_succ,List.foldl_append]
  rfl

theorem phi_pow_bounds (q t : Nat) (hq : 2 ≤ q) :
    q^t ≤ phi q (t+1) ∧ phi q (t+1) < 2*q^t := by
  induction t with
  | zero => norm_num [phi]
  | succ t ih =>
    rw [phi_succ q (t+1) (by omega),pow_succ]
    have qpos : 0 < q := by omega
    constructor
    · exact (Nat.mul_le_mul_right _ ih.1).trans (Nat.le_succ _)
    · have H : (phi q (t+1)+1)*q ≤ (2*q^t)*q := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul,one_mul,Nat.mul_assoc] at H
      omega

private theorem phi_extend (q t : Nat) : phi q (t+2)=q^(t+1)+phi q (t+1) := by
  induction t with
  | zero => norm_num [phi]
  | succ t ih =>
    calc
      phi q (t+1+2) = phi q (t+2)*q+1 := by
        rw [show t+1+2=t+2+1 by omega,phi_succ q (t+2) (by omega)]
      _ = (q^(t+1)+phi q (t+1))*q+1 := by rw [ih]
      _ = q^(t+1+1)+phi q (t+1+1) := by
        rw [pow_succ,phi_succ q (t+1) (by omega)]
        ring

theorem phi_prefix_root (q r X : Nat) (hq : 2 ≤ q) (hr : 2 ≤ r) (hX : q ≤ X) :
    root r (phi q (r+1)) X = q := by
  apply root_spec hX (phi_pow_bounds q r hq).1
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hr
  have L : phi q (r+1)=q^r + phi q r := by
    have H := phi_extend q (r-1)
    rwa [show r-1+2=r+1 by omega,show r-1+1=r by omega] at H
  have hb := (phi_pow_bounds q (r-1) hq).2
  rw [show r-1+1=r by omega] at hb
  rw [L]
  have hP : q^r+2*q^(r-1) ≤ (q+1)^r := by
    rw [hs]
    have e : 2+s-1 = 1+s := by omega
    rw [e,pow_add,pow_add,pow_add,pow_one]
    have hQ : q^s ≤ (q+1)^s := Nat.pow_le_pow_left (by omega) _
    calc q^2*q^s+2*(q*q^s) = (q^2+2*q)*q^s := by ring
         _ ≤ (q+1)^2*(q+1)^s := Nat.mul_le_mul (by nlinarith) hQ
  omega


open Finset
open scoped BigOperators

theorem phi_eq_sum (q l : ℕ) : phi q l = if l=0 then 1 else ∑ i ∈ Finset.range l,q^i := by
  cases l with
  | zero => simp [phi]
  | succ t =>
    induction t with
    | zero => simp [phi]
    | succ t ih =>
      rw [if_neg (by omega)] at ih ⊢
      calc
        phi q (t+1+1) = q^(t+1)+phi q (t+1) := phi_extend q t
        _ = q^(t+1)+∑ i ∈ Finset.range (t+1),q^i := by rw [ih]
        _ = ∑ i ∈ Finset.range (t+1+1),q^i := by
          conv_rhs => rw [Finset.sum_range_succ]
          ac_rfl

theorem phi_sq_lower (q l : ℕ) (hq : 2 ≤ q) (hl : 2 ≤ l) : l < phi q l := by
  rw [phi_eq_sum,if_neg (by omega)]
  have H : (∑ _i ∈ Finset.range l,(1:ℕ)) < (∑ i ∈ Finset.range l,q^i) := by
    apply Finset.sum_lt_sum
    · intro i hi
      exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
    · exact ⟨1,Finset.mem_range.mpr (by omega),by simpa using (show 1 < q by omega)⟩
  simpa using H

theorem phi_strict_mono (l : ℕ) (hl : 2 ≤ l) :
    StrictMono fun q => phi q l := by
  intro x y h
  change phi x l < phi y l
  rw [phi_eq_sum x,phi_eq_sum y,if_neg (by omega),if_neg (by omega)]
  apply Finset.sum_lt_sum
  · intro i hi
    exact Nat.pow_le_pow_left h.le _
  · exact ⟨1,Finset.mem_range.mpr (by omega),by simpa using h⟩

theorem phi_dvd_geom_sum {q l a : ℕ} (hl : l.Prime) (hd : l ∣ a) :
    phi q l ∣ ∑ i ∈ Finset.range a,q^i := by
  letI : Fact l.Prime := ⟨hl⟩
  have H := Polynomial.cyclotomic_dvd_geom_sum_of_dvd ℤ hd hl.ne_one
  have H' := map_dvd (Polynomial.evalRingHom (q : ℤ)) H
  change Polynomial.eval (q:ℤ) (Polynomial.cyclotomic l ℤ) ∣
    Polynomial.eval (q:ℤ) (∑ i ∈ Finset.range a,(Polynomial.X : Polynomial ℤ)^i) at H'
  simp only [Polynomial.cyclotomic_prime,Polynomial.eval_finsetSum,
    Polynomial.eval_pow,Polynomial.eval_X] at H'
  rw [phi_eq_sum,if_neg hl.ne_zero]
  exact_mod_cast H'

theorem phi_dvd_sigma_factor {n q : ℕ} (hn : n ≠ 0) (hq : q ∈ n.primeFactors) :
    ∃ l : ℕ, l.Prime ∧ phi q l ∣ ArithmeticFunction.sigma 1 n := by
  have hF : 0 < n.factorization q := by
    simpa only [← Nat.support_factorization, Finsupp.mem_support_iff, Nat.pos_iff_ne_zero] using hq
  let a := n.factorization q + 1
  have ha : a ≠ 1 := by dsimp [a]; omega
  let l := a.minFac
  have hl : l.Prime := Nat.minFac_prime ha
  refine ⟨l,hl,(phi_dvd_geom_sum (q:=q) hl (Nat.minFac_dvd a)).trans ?_⟩
  rw [ArithmeticFunction.sigma_one_apply,Nat.sum_divisors hn]
  exact Finset.dvd_prod_of_mem (fun p => ∑ i ∈ Finset.range (n.factorization p+1),p^i) hq

private theorem phi_zmod_sum {p q l : ℕ} (hl : 0 < l) :
    (phi q l : ZMod p) = ∑ i ∈ Finset.range l,(q:ZMod p)^i := by
  rw [phi_eq_sum,if_neg hl.ne']
  push_cast
  rfl

theorem phi_prime_divisor_order {q l p : ℕ} (hl : l.Prime) (hp : p.Prime)
    (hne : p ≠ l) (hd : p ∣ phi q l) : l ∣ p-1 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact l.Prime := ⟨hl⟩
  letI : NeZero (l : ZMod p) := ⟨fun he =>
    (Nat.dvd_prime hl).mp ((ZMod.natCast_eq_zero_iff _ _).mp he) |>.elim hp.ne_one hne⟩
  have hz : (phi q l : ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  have hroot : Polynomial.IsRoot (Polynomial.cyclotomic l (ZMod p)) (q:ZMod p) := by
    rw [Polynomial.IsRoot.def,Polynomial.cyclotomic_prime,Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_pow, Polynomial.eval_X]
    rwa [←phi_zmod_sum hl.pos]
  have H := Polynomial.isRoot_cyclotomic_iff.mp hroot
  have hz' : (q:ZMod p) ≠ 0 := by
    intro he
    simpa [he,zero_pow hl.ne_zero] using H.pow_eq_one
  rw [H.eq_orderOf]
  exact ZMod.orderOf_dvd_card_sub_one hz'

theorem phi_prime_self_no_square {q l : ℕ} (hl : l.Prime) (hodd : Odd l)
    (hd : l ∣ phi q l) : ¬l^2 ∣ phi q l := by
  letI : Fact l.Prime := ⟨hl⟩
  have hz : (phi q l : ZMod l)=0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  have Hmul := geom_sum_mul (q:ZMod l) l
  rw [←phi_zmod_sum hl.pos,hz,zero_mul,ZMod.pow_card] at Hmul
  have hq1 : (1:ZMod l)=(q:ZMod l) := sub_eq_zero.mp Hmul.symm |>.symm
  have hdif : (l:ℤ) ∣ (q:ℤ)-1 := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 q l).mp (by simpa using hq1)
  have hN : ¬(l:ℤ) ∣ (q:ℤ) := by
    intro h
    have hcast : (q:ZMod l)=0 := by
      exact (ZMod.natCast_eq_zero_iff _ _).2 (by exact_mod_cast h)
    exact one_ne_zero (hq1.trans hcast)
  have hVal := emultiplicity_geom_sum₂_eq_one (x:=(q:ℤ)) (y:=1)
    (Nat.prime_iff_prime_int.mp hl) hodd hdif hN
  have HH : ¬(l:ℤ)^2 ∣ ∑ i ∈ Finset.range l,(q:ℤ)^i := by
    have HH := (emultiplicity_eq_coe.mp hVal).2
    simpa using HH
  intro h
  apply HH
  rw [← show (phi q l : ℤ) = ∑ i ∈ Finset.range l,(q:ℤ)^i from by rw [phi_eq_sum,if_neg hl.ne_zero]; push_cast; rfl]
  exact_mod_cast h

theorem phi_has_other_prime {q l : ℕ} (hq : 2 ≤ q) (hl : l.Prime) (hodd : Odd l) :
    ∃ p, p.Prime ∧ p ≠ l ∧ p ∣ phi q l := by
  have hG := phi_sq_lower q l hq hl.two_le
  by_cases hd : l ∣ phi q l
  · obtain ⟨u,hu⟩ := hd
    have hu1 : u ≠ 1 := by
      intro u1
      simp [u1] at hu
      omega
    let p := u.minFac
    have hp : p.Prime := Nat.minFac_prime hu1
    have hD : p ∣ u := Nat.minFac_dvd _
    refine ⟨p,hp,?_,hD.trans (hu ▸ dvd_mul_left _ _)⟩
    intro hh
    have hd' : l ∣ u := hh ▸ hD
    exact phi_prime_self_no_square hl hodd ⟨u,hu⟩
      (by rw [hu,pow_two]; exact Nat.mul_dvd_mul_left _ hd')
  · let p := (phi q l).minFac
    have hP : p ∣ phi q l := Nat.minFac_dvd _
    exact ⟨p,Nat.minFac_prime (by have := hl.two_le; omega),
      (fun hh => hd (hh ▸ hP)),hP⟩

theorem phi_mono {q Q : Nat} (hq : q ≤ Q) (l : Nat) : phi q l ≤ phi Q l := by
  induction l with
  | zero => simp [phi]
  | succ l ih =>
    by_cases hl : l=0
    · subst l; simp [phi]
    · rw [phi_succ _ _ (Nat.pos_of_ne_zero hl),phi_succ _ _ (Nat.pos_of_ne_zero hl)]
      exact Nat.add_le_add_right (Nat.mul_le_mul ih hq) 1

def rowQs (S : List Nat) (l X : Nat) : List Nat :=
  let primes := if l=2 then S else S.filter (fun p => (p-1)%l==0)
  let extras := if l>2 && S.contains l then [1,l] else [1]
  extras.flatMap fun w =>
    (smooth primes (phi X l / w)).filterMap fun v =>
      let u := v*w
      let q := if l=2 then u-1 else root (l-1) u X
      if q ≥ 2 && q ≤ X && (q==2 || q==3 || q%6==1 || q%6==5) && phi q l==u then
        some q else none

private theorem prime_mod6 {q : Nat} (hq : q.Prime) : q=2 ∨ q=3 ∨ q%6=1 ∨ q%6=5 := by
  rcases eq_or_ne q 2 with rfl | h2
  · exact Or.inl rfl
  rcases eq_or_ne q 3 with rfl | h3
  · exact Or.inr (Or.inl rfl)
  have hp2 : ¬2 ∣ q := by
    intro h
    rcases (Nat.dvd_prime hq).mp h with h' | h'
    · omega
    · exact h2 h'.symm
  have hp3 : ¬3 ∣ q := by
    intro h
    rcases (Nat.dvd_prime hq).mp h with h' | h'
    · omega
    · exact h3 h'.symm
  rw [Nat.dvd_iff_mod_eq_zero] at hp2 hp3
  omega

theorem mem_rowQs_of_representation {S : List Nat} {q l X w : Nat} (a : Nat→Nat)
    (hq : q.Prime) (hX : q ≤ X) (hl : 2 ≤ l)
    (hw : w ∈ (if l>2 && S.contains l then [1,l] else [1]))
    (hw0 : 0 < w)
    (hS : ∀ p ∈ S, 1 < p)
    (hrep : phi q l = w * powerProduct a (if l=2 then S else S.filter (fun p => (p-1)%l==0))) :
    q ∈ rowQs S l X := by
  let ps := if l=2 then S else S.filter (fun p => (p-1)%l==0)
  change phi q l = w * powerProduct a ps at hrep
  have hsub : ∀ p ∈ ps, 1 < p := by
    intro p hp
    by_cases h : l=2
    · exact hS _ (by simpa [ps,h] using hp)
    · have he : p ∈ S.filter (fun p => (p-1)%l==0) := by simpa [ps,h] using hp
      exact hS _ (List.mem_filter.mp he).1
  have hbound : powerProduct a ps ≤ phi X l / w := by
    apply (Nat.le_div_iff_mul_le hw0).2
    rw [Nat.mul_comm,←hrep]
    exact phi_mono hX l
  have hmem := mem_smooth_of_powerProduct a ps _ hsub hbound
  simp only [rowQs,List.mem_flatMap,List.mem_filterMap]
  refine ⟨w,hw,powerProduct a ps,hmem,?_⟩
  have heq : powerProduct a ps * w = phi q l := by rw [hrep,Nat.mul_comm]
  rw [heq]
  have Hq : (if l=2 then phi q l - 1 else root (l-1) (phi q l) X) = q := by
    split
    · rename_i he
      simp only [he,phi]
      norm_num
    · rename_i he
      have H := phi_prefix_root q (l-1) X hq.two_le (by omega) hX
      simpa only [show l-1+1=l by omega] using H
  rw [Hq]
  have hM := prime_mod6 hq
  have hBool : (q==2 || q==3 || q%6==1 || q%6==5) = true := by simpa [or_assoc] using hM
  simp [hq.two_le,hX,hBool]


def support (R : Nat) : List Nat := R.primeFactorsList.dedup
def ls (S : List Nat) : List Nat :=
  2 :: (S.flatMap (fun p => ((p-1).primeFactorsList).filter (·>2))).dedup

def subSupport (S : List Nat) (l : Nat) : List Nat :=
  if l=2 then S else S.filter (fun p => (p-1)%l==0 || p==l)

@[simp] theorem support_toFinset (R : ℕ) : (support R).toFinset=R.primeFactors := by
  ext p
  rw [←Nat.toFinset_factors]
  simp only [support,List.mem_toFinset,List.mem_dedup]

theorem mem_ls {S : List Nat} {l : Nat} :
  l ∈ ls S ↔ l=2 ∨ (2 < l ∧ ∃ p ∈ S, l ∈ (p-1).primeFactors) := by
  simp only [ls,List.mem_cons,List.mem_dedup,List.mem_flatMap,List.mem_filter,
    decide_eq_true_eq,←Nat.toFinset_factors,List.mem_toFinset]
  tauto

theorem prime_of_mem_ls {S : List Nat} {l : Nat} (hl : l ∈ ls S) : l.Prime := by
  rcases mem_ls.mp hl with rfl | ⟨_,p,_,hm⟩
  · exact Nat.prime_two
  · exact Nat.prime_of_mem_primeFactors hm

theorem nodup_ls (S : List Nat) : (ls S).Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨?_,List.nodup_dedup _⟩
  simp only [List.mem_dedup,List.mem_flatMap,List.mem_filter,decide_eq_true_eq,not_exists,not_and]
  intro p hp hl
  omega

theorem choose_phi_smooth {n q : ℕ} {S : List Nat} (hn : n ≠ 0)
    (hq : q ∈ n.primeFactors)
    (hs : ∀ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors,p ∈ S) :
    ∃ l ∈ ls S, phi q l ∈ Nat.factoredNumbers (subSupport S l).toFinset := by
  have hnS := (ArithmeticFunction.sigma_pos 1 n hn).ne'
  obtain ⟨l,hl,hd⟩ := phi_dvd_sigma_factor hn hq
  have hl2 : 2 ≤ l := hl.two_le
  have hq2 := (Nat.prime_of_mem_primeFactors hq).two_le
  have hS {p : ℕ} (hP : p ∈ (phi q l).primeFactors) : p ∈ S :=
    hs _ (Nat.primeFactors_mono hd hnS hP)
  have hlMem : l ∈ ls S := by
    apply mem_ls.mpr
    by_cases h2 : l=2
    · exact Or.inl h2
    · obtain ⟨p,hp,hne,hpD⟩ := phi_has_other_prime hq2 hl (hl.odd_of_ne_two h2)
      have hm : p ∈ (phi q l).primeFactors := Nat.mem_primeFactors.mpr
        ⟨hp,hpD, (lt_trans (by omega : 0 < l) (phi_sq_lower q l hq2 hl2)).ne'⟩
      have hL := phi_prime_divisor_order hl hp hne hpD
      refine Or.inr ⟨by omega,p,hS hm,Nat.mem_primeFactors.mpr ⟨hl,hL,?_⟩⟩
      have hpt := hp.two_le
      omega
  refine ⟨l,hlMem,Nat.mem_factoredNumbers_of_primeFactors_subset
    (lt_trans (by omega : 0 < l) (phi_sq_lower q l hq2 hl2)).ne' ?_⟩
  intro p hp
  simp only [List.mem_toFinset, subSupport]
  split
  · exact hS hp
  · apply List.mem_filter.mpr
    refine ⟨hS hp,?_⟩
    by_cases hEq : p=l
    · simp [hEq]
    · have H := Nat.mem_primeFactors.mp hp
      simp [Nat.dvd_iff_mod_eq_zero.mp (phi_prime_divisor_order hl H.1 hEq H.2.1)]

private theorem supportRep (P : List Nat) (u : Nat) (hu : u ≠ 0)
    (hN : P.Nodup) (hU : u.primeFactors ⊆ P.toFinset) :
    powerProduct u.factorization P=u := by
  rw [powerProduct,← List.prod_toFinset _ hN]
  rw [←Finset.prod_subset hU]
  · exact (Nat.prod_primeFactors_pow_factorization hu).symm
  · intro p hp hn
    rw [← Nat.support_factorization,Finsupp.notMem_support_iff] at hn
    simp [hn]

theorem mem_row_of_prime_smooth {q l X : ℕ} (P : List Nat)
    (hP : ∀ p ∈ P, p.Prime) (hN : P.Nodup) (hq : q.Prime)
    (hl : l.Prime) (hX : q ≤ X)
    (hF : phi q l ∈ Nat.factoredNumbers (subSupport P l).toFinset) :
    q ∈ rowQs P l X := by
  let F := phi q l
  have hFF : F ≠ 0 := Nat.ne_zero_of_mem_factoredNumbers hF
  have hFS := Nat.primeFactors_subset_of_mem_factoredNumbers hF
  by_cases hL : l=2
  · have hm : F.primeFactors ⊆ P.toFinset := by simpa [F,subSupport,hL] using hFS
    refine mem_rowQs_of_representation F.factorization hq hX hl.two_le ?_ (by decide : 0 < (1:ℕ))
      (fun p hp => (hP p hp).one_lt) ?_
    · simp [hL]
    · rw [if_pos hL,one_mul]
      change F=powerProduct F.factorization P
      exact (supportRep P F hFF hN hm).symm
  · let Q := P.filter (fun p => (p-1)%l==0)
    let w := if l ∣ F then l else 1
    let u := F/w
    have hwD : w ∣ F := by dsimp [w]; split <;> simp_all
    have hw0 : 0 < w := by dsimp [w]; split <;> simp [hl.pos]
    have hwu : w*u=F := Nat.mul_div_cancel' hwD
    have hu0 : u ≠ 0 := by
      intro he
      rw [he,mul_zero] at hwu
      exact hFF hwu.symm
    have hQl : u.primeFactors ⊆ Q.toFinset := by
      intro p hp
      have h' := Nat.mem_primeFactors.mp hp
      have hpF : p ∣ F := h'.2.1.trans (hwu ▸ dvd_mul_left _ _)
      have hpFmem : p ∈ F.primeFactors := Nat.mem_primeFactors.mpr ⟨h'.1,hpF,hFF⟩
      have hIn := hFS hpFmem
      rw [List.mem_toFinset] at hIn ⊢
      have hInside : p ∈ P := by
        simpa [subSupport,hL,List.mem_filter] using (List.mem_filter.mp (by simpa [subSupport,hL] using hIn : p ∈ P.filter (fun p => (p-1)%l==0 || p==l))).1
      have hne : p ≠ l := by
        intro he
        have hd : l ∣ F := he ▸ hpF
        have hw : w=l := by simp [w,hd]
        rw [hw] at hwu
        have hh : l ∣ u := he ▸ h'.2.1
        exact phi_prime_self_no_square hl (hl.odd_of_ne_two hL) hd
          (by change l^2 ∣ F; rw [←hwu,pow_two]; exact Nat.mul_dvd_mul_left _ hh)
      apply List.mem_filter.mpr
      refine ⟨hInside,?_⟩
      simpa [Nat.dvd_iff_mod_eq_zero] using phi_prime_divisor_order hl h'.1 hne hpF
    have hQnodup : Q.Nodup := hN.filter _
    have rep : powerProduct u.factorization Q=u := supportRep Q u hu0 hQnodup hQl
    refine mem_rowQs_of_representation u.factorization hq hX hl.two_le ?_ hw0
       (fun p hp => (hP p hp).one_lt) ?_
    · by_cases hd : l ∣ F
      · have hFm : l ∈ F.primeFactors := Nat.mem_primeFactors.mpr ⟨hl,hd,hFF⟩
        have hs' := hFS hFm
        have hP' : l ∈ P := by simpa [List.mem_toFinset,subSupport,hL] using hs'
        have H : l>2 := by have := hl.two_le; omega
        simp [w,hd,hP',H]
      · simp only [w,if_neg hd]
        split <;> simp
    · rw [if_neg hL]
      change F=w*powerProduct u.factorization Q
      rw [rep,hwu]


theorem foldMax_ge_initial (L : List ℕ) (a : ℕ) :
    a ≤ L.foldl max a := by
  induction L generalizing a with
  | nil => exact le_rfl
  | cons b L ih =>
    exact (le_max_left a b).trans (ih _)

theorem foldMax_bound (L : List ℕ) (a R : ℕ) (ha : a ≤ R) (hL : ∀ b ∈ L,b ≤ R) :
    L.foldl max a ≤ R := by
  induction L generalizing a with
  | nil => exact ha
  | cons b L ih =>
    exact ih _ (max_le ha (hL _ (by simp))) (fun x hx => hL x (by simp [hx]))

theorem foldMax_ge_member (L : List ℕ) (a b : ℕ) (hb : b ∈ L) :
    b ≤ L.foldl max a := by
  induction L generalizing a with
  | nil => simp at hb
  | cons x L ih =>
    rw [List.mem_cons] at hb
    rcases hb with e | bL
    · subst b
      exact (le_max_right a x).trans (foldMax_ge_initial L (max a x))
    · exact ih _ bL

def limitA (S : List ℕ) : ℕ := max 4 (2*S.foldl max 0)

theorem numeralA_of_label {S : List ℕ} {l : ℕ} (hs : ∀ p ∈ S,p.Prime)
    (hl : l ∈ ls S) : 4*(l-1) ≤ limitA S := by
  rcases mem_ls.mp hl with rfl | ⟨h2,p,hp,hDiv⟩
  · exact le_max_left _ _
  · have hP := hs p hp
    have H := Nat.mem_primeFactors.mp hDiv
    obtain ⟨d,hd⟩ := H.2.1
    have hlne : l ≠ 2 := by omega
    have hpne : p ≠ 2 := by
      intro he
      rw [he] at hd
      have Z : l ≤ 1 := Nat.le_of_dvd (by decide) (by exact ⟨d,by simpa using hd⟩)
      omega
    have hpOdd := Nat.odd_iff.mp (hP.odd_of_ne_two hpne)
    have hlOdd := Nat.odd_iff.mp (H.1.odd_of_ne_two hlne)
    have hd2 : 2 ≤ d := by
      by_contra! h0
      have hcases : d=0 ∨ d=1 := by omega
      rcases hcases with rfl|rfl
      · simp at hd
        have := hP.two_le
        omega
      · simp at hd
        omega
    have hpMax := foldMax_ge_member S 0 p hp
    have hf := Nat.mul_le_mul_left l hd2
    rw [←hd] at hf
    calc
      4*(l-1) ≤ 2*p := by omega
      _ ≤ 2*S.foldl max 0 := Nat.mul_le_mul_left 2 hpMax
      _ ≤ limitA S := le_max_right _ _

theorem support_metrics {R : ℕ} (hR : 2 ≤ R) (hProd : (support R).prod=R) :
    2^(support R).length ≤ R ∧ limitA (support R) ≤ 2*R ∧ (ls (support R)).length ≤ R := by
  have hsPrime : ∀ p ∈ support R,p.Prime := by
    intro p hp
    have H : p ∈ (support R).toFinset := List.mem_toFinset.mpr hp
    rw [support_toFinset] at H
    exact Nat.prime_of_mem_primeFactors H
  have hBound : ∀ p ∈ support R,p ≤ R := by
    intro p hp
    have H : p ∈ (support R).toFinset := List.mem_toFinset.mpr hp
    rw [support_toFinset] at H
    exact Nat.le_of_dvd (by omega) (Nat.mem_primeFactors.mp H).2.1
  refine ⟨?_,?_,?_⟩
  · have H (L : List ℕ) (hL : ∀ p ∈ L, 2 ≤ p) : 2^L.length ≤ L.prod := by
      induction L with
      | nil => simp
      | cons p ps ih =>
        simp only [List.length_cons,List.prod_cons,pow_succ']
        exact Nat.mul_le_mul (hL p (by simp)) (ih (fun q hq => hL q (by simp [hq])))
    exact (H _ (fun p hp => (hsPrime p hp).two_le)).trans_eq hProd
  · unfold limitA
    exact max_le (by omega) (Nat.mul_le_mul_left _ (foldMax_bound _ _ _ (by omega) hBound))
  · have hsL : (ls (support R)).toFinset ⊆ Finset.Ioc 0 R := by
      intro l hl
      have hM := mem_ls.mp (List.mem_toFinset.mp hl)
      apply Finset.mem_Ioc.mpr
      rcases hM with rfl | ⟨hl2,p,hp,hL⟩
      · exact ⟨by decide,hR⟩
      · exact ⟨by omega,(Nat.le_of_dvd (by have := (hsPrime p hp).two_le; omega)
          (Nat.mem_primeFactors.mp hL).2.1).trans (Nat.sub_le _ _ |>.trans (hBound p hp))⟩
    have HC := Finset.card_le_card hsL
    simpa [List.toFinset_card_of_nodup (nodup_ls _)] using HC


theorem nodup_support (R : ℕ) : (support R).Nodup := List.nodup_dedup _

theorem support_Rad (t : ℕ) (ht : 2 ≤ t) :
    let R := ∏ p ∈ t.primeFactors,p
    2 ≤ R ∧ R ≤ t ∧ (support R).prod=R ∧ R.primeFactors=t.primeFactors := by
  let R := ∏ p ∈ t.primeFactors,p
  have ht0 : 0 < t := by omega
  have hR0 : 0 < R := Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  let p := t.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpD : p ∣ t := Nat.minFac_dvd t
  have hpm : p ∈ t.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpD,ht0.ne'⟩
  have hpR : p ∣ R := Finset.dvd_prod_of_mem (fun p=>p) hpm
  have hR2 : 2 ≤ R := hp.two_le.trans (Nat.le_of_dvd hR0 hpR)
  have hRt : R ≤ t := Nat.le_of_dvd ht0 (Nat.prod_primeFactors_dvd t)
  have S : R.primeFactors=t.primeFactors := Nat.primeFactors_prod_primeFactors t
  refine ⟨hR2,hRt,?_,S⟩
  change (support R).prod = R
  have Q : (∏ p ∈ (support R).toFinset,p) = (support R).prod := by
    simpa using (List.prod_toFinset (fun p : ℕ => p) (nodup_support R))
  rw [←Q,support_toFinset,S]

end SigmaRootEnumAudit

namespace SigmaSmoothMoment
open Nat Finset
open scoped BigOperators

noncomputable def rpowWeight (α : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ)^(-α)
  map_one' := by simp
  map_mul' n m := by simp only [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

theorem smooth_rpow_hasSum (s : Finset Nat) (α : ℝ) (ha : 0 < α) :
    HasSum (fun n : factoredNumbers s ↦ ((n : ℕ) : ℝ)^(-α))
      (∏ p ∈ s with p.Prime, (1 - (p : ℝ)^(-α))⁻¹) := by
  exact (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := rpowWeight α)
    (fun {p} hp => by
      change ‖(p : ℝ)^(-α)‖ < 1
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith))
    s).2

noncomputable def E (p : ℕ) : ℝ := (1-(p : ℝ)⁻¹)⁻¹
noncomputable def J (p : ℕ) : ℝ := Real.log p / ((p : ℝ)-1)
noncomputable def W (n : ℕ) : ℝ := (n : ℝ)⁻¹
noncomputable def V (n : ℕ) : ℝ := Real.log n * W n

theorem smooth_W_hasSum (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    HasSum (fun n : factoredNumbers s ↦ W n) (∏ p ∈ s, E p) := by
  have h : s.filter (fun p => p.Prime) = s :=
    Finset.filter_eq_self.mpr hs
  simpa [E,W,Real.rpow_neg_one,h] using smooth_rpow_hasSum s 1 (by norm_num)

private theorem w_nonneg (n : ℕ) : 0 ≤ W n := by unfold W; positivity
private theorem v_nonneg {n : ℕ} (hn : n ≠ 0) : 0 ≤ V n := by
  unfold V
  exact mul_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)) (w_nonneg _)

private theorem V_mul {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) :
    V (n*m) = V n * W m + W n * V m := by
  unfold V W
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hn) (by exact_mod_cast hm),mul_inv]
  ring

private theorem V_pow (p e : ℕ) : V (p^e) = (Real.log p) * ((e : ℝ)*((p:ℝ)⁻¹)^e) := by
  unfold V W
  rw [Nat.cast_pow, Real.log_pow, inv_pow]
  ring

private theorem W_pow (p e : ℕ) : W (p^e)=((p:ℝ)⁻¹)^e := by
  simp [W,inv_pow]

private theorem Egeom {p : ℕ} (hp : 1 < p) :
    HasSum (fun e : ℕ => ((p : ℝ)⁻¹)^e) (E p) := by
  refine hasSum_geometric_of_lt_one (by positivity) ?_
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp)

private theorem Jgeom {p : ℕ} (hp : 1 < p) :
    HasSum (fun e : ℕ => V (p^e)) (E p * J p) := by
  have P : 1 < (p:ℝ) := by exact_mod_cast hp
  have pinv0 : 0 ≤ (p:ℝ)⁻¹ := by positivity
  have pinv1 : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ P
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖(p:ℝ)⁻¹‖ <1 by simpa [Real.norm_of_nonneg pinv0] using pinv1)).mul_left (Real.log p)
  have Heq : Real.log p * ((p:ℝ)⁻¹ / (1-(p:ℝ)⁻¹)^2) = E p * J p := by
    unfold E J
    field_simp [ne_of_gt (show 0 < (p:ℝ) by positivity), ne_of_gt (show (0:ℝ) < p-1 by linarith)]
  simpa [V_pow, Heq] using h

theorem smooth_V_hasSum (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    HasSum (fun n : factoredNumbers s ↦ V n)
      ((∏ p ∈ s,E p)*(∑ p ∈ s,J p)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Nat.factoredNumbers_empty]
    simp only [prod_empty,sum_empty,mul_zero]
    have H := hasSum_singleton (1 : ℕ) V
    have Hzero : V 1 = 0 := by simp [V,W]
    rw [Hzero] at H
    exact H
  | insert p s hp ih =>
    have hp' : p.Prime := hs _ (by simp)
    have hsp : ∀ q ∈ s,q.Prime := by
      intro q hq
      exact hs _ (by simp [hq])
    have M := ih hsp
    have Z := smooth_W_hasSum s hsp
    have A := Egeom hp'.one_lt
    have B := Jgeom hp'.one_lt
    rw [prod_insert hp,sum_insert hp,← (Nat.equivProdNatFactoredNumbers hp' hp).hasSum_iff,
      Function.comp_def]
    have K1 := B.mul Z (B.summable.mul_of_nonneg Z.summable
      (fun e => v_nonneg (pow_ne_zero _ hp'.ne_zero)) (fun n => w_nonneg _))
    have K2 := A.mul M (A.summable.mul_of_nonneg M.summable
      (fun e => by positivity) (fun n => v_nonneg (Nat.ne_zero_of_mem_factoredNumbers n.2)))
    have hFun : (fun x : ℕ × factoredNumbers s => V ↑((Nat.equivProdNatFactoredNumbers hp' hp) x)) =
        (fun x => V (p ^ x.1) * W ↑x.2 + ((p:ℝ)⁻¹)^x.1 * V ↑x.2) := by
      funext x
      rcases x with ⟨e,n⟩
      simp only [Nat.equivProdNatFactoredNumbers_apply']
      rw [V_mul (pow_ne_zero _ hp'.ne_zero) (Nat.ne_zero_of_mem_factoredNumbers n.2), W_pow]
    have hTotal : (E p*(∏ x ∈ s,E x))*(J p+∑ x ∈ s,J x) =
        (E p*J p)*(∏ x ∈ s,E x)+E p*((∏ x ∈ s,E x)*(∑ x ∈ s,J x)) := by ring
    rw [hFun,hTotal]
    exact K1.add K2


private theorem recover_weight (X q u r : ℕ) (hX : 0 < X) (hq : X < q)
    (hu : 0 < u) (hr : 0 < r) (hbound : u ≤ 2*q^r) :
    (q : ℝ)⁻¹ ≤ 2*(X : ℝ)^(-(1/2:ℝ))*(u : ℝ)^(-(1/(2*(r:ℝ)))) := by
  let a : ℝ := 1/(2*(r:ℝ))
  have hR : 0 < (r:ℝ) := by exact_mod_cast hr
  have ha : 0 < a := by dsimp [a]; positivity
  have hau : a ≤ 1 := by
    dsimp [a]
    exact (div_le_iff₀ (by positivity)).mpr (by
      have H : (1:ℝ) ≤ r := by exact_mod_cast hr
      linarith)
  have HX : 0 < (X:ℝ) := by exact_mod_cast hX
  have HQ : 0 < (q:ℝ) := by exact_mod_cast hX.trans hq
  have HU : 0 < (u:ℝ) := by exact_mod_cast hu
  have hSmall : (q:ℝ)^(-(1/2:ℝ)) ≤ (X:ℝ)^(-(1/2:ℝ)) :=
    Real.rpow_le_rpow_of_nonpos HX (by exact_mod_cast hq.le) (by norm_num)
  have hExp : (r:ℝ)*(-a)=-(1/2:ℝ) := by dsimp [a]; field_simp
  have hF : (2:ℝ)^(-a)*(q:ℝ)^(-(1/2:ℝ)) ≤ (u:ℝ)^(-a) := by
    have HW := Real.rpow_le_rpow_of_nonpos HU (show (u:ℝ) ≤ 2*(q:ℝ)^r by exact_mod_cast hbound)
      (by linarith : -a ≤ 0)
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (pow_nonneg HQ.le _),← Real.rpow_natCast_mul HQ.le,hExp] at HW
    exact HW
  have H2 : (1/2:ℝ) ≤ (2:ℝ)^(-a) := by
    have H := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show (-1:ℝ) ≤ -a by linarith)
    simpa [Real.rpow_neg_one] using H
  have hf : (q:ℝ)^(-(1/2:ℝ)) ≤ 2*(u:ℝ)^(-a) := by
    linarith [mul_le_mul_of_nonneg_right H2 (Real.rpow_nonneg HQ.le (-(1/2:ℝ)))]
  have hxpos : 0 ≤ (X:ℝ)^(-(1/2:ℝ)) := Real.rpow_nonneg HX.le _
  have hqpos : 0 ≤ (q:ℝ)^(-(1/2:ℝ)) := Real.rpow_nonneg HQ.le _
  change (q:ℝ)⁻¹ ≤ 2*(X:ℝ)^(-(1/2:ℝ))*(u:ℝ)^(-a)
  calc
    (q:ℝ)⁻¹ = (q:ℝ)^(-(1/2:ℝ))*(q:ℝ)^(-(1/2:ℝ)) := by
      rw [← Real.rpow_add HQ,show -(1/2:ℝ)+(-(1/2:ℝ))=-1 by norm_num,Real.rpow_neg_one]
    _ ≤ (X:ℝ)^(-(1/2:ℝ))*(2*(u:ℝ)^(-a)) := mul_le_mul hSmall hf hqpos hxpos
    _ = 2*(X:ℝ)^(-(1/2:ℝ))*(u:ℝ)^(-a) := by ring

private theorem geom_factor_bound (r p : ℕ) (hr : 0 < r) (hp : 2 ≤ p) :
    (1-(p:ℝ)^(-(1/(2*(r:ℝ)))))⁻¹ ≤ 4*(r:ℝ) := by
  let d : ℝ := 4*(r:ℝ)
  let a : ℝ := 1/(2*(r:ℝ))
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hd : 0 < d := by dsimp [d]; linarith
  have hD : (1:ℝ) < d := by dsimp [d]; linarith
  have hi : d⁻¹ < 1 := inv_lt_one_of_one_lt₀ hD
  have ha : 0 < a := by dsimp [a]; positivity
  have Hp : (2:ℝ) ≤ p := by exact_mod_cast hp
  have H := one_add_mul_le_pow (a:= -(d⁻¹))
    (by linarith : (-2:ℝ) ≤ -(d⁻¹)) (2*r)
  have hE : 1+((2*r:ℕ):ℝ)*(-(d⁻¹)) = (1/2:ℝ) := by
    dsimp [d]; push_cast; field_simp; norm_num
  rw [hE,show 1 + -(d⁻¹)=1-d⁻¹ by ring] at H
  have hA : (1/2:ℝ)^a ≤ 1-d⁻¹ := by
    have Q := (Real.rpow_inv_le_iff_of_pos (by norm_num : (0:ℝ) ≤ 1/2)
      (by linarith : 0 ≤ 1-d⁻¹) (show 0 < ((2*r:ℕ):ℝ) by positivity)).mpr
        (by rw [Real.rpow_natCast]; exact H)
    simpa [a,one_div,Nat.cast_mul,Nat.cast_ofNat] using Q
  have hB : (2:ℝ)^(-a) ≤ 1-d⁻¹ := by
    simpa [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),one_div,Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2)] using hA
  have hC := (Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 2) Hp (show -a ≤ 0 by linarith)).trans hB
  change (1-(p:ℝ)^(-a))⁻¹ ≤ d
  have Q : d⁻¹ ≤ 1-(p:ℝ)^(-a) := by linarith
  have Q0 : 0 < d⁻¹ := inv_pos.mpr hd
  have hj := (inv_le_inv₀ (Q0.trans_le Q) Q0).mpr Q
  simpa using hj

theorem smooth_tail_bound (s U : Finset ℕ) (F : ℕ→ℕ) (X r : ℕ)
    (hX : 0 < X) (hr : 0 < r) (hs : ∀ p ∈ s,p.Prime)
    (hf : Set.InjOn F ↑U)
    (h : ∀ q ∈ U, X < q ∧ F q ∈ factoredNumbers s ∧ F q ≤ 2*q^r) :
    (∑ q ∈ U,(q:ℝ)⁻¹) ≤ 2*(X:ℝ)^(-(1/2:ℝ))*(4*(r:ℝ))^s.card := by
  classical
  let a : ℝ := 1/(2*(r:ℝ))
  let M : ℝ := 2*(X:ℝ)^(-(1/2:ℝ))
  have a0 : 0 < a := by dsimp [a]; positivity
  have M0 : 0 ≤ M := by dsimp [M]; positivity
  let ι : U → factoredNumbers s := fun q => ⟨F q,(h q q.2).2.1⟩
  have hinj : Function.Injective ι := by
    intro q q' he
    exact Subtype.ext (hf q.2 q'.2 (congrArg Subtype.val he))
  let nums := U.attach.map ⟨ι,hinj⟩
  have hSum : (∑ q ∈ U,(F q:ℝ)^(-a)) ≤ ∏ p ∈ s,(1-(p:ℝ)^(-a))⁻¹ := by
    have hS := smooth_rpow_hasSum s a a0
    rw [Finset.filter_eq_self.mpr hs] at hS
    have hBound := hS.summable.sum_le_tsum nums (fun m _ => Real.rpow_nonneg (Nat.cast_nonneg (m:ℕ)) _)
    rw [hS.tsum_eq] at hBound
    unfold nums at hBound
    rw [Finset.sum_map] at hBound
    exact (Finset.sum_attach U (fun q => (F q:ℝ)^(-a))) ▸ hBound
  have hUpper : (∏ p ∈ s,(1-(p:ℝ)^(-a))⁻¹) ≤ (4*(r:ℝ))^s.card := by
    rw [← Finset.prod_const (s:=s)]
    apply Finset.prod_le_prod
    · intro p hp
      have Q : (1:ℝ) < p := by exact_mod_cast (hs p hp).one_lt
      exact inv_nonneg.mpr (sub_nonneg.mpr (Real.rpow_lt_one_of_one_lt_of_neg Q (by linarith)).le)
    · intro p hp
      exact geom_factor_bound r p hr (hs p hp).two_le
  change (∑ q ∈ U,(q:ℝ)⁻¹) ≤ M*(4*(r:ℝ))^s.card
  calc (∑ q ∈ U,(q:ℝ)⁻¹) ≤ ∑ q ∈ U,M*(F q:ℝ)^(-a) := by
        apply Finset.sum_le_sum
        intro q hq
        have Q := h q hq
        exact recover_weight X q (F q) r hX Q.1
          (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_factoredNumbers Q.2.1)) hr Q.2.2
       _ ≤ M*(4*(r:ℝ))^s.card := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hSum.trans hUpper) M0

end SigmaSmoothMoment

namespace SigmaProducts
open scoped BigOperators

theorem prod_one_sub_lower {ι : Type*} (s : Finset ι) (f : ι→ℝ)
    (h0 : ∀ i ∈ s,0 ≤ f i) (h1 : ∀ i ∈ s,f i ≤ 1) :
    1-(∑ i ∈ s,f i) ≤ ∏ i ∈ s,(1-f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have za := h0 a (by simp)
    have za1 := h1 a (by simp)
    have htail0 : ∀ i ∈ s,0 ≤ f i := by
      intro i hi
      exact h0 i (by simp [hi])
    have htail1 : ∀ i ∈ s,f i ≤ 1 := by
      intro i hi
      exact h1 i (by simp [hi])
    have sum0 := Finset.sum_nonneg htail0
    rw [Finset.sum_insert ha,Finset.prod_insert ha]
    calc
      _ ≤ (1-f a)*(1-∑ i ∈ s,f i) := by nlinarith [mul_nonneg za sum0]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih htail0 htail1) (sub_nonneg.mpr za1)

theorem prod_inv_one_sub_upper {ι : Type*} (s : Finset ι) (f : ι→ℝ) (D : ℝ)
    (h0 : ∀ i ∈ s,0 ≤ f i) (h1 : ∀ i ∈ s,f i ≤ 1)
    (hD : (∑ i ∈ s,f i) ≤ D) (h : D < 1) :
    (∏ i ∈ s,(1-f i)⁻¹) ≤ (1-D)⁻¹ := by
  rw [Finset.prod_inv_distrib]
  have hp : (1-D) ≤ ∏ i ∈ s,(1-f i) :=
    (sub_le_sub_left hD 1).trans (prod_one_sub_lower s f h0 h1)
  exact (inv_le_inv₀ ((by linarith : 0 < 1-D).trans_le hp) (by linarith : 0 < 1-D)).2 hp

private theorem ceil_div_ge (a D : ℕ) (hD : 0 < D) :
    a ≤ ((a+D-1)/D)*D := by
  have H := Nat.div_add_mod (a+D-1) D
  have Hm := Nat.mod_lt (a+D-1) hD
  rw [Nat.mul_comm D] at H
  omega

def step (A B : ℕ→ℕ) (z q : ℕ) : ℕ := (z*A q+B q-1)/B q

private theorem list_prod_nonneg (A B : ℕ→ℕ) (L : List ℕ) :
    0 ≤ ((L.map fun q => (A q:ℝ)/B q).prod) := by
  induction L with
  | nil => simp
  | cons q L ih =>
    simp only [List.map_cons,List.prod_cons]
    exact mul_nonneg (by positivity) ih

theorem rounded_product_upper (A B : ℕ→ℕ) (L : List ℕ) (initial scale : ℕ)
    (hs : 0 < scale) (hB : ∀ q ∈ L, 0 < B q) :
    ((initial:ℝ)/scale)*((L.map fun q => (A q:ℝ)/B q).prod) ≤
      ((L.foldl (step A B) initial : ℕ):ℝ)/scale := by
  induction L generalizing initial with
  | nil => simp
  | cons q L ih =>
    have D0 := hB q (by simp)
    have hsR : (0:ℝ) < scale := by exact_mod_cast hs
    have hBR : (0:ℝ) < B q := by exact_mod_cast D0
    have HR := ceil_div_ge (initial*A q) (B q) D0
    have HR' : (initial:ℝ)*(A q:ℝ) ≤ (step A B initial q : ℝ)*(B q:ℝ) := by
      exact_mod_cast HR
    have HQ : ((initial:ℝ)/scale)*((A q:ℝ)/B q) ≤ (step A B initial q : ℝ)/scale := by
      rw [div_mul_div_comm]
      apply (div_le_iff₀ (mul_pos hsR hBR)).2
      calc (initial:ℝ)*↑(A q) ≤ _ := HR'
           _ = _ := by field_simp
    have Hprod := list_prod_nonneg A B L
    simp only [List.map_cons,List.prod_cons,List.foldl_cons]
    rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_right HQ Hprod).trans
      (ih _ (by intro i hi; exact hB i (by simp [hi])))

end SigmaProducts


namespace SigmaRootEnumAudit
open Finset
open scoped BigOperators
abbrev S (n : ℕ) := ArithmeticFunction.sigma 1 n

noncomputable def BaseWeight (q : ℕ) : ℝ := (q:ℝ)/((q:ℝ)-1)

noncomputable def Weight (R q : ℕ) : ℝ :=
  if R=6 ∧ q=2 then 3/2 else BaseWeight q

theorem geom_factor_upper {q e : ℕ} (hq : 2 ≤ q) :
    ((phi q (e+1):ℕ):ℝ)/(q:ℝ)^e ≤ BaseWeight q := by
  have pR : (2:ℝ) ≤ q := by exact_mod_cast hq
  have HQ : (0:ℝ) < q := by linarith
  have he := geom_sum_mul (q:ℝ) (e+1)
  have heq : ((phi q (e+1):ℕ):ℝ)= ∑ i ∈ Finset.range (e+1),(q:ℝ)^i := by
    rw [phi_eq_sum,if_neg (by omega)]
    push_cast
    rfl
  rw [←heq] at he
  unfold BaseWeight
  apply (div_le_div_iff₀ (pow_pos HQ _) (by linarith : 0 < (q:ℝ)-1)).2
  rw [he,pow_succ,mul_comm]
  linarith

theorem pow_three_mod_eight (e : ℕ) : 3^e % 8=1 ∨ 3^e % 8=3 := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [pow_succ,Nat.mul_mod]
    rcases ih with h|h <;> rw [h] <;> decide

theorem factorization_two_of_sigma_6smooth {n : ℕ} (hn : n ≠ 0) (h2 : 2 ∈ n.primeFactors)
    (hs : ∀ p ∈ (S n).primeFactors,p=2 ∨ p=3) : n.factorization 2=1 := by
  let e := n.factorization 2
  have he : 0 < e :=
    Nat.pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using h2))
  let F := phi 2 (e+1)
  have hF : F ∣ S n := by
    change phi 2 (n.factorization 2+1) ∣ _
    have hEq : S n = ∑ d ∈ n.divisors,d := ArithmeticFunction.sigma_one_apply _
    rw [hEq,Nat.sum_divisors hn,phi_eq_sum,if_neg (by omega)]
    exact Finset.dvd_prod_of_mem (fun p => ∑ i ∈ Finset.range (n.factorization p+1),p^i) h2
  have hFpow : F+1=2^(e+1) := by
    have H := geom_sum_mul_add (1:ℕ) (e+1)
    change phi 2 (e+1)+1=_
    rw [phi_eq_sum,if_neg (by omega)]
    simpa using H
  have hF0 : F ≠ 0 := by
    have H := (phi_pow_bounds 2 e (by decide)).1
    have h := Nat.pow_pos (a:=2) (n:=e) (by decide)
    dsimp [F]
    omega
  have hFodd : ¬2 ∣ F := by
    have HH := dvd_pow_self 2 (show e+1 ≠ 0 by omega)
    rw [←hFpow,Nat.dvd_iff_mod_eq_zero] at HH
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have hFs : F.primeFactors ⊆ {3} := by
    intro p hp
    have hNp := Nat.primeFactors_mono hF (ArithmeticFunction.sigma_pos 1 n hn).ne' hp
    rcases hs p hNp with rfl|rfl
    · exact False.elim (hFodd (Nat.mem_primeFactors.mp hp).2.1)
    · simp
  have hf3 : F=3^(F.factorization 3) := by
    calc F = ∏ p ∈ F.primeFactors,p^F.factorization p := Nat.prod_primeFactors_pow_factorization hF0
         _ = ∏ p ∈ ({3}:Finset ℕ),p^F.factorization p := by
           apply Finset.prod_subset hFs
           intro p _ hp
           rw [←Nat.support_factorization,Finsupp.notMem_support_iff] at hp
           simp [hp]
         _ = _ := by simp
  by_contra hh
  have he2 : 2 ≤ e := by change e ≠ 1 at hh; omega
  have hd8 : 8 ∣ 2^(e+1) := pow_dvd_pow 2 (by omega : 3 ≤ e+1)
  rw [←hFpow,hf3,Nat.dvd_iff_mod_eq_zero] at hd8
  have hh3 := pow_three_mod_eight (F.factorization 3)
  omega

theorem sigma_product_upper (n R : ℕ) (hn : 0 < n)
    (h6 : R=6 → ∀ p ∈ (S n).primeFactors,p=2 ∨ p=3) :
    (S n : ℝ)/(n:ℝ) ≤ ∏ q ∈ n.primeFactors, Weight R q := by
  have hEq : S n = ∑ d ∈ n.divisors,d := ArithmeticFunction.sigma_one_apply _
  have hNat : S n = ∏ p ∈ n.primeFactors,phi p (n.factorization p+1) := by
    rw [hEq,Nat.sum_divisors hn.ne']
    apply Finset.prod_congr rfl
    intro p hp
    rw [phi_eq_sum,if_neg (by omega)]
  have hNum : (S n : ℝ) = ∏ p ∈ n.primeFactors,((phi p (n.factorization p+1):ℕ):ℝ) := by
    exact_mod_cast hNat
  have hDen : (n : ℝ) = ∏ p ∈ n.primeFactors,(p:ℝ)^(n.factorization p) := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hn.ne'
  rw [hNum,hDen,←Finset.prod_div_distrib]
  apply Finset.prod_le_prod
  · intro q hq
    positivity
  · intro q hq
    have hq2 := (Nat.prime_of_mem_primeFactors hq).two_le
    by_cases HH : R=6 ∧ q=2
    · have he := factorization_two_of_sigma_6smooth hn.ne' (HH.2 ▸ hq) (h6 HH.1)
      rcases HH with ⟨rfl,rfl⟩
      norm_num [Weight,he,phi]
    · simpa [Weight,HH] using geom_factor_upper hq2 (e:=n.factorization q)


def tailN (P : List ℕ) : ℕ :=
  ((ls P).map fun l => 2*(4*(l-1))^(subSupport P l).length).sum

private theorem subSupport_mem {P : List ℕ} {l p : ℕ} (h : p ∈ subSupport P l) : p ∈ P := by
  unfold subSupport at h
  split at h
  · exact h
  · exact (List.mem_filter.mp h).1

private theorem subSupport_nodup {P : List ℕ} (h : P.Nodup) (l : ℕ) : (subSupport P l).Nodup := by
  unfold subSupport
  split
  · exact h
  · exact h.filter _

theorem aggregate_tail (P : List ℕ) (U : Finset ℕ) (X : ℕ) (hX : 0 < X)
    (hP : ∀ p ∈ P,p.Prime) (hPN : P.Nodup)
    (hU : ∀ q ∈ U, X < q ∧ 2 ≤ q ∧ ∃ l ∈ ls P, phi q l ∈ Nat.factoredNumbers (subSupport P l).toFinset) :
    (∑ q ∈ U,(q:ℝ)⁻¹) ≤ (X:ℝ)^(-(1/2:ℝ)) * (tailN P : ℝ) := by
  classical
  let L := (ls P).toFinset
  let C (l q : ℕ) : Prop := phi q l ∈ Nat.factoredNumbers (subSupport P l).toFinset
  have H₁ : (∑ q ∈ U,(q:ℝ)⁻¹) ≤ ∑ q ∈ U,∑ l ∈ L,if C l q then (q:ℝ)⁻¹ else 0 := by
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨l,hl,hw⟩ := (hU q hq).2.2
    have hl' : l ∈ L := List.mem_toFinset.mpr hl
    have H := Finset.single_le_sum (f:=fun l=>if C l q then (q:ℝ)⁻¹ else 0)
      (fun p _ => by positivity) hl'
    simpa [C,hw] using H
  have H₂ (l : ℕ) (hl : l ∈ L) :
      (∑ q ∈ U,if C l q then (q:ℝ)⁻¹ else 0) ≤
      2*(X:ℝ)^(-(1/2:ℝ))*(4*((l-1 : ℕ):ℝ))^(subSupport P l).length := by
    have hl2 := (prime_of_mem_ls (List.mem_toFinset.mp hl)).two_le
    rw [←Finset.sum_filter]
    have H := SigmaSmoothMoment.smooth_tail_bound (subSupport P l).toFinset
      (U.filter (C l)) (fun q=>phi q l) X (l-1) hX (by omega)
      (fun p hp => hP p (subSupport_mem (List.mem_toFinset.mp hp)))
      (phi_strict_mono l hl2).injective.injOn (fun q hq => by
        obtain ⟨hqU,hqC⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqX,hq2,_⟩ := hU _ hqU
        have hf := (phi_pow_bounds q (l-1) hq2).2.le
        rw [show l-1+1=l by omega] at hf
        exact ⟨hqX,hqC,hf⟩)
    rwa [List.toFinset_card_of_nodup (subSupport_nodup hPN l)] at H
  rw [Finset.sum_comm] at H₁
  apply H₁.trans ((Finset.sum_le_sum H₂).trans ?_)
  have hTail : (tailN P:ℝ)=∑ l ∈ L,2*(4*((l-1:ℕ):ℝ))^(subSupport P l).length := by
    unfold tailN
    rw [←List.sum_toFinset _ (nodup_ls P)]
    push_cast
    rfl
  rw [hTail,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l hl
  exact le_of_eq (by ring)

private theorem list_sum_bound (L : List Nat) (M : Nat) (h : ∀ u ∈ L,u ≤ M) :
    L.sum ≤ L.length*M := by
  induction L with
  | nil => simp
  | cons u L ih =>
    simp only [List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
    have hL := ih (by intro a ha; exact h _ (by simp [ha]))
    have hu := h u (by simp)
    omega

theorem tailN_uniform (P : List ℕ) (hP : ∀ p ∈ P,p.Prime) :
    tailN P ≤ 2*(ls P).length*(limitA P)^P.length := by
  unfold tailN
  have h1 : ∀ l ∈ ls P, 2*(4*(l-1))^(subSupport P l).length ≤ 2*(limitA P)^P.length := by
    intro l hl
    have hs : (subSupport P l).length ≤ P.length := by
      unfold subSupport
      split
      · exact le_rfl
      · exact List.length_filter_le ..
    have H₀ := Nat.pow_le_pow_left (numeralA_of_label hP hl) (subSupport P l).length
    have H₁ := Nat.pow_le_pow_right (show 0 < limitA P from by unfold limitA; omega) hs
    exact Nat.mul_le_mul_left _ (H₀.trans H₁)
  have hSum : ((ls P).map fun l => 2*(4*(l-1))^(subSupport P l).length).sum ≤
      (ls P).length * (2*(limitA P)^P.length) := by
    have H := list_sum_bound ((ls P).map fun l => 2*(4*(l-1))^(subSupport P l).length)
      (2*(limitA P)^P.length) (fun u hu => by
        obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hu
        exact h1 l hl)
    simpa using H
  exact hSum.trans_eq (by ring)

theorem baseWeight_inverse {q : ℕ} (hq : 2 ≤ q) :
    BaseWeight q=(1-(q:ℝ)⁻¹)⁻¹ := by
  unfold BaseWeight
  have hpp : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hp : (q:ℝ) ≠ 0 := by linarith
  have hq1 : (q:ℝ)-1 ≠ 0 := by linarith
  have hs : 1-(q:ℝ)⁻¹ ≠ 0 := by
    have H := inv_lt_one_of_one_lt₀ (show (1:ℝ) < q by linarith)
    exact ne_of_gt (sub_pos.mpr H)
  field_simp [hp,hq1,hs]

theorem tail_weight_product {P : List ℕ} {U : Finset ℕ} {X R : ℕ}
    (hX : 0 < X) (hP : ∀ p ∈ P,p.Prime) (hPN : P.Nodup)
    (hU : ∀ q ∈ U, X < q ∧ 2 ≤ q ∧ ∃ l ∈ ls P, phi q l ∈ Nat.factoredNumbers (subSupport P l).toFinset)
    (D : ℝ) (hD : (X:ℝ)^(-(1/2:ℝ))*(tailN P:ℝ) ≤ D) (hD' : D < 1) :
    (∏ q ∈ U,Weight R q) ≤ (1-D)⁻¹ := by
  have HH := (aggregate_tail P U X hX hP hPN hU).trans hD
  have H : (∏ q ∈ U,(1-(q:ℝ)⁻¹)⁻¹) ≤ (1-D)⁻¹ :=
    SigmaProducts.prod_inv_one_sub_upper U _ D
      (fun q hq => by positivity)
      (fun q hq => (inv_lt_one_of_one_lt₀ (show (1:ℝ) < q by exact_mod_cast Nat.lt_of_succ_le (hU q hq).2.1)).le)
      HH hD'
  apply le_trans ?_ H
  apply Finset.prod_le_prod
  · intro q hq
    unfold Weight BaseWeight
    split
    · norm_num
    · have Q : (2:ℝ) ≤ q := by exact_mod_cast (hU q hq).2.1
      exact div_nonneg (by linarith) (by linarith)
  · intro q hq
    rw [←baseWeight_inverse (hU q hq).2.1]
    unfold Weight
    split
    · rename_i hs
      rcases hs with ⟨_,rfl⟩
      norm_num [BaseWeight]
    · exact le_rfl

end SigmaRootEnumAudit


namespace SigmaSmoothMoment
open Nat Finset
open scoped BigOperators
theorem primeEulerBound_of_moment (X : ℕ) (hX : 4 ≤ Real.log (X : ℝ))
    (s : Finset ℕ) (hs : ∀ p ∈ s,p.Prime)
    (hsJ : (∑ p ∈ s,J p) ≤ 2*Real.log (X : ℝ)+2) :
    (∏ p ∈ s,E p) ≤ 2+10*Real.log (X : ℝ) := by
  classical
  let C : Finset ℕ := (Finset.range (X^5)).map ⟨fun n => n+1, by intro x y h; change x+1=y+1 at h; omega⟩
  let D : Finset (factoredNumbers s) := C.subtype (fun n => n ∈ factoredNumbers s)
  let T (n : factoredNumbers s) : ℝ := if n ∈ D then W n else 0
  let A : ℝ := 5*Real.log (X : ℝ)
  have hA : 0 < A := by dsimp [A]; linarith
  have hnX : 0 < X := by
    by_contra! h
    have h0 : X=0 := by omega
    norm_num [h0] at hX
  have Tsum : HasSum T (∑ n ∈ D,W n) := by
    have HT : HasSum T (∑ n ∈ D,T n) :=
      hasSum_sum_of_ne_finset_zero (by intro n hn; simp [T,hn])
    simp only [T,Finset.sum_ite_mem] at HT
    simpa [Finset.sum_ite_irrel] using HT
  have Hterm (u : factoredNumbers s) : W u ≤ A⁻¹ * V u + T u := by
    have hu : (u : ℕ) ≠ 0 := Nat.ne_zero_of_mem_factoredNumbers u.2
    by_cases h : u ∈ D
    · simp only [T,h,if_true]
      exact le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr hA.le) (v_nonneg hu))
    · have hL : X^5 < (u : ℕ) := by
        by_contra! hn
        apply h
        change u ∈ C.subtype _
        rw [Finset.mem_subtype]
        apply Finset.mem_map.mpr
        refine ⟨(u : ℕ)-1, Finset.mem_range.mpr (by omega), ?_⟩
        change (u : ℕ)-1+1 = (u : ℕ)
        omega
      have hXpow : (X : ℝ)^5 < (u : ℝ) := by exact_mod_cast hL
      have hXV : A ≤ Real.log (u : ℕ) := by
        have Q := Real.log_le_log (pow_pos (by exact_mod_cast hnX) 5) hXpow.le
        dsimp [A]; simpa [Real.log_pow] using Q
      have hM : 1 ≤ A⁻¹ * Real.log (u : ℕ) := by
        calc 1 = A⁻¹*A := (inv_mul_cancel₀ hA.ne').symm
             _ ≤ A⁻¹*Real.log (u : ℕ) := mul_le_mul_of_nonneg_left hXV (inv_nonneg.mpr hA.le)
      simp only [T,h,if_false,add_zero,V,←mul_assoc]
      simpa using mul_le_mul_of_nonneg_right hM (w_nonneg (u : ℕ))
  let Z := ∏ p ∈ s,E p
  let Jsum := ∑ p ∈ s,J p
  have hw := smooth_W_hasSum s hs
  have hv := smooth_V_hasSum s hs
  have RHS := (hv.mul_left A⁻¹).add Tsum
  have H := hw.summable.tsum_le_tsum Hterm RHS.summable
  rw [hw.tsum_eq,RHS.tsum_eq] at H
  change Z ≤ A⁻¹*(Z*Jsum) + (∑ n ∈ D,W n) at H
  have Jhalf : A⁻¹*Jsum ≤ 1/2 := by
    have hP : Jsum ≤ A/2 := by dsimp [Jsum,A]; linarith
    calc A⁻¹*Jsum ≤ A⁻¹*(A/2) := mul_le_mul_of_nonneg_left hP (inv_nonneg.mpr hA.le)
         _ = 1/2 := by field_simp
  have Z0 : 0 ≤ Z := by
    apply Finset.prod_nonneg
    intro p hp
    unfold E
    exact inv_nonneg.mpr (sub_nonneg.mpr
      (inv_lt_one_of_one_lt₀ (show (1:ℝ) < p by exact_mod_cast (hs p hp).one_lt)).le)
  have Hhalf : A⁻¹*(Z*Jsum) ≤ Z/2 := by
    calc A⁻¹*(Z*Jsum) = Z*(A⁻¹*Jsum) := by ring
         _ ≤ Z*(1/2) := mul_le_mul_of_nonneg_left Jhalf Z0
         _ = Z/2 := by ring
  have Hd : (∑ n ∈ D,W n) ≤ harmonic (X^5) := by
    have Hf : (∑ n ∈ D,W n) ≤ ∑ n ∈ C,W n := by
      unfold D
      rw [Finset.sum_subtype_eq_sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intro n _ _; exact w_nonneg n)
    apply Hf.trans
    unfold C harmonic
    simp [W]
    apply Finset.sum_le_sum
    intro i hi
    change ((i+1 : ℕ) : ℝ)⁻¹ ≤ ((i:ℝ)+1)⁻¹
    push_cast
    exact le_rfl
  have harm := harmonic_le_one_add_log (X^5)
  rw [Nat.cast_pow,Real.log_pow] at harm
  norm_num at harm
  change Z ≤ _
  linarith [H,Hhalf,Hd,harm]

end SigmaSmoothMoment


namespace SigmaPrimeLog
open Finset
open scoped BigOperators Nat

private theorem floor_le_factorial_factorization (X p : Nat) (hp : p.Prime) :
    X/p ≤ (Nat.factorial X).factorization p := by
  rw [Nat.factorization_factorial hp (b:=Nat.log p X+2) (by omega)]
  simpa using (Finset.single_le_sum (f:=fun i => X/p^i)
    (fun _ _ => Nat.zero_le _) (show 1 ∈ Ico 1 (Nat.log p X+2) by simp))

private theorem div_cast_le_floor_add_one (X p : Nat) (hp : 0 < p) :
    (X : ℝ) / p ≤ ((X/p : ℕ) : ℝ) + 1 := by
  have hl : X ≤ (((X / p)+1)*p) := by
    rw [Nat.add_mul,one_mul]
    have h1 := Nat.div_add_mod X p
    have h2 := Nat.mod_lt X hp
    rw [Nat.mul_comm p (X/p)] at h1
    omega
  apply (div_le_iff₀ (by exact_mod_cast hp)).2
  exact_mod_cast hl

theorem sum_log_div_prime_le (X : Nat) (hX : 0 < X) :
    (∑ p ∈ X.primesLE, Real.log (p : ℝ) / (p : ℝ)) ≤ 2*Real.log (X : ℝ) := by
  let P := X.primesLE
  have hXR : 0 < (X : ℝ) := by exact_mod_cast hX
  have hlogX : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  have hpL {p : Nat} (hp : p ∈ P) : p ≤ X ∧ p.Prime := Nat.mem_primesLE.mp hp
  have hFactor :
      (∑ p ∈ P, ((Nat.factorial X).factorization p : ℝ)*Real.log (p:ℝ)) ≤ Real.log ((Nat.factorial X : ℕ):ℝ) := by
    rw [Real.log_nat_eq_sum_factorization]
    change (∑ p ∈ P, ((Nat.factorial X).factorization p : ℝ)*Real.log (p:ℝ)) ≤
      (∑ p ∈ (Nat.factorial X).primeFactors, ((Nat.factorial X).factorization p : ℝ)*Real.log (p:ℝ))
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      exact Nat.mem_primeFactors.mpr ⟨(hpL hp).2,
        Nat.dvd_factorial (hpL hp).2.pos (hpL hp).1,Nat.factorial_ne_zero _⟩
    · intro p hp _
      have hp' := Nat.prime_of_mem_primeFactors hp
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hp'.one_lt.le))
  have hLogFact : Real.log ((Nat.factorial X : ℕ):ℝ) ≤ (X:ℝ)*Real.log (X:ℝ) := by
    have H := Real.log_le_log (by exact_mod_cast (Nat.factorial_pos X))
      (show ((Nat.factorial X : ℕ):ℝ) ≤ (X:ℝ)^X by exact_mod_cast Nat.factorial_le_pow X)
    simpa [Real.log_pow] using H
  have hCard : P.card ≤ X := by
    have Q : P ⊆ Ioc 0 X := by
      intro p hp
      exact Finset.mem_Ioc.mpr ⟨(hpL hp).2.pos,(hpL hp).1⟩
    simpa using (Finset.card_le_card Q)
  have hSumLog : ∑ p ∈ P, Real.log (p:ℝ) ≤ (X:ℝ)*Real.log (X:ℝ) := by
    have H : ∑ p ∈ P,Real.log (p:ℝ) ≤ ∑ _p ∈ P, Real.log (X:ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      exact Real.log_le_log (by exact_mod_cast (hpL hp).2.pos) (by exact_mod_cast (hpL hp).1)
    simpa using H.trans
      (show (∑ _p ∈ P,Real.log (X:ℝ)) ≤ (X:ℝ)*Real.log (X:ℝ) from by
        simp only [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) hlogX)
  apply (le_of_mul_le_mul_left ?_ hXR)
  change (X:ℝ) * (∑ p ∈ P, Real.log (p:ℝ)/(p:ℝ)) ≤ (X:ℝ)*(2*Real.log (X:ℝ))
  rw [Finset.mul_sum]
  calc
    (∑ p ∈ P,(X:ℝ)*(Real.log (p:ℝ)/(p:ℝ))) ≤
        ∑ p ∈ P,(((Nat.factorial X).factorization p : ℝ)*Real.log (p:ℝ)+Real.log (p:ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      have D : ((X/p : ℕ) : ℝ) ≤ ((Nat.factorial X).factorization p : ℝ) := by
        exact_mod_cast floor_le_factorial_factorization X p (hpL hp).2
      have d : (X:ℝ)/(p:ℝ) ≤ ((Nat.factorial X).factorization p : ℝ)+1 :=
        (div_cast_le_floor_add_one X p (hpL hp).2.pos).trans (by linarith)
      have hpOne : (1:ℝ) ≤ (p:ℝ) := by exact_mod_cast (hpL hp).2.one_lt.le
      have h := mul_le_mul_of_nonneg_right d (Real.log_nonneg hpOne)
      convert h using 1 <;> ring
    _ = (∑ p ∈ P,((Nat.factorial X).factorization p : ℝ)*Real.log (p:ℝ)) +
          ∑ p ∈ P,Real.log (p:ℝ) := Finset.sum_add_distrib
    _ ≤ _ := by linarith [hFactor,hLogFact,hSumLog]


noncomputable def remLog (x : ℝ) : ℝ := Real.log x/(x*(x-1))

private theorem log_ratio_step (x : ℝ) (hx : 2 ≤ x) :
    remLog (x+1) + Real.log (x+1)/(x+1) + 1/x ≤
      Real.log x/x+1/(x-1) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x-1 := by linarith
  have hxs : 0 < x+1 := by linarith
  have H := Real.log_le_sub_one_of_pos (div_pos hxs hx0)
  rw [Real.log_div hxs.ne' hx0.ne', show (x+1)/x-1 = 1/x by field_simp; ring] at H
  have h1 : Real.log (x+1)/x ≤ Real.log x/x+1/x^2 := by
    have hh : Real.log (x+1) ≤ Real.log x + 1/x := by linarith
    calc Real.log (x+1)/x ≤ (Real.log x+1/x)/x := div_le_div_of_nonneg_right hh hx0.le
       _ = _ := by field_simp
  have h2 : 1/x^2 + 1/x ≤ 1/(x-1) := by
    have d : (1/x^2 + 1/x)*(x-1) ≤ 1 := by
      calc (1/x^2 + 1/x)*(x-1) = 1 - 1/x^2 := by field_simp; ring
          _ ≤ 1 := sub_le_self _ (by positivity)
    exact (le_div_iff₀ hx1).mpr d
  have hEq : remLog (x+1) + Real.log (x+1)/(x+1) = Real.log (x+1)/x := by
    unfold remLog
    field_simp [hx0.ne',hxs.ne']
    ring
  rw [hEq]
  linarith

private theorem remLog_finite (n : Nat) :
    (∑ i ∈ Finset.range (n+1),remLog ((i:ℝ)+2)) ≤
      Real.log 2 + 1 - Real.log ((n:ℝ)+2)/((n:ℝ)+2) - 1/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num [remLog]; linarith
  | succ n ih =>
    rw [show n.succ+1=(n+1)+1 by omega,Finset.sum_range_succ]
    simp only [Nat.cast_add,Nat.cast_one]
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    have H := log_ratio_step ((n:ℝ)+2) (by linarith)
    rw [show (n:ℝ)+1+2=(n:ℝ)+2+1 by ring, show (n:ℝ)+1+1=(n:ℝ)+2 by ring]
    rw [show (n:ℝ)+2-1=(n:ℝ)+1 by ring] at H
    linarith [ih,H]

private theorem sum_remLog_prime_le (X : Nat) (hX : 0 < X) :
    (∑ p ∈ X.primesLE, remLog (p : ℝ)) ≤ 2 := by
  let C : Finset Nat := (Finset.range X).map ⟨fun i => i+2, by
    intro u v h
    change u+2=v+2 at h
    omega⟩
  have hSub : X.primesLE ⊆ C := by
    intro p hp
    have h := Nat.mem_primesLE.mp hp
    apply Finset.mem_map.mpr
    refine ⟨p-2, Finset.mem_range.mpr (by have := h.2.two_le; omega), ?_⟩
    change p-2+2=p
    have := h.2.two_le
    omega
  have hs : (∑ p ∈ X.primesLE,remLog (p:ℝ)) ≤ ∑ p ∈ C,remLog (p:ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hSub
    intro p hp _
    obtain ⟨i,hi,he⟩ := Finset.mem_map.mp hp
    change i+2=p at he
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
    unfold remLog
    exact div_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have ht : (∑ p ∈ C,remLog (p:ℝ)) ≤ Real.log 2 + 1 := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hX.ne'
    have eqC : (∑ p ∈ C,remLog (p:ℝ)) = ∑ i ∈ Finset.range X,remLog ((i:ℝ)+2) := by
      unfold C
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro i hi
      change remLog (((i+2:Nat):ℝ)) = remLog ((i:ℝ)+2)
      push_cast
      rfl
    rw [eqC,hn]
    have H := remLog_finite n
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    have ha : 0 ≤ Real.log ((n:ℝ)+2)/((n:ℝ)+2) :=
      div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
    have hb : 0 ≤ (1:ℝ)/((n:ℝ)+1) := by positivity
    linarith
  have hlog : Real.log (2:ℝ) ≤ 1 := by
    have H := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    norm_num at H ⊢
    exact H
  linarith

theorem sum_log_div_pred_prime_le (X : Nat) (hX : 0 < X) :
    (∑ p ∈ X.primesLE, Real.log (p:ℝ)/((p:ℝ)-1)) ≤ 2*Real.log (X:ℝ)+2 := by
  calc
    (∑ p ∈ X.primesLE, Real.log (p:ℝ)/((p:ℝ)-1)) =
        ∑ p ∈ X.primesLE, (Real.log (p:ℝ)/(p:ℝ)+remLog (p:ℝ)) := by
      apply Finset.sum_congr rfl
      intro p hp
      have p2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
      unfold remLog
      have pp : (p:ℝ) ≠ 0 := by linarith
      have pp' : (p:ℝ)-1 ≠ 0 := by linarith
      field_simp [pp,pp']
      ring
    _ = (∑ p ∈ X.primesLE, Real.log (p:ℝ)/(p:ℝ)) +
        (∑ p ∈ X.primesLE, remLog (p:ℝ)) := by rw [Finset.sum_add_distrib]
    _ ≤ _ := add_le_add (sum_log_div_prime_le X hX) (sum_remLog_prime_le X hX)

end SigmaPrimeLog


namespace SigmaSmoothMoment
open scoped BigOperators

theorem elementaryPrimeEulerBound (X : ℕ) (hX : 4 ≤ Real.log (X : ℝ)) :
    (∏ p ∈ X.primesLE,E p) ≤ 2+10*Real.log (X : ℝ) := by
  have hx0 : 0 < X := by
    by_contra! h
    have he : X=0 := by omega
    norm_num [he] at hX
  exact primeEulerBound_of_moment X hX X.primesLE
    (fun _ h => Nat.prime_of_mem_primesLE h)
    (SigmaPrimeLog.sum_log_div_pred_prime_le X hx0)

end SigmaSmoothMoment

namespace SigmaCutoffs

private theorem lg2 : Real.log (2:ℝ) ≤ 7/10 := by
  linarith [Real.log_two_lt_d9]

private theorem polynomial_dyadic (j : ℕ) (hj : 12 ≤ j) :
    17*(j*j+3*j+6) ≤ 2^j := by
  induction j,hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ]
    calc 17*((j+1)*(j+1)+3*(j+1)+6) ≤ 17*(j*j+3*j+6)*2 := by nlinarith
         _ ≤ 2^j*2 := Nat.mul_le_mul_right _ ih

private theorem log_bound_of_le_pow {n b : ℕ} (hn : 0 < n) (h : n ≤ 2^b) :
    Real.log (n:ℝ) ≤ (b:ℝ)*Real.log (2:ℝ) := by
  have H := Real.log_le_log (show (0:ℝ) < n by exact_mod_cast hn)
    (show (n:ℝ) ≤ (2:ℝ)^b by exact_mod_cast h)
  simpa [Real.log_pow] using H

theorem global_abundancy_numeric_bound {R k A s : ℕ} (hR : 4096 ≤ R) (hk : 2^k ≤ R)
    (hA : 0 < A) (hA' : A ≤ 2*R) (hs : 0 < s) (hs' : s ≤ R) :
    24*((k:ℝ)*Real.log (A:ℝ)+Real.log (20*(s:ℝ))) ≤ (R:ℝ) := by
  let j := Nat.log2 R
  have hR0 : 0 < R := by omega
  have hj : 12 ≤ j := (Nat.le_log2 hR0.ne').2 (by simpa using hR)
  have hk' : k ≤ j := (Nat.le_log2 hR0.ne').2 hk
  have hR' : 2^j ≤ R := (Nat.le_log2 hR0.ne').1 le_rfl
  have hRu : R ≤ 2^(j+1) := by
    have h := Nat.lt_pow_succ_log_self Nat.one_lt_two R
    rw [←Nat.log2_eq_log_two] at h
    exact h.le
  have ha : A ≤ 2^(j+2) := by
    calc A ≤ 2*R := hA'
         _ ≤ 2*2^(j+1) := Nat.mul_le_mul_left 2 hRu
         _=2^(j+2) := by
           exact (pow_succ' 2 (j+1)).symm
  have hss : 20*s ≤ 2^(j+6) := by
    calc 20*s ≤ 32*R := Nat.mul_le_mul (by decide) hs'
         _ ≤ 32*2^(j+1) := Nat.mul_le_mul_left _ hRu
         _=2^(j+6) := by
           calc 32*2^(j+1)=2^5*2^(j+1) := by norm_num
                _=2^(5+(j+1)) := (pow_add (2:ℕ) 5 (j+1)).symm
                _=2^(j+6) := by congr 1; omega
  have haLog := log_bound_of_le_pow hA ha
  have hsLog := log_bound_of_le_pow (Nat.mul_pos (by decide : 0 < 20) hs) hss
  have hAL0 : 0 ≤ Real.log (A:ℝ) :=
    Real.log_nonneg (by exact_mod_cast hA)
  have hJ0 : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  have hJk : (k:ℝ) ≤ j := by exact_mod_cast hk'
  push_cast at haLog hsLog
  have hLog : (k:ℝ)*Real.log (A:ℝ)+Real.log (20*(s:ℝ)) ≤
      ((j:ℝ)*(j:ℝ)+3*(j:ℝ)+6)*Real.log (2:ℝ) := by
    calc
      _ ≤ (j:ℝ)*Real.log (A:ℝ)+Real.log (20*(s:ℝ)) :=
        by linarith [mul_le_mul_of_nonneg_right hJk hAL0]
      _ ≤ (j:ℝ)*(((j:ℝ)+2)*Real.log (2:ℝ))+((j:ℝ)+6)*Real.log (2:ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left haLog hJ0) hsLog
      _ = _ := by ring
  have hC : 0 ≤ (j:ℝ)*(j:ℝ)+3*(j:ℝ)+6 := by positivity
  have hN : (17:ℝ)*((j:ℝ)*(j:ℝ)+3*(j:ℝ)+6) ≤ (R:ℝ) := by
    exact_mod_cast (polynomial_dyadic j hj).trans hR'
  nlinarith [mul_le_mul_of_nonneg_left lg2 hC]

theorem small_abundancy_numeric_bound {k A s i j R : ℕ}
    (hA : 0 < A) (hAi : A ≤ 2^i) (hs : 0 < s) (hsj : 20*s ≤ 2^j)
    (good : 84*(k*i+j) ≤ 5*R) :
    24*((k:ℝ)*Real.log (A:ℝ)+Real.log (20*(s:ℝ))) ≤ (R:ℝ) := by
  have hALog := log_bound_of_le_pow hA hAi
  have B := log_bound_of_le_pow (Nat.mul_pos (by decide : 0 < 20) hs) hsj
  have K : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  push_cast at B
  have C :
      (k:ℝ)*Real.log (A:ℝ)+Real.log (20*(s:ℝ)) ≤ ((k:ℝ)*(i:ℝ)+(j:ℝ))*Real.log (2:ℝ) := by
    calc _ ≤ (k:ℝ)*((i:ℝ)*Real.log (2:ℝ))+(j:ℝ)*Real.log (2:ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left hALog K) B
         _ = _ := by ring
  have hD : 0 ≤ (k:ℝ)*(i:ℝ)+(j:ℝ) := by positivity
  have hN : (84:ℝ)*((k:ℝ)*(i:ℝ)+(j:ℝ)) ≤ 5*(R:ℝ) := by exact_mod_cast good
  nlinarith [mul_le_mul_of_nonneg_left lg2 hD]

end SigmaCutoffs

namespace SigmaRootEnumAudit
open Finset
open scoped BigOperators

theorem weight_ge_one (R q : ℕ) (hq : 2 ≤ q) : 1 ≤ Weight R q := by
  unfold Weight BaseWeight
  split
  · norm_num
  · have hQ : (2:ℝ) ≤ q := by exact_mod_cast hq
    apply (le_div_iff₀ (by linarith : (0:ℝ) < q-1)).mpr
    linarith

theorem weight_le_base (R q : ℕ) (hq : 2 ≤ q) : Weight R q ≤ BaseWeight q := by
  unfold Weight
  split
  · rename_i H
    rcases H with ⟨_,rfl⟩
    norm_num [BaseWeight]
  · exact le_rfl

private theorem E_eq_base {q : ℕ} (hq : 2 ≤ q) : SigmaSmoothMoment.E q=BaseWeight q :=
  (baseWeight_inverse hq).symm

theorem prefix_mass {n R X : ℕ} (hn : 0 < n) (hX : 0 < X)
    (hs : ∀ p ∈ (S n).primeFactors,p ∈ support R)
    (D : ℝ) (hD : (X:ℝ)^(-(1/2:ℝ))*(tailN (support R):ℝ) ≤ D) (hD' : D < 1) :
    (S n : ℝ)/(n:ℝ) ≤ (∏ q ∈ n.primeFactors with q ≤ X, Weight R q)*(1-D)⁻¹ := by
  classical
  have hP : ∀ p ∈ support R,p.Prime := by
    intro p hp
    have hT : p ∈ (support R).toFinset := List.mem_toFinset.mpr hp
    rw [support_toFinset] at hT
    exact Nat.prime_of_mem_primeFactors hT
  have h6 : R=6 → ∀ p ∈ (S n).primeFactors,p=2 ∨ p=3 := by
    intro hR p hp
    have H := hs p hp
    have hP6 : p ∈ (support R).toFinset := List.mem_toFinset.mpr H
    rw [support_toFinset,hR] at hP6
    have hp := Nat.mem_primeFactors.mp hP6
    have hD : p ∣ 2*3 := hp.2.1
    rcases (Nat.Prime.dvd_mul hp.1).mp hD with hd|hd
    · exact Or.inl (((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hp.1.ne_one)
    · exact Or.inr (((Nat.dvd_prime Nat.prime_three).mp hd).resolve_left hp.1.ne_one)
  have H := sigma_product_upper n R hn h6
  have hU : (∏ q ∈ n.primeFactors with ¬q ≤ X,Weight R q) ≤ (1-D)⁻¹ := by
    apply tail_weight_product hX hP (nodup_support R) _ D hD hD'
    intro q hq
    obtain ⟨hQ,hxq⟩ := Finset.mem_filter.mp hq
    exact ⟨by omega,(Nat.prime_of_mem_primeFactors hQ).two_le,
      choose_phi_smooth hn.ne' hQ hs⟩
  rw [←Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun q=>q ≤ X)] at H
  apply H.trans
  apply mul_le_mul_of_nonneg_left hU
  apply Finset.prod_nonneg
  intro q hq
  exact le_trans (by norm_num : (0:ℝ) ≤ 1)
    (weight_ge_one R q (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).two_le)

theorem prefix_weight_le_prime_Euler (n R X : ℕ) :
    (∏ q ∈ n.primeFactors with q ≤ X,Weight R q) ≤
      (∏ q ∈ X.primesLE,SigmaSmoothMoment.E q) := by
  classical
  let S := n.primeFactors.filter (· ≤ X)
  have hs : S ⊆ X.primesLE := by
    intro q hq
    have H := Finset.mem_filter.mp hq
    exact Nat.mem_primesLE.mpr ⟨H.2,Nat.prime_of_mem_primeFactors H.1⟩
  change (∏q ∈ S,Weight R q) ≤ _
  calc
    _ ≤ ∏q ∈ S,SigmaSmoothMoment.E q := by
      apply Finset.prod_le_prod
      · intro p hp
        exact le_trans (by norm_num : (0:ℝ) ≤ 1)
          (weight_ge_one R p (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le)
      · intro p hp
        have hQ := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
        rw [E_eq_base hQ]
        exact weight_le_base R p hQ
    _ ≤ _ := by
      have H (p : ℕ) (hp : p ∈ X.primesLE) : 1 ≤ SigmaSmoothMoment.E p := by
        have hQ := (Nat.prime_of_mem_primesLE hp).two_le
        rw [E_eq_base hQ]
        simpa [Weight] using weight_ge_one 0 p hQ
      exact Finset.prod_le_prod_of_subset_of_one_le hs
        (fun p hp => zero_le_one.trans (H p (hs hp))) (fun p hp _ => H p hp)

theorem sqrt_cutoff_exact (Z : ℕ) (hZ : 0 < Z) :
    (((Z^2:ℕ):ℝ)^(-(1/2:ℝ))) = (Z:ℝ)⁻¹ := by
  have hz : 0 < (Z:ℝ) := by exact_mod_cast hZ
  rw [Nat.cast_pow,←Real.rpow_natCast_mul hz.le,show (2:ℕ)*( -(1/2 : ℝ)) = -1 by norm_num,
    Real.rpow_neg_one]

theorem sigma_lt_of_numeric_log (n R : ℕ) (hn : 0 < n)
    (hs : ∀ p ∈ (S n).primeFactors,p ∈ support R)
    (hNum : 24*(((support R).length:ℝ)*Real.log (limitA (support R):ℝ)+
      Real.log (20*((ls (support R)).length:ℝ))) ≤ (R:ℝ)) :
    (S n : ℝ)/(n:ℝ) < R := by
  let P := support R
  let s := (ls P).length
  let A := limitA P
  let k := P.length
  let Z := 20*s*A^k
  let X := Z^2
  have hs0 : 0 < s := by simp [s,ls]
  have hA : 4 ≤ A := le_max_left _ _
  have hA0 : 0 < A := by omega
  have hZ : 20 ≤ Z := by
    dsimp [Z]
    exact (Nat.le_mul_of_pos_right _ hs0).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hA0))
  have hZ0 : 0 < Z := by omega
  have hX0 : 0 < X := Nat.pow_pos hZ0
  have hXg : 2^8 ≤ X := by
    have H := Nat.pow_le_pow_left (show 16 ≤ Z by omega) 2
    simpa [X] using H
  have hLogX : 4 ≤ Real.log (X:ℝ) := by
    have H := Real.log_le_log (show (0:ℝ) < (2:ℝ)^8 by positivity)
      (show (2:ℝ)^8 ≤ X by exact_mod_cast hXg)
    rw [Real.log_pow] at H
    norm_num at H
    linarith [Real.log_two_gt_d9]
  have hP : ∀ p ∈ P,p.Prime := by
    intro p hp
    have hQ : p ∈ P.toFinset := List.mem_toFinset.mpr hp
    change p ∈ (support R).toFinset at hQ
    rw [support_toFinset] at hQ
    exact Nat.prime_of_mem_primeFactors hQ
  have hT : ((tailN P):ℝ) ≤ (2:ℝ)*s*(A:ℝ)^k := by
    exact_mod_cast tailN_uniform P hP
  have hD : (X:ℝ)^(-(1/2:ℝ))*(tailN P:ℝ) ≤ 1/10 := by
    change (((Z^2:ℕ):ℝ)^(-(1/2:ℝ)))*_ ≤ _
    rw [sqrt_cutoff_exact Z hZ0,inv_mul_eq_div]
    apply (div_le_iff₀ (show (0:ℝ) < Z by exact_mod_cast hZ0)).mpr
    dsimp [Z]
    push_cast
    linarith [hT]
  have HE := SigmaSmoothMoment.elementaryPrimeEulerBound X hLogX
  have H := prefix_mass hn hX0 hs (1/10) hD (by norm_num)
  have hJ := prefix_weight_le_prime_Euler n R X
  have hW : (S n:ℝ)/(n:ℝ) ≤ (2+10*Real.log (X:ℝ))*(10/9) := by
    have H' := mul_le_mul_of_nonneg_right (hJ.trans HE) (show 0 ≤ (1-1/10:ℝ)⁻¹ by norm_num)
    have H'' := H.trans H'
    rw [show (1-1/10:ℝ)⁻¹ = (10/9:ℝ) by norm_num] at H''
    exact H''
  have hLs : Real.log (X:ℝ)=2*(Real.log (20*(s:ℝ))+(k:ℝ)*Real.log (A:ℝ)) := by
    dsimp [X,Z]
    push_cast
    rw [Real.log_pow,Real.log_mul (by positivity : (20:ℝ)*s ≠ 0)
      (pow_ne_zero _ (by positivity : (A:ℝ) ≠ 0)),Real.log_pow]
    norm_num
  have hL : (S n:ℝ)/(n:ℝ) < 12*Real.log (X:ℝ) := by linarith
  rw [hLs] at hL
  change 24*((k:ℝ)*Real.log (A:ℝ)+Real.log (20*(s:ℝ))) ≤ (R:ℝ) at hNum
  linarith

end SigmaRootEnumAudit

namespace SigmaRootEnumAudit
open Finset
open scoped BigOperators

def numW (R q : ℕ) : ℕ := if R=6 ∧ q=2 then 3 else q
def denW (R q : ℕ) : ℕ := if R=6 ∧ q=2 then 2 else q-1

def setZ (P : List ℕ) : ℕ :=
  let d := tailN P
  max 20 (d + (28*d)/P.prod + 1)
def filterList (P : List ℕ) (X : ℕ) : List ℕ := (ls P).flatMap (fun l => rowQs P l X)
def scaled (R : ℕ) (P : List ℕ) : ℕ :=
  (filterList P ((setZ P)^2)).foldl (SigmaProducts.step (numW R) (denW R)) 100000000
def Good (R : ℕ) : Bool :=
  let P := support R
  let D := tailN P
  let Z := setZ P
  D < Z && scaled R P * Z < R * 100000000 * (Z-D)

private theorem rowQs_positive {P : List ℕ} {l X q : ℕ} (h : q ∈ rowQs P l X) : 2 ≤ q := by
  simp only [rowQs,List.mem_flatMap,List.mem_filterMap] at h
  obtain ⟨w,_,v,_,hm⟩ := h
  by_cases hL : l=2 <;> simp [hL] at hm <;> omega

private theorem weight_of_fraction (R q : ℕ) (hq : 2 ≤ q) :
    Weight R q=(numW R q:ℝ)/(denW R q:ℝ) := by
  unfold Weight BaseWeight numW denW
  split
  · norm_num
  · rw [Nat.cast_sub (by omega),Nat.cast_one]

private theorem pos_denW (R q : ℕ) (hq : 2 ≤ q) : 0 < denW R q := by
  unfold denW
  split <;> omega

private theorem prod_list_cover {L : List ℕ} {T : Finset ℕ} {f : ℕ→ℝ}
    (hmap : ∀ q ∈ T,q ∈ L) (hf : ∀ q ∈ L,1 ≤ f q) :
    (∏ q ∈ T,f q) ≤ (L.map f).prod := by
  classical
  have hs : T ⊆ L.toFinset := by
    intro q hq
    exact List.mem_toFinset.mpr (hmap q hq)
  apply (Finset.prod_le_prod_of_subset_of_one_le hs
    (by intro q hq; exact zero_le_one.trans (hf q (hmap q hq)))
    (by intro q hq _; exact hf q (List.mem_toFinset.mp hq))).trans
  clear hmap hs T
  induction L with
  | nil => simp
  | cons q t ih =>
    have hfq := hf q (by simp)
    have ht : ∀ p ∈ t,1 ≤ f p := by intro p hp; exact hf p (by simp [hp])
    have hIH := ih ht
    simp only [List.toFinset_cons,List.map_cons,List.prod_cons]
    by_cases hh : q ∈ t.toFinset
    · rw [Finset.insert_eq_of_mem hh]
      have hP : 0 ≤ (∏ p ∈ t.toFinset,f p) := by
        apply Finset.prod_nonneg
        intro p hp
        exact zero_le_one.trans (ht p (List.mem_toFinset.mp hp))
      calc _ ≤ f q*(∏ p ∈ t.toFinset,f p) := by nlinarith [mul_nonneg (sub_nonneg.mpr hfq) hP]
           _ ≤ _ := mul_le_mul_of_nonneg_left hIH (zero_le_one.trans hfq)
    · rw [Finset.prod_insert hh]
      exact mul_le_mul_of_nonneg_left hIH (zero_le_one.trans hfq)

theorem small_prefix_scaled {R n : ℕ} (hn : 0 < n)
    (hs : ∀ p ∈ (S n).primeFactors,p ∈ support R) :
    (∏ q ∈ n.primeFactors with q ≤ (setZ (support R))^2,Weight R q) ≤
      (scaled R (support R):ℝ)/100000000 := by
  let P := support R
  let X := (setZ P)^2
  let L := filterList P X
  have hP : ∀ p ∈ P,p.Prime := by
    intro p hp
    have H : p ∈ P.toFinset := List.mem_toFinset.mpr hp
    change p ∈ (support R).toFinset at H
    rw [support_toFinset] at H
    exact Nat.prime_of_mem_primeFactors H
  have hL : ∀ q ∈ L,2 ≤ q := by
    intro q hq
    obtain ⟨l,hl,hq'⟩ := List.mem_flatMap.mp hq
    exact rowQs_positive hq'
  have hCover : ∀ q ∈ n.primeFactors.filter (· ≤ X),q ∈ L := by
    intro q hq
    obtain ⟨hpf,hX⟩ := Finset.mem_filter.mp hq
    obtain ⟨l,hl,hf⟩ := choose_phi_smooth hn.ne' hpf hs
    exact List.mem_flatMap.mpr ⟨l,hl, mem_row_of_prime_smooth P hP (nodup_support R)
      (Nat.prime_of_mem_primeFactors hpf) (prime_of_mem_ls hl) hX hf⟩
  have H := prod_list_cover (f:=Weight R) hCover (fun q hq=>weight_ge_one R q (hL q hq))
  apply H.trans
  have eqMaps : L.map (Weight R) = L.map (fun q => (numW R q:ℝ)/(denW R q:ℝ)) := by
    apply List.map_congr_left
    intro q hq
    exact weight_of_fraction R q (hL q hq)
  rw [eqMaps]
  have H' := SigmaProducts.rounded_product_upper (numW R) (denW R) L
    100000000 100000000 (by decide) (fun q hq=>pos_denW R q (hL q hq))
  norm_num at H' ⊢
  exact H'

theorem sigma_lt_of_Good {R n : ℕ} (hn : 0 < n)
    (hs : ∀ p ∈ (S n).primeFactors,p ∈ support R) (hG : Good R=true) :
    (S n:ℝ)/(n:ℝ) < R := by
  let P := support R
  let z := setZ P
  let d := tailN P
  let N := scaled R P
  let X := z^2
  have hz : 0 < z := (by decide : 0 < 20).trans_le (le_max_left _ _)
  have hzR : 0 < (z:ℝ) := by exact_mod_cast hz
  have hZ : d < z ∧ N*z < R*100000000*(z-d) := by
    simpa only [Good,Bool.and_eq_true,decide_eq_true_eq] using hG
  have hSep : (d:ℝ)/z < 1 := by
    apply (div_lt_iff₀ hzR).2
    rw [one_mul]
    exact_mod_cast hZ.1
  have hD : (X:ℝ)^(-(1/2:ℝ))*(tailN P:ℝ) ≤ (d:ℝ)/z := by
    change (((z^2:ℕ):ℝ)^(-(1/2:ℝ)))*_ ≤ _
    rw [sqrt_cutoff_exact _ hz,inv_mul_eq_div]
  have H := prefix_mass hn (Nat.pow_pos hz) hs _ hD hSep
  have H' := small_prefix_scaled hn hs
  have H'' := mul_le_mul_of_nonneg_right H' (inv_nonneg.mpr (sub_nonneg.mpr hSep.le))
  apply (H.trans H'').trans_lt
  change (N:ℝ)/100000000*(1-(d:ℝ)/z)⁻¹ < (R:ℝ)
  have d0 : 0 < (z:ℝ)-(d:ℝ) := sub_pos.mpr (by exact_mod_cast hZ.1)
  have D : (N:ℝ)*(z:ℝ) < (R:ℝ)*100000000*((z:ℝ)-(d:ℝ)) := by
    have hR : (N:ℝ)*(z:ℝ) < (R:ℝ)*100000000*((z-d:ℕ):ℝ) := by exact_mod_cast hZ.2
    rwa [Nat.cast_sub hZ.1.le] at hR
  have hEq : (N:ℝ)/100000000*(1-(d:ℝ)/z)⁻¹ =
      (N:ℝ)*(z:ℝ)/(100000000*((z:ℝ)-(d:ℝ))) := by
    field_simp [hzR.ne',d0.ne']
  rw [hEq]
  exact (div_lt_iff₀ (by positivity)).2 (by simpa only [mul_assoc] using D)

end SigmaRootEnumAudit

namespace SigmaRootEnumAudit
open Finset
open scoped BigOperators

def ceilBinary (n : ℕ) : ℕ := if n ≤ 1 then 0 else Nat.log2 (n-1)+1

theorem ceilBinary_pow_ge (n : ℕ) : n ≤ 2^ceilBinary n := by
  unfold ceilBinary
  split
  · simpa
  · have HL := Nat.lt_pow_succ_log_self (b:=2) (by decide) (n-1)
    rw [←Nat.log2_eq_log_two] at HL
    omega

def codedExceptional (R : ℕ) : Bool :=
  let P := support R
  R ≥ 2 && P.prod==R && 84*(P.length*ceilBinary (limitA P)+ceilBinary (20*(ls P).length))>5*R

def exceptional : List ℕ := (List.range 1024).filter codedExceptional

private theorem foldl_max_initial (P : List ℕ) (a : ℕ) :
    P.foldl max a = max a (P.foldl max 0) := by
  induction P generalizing a with
  | nil => simp
  | cons p P ih =>
    simp only [List.foldl_cons, Nat.zero_max]
    rw [ih, ih p, max_assoc]

private theorem pow_length_le_prod (P : List ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    2^P.length ≤ P.prod := by
  induction P with
  | nil => simp
  | cons p P ih =>
    have hp := hP p (List.mem_cons_self)
    have hRest : ∀ q ∈ P, 2 ≤ q := fun q hq => hP q (List.mem_cons_of_mem _ hq)
    rw [List.length_cons, pow_succ, List.prod_cons, Nat.mul_comm (2^P.length) 2]
    exact Nat.mul_le_mul hp (ih hRest)

private theorem foldl_max_times_pow_le (P : List ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    P.foldl max 0 * 2^P.length ≤ 2*P.prod := by
  induction P with
  | nil => simp
  | cons p P ih =>
    have hp := hP p (List.mem_cons_self)
    have hRest : ∀ q ∈ P, 2 ≤ q := fun q hq => hP q (List.mem_cons_of_mem _ hq)
    rw [List.foldl_cons, Nat.zero_max, foldl_max_initial, List.length_cons, pow_succ, List.prod_cons]
    rcases le_total p (P.foldl max 0) with h | h
    · rw [max_eq_right h, ← Nat.mul_assoc]
      calc
        P.foldl max 0 * 2^P.length * 2 ≤ (2*P.prod)*2 :=
          Nat.mul_le_mul_right _ (ih hRest)
        _ = 2*(2*P.prod) := by ac_rfl
        _ ≤ 2*(p*P.prod) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp)
    · rw [max_eq_left h]
      calc
        p * (2^P.length*2) ≤ p * (P.prod*2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (pow_length_le_prod P hRest))
        _ = 2*(p*P.prod) := by ac_rfl

private theorem limitA_times_pow_le (P : List ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    limitA P * 2^P.length ≤ 4*P.prod := by
  unfold limitA
  by_cases h : 4 ≤ 2*P.foldl max 0
  · rw [max_eq_right h]
    calc
      (2*P.foldl max 0)*2^P.length = 2*(P.foldl max 0*2^P.length) := by ac_rfl
      _ ≤ 2*(2*P.prod) := Nat.mul_le_mul_left _ (foldl_max_times_pow_le P hP)
      _ = 4*P.prod := by simp only [← Nat.mul_assoc]
  · rw [max_eq_left (by omega)]
    exact Nat.mul_le_mul_left _ (pow_length_le_prod P hP)

private theorem ceilBinary_le_of_le_pow {n k : ℕ} (h : n ≤ 2^k) : ceilBinary n ≤ k := by
  unfold ceilBinary
  split
  · omega
  · rename_i hn
    rw [Nat.log2_eq_log_two]
    have H := Nat.log_lt_of_lt_pow (b := 2) (x := k) (y := n-1)
      (by omega) (show n-1 < 2^k by omega)
    omega

private theorem ceilBinary_mul_pow_bound {A k L : ℕ} (hk : k ≤ L)
    (h : A*2^k ≤ 2^L) : ceilBinary A ≤ L-k := by
  have hM : A*2^k ≤ 2^(L-k)*2^k := by
    rw [← pow_add, Nat.sub_add_cancel hk]
    exact h
  apply ceilBinary_le_of_le_pow
  exact Nat.le_of_mul_le_mul_right hM (Nat.pow_pos (by decide : 0 < (2:ℕ)))

private theorem midCutoffNumeric {R A k s : ℕ}
    (hR0 : 1024 ≤ R) (hR1 : R < 4096)
    (hk : 2^k ≤ R) (hRA : A*2^k ≤ 4*R) (hs : s ≤ R) :
    84*(k*ceilBinary A+ceilBinary (20*s)) ≤ 5*R := by
  have hk12 : k ≤ 12 := by
    by_contra! h
    have hstep := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 13 ≤ k by omega)
    change 8192 ≤ 2^k at hstep
    omega
  by_cases hR2 : R < 2048
  · have hA : ceilBinary A ≤ 13-k :=
      ceilBinary_mul_pow_bound (by omega) (show A*2^k ≤ 2^13 by change A*2^k ≤ 8192; omega)
    have hS : ceilBinary (20*s) ≤ 16 :=
      ceilBinary_le_of_le_pow (show 20*s ≤ 2^16 by change 20*s ≤ 65536; omega)
    have hK : k*(13-k) ≤ 42 := by interval_cases k <;> decide
    have hM : k*ceilBinary A ≤ 42 := (Nat.mul_le_mul_left k hA).trans hK
    omega
  · have hA : ceilBinary A ≤ 14-k :=
      ceilBinary_mul_pow_bound (by omega) (show A*2^k ≤ 2^14 by change A*2^k ≤ 16384; omega)
    have hS : ceilBinary (20*s) ≤ 17 :=
      ceilBinary_le_of_le_pow (show 20*s ≤ 2^17 by change 20*s ≤ 131072; omega)
    have hK : k*(14-k) ≤ 49 := by interval_cases k <;> decide
    have hM : k*ceilBinary A ≤ 49 := (Nat.mul_le_mul_left k hA).trans hK
    omega

theorem from_finite_certificate (hCert : (exceptional.all Good)=true)
    (n R : ℕ) (hn : 0 < n) (hR : 2 ≤ R) (h_prod : (support R).prod=R)
    (hs : ∀ p ∈ (S n).primeFactors, p ∈ support R) : (S n:ℝ)/(n:ℝ) < R := by
  let P := support R
  let k := P.length
  let s := (ls P).length
  let A := limitA P
  have ⟨hk,hA,hs'⟩ := support_metrics hR h_prod
  have hs0 : 0 < s := by simp [s,ls]
  have hA0 : 0 < A := lt_of_lt_of_le (by decide : 0 < 4) (le_max_left _ _)
  by_cases hlarge : 4096 ≤ R
  · exact sigma_lt_of_numeric_log n R hn hs
      (SigmaCutoffs.global_abundancy_numeric_bound hlarge hk hA0 hA hs0 hs')
  · by_cases hr : 84*(k*ceilBinary A+ceilBinary (20*s)) ≤ 5*R
    · exact sigma_lt_of_numeric_log n R hn hs
        (SigmaCutoffs.small_abundancy_numeric_bound hA0 (ceilBinary_pow_ge A) hs0
           (ceilBinary_pow_ge (20*s)) hr)
    · have hMem : R ∈ exceptional := by
        have hRsmall : R < 1024 := by
          by_contra! hRM
          have hp (p : ℕ) (hp : p ∈ P) : 2 ≤ p := by
            change p ∈ support R at hp
            have hpm : p ∈ R.primeFactors := by
              rw [← support_toFinset]
              exact List.mem_toFinset.mpr hp
            exact (Nat.prime_of_mem_primeFactors hpm).two_le
          have hAB : A*2^k ≤ 4*R := by
            change limitA P * 2^P.length ≤ 4*R
            rw [← h_prod]
            exact limitA_times_pow_le P hp
          exact hr (midCutoffNumeric hRM (Nat.lt_of_not_ge hlarge) hk hAB hs')
        apply List.mem_filter.mpr
        refine ⟨List.mem_range.mpr hRsmall,?_⟩
        have Q : 84*((support R).length*ceilBinary (limitA (support R))+
          ceilBinary (20*(ls (support R)).length))>5*R := Nat.lt_of_not_ge hr
        simp [codedExceptional,hR,h_prod,Q]
      have hG := (List.all_eq_true.mp hCert) R hMem
      exact sigma_lt_of_Good hn hs hG

theorem primePowerAbundancyBound (hCert : exceptional.all Good=true) {n t b : ℕ}
    (hn : 0 < n) (ht : 2 ≤ t) (hb : 0 < b) (he : S n = t^b) : S n < t*n := by
  let R := ∏ p ∈ t.primeFactors,p
  obtain ⟨hR2,hRt,hProd,hRprime⟩ := support_Rad t ht
  have hSup (p : ℕ) (hp : p ∈ (S n).primeFactors) : p ∈ support R := by
    apply List.mem_toFinset.mp
    rw [support_toFinset,hRprime]
    rwa [he,Nat.primeFactors_pow t hb.ne'] at hp
  have H := from_finite_certificate hCert n R hn hR2 hProd hSup
  have H' := H.trans_le (show (R:ℝ) ≤ t by exact_mod_cast hRt)
  have Q := (div_lt_iff₀ (show (0:ℝ) < n by exact_mod_cast hn)).mp H'
  exact_mod_cast Q

end SigmaRootEnumAudit



namespace DivisorRootAudit
open Finset
open scoped BigOperators
abbrev S (n : ℕ) := ArithmeticFunction.sigma 1 n
noncomputable def K (n : ℕ) : ℝ := (S n : ℝ) ^ (1 / (n : ℝ))

private theorem sigma_ge_two_divisors {n s t : ℕ}
    (hn : n ≠ 0) (hs : s ∣ n) (ht : t ∣ n) (hst : s ≠ t) :
    s + t ≤ S n := by
  have hS : ({s,t} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨hs,hn⟩
    · exact Nat.mem_divisors.mpr ⟨ht,hn⟩
  have hEq : S n = ∑ d ∈ n.divisors, d := ArithmeticFunction.sigma_one_apply _
  rw [hEq]
  simpa [hst] using (sum_le_sum_of_subset (f := fun d => d) hS)

private theorem sigma_double_le (g : ℕ) : S (2*g) ≤ 3*S g := by
  obtain rfl | hg := eq_or_ne g 0
  · simp
  let L := g.divisors
  let M := L.image (fun u => 2*u)
  have hsub : (2*g).divisors ⊆ L ∪ M := by
    intro d hd
    have hD := (Nat.mem_divisors.mp hd).1
    apply mem_union.mpr
    by_cases hdiv : 2 ∣ d
    · right
      obtain ⟨u, rfl⟩ := hdiv
      exact mem_image.mpr ⟨u, Nat.mem_divisors.mpr
        ⟨Nat.dvd_of_mul_dvd_mul_left (by decide) hD,hg⟩, rfl⟩
    · left
      have hc : d.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hdiv).symm
      exact Nat.mem_divisors.mpr ⟨hc.dvd_of_dvd_mul_left hD,hg⟩
  have hUnion : (∑ d ∈ L ∪ M, d) ≤ (∑ d ∈ L, d)+(∑ d ∈ M,d) := by
    rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union Finset.disjoint_sdiff]
    exact Nat.add_le_add_left (sum_le_sum_of_subset Finset.sdiff_subset) _
  have him : (∑ d ∈ M, d) = 2 * S g := by
    simp only [S, ArithmeticFunction.sigma_one_apply]
    dsimp [M,L]
    rw [sum_image (by
      intro x hx y hy h
      change 2*x=2*y at h
      omega), Finset.mul_sum]
  have hUnfold : S (2*g) = ∑ d ∈ (2*g).divisors, d :=
    ArithmeticFunction.sigma_one_apply _
  rw [hUnfold]
  apply (sum_le_sum_of_subset hsub).trans (hUnion.trans ?_)
  have hL : (∑ d ∈ L,d) = S g := (ArithmeticFunction.sigma_one_apply _).symm
  rw [him,hL]
  omega

private theorem k_pow {n : ℕ} (hn : 0 < n) : (K n)^n = (S n : ℝ) := by
  rw [K, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [one_div, inv_mul_cancel₀ hnR, Real.rpow_one]

private theorem pair_of_eq_k {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (he : K m = K n) :
    (S m)^n = (S n)^m := by
  have E : (S m : ℝ)^n = (S n : ℝ)^m := by
    calc
      (S m : ℝ)^n = ((K m)^m)^n := by rw [k_pow hm]
      _ = ((K n)^n)^m := by rw [he, ← pow_mul, ← pow_mul, Nat.mul_comm m n]
      _ = (S n : ℝ)^m := by rw [k_pow hn]
  exact_mod_cast E

private theorem ge_nat_pow (t d : ℕ) (ht : 2 ≤ t) : d+1 ≤ t^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ]
    calc d+1+1 ≤ (d+1)*2 := by omega
         _ ≤ t^d*t := Nat.mul_le_mul ih ht

private theorem ge_nat_pow_three (t d : ℕ) (ht : 3 ≤ t) : d+3 ≤ t^(d+1) := by
  induction d with
  | zero => simpa using ht
  | succ d ih =>
    rw [pow_succ t (d+1)]
    calc d+1+3 ≤ (d+3)*3 := by omega
         _ ≤ t^(d+1)*t := Nat.mul_le_mul ih ht

theorem conditional_injective
    (abund : ∀ n t b : ℕ, 0 < n → 2 ≤ t → 0 < b → S n = t^b → S n < t*n) :
    ∀ m n : ℕ, 0 < m → 0 < n → K m = K n → m = n := by
  suffices prevent : ∀ m n : ℕ, 0 < m → m < n → K m ≠ K n by
    intro m n hm hn hh
    rcases lt_trichotomy m n with h | h | h
    · exact False.elim (prevent m n hm h hh)
    · exact h
    · exact False.elim (prevent n m hn h hh.symm)
  intro m n hm hmn hh
  have hn : 0 < n := hm.trans hmn
  obtain ⟨t, hM, hN⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hn.ne') (pair_of_eq_k hm hn hh)
  let g := n.gcd m
  let a := m / g
  let b := n / g
  change S m = t^a at hM
  change S n = t^b at hN
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn
  have hAg : a*g = m := Nat.div_mul_cancel (Nat.gcd_dvd_right n m)
  have hBg : b*g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n m)
  have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_right n m)) hg
  have hab : a < b := by
    have h : a*g < b*g := by rw [hAg,hBg]; exact hmn
    exact Nat.lt_of_mul_lt_mul_right h
  have hb : 0 < b := ha.trans hab
  have ht : 2 ≤ t := by
    have hn1 : 1 ≠ n := by omega
    have q := sigma_ge_two_divisors hn.ne' (one_dvd n) dvd_rfl hn1
    by_contra! ht
    have h := Nat.pow_le_pow_left (show t ≤ 1 by omega) b
    rw [one_pow, ← hN] at h
    omega
  have bound : S n < t*n := abund n t b hn ht hb hN
  by_cases ha1 : a=1
  · have hmG : g=m := by simpa [ha1] using hAg
    have tm : S g=t := by simpa [ha1,hmG] using hM
    have hg1 : 1 < g := by
      by_contra! h
      have g1 : g=1 := by omega
      have t1 : t=1 := by simpa [g1, ArithmeticFunction.sigma_one] using tm.symm
      omega
    have ht3 : 3 ≤ t := by
      have H := sigma_ge_two_divisors hg.ne' (one_dvd g) dvd_rfl (by omega : 1 ≠ g)
      omega
    have h2 : 2 ≤ b := by omega
    rcases eq_or_lt_of_le h2 with hb2 | hb3
    · have hG2 : 2*g=n := by simpa [← hb2] using hBg
      have hD := sigma_double_le g
      rw [hG2,hN,tm,←hb2,pow_two] at hD
      have htpos : 0 < t := by omega
      have ht_le : t ≤ 3 := Nat.le_of_mul_le_mul_right (by simpa [Nat.mul_comm] using hD) htpos
      have t3 : t=3 := by omega
      have hG : g ≤ 2 := by
        have hbnd := sigma_ge_two_divisors hg.ne' (one_dvd g) dvd_rfl (by omega : 1 ≠ g)
        omega
      have g2 : g=2 := by omega
      have n4 : n=4 := by omega
      have sig4 : S 4 = 7 := by
        change ArithmeticFunction.sigma 1 (2 ^ 2) = 7
        rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
        norm_num [Finset.sum_range_succ]
      rw [n4,sig4,t3,←hb2] at hN
      norm_num at hN
    · have pLt : t^(b-1) < b*g := by
        rw [hN, ←hBg, show t^b=t^(b-1)*t by
          conv_lhs => rw [show b=(b-1)+1 by omega,pow_succ],
          Nat.mul_comm t (b*g)] at bound
        exact Nat.lt_of_mul_lt_mul_right bound
      have tp := ge_nat_pow_three t (b-3) ht3
      have q : b ≤ t^(b-2) := by
        rwa [show b-3+3=b by omega,show b-3+1=b-2 by omega] at tp
      have hPow : t^(b-2)*t = t^(b-1) := by
        rw [← pow_succ]; congr 1; omega
      have lg : g < t := by
        have hbnd := sigma_ge_two_divisors hg.ne' (one_dvd g) dvd_rfl (by omega : 1 ≠ g)
        omega
      have C := Nat.mul_le_mul q (show g ≤ t from lg.le)
      rw [hPow] at C
      omega
  · let d := b-a
    have hd : 0 < d := by dsimp [d]; omega
    have hba : b=a+d := by dsimp [d]; omega
    have hm2 : g ≠ m := by
      intro h
      have hma : a*g=1*g := by simpa [h] using hAg
      have a1 : a=1 := Nat.eq_of_mul_eq_mul_right hg hma
      exact ha1 a1
    have hlow := sigma_ge_two_divisors hm.ne' (hAg ▸ dvd_mul_left g a) dvd_rfl hm2
    have hlow' : (a+1)*g ≤ t^a := by
      rw [Nat.add_mul,one_mul,hAg, ←hM]
      simpa [Nat.add_comm] using hlow
    have L : d ≤ t^(d-1) := by
      have Q := ge_nat_pow t (d-1) ht
      rwa [show d-1+1=d by omega] at Q
    have D : b ≤ t^(d-1)*(a+1) := by
      calc
        b = a+d := hba
        _ ≤ d*(a+1) := by
          rw [Nat.mul_add, Nat.mul_one]
          exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hd) _
        _ ≤ t^(d-1)*(a+1) := Nat.mul_le_mul_right _ L
    have B : t*b*g ≤ t^b := by
      calc
        t*b*g = b*(t*g) := by ring
        _ ≤ (t^(d-1)*(a+1))*(t*g) := Nat.mul_le_mul_right _ D
        _ = ((a+1)*g)*(t^(d-1)*t) := by ring
        _ ≤ t^a * (t^(d-1)*t) := Nat.mul_le_mul_right _ hlow'
        _ = t^b := by rw [←pow_succ, ←pow_add, hba, show d-1+1=d by omega]
    rw [Nat.mul_assoc,hBg,←hN] at B
    omega

end DivisorRootAudit

theorem A234519_of_finite_certificate
    (hCert : SigmaRootEnumAudit.exceptional.all SigmaRootEnumAudit.Good = true) :
    ∀ m n : ℕ, 0 < m → 0 < n → DivisorRootAudit.K m=DivisorRootAudit.K n → m=n := by
  apply DivisorRootAudit.conditional_injective
  intro n t b hn ht hb he
  exact SigmaRootEnumAudit.primePowerAbundancyBound hCert hn ht hb he



namespace SigmaRootVerifiedCertificate

def block0 : List Nat := [2,3,5,6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked0 : block0.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block1 : List Nat := [7,10,11,13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked1 : block1.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block2 : List Nat := [14,15,17,19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked2 : block2.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block3 : List Nat := [21,22,23,26]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked3 : block3.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block4 : List Nat := [29,30,31,33]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked4 : block4.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block5 : List Nat := [34,35,37,38]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked5 : block5.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block6 : List Nat := [39,41,42,43]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked6 : block6.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block7 : List Nat := [46,47,51,53]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked7 : block7.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block8 : List Nat := [55,57,58,59]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked8 : block8.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block9 : List Nat := [61,62,65,66]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked9 : block9.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block10 : List Nat := [67,69,70,71]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked10 : block10.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block11 : List Nat := [73,74,77,78]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked11 : block11.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block12 : List Nat := [79,82,83,85]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked12 : block12.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block13 : List Nat := [86,87,89,91]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked13 : block13.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block14 : List Nat := [93,94,95,97]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked14 : block14.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block15 : List Nat := [101,102,103,105]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked15 : block15.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block16 : List Nat := [106,107,109,110]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked16 : block16.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block17 : List Nat := [111,113,114,115]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked17 : block17.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block18 : List Nat := [118,119,122,123]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked18 : block18.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block19 : List Nat := [127,129,130,131]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked19 : block19.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block20 : List Nat := [133,134,137,138]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked20 : block20.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block21 : List Nat := [139,141,142,143]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked21 : block21.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block22 : List Nat := [145,146,149,151]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked22 : block22.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block23 : List Nat := [154,155,157,158]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked23 : block23.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block24 : List Nat := [159,161,163,165]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked24 : block24.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block25 : List Nat := [166,167,170,173]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked25 : block25.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block26 : List Nat := [174,177,178,179]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked26 : block26.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block27 : List Nat := [181,182,183,185]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked27 : block27.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block28 : List Nat := [186,187,190,191]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked28 : block28.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block29 : List Nat := [193,194,195,197]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked29 : block29.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block30 : List Nat := [199,201,202,203]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked30 : block30.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block31 : List Nat := [205,206,209,210]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked31 : block31.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block32 : List Nat := [211,213,214,215]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked32 : block32.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block33 : List Nat := [217,218,219,221]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked33 : block33.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block34 : List Nat := [222,223,226,227]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked34 : block34.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block35 : List Nat := [229,230,231,233]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked35 : block35.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block36 : List Nat := [235,237,238,239]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked36 : block36.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block37 : List Nat := [241,246,247,249]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked37 : block37.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block38 : List Nat := [251,253,254,255]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked38 : block38.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block39 : List Nat := [258,259,262,263]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked39 : block39.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block40 : List Nat := [265,266,267,273]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked40 : block40.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block41 : List Nat := [274,278,282,285]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked41 : block41.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block42 : List Nat := [286,287,290,291]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked42 : block42.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block43 : List Nat := [295,298,299,301]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked43 : block43.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block44 : List Nat := [302,303,305,309]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked44 : block44.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block45 : List Nat := [310,314,318,321]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked45 : block45.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block46 : List Nat := [322,326,327,329]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked46 : block46.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block47 : List Nat := [330,334,335,339]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked47 : block47.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block48 : List Nat := [345,346,354,355]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked48 : block48.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block49 : List Nat := [357,358,362,365]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked49 : block49.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block50 : List Nat := [366,370,374,382]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked50 : block50.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block51 : List Nat := [386,390,393,394]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked51 : block51.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block52 : List Nat := [398,399,402,410]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked52 : block52.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block53 : List Nat := [426,430,438,474]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked53 : block53.all SigmaRootEnumAudit.Good = true := by decide +kernel
def block54 : List Nat := [498]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checked54 : block54.all SigmaRootEnumAudit.Good = true := by decide +kernel
def exceptionalData : List Nat := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45 ++ block46 ++ block47 ++ block48 ++ block49 ++ block50 ++ block51 ++ block52 ++ block53 ++ block54
private def rangeChunk (i : Nat) : List Nat :=
  (List.range' (64*i) 64).filter SigmaRootEnumAudit.codedExceptional

private theorem rangeChunks (k : Nat) :
    (List.range' 0 (64*k)).filter SigmaRootEnumAudit.codedExceptional =
    (List.range k).flatMap rangeChunk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, ← List.range'_append_1, List.filter_append, ih,
      List.range_succ, List.flatMap_append]
    simp only [rangeChunk, Nat.zero_add, List.flatMap_cons, List.flatMap_nil, List.append_nil]

private theorem exceptionalAsChunks :
    SigmaRootEnumAudit.exceptional = (List.range 16).flatMap rangeChunk := by
  unfold SigmaRootEnumAudit.exceptional
  rw [List.range_eq_range']
  exact rangeChunks 16

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem codeChunk0 : rangeChunk 0 = [2,3,5,6,7,10,11,13,14,15,17,19,21,22,23,26,29,30,31,33,34,35,37,38,39,41,42,43,46,47,51,53,55,57,58,59,61,62] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem codeChunk1 : rangeChunk 1 = [65,66,67,69,70,71,73,74,77,78,79,82,83,85,86,87,89,91,93,94,95,97,101,102,103,105,106,107,109,110,111,113,114,115,118,119,122,123,127] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem codeChunk2 : rangeChunk 2 = [129,130,131,133,134,137,138,139,141,142,143,145,146,149,151,154,155,157,158,159,161,163,165,166,167,170,173,174,177,178,179,181,182,183,185,186,187,190,191] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem codeChunk3 : rangeChunk 3 = [193,194,195,197,199,201,202,203,205,206,209,210,211,213,214,215,217,218,219,221,222,223,226,227,229,230,231,233,235,237,238,239,241,246,247,249,251,253,254,255] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem codeChunk4 : rangeChunk 4 = [258,259,262,263,265,266,267,273,274,278,282,285,286,287,290,291,295,298,299,301,302,303,305,309,310,314,318] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem codeChunk5 : rangeChunk 5 = [321,322,326,327,329,330,334,335,339,345,346,354,355,357,358,362,365,366,370,374,382] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem codeChunk6 : rangeChunk 6 = [386,390,393,394,398,399,402,410,426,430,438] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem codeChunk7 : rangeChunk 7 = [474,498] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem codeChunk8 : rangeChunk 8 = [] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem codeChunk9 : rangeChunk 9 = [] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem codeChunk10 : rangeChunk 10 = [] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem codeChunk11 : rangeChunk 11 = [] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem codeChunk12 : rangeChunk 12 = [] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem codeChunk13 : rangeChunk 13 = [] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem codeChunk14 : rangeChunk 14 = [] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem codeChunk15 : rangeChunk 15 = [] := by decide +kernel

set_option maxRecDepth 12000 in
theorem exactExceptionalList : SigmaRootEnumAudit.exceptional = exceptionalData := by
  rw [exceptionalAsChunks, show List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] by decide]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    codeChunk0, codeChunk1, codeChunk2, codeChunk3, codeChunk4, codeChunk5, codeChunk6, codeChunk7,
    codeChunk8, codeChunk9, codeChunk10, codeChunk11, codeChunk12, codeChunk13, codeChunk14, codeChunk15] <;> rfl
theorem exactSmallPrefix : SigmaRootEnumAudit.exceptional.all SigmaRootEnumAudit.Good = true := by
  rw [exactExceptionalList]
  unfold exceptionalData
  simp only [List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,checked20,checked21,checked22,checked23,checked24,checked25,checked26,checked27,checked28,checked29,checked30,checked31,checked32,checked33,checked34,checked35,checked36,checked37,checked38,checked39,checked40,checked41,checked42,checked43,checked44,checked45,checked46,checked47,checked48,checked49,checked50,checked51,checked52,checked53,checked54,Bool.true_and]
end SigmaRootVerifiedCertificate

theorem A234519_standalone_solution :
    ∀ m n : ℕ, 0 < m → 0 < n → DivisorRootAudit.K m=DivisorRootAudit.K n → m=n := by
  exact A234519_of_finite_certificate SigmaRootVerifiedCertificate.exactSmallPrefix

theorem OMA.solution : type_of% @OMA.S_oeis_a234519.main := by
  intro m n hm hn h
  apply A234519_standalone_solution m n hm hn
  simpa only [OMA.S_oeis_a234519.k, DivisorRootAudit.K, DivisorRootAudit.S,
    ArithmeticFunction.sigma_one_apply] using h
