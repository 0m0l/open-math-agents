import OMAStatements.S_mo_222450
import Mathlib

open OMA.S_mo_222450

namespace MO222450

local instance (R : CRing) : Std.Associative R.mul := ⟨R.mul_assoc⟩
local instance (R : CRing) : Std.Commutative R.mul := ⟨R.mul_comm⟩

private theorem az (R : CRing) (x : R.carrier) : R.add x R.zero = x := by
  rw [R.add_comm, R.zero_add]

private theorem zm (R : CRing) (x : R.carrier) : R.mul x R.zero = R.zero := by
  have h : R.add (R.mul x R.zero) (R.mul x R.zero) = R.mul x R.zero := by
    rw [← R.left_distrib, R.zero_add]
  have h' := congrArg (R.add (R.neg (R.mul x R.zero))) h
  simpa only [← R.add_assoc, R.add_left_neg, R.zero_add] using h'

private theorem mo (R : CRing) (x : R.carrier) : R.mul x R.one = x := by
  rw [R.mul_comm, R.one_mul]

private theorem pwadd (R : CRing) (x : R.carrier) (n k : Nat) :
    ringPow R x (n+k) = R.mul (ringPow R x n) (ringPow R x k) := by
  induction n with
  | zero => rw [Nat.zero_add, ringPow, R.one_mul]
  | succ n ih => rw [Nat.succ_add, ringPow, ih, ringPow, R.mul_assoc]

private theorem pwmul (R : CRing) (x : R.carrier) (a n : Nat) :
    ringPow R (ringPow R x a) n = ringPow R x (a*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ringPow, ih, Nat.mul_succ, Nat.add_comm (a*n), pwadd]

private theorem primeMax {R : CRing} {m : OMA.S_mo_222450.Ideal R}
    (hm : IsMaximalIdeal R m) : IsPrimeIdeal R m := by
  refine ⟨hm.proper, ?_⟩
  intro u v huv
  by_cases hu : m.mem u
  · exact Or.inl hu
  · obtain ⟨s,t,ht,hst⟩ := hm.comaximal u hu
    apply Or.inr
    have H := m.add_mem (m.mul_mem s huv) (m.mul_mem v ht)
    have E : R.mul s (R.mul u v) = R.mul v (R.mul u s) := by
      ac_rfl
    rwa [E, ← R.left_distrib, hst, mo] at H

private theorem primePow {R : CRing} {p : OMA.S_mo_222450.Ideal R}
    (hp : IsPrimeIdeal R p) (x : R.carrier) (n : Nat) :
    p.mem (ringPow R x n) → p.mem x := by
  induction n with
  | zero => exact fun h => (hp.proper h).elim
  | succ n ih => exact fun h => (hp.mul_or h).elim id ih

private theorem powMem {R : CRing} {m : OMA.S_mo_222450.Ideal R}
    {x : R.carrier} (hx : m.mem x) (n : Nat) : IdealPowMem R m n (ringPow R x n) := by
  induction n with
  | zero => exact IdealPowMem.zero_pow _
  | succ n ih => exact IdealPowMem.mul_step hx ih

private theorem powSubset {R : CRing} {m : OMA.S_mo_222450.Ideal R}
    {n : Nat} {x : R.carrier} (hx : IdealPowMem R m n x) : 0 < n → m.mem x := by
  induction hx with
  | zero_pow => omega
  | zero_mem => exact fun _ => m.zero_mem
  | add_mem _ _ ih ih' => exact fun hn => m.add_mem (ih hn) (ih' hn)
  | @mul_step _ a b ha _ _ =>
    intro _
    rw [R.mul_comm]
    exact m.mul_mem b ha

private theorem primary {R : CRing} {m I : OMA.S_mo_222450.Ideal R}
    (hm : IsMaximalIdeal R m) (a : Nat)
    (hl : ∀ r, m.mem r → I.mem (ringPow R r a)) (hr : ∀ r, I.mem r → m.mem r) :
    IsPrimaryIdeal R I m := by
  refine ⟨fun h => hm.proper (hr _ h), fun r => ⟨?_, fun h => ⟨a, hl _ h⟩⟩, ?_⟩
  · rintro ⟨k,hk⟩
    exact primePow (primeMax hm) r k (hr _ hk)
  · intro u v huv hu
    by_cases hv : m.mem v
    · exact ⟨a, hl _ hv⟩
    · obtain ⟨s,t,ht,hst⟩ := hm.comaximal v hv
      have step (n : Nat) (ih : I.mem (R.mul u (ringPow R t (n+1)))) :
          I.mem (R.mul u (ringPow R t n)) := by
        have h := I.add_mem (I.mul_mem (R.mul s (ringPow R t n)) huv) ih
        rw [ringPow] at h
        have e₁ : R.mul (R.mul s (ringPow R t n)) (R.mul u v) =
            R.mul (R.mul u (ringPow R t n)) (R.mul v s) := by ac_rfl
        have e₂ : R.mul u (R.mul t (ringPow R t n)) =
            R.mul (R.mul u (ringPow R t n)) t := by ac_rfl
        rwa [e₁, e₂, ← R.left_distrib, hst, mo] at h
      have down (n : Nat) : I.mem (R.mul u (ringPow R t n)) → I.mem u := by
        induction n with
        | zero => simp only [ringPow, mo, imp_self]
        | succ n ih => exact fun h => ih (step n h)
      exact (hu (down a (I.mul_mem u (hl _ ht)))).elim

private theorem sumMem {R : CRing} (m : OMA.S_mo_222450.Ideal R) (n : Nat)
    (f : Fin n → R.carrier) (hf : ∀ i, m.mem (f i)) : m.mem (ringSumFin R n f) := by
  induction n with
  | zero => exact m.zero_mem
  | succ n ih =>
    exact m.add_mem (ih _ (fun i => hf _)) (hf _)

private theorem subsetIntegral {R : CRing} {J : OMA.S_mo_222450.Ideal R}
    {r : R.carrier} (h : J.mem r) : IsIntegralOverIdeal R J r := by
  refine ⟨1, fun _ => R.neg r, by decide, ?_, ?_⟩
  · intro i
    obtain hi : i.val = 0 := by omega
    rw [hi]
    have hh : J.mem (R.neg r) := by
      have hzero : R.mul (R.neg R.one) r = R.neg r := by
        have e : R.add (R.mul (R.neg R.one) r) r = R.zero := by
          calc
            _ = R.add (R.mul r (R.neg R.one)) (R.mul r R.one) := by
              rw [R.mul_comm (R.neg R.one), mo]
            _ = _ := by rw [← R.left_distrib, R.add_left_neg, zm]
        calc
          _ = R.add (R.mul (R.neg R.one) r) (R.add r (R.neg r)) := by
            rw [R.add_comm r, R.add_left_neg, az]
          _ = _ := by rw [← R.add_assoc, e, R.zero_add]
      rw [← hzero]
      exact J.mul_mem _ h
    rw [← mo R (R.neg r)]
    exact IdealPowMem.mul_step hh (IdealPowMem.zero_pow _)
  · change R.add (R.mul r R.one) (R.add R.zero (R.mul (R.neg r) R.one)) = R.zero
    rw [R.zero_add, mo, mo, R.add_comm, R.add_left_neg]

private theorem integralSubset {R : CRing} {m : OMA.S_mo_222450.Ideal R}
    (hm : IsMaximalIdeal R m) {a : Nat} (ha : 0 < a) {r : R.carrier}
    (h : IsIntegralOverIdeal R (idealPowIdeal R m a) r) : m.mem r := by
  obtain ⟨d,c,_,hc,he⟩ := h
  let s := ringSumFin R d (fun i => R.mul (c i) (ringPow R r (d - (i.val+1))))
  have hs : m.mem s := sumMem m d _ (fun i => by
    rw [R.mul_comm]
    exact m.mul_mem _ (powSubset (powSubset (hc i) (Nat.succ_pos _)) ha))
  have hz : R.add (ringPow R r d) s = R.zero := he
  have e : R.mul (R.neg R.one) s = ringPow R r d := by
    have e₀ : R.add (R.mul (R.neg R.one) s) s = R.zero := by
      calc
        _ = R.add (R.mul s (R.neg R.one)) (R.mul s R.one) := by
          rw [R.mul_comm (R.neg R.one), mo]
        _ = _ := by rw [← R.left_distrib, R.add_left_neg, zm]
    calc
      _ = R.add (R.mul (R.neg R.one) s) (R.add s (ringPow R r d)) := by
        rw [R.add_comm s, hz, az]
      _ = _ := by rw [← R.add_assoc, e₀, R.zero_add]
  exact primePow (primeMax hm) r d (e ▸ m.mul_mem _ hs)

private theorem gradedPow {A : CRing} {S : GradedSubring A} {d : Nat} {g : A.carrier}
    (hg : S.mem d g) (k : Nat) : S.mem (k*d) (ringPow A g k) := by
  induction k with
  | zero => simpa only [Nat.zero_mul, ringPow] using S.one_mem
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm]
    exact S.mul_mem hg ih

private theorem charts (A : CRing) (S T : GradedSubring A) (a d : Nat) (g : A.carrier)
    (ha : 0 < a) (hg : S.mem d g)
    (hST : ∀ n x, S.mem (n*a) x ↔ T.mem n x) :
    ∃ hga : T.mem d (ringPow A g a), Nonempty (HomogLocIso hg hga) := by
  let G := ringPow A g a
  let P := ringPow A g
  let Q := ringPow A G
  let pad := fun n : Nat => (a-1)*n
  have ep (n : Nat) : a*n = n + pad n := by
    dsimp [pad]
    calc
      a*n = (1 + (a-1))*n := by
        congr 1
        omega
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]
  have pq (n : Nat) : Q n = P (a*n) := pwmul A g a n
  have qp (n : Nat) : Q n = A.mul (P n) (P (pad n)) := by
    rw [pq, ep]
    exact pwadd A g _ _
  have pa (n k : Nat) : P (pad (n+k)) = A.mul (P (pad n)) (P (pad k)) := by
    dsimp [pad]
    rw [Nat.mul_add]
    exact pwadd A g _ _
  have hga : T.mem d G := (hST _ _).mp (by
    rw [Nat.mul_comm]
    exact gradedPow hg a)
  let F (u : HomogFrac S d g) : HomogFrac T d G :=
    ⟨u.exp, A.mul u.num (P (pad u.exp)), (hST _ _).mp (by
      rw [Nat.mul_right_comm, Nat.mul_comm u.exp a, ep, Nat.add_mul]
      exact S.mul_mem u.num_mem (gradedPow hg _))⟩
  let B (v : HomogFrac T d G) : HomogFrac S d g :=
    ⟨a*v.exp, v.num, by
      rw [Nat.mul_comm a, Nat.mul_right_comm]
      exact (hST _ _).mpr v.num_mem⟩
  have same (u v : HomogFrac T d G) (he : u.exp = v.exp) (hn : u.num = v.num) :
      HomogFracEq u v := by
    refine ⟨0, ?_⟩
    rw [he, hn]
  refine ⟨hga, ⟨⟨F, B, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro u v h
    obtain ⟨m, hm⟩ := h
    refine ⟨m, ?_⟩
    change A.mul (Q m) (A.mul (A.mul u.num (P (pad u.exp))) (Q v.exp)) =
      A.mul (Q m) (A.mul (A.mul v.num (P (pad v.exp))) (Q u.exp))
    change A.mul (P m) (A.mul u.num (P v.exp)) =
      A.mul (P m) (A.mul v.num (P u.exp)) at hm
    simp only [qp]
    calc
      _ = A.mul (A.mul (P (pad m)) (A.mul (P (pad u.exp)) (P (pad v.exp))))
          (A.mul (P m) (A.mul u.num (P v.exp))) := by ac_rfl
      _ = A.mul (A.mul (P (pad m)) (A.mul (P (pad u.exp)) (P (pad v.exp))))
          (A.mul (P m) (A.mul v.num (P u.exp))) := by rw [hm]
      _ = _ := by ac_rfl
  · intro u v h
    obtain ⟨m, hm⟩ := h
    refine ⟨a*m, ?_⟩
    change A.mul (Q m) (A.mul u.num (Q v.exp)) =
      A.mul (Q m) (A.mul v.num (Q u.exp)) at hm
    simpa only [pq] using hm
  · apply same
    · rfl
    · change A.mul A.zero A.one = A.zero
      exact mo A _
  · apply same
    · rfl
    · change A.mul A.one A.one = A.one
      exact mo A _
  · intro u v
    apply same
    · rfl
    · change A.mul (A.add (A.mul u.num (P v.exp)) (A.mul v.num (P u.exp)))
        (P (pad (u.exp + v.exp))) =
      A.add (A.mul (A.mul u.num (P (pad u.exp))) (Q v.exp))
        (A.mul (A.mul v.num (P (pad v.exp))) (Q u.exp))
      rw [pa, A.mul_comm (A.add _ _), A.left_distrib, qp, qp]
      congr 1 <;> ac_rfl
  · intro u v
    apply same
    · rfl
    · change A.mul (A.mul u.num v.num) (P (pad (u.exp + v.exp))) =
      A.mul (A.mul u.num (P (pad u.exp))) (A.mul v.num (P (pad v.exp)))
      rw [pa]
      ac_rfl
  · intro u
    refine ⟨0, ?_⟩
    change A.mul A.one (A.mul (A.mul u.num (P (pad u.exp))) (P u.exp)) =
      A.mul A.one (A.mul u.num (P (a*u.exp)))
    rw [← pq, qp]
    ac_rfl
  · intro v
    refine ⟨0, ?_⟩
    change A.mul A.one (A.mul (A.mul v.num (P (pad (a*v.exp)))) (Q v.exp)) =
      A.mul A.one (A.mul v.num (Q (a*v.exp)))
    rw [qp (a*v.exp), pq v.exp]
    ac_rfl

open scoped BigOperators
open Polynomial

private def f3val : F3 → ZMod 3
  | .z0 => 0
  | .z1 => 1
  | .z2 => 2

private theorem f3val_inj : Function.Injective f3val := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact False.elim (by revert h; decide)

private theorem f3val_add (a b : F3) : f3val (f3Add a b) = f3val a + f3val b := by
  cases a <;> cases b <;> decide

private theorem f3val_mul (a b : F3) : f3val (f3Mul a b) = f3val a * f3val b := by
  cases a <;> cases b <;> decide

private theorem f3val_sum (n : Nat) (f : Nat → F3) :
    f3val (f3SumNat n f) = ∑ i ∈ Finset.range n, f3val (f i) := by
  induction n with
  | zero => simp [f3SumNat, f3val]
  | succ n ih => rw [f3SumNat, f3val_add, ih, Finset.sum_range_succ]

private noncomputable def poly (p : Poly2) : Polynomial (Polynomial (ZMod 3)) :=
  ∑ i ∈ Finset.range (p.bound+1), monomial i
    (∑ j ∈ Finset.range (p.bound+1), monomial j (f3val (p.coeff i j)))

private theorem poly_coeff (p : Poly2) (i j : Nat) :
    ((poly p).coeff i).coeff j = f3val (p.coeff i j) := by
  classical
  by_cases hi : i ≤ p.bound <;> by_cases hj : j ≤ p.bound
  · simp [poly, finsetSum_coeff, coeff_monomial, hi, hj]
  · have h := p.vanish i j (Or.inr (by omega))
    simp [poly, finsetSum_coeff, coeff_monomial, hi, hj, h, f3val]
  all_goals
    have h := p.vanish i j (Or.inl (by omega))
    simp [poly, finsetSum_coeff, coeff_monomial, hi, h, f3val]

private theorem poly_eq (p q : Poly2) : Poly2Eq p q ↔ poly p = poly q := by
  constructor
  · intro h
    apply Polynomial.ext
    intro i
    apply Polynomial.ext
    intro j
    rw [poly_coeff, poly_coeff, h i j]
  · intro h i j
    apply f3val_inj
    rw [← poly_coeff, h, poly_coeff]

private theorem poly_add (p q : Poly2) : poly (p2Add p q) = poly p + poly q := by
  apply Polynomial.ext
  intro i
  apply Polynomial.ext
  intro j
  simp [poly_coeff, p2Add, f3val_add]

private theorem sum_trunc (n N : Nat) (f : Nat → ZMod 3)
    (hf : ∀ i, N ≤ i → f i = 0) :
    (∑ i ∈ Finset.range N, if i ≤ n then f i else 0) =
      ∑ i ∈ Finset.range (n+1), f i := by
  by_cases h : N ≤ n+1
  · calc
      _ = ∑ i ∈ Finset.range N, f i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        exact if_pos (by omega)
      _ = _ := Finset.sum_subset (Finset.range_mono h) (by
        intro i _ hi
        rw [Finset.mem_range] at hi
        exact hf i (by omega))
  · calc
      _ = ∑ i ∈ Finset.range (n+1), (if i ≤ n then f i else 0) := by
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro i _ hi
        rw [Finset.mem_range] at hi
        exact if_neg (by omega)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        exact if_pos (by omega)

private theorem poly_mul (p q : Poly2) : poly (p2Mul p q) = poly p * poly q := by
  apply Polynomial.ext
  intro i
  apply Polynomial.ext
  intro j
  rw [poly_coeff, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, finsetSum_coeff]
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, poly_coeff]
  let f (a b : Nat) := f3val (p.coeff a b) * f3val (q.coeff (i-a) (j-b))
  change f3val ((p2Mul p q).coeff i j) = ∑ a ∈ Finset.range (i+1), ∑ b ∈ Finset.range (j+1), f a b
  simp only [p2Mul, f3val_sum]
  have e (a b : Nat) :
      f3val (if a ≤ i ∧ b ≤ j then f3Mul (p.coeff a b) (q.coeff (i-a) (j-b)) else .z0) =
        if a ≤ i then (if b ≤ j then f a b else 0) else 0 := by
    by_cases ha : a ≤ i <;> by_cases hb : b ≤ j <;> simp [ha, hb, f, f3val_mul, show f3val F3.z0 = 0 from rfl]
  simp only [e]
  have inner (a : Nat) :
      (∑ b ∈ Finset.range (p.bound+1), if a ≤ i then (if b ≤ j then f a b else 0) else 0) =
        if a ≤ i then (∑ b ∈ Finset.range (j+1), f a b) else 0 := by
    by_cases ha : a ≤ i
    · simp only [if_pos ha]
      apply sum_trunc
      intro b hb
      simp [f, p.vanish a b (Or.inr (by omega)), f3val]
    · simp [ha]
  simp only [inner]
  apply sum_trunc
  intro a ha
  apply Finset.sum_eq_zero
  intro b _
  simp [f, p.vanish a b (Or.inl (by omega)), f3val]

private theorem poly_zero : poly p2Zero = 0 := by
  apply Polynomial.ext
  intro i
  apply Polynomial.ext
  intro j
  simp [poly_coeff, p2Zero, f3val]

private theorem poly_const (c : F3) :
    poly (p2Const c) = monomial 0 (monomial 0 (f3val c)) := by
  apply Polynomial.ext
  intro i
  apply Polynomial.ext
  intro j
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp [poly_coeff, p2Const, coeff_C, hi, hj, show f3val F3.z0 = 0 from rfl]

private theorem poly_mono (a b : Nat) :
    poly (p2Mono a b) = monomial a (monomial b (1 : ZMod 3)) := by
  apply Polynomial.ext
  intro i
  apply Polynomial.ext
  intro j
  by_cases hi : i = a <;> by_cases hj : j = b <;>
    simp [poly_coeff, p2Mono, coeff_monomial, eq_comm (a := a), eq_comm (a := b), hi, hj, f3val]

private theorem poly_monomial (a b : Nat) :
    poly (p2Mono a b) = (X : Polynomial (Polynomial (ZMod 3))) ^ a *
      (C (X : Polynomial (ZMod 3))) ^ b := by
  rw [poly_mono, ← X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, map_pow, mul_comm]

private theorem poly_one : poly (p2Const F3.z1) = 1 := by
  rw [poly_const, monomial_zero_left, monomial_zero_left]
  simp [f3val]

private theorem poly_disc :
    poly discBlowupChart =
      (X : Polynomial (Polynomial (ZMod 3))) ^ 2 * poly discNormChart := by
  simp only [discBlowupChart, discNormChart, poly_add, poly_monomial, poly_one]
  ring

private theorem poly_x :
    poly (p2Mono 1 0) = (X : Polynomial (Polynomial (ZMod 3))) := by
  simp [poly_monomial]

end MO222450

open MO222450

theorem OMA.solution : type_of% @OMA.S_mo_222450.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R m I a hm _ hl hr
    refine ⟨primary hm a hl hr, ?_⟩
    rintro p hp ⟨t, ht, htp⟩
    exact ⟨ringPow R t a, hl _ ht, fun h => htp (primePow hp t a h)⟩
  · intro R m a hm ha
    refine ⟨fun r h => subsetIntegral (J := idealPowIdeal R m a) h,
      fun r => integralSubset hm ha, ?_⟩
    intro I hl hr
    exact primary hm a (fun r h => hl _ (powMem h a))
      (fun r h => integralSubset hm ha (hr r h))
  · intro A S a d g ha hg
    exact charts A S (veronese S a) a d g ha hg (fun _ _ => Iff.rfl)
  · intro A S T a d g ha hg hST
    exact charts A S T a d g ha hg hST
  · refine ⟨⟨by rfl, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have e : F3.z1 = F3.z0 := h.2.2.2
      cases e
    · constructor
      · intro i j h
        have hi : i < 4 := by omega
        have hj : j < 4 := by omega
        interval_cases i <;> interval_cases j <;> first | omega | decide
      · intro i j h
        have hi : i < 3 := by omega
        have hj : j < 3 := by omega
        interval_cases i <;> interval_cases j <;> first | omega | decide
    · simp [QuadExtEq, poly_eq, chartMap, qeZero, poly_zero, poly_mul]
    · simp [QuadExtEq, poly_eq, chartMap, qeOne, poly_zero, poly_mul]
    · intro a b
      simp [QuadExtEq, poly_eq, chartMap, qeAdd, poly_add, poly_mul, mul_add]
    · intro a b
      simp only [QuadExtEq, poly_eq, chartMap, qeMul, poly_add, poly_mul, poly_x, poly_disc]
      constructor <;> ring
    · intro a b h
      simp only [QuadExtEq, poly_eq, chartMap, poly_mul, poly_x] at h ⊢
      exact ⟨h.1, mul_left_cancel₀ Polynomial.X_ne_zero h.2⟩
    · simp [QuadExtEq, poly_eq, qeMul, chartMap, chartX, normU, chartZ1,
        poly_add, poly_mul, poly_zero, poly_one]
    · simp [QuadExtEq, poly_eq, qeMul, chartMap, normU, chartOnePlusY4,
        poly_add, poly_mul, poly_zero, poly_one]
    · rintro ⟨a, h⟩
      have e := h.2 0 0
      change F3.z0 = F3.z1 at e
      cases e
