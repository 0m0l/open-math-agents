import OMAReductions.R_mo_338528_R2_H2_R1

-- Reduction mo-338528.R2.H2.R1.H2.R1 of step mo-338528.R2.H2.R1.H2
-- Credit: @a458312

namespace OMA.R_mo_338528_R2_H2_R1_H2_R1

open OMA.S_mo_338528 (u)
open Finset
open scoped Classical

/-!
A finite, one-scale criterion for the greedy no-three-in-line sequence.

Take L = 2^(2s). At stage k keep those n < L with no downward secant
from (n,v) of slope -p/q in the rectangle 1 ≤ q ≤ 2^k, 1 ≤ p ≤ 3·4^k.
The first rectangle has just the three slopes -1, -2 and -3.
Its reciprocal sum is exactly one, so even a sharp non-strict
single-direction estimate need not leave any candidates.

H1 supplies a positive initial proportion including that boundary case.
H2 controls the relative loss in just one enlargement at a time. For
each requested population A, the scale s ≥ A can be chosen freely.
There is no uniform margin above one half required across scales,
and the estimate need not apply to a population smaller than A.

The population lemma propagates the lower threshold without ever
appealing to the one-step estimate on a small set. Its gain over 2s
steps is at least (1+A)^2. Finally the elementary bound u j ≤ j^2
makes the last rectangle exhaustive, even without reducing fractions.
-/

/-- Uniform avoidance at the critical reciprocal sum. The family of
directions can be infinite. The distinguished member controls the
explicit constant, which is independent of all other slopes. -/
def H1 : Prop :=
  ∀ (f : ℕ → ℤ), (∀ i j n : ℕ, i < j → j < n →
    (f j - f i) * ((n : ℤ) - j) ≠ (f n - f j) * ((j : ℤ) - i)) →
  ∀ (V : ℤ) (P : Set (ℕ × ℕ)) (d : ℕ × ℕ),
    (∀ e ∈ P, 0 < e.1 ∧ 0 < e.2 ∧ Nat.Coprime e.1 e.2) →
    d ∈ P →
    (∀ D : Finset (ℕ × ℕ), (∀ e ∈ D, e ∈ P) →
      (∑ e ∈ D, (1 : ℚ) / (e.2 + 2)) ≤ 1) →
    ∀ L : ℕ, 16 * (d.2 + 2) ≤ L →
      d.2 * L ≤ 240 * (d.2 + 2)^3 *
        ((range L).filter fun n => ∀ e ∈ P,
          ((range n).filter fun i => 0 < e.1 ∧ 0 < e.2 ∧
            (e.2:ℤ) * (f i - V) = (e.1:ℤ) * ((n:ℤ) - i)).card < 2).card

/-- A one-step estimate on the actual greedy sequence. Doubling the
denominator cutoff also quadruples the numerator cutoff. It is enough
to keep slightly more than half of the survivors at each enlargement.
Only populations of size at least A have to be considered. -/
def H2 : Prop :=
  ∀ v : ℕ, 10 ≤ v → ∀ A : ℕ, 1 ≤ A → ∃ s : ℕ, A ≤ s ∧
    let G := fun k : ℕ => (range (2^(2*s))).filter fun n =>
        ∀ p ∈ Icc (1:ℕ) (3 * (2^k)^2), ∀ q ∈ Icc (1:ℕ) (2^k),
          ((range n).filter fun i =>
            (q:ℤ) * ((u i:ℤ) - v) = (p:ℤ) * ((n:ℤ) - i)).card < 2
    ∀ k : ℕ, k < 2*s → A ≤ (G k).card →
      (s+A) * (G k).card ≤ (2*s) * (G (k+1)).card

theorem first_box (h : H1) (v s : ℕ) (large : 48 ≤ 2^(2*s)) :
    let G := fun k : ℕ => (range (2^(2*s))).filter fun n =>
        ∀ p ∈ Icc (1:ℕ) (3 * (2^k)^2), ∀ q ∈ Icc (1:ℕ) (2^k),
          ((range n).filter fun i =>
            (q:ℤ) * ((u i:ℤ) - v) = (p:ℤ) * ((n:ℤ) - i)).card < 2
    2^(2*s) ≤ 6480*(G 0).card := by
  intro G
  let D : Finset (ℕ × ℕ) := {(1,1),(2,1),(3,1)}
  let f : ℕ → ℤ := fun i => (u i:ℤ)
  let L := 2^(2*s)
  let P : Set (ℕ × ℕ) := ↑D
  have good : ∀ e ∈ P, 0 < e.1 ∧ 0 < e.2 ∧ Nat.Coprime e.1 e.2 := by
    intro e he
    change e ∈ D at he
    simp only [D,mem_insert,mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> decide
  have budget (T : Finset (ℕ × ℕ)) (sub : ∀ e ∈ T, e ∈ P) :
      ∑ e ∈ T, (1:ℚ)/(e.2+2) ≤ 1 := by
    have le : T ⊆ D := fun e he => sub e he
    refine le_trans (sum_le_sum_of_subset_of_nonneg le (fun e _ _ => by positivity)) ?_
    norm_num [D]
  have special := h f SecantBridge.u_noThree v P (1,1) good
    (by change (1,1) ∈ D;simp [D]) budget L large
  let family (X : Set (ℕ × ℕ)) := (range L).filter fun n => ∀ e ∈ X,
    ((range n).filter fun i => 0 < e.1 ∧ 0 < e.2 ∧
      (e.2:ℤ) * (f i - v) = (e.1:ℤ) * ((n:ℤ) - i)).card < 2
  let E := family P
  have bound : L ≤ 6480 * E.card := by
    change 1 * L ≤ 240 * (1+2)^3 * E.card at special
    rw [one_mul,show (240:ℕ)*(1+2)^3=6480 by decide] at special
    exact special
  have sub : E ⊆ G 0 := by
    intro n hn
    simp only [E,family,G,mem_filter] at hn ⊢
    obtain ⟨le,ok⟩ := hn
    refine ⟨le,?_⟩
    intro p hp q hq
    norm_num [mem_Icc] at hp hq
    have pos : 0 < p := by omega
    have pos' : 0 < q := by omega
    have mem : (p,q) ∈ P := by
      change (p,q) ∈ D
      simp only [D,mem_insert,mem_singleton,Prod.mk.injEq]
      omega
    simpa only [pos,pos',true_and,f] using ok (p,q) mem
  exact bound.trans (Nat.mul_le_mul_left _ (card_le_card sub))

/-- At step n every smaller height is ruled out by a pair of earlier
columns, and the same pair cannot rule out two different heights. -/
theorem square_height (n : ℕ) : u n ≤ n^2 := by
  by_contra! h
  let T := range (n^2+1)
  let S := range n ×ˢ range n
  have blocked (m : ℕ) (hm : m ∈ T) :
      ∃ z ∈ S, z.1 < z.2 ∧
        ((u z.2:ℤ)-u z.1)*((n:ℤ)-z.2) = ((m:ℤ)-u z.2)*((z.2:ℤ)-z.1) := by
    have lt : m < u n := by have := mem_range.mp hm;omega
    have fail : ¬(∀ j < n, ∀ i < j,
        ((u j:ℤ)-u i)*((n:ℤ)-j) ≠ ((m:ℤ)-u j)*((j:ℤ)-i)) := by
      intro adm
      rw [u.eq_def n] at lt
      exact lt.not_ge (Nat.sInf_le adm)
    push Not at fail
    obtain ⟨j,hj,i,hi,eq⟩ := fail
    exact ⟨(i,j),mem_product.mpr ⟨mem_range.mpr (hi.trans hj),mem_range.mpr hj⟩,hi,eq⟩
  choose! edge valid hit using blocked
  have inj : Set.InjOn edge (↑T : Set ℕ) := by
    intro x hx y hy eq
    obtain ⟨lt,hx'⟩ := hit x hx
    have hy' := (hit y hy).2
    rw [← eq] at hy'
    have nz : ((edge x).2:ℤ)-(edge x).1 ≠ 0 := by omega
    have := mul_right_cancel₀ nz (hx'.symm.trans hy')
    omega
  have card := card_le_card_of_injOn edge valid inj
  simp only [T,S,card_product,card_range,sq] at card
  omega

/-- A natural-number version of Bernoulli's inequality.
No division by the scale or rounding is needed. -/
lemma amplify (s A : ℕ) (hs : 0 < s) : (A+1)*s^s ≤ (s+A)^s := by
  have grow (k : ℕ) : (s+k*A)*s^k ≤ s*(s+A)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        (s+(k+1)*A)*s^(k+1) ≤ (s+k*A)*s^k*(s+A) := by
          rw [pow_succ]
          nlinarith only [Nat.zero_le (k*A^2*s^k)]
        _ ≤ s*(s+A)^k*(s+A) := Nat.mul_le_mul_right _ ih
        _ = s*(s+A)^(k+1) := by rw [pow_succ,mul_assoc]
  apply (Nat.mul_le_mul_left_iff hs).mp
  rw [← mul_assoc,show s*(A+1)=s+s*A by ring]
  exact grow s

/-- Apply the local loss estimate only while at least A options are
present. The potential at each stage implies precisely that threshold. -/
theorem population (c : ℕ → ℕ) (s A : ℕ) (large : 6480 ≤ A) (hs : A ≤ s)
    (base : 2^(2*s) ≤ 6480*c 0)
    (step : ∀ k : ℕ, k < 2*s → A ≤ c k → (s+A)*c k ≤ (2*s)*c (k+1)) :
    A ≤ c (2*s) := by
  have start : A*(2*s)^(2*s) ≤ c 0*(s+A)^(2*s) := by
    have boost : 6480*A*s^(2*s) ≤ (s+A)^(2*s) := by
      rw [mul_comm 2 s,pow_mul,pow_mul]
      have h := Nat.pow_le_pow_left (amplify s A (by omega)) 2
      rw [mul_pow] at h
      exact (Nat.mul_le_mul_right _ (show 6480*A ≤ (A+1)^2 by nlinarith)).trans h
    calc
      A*(2*s)^(2*s) = 2^(2*s)*(A*s^(2*s)) := by rw [mul_pow];ring
      _ ≤ 6480*c 0*(A*s^(2*s)) := Nat.mul_le_mul_right _ base
      _ = c 0*(6480*A*s^(2*s)) := by ring
      _ ≤ c 0*(s+A)^(2*s) := Nat.mul_le_mul_left _ boost
  have inv (k : ℕ) (hk : k ≤ 2*s) :
      A*(2*s)^(2*s-k) ≤ c k*(s+A)^(2*s-k) := by
    induction k with
    | zero => simpa only [Nat.sub_zero] using start
    | succ k ih =>
      have prev := ih (by omega)
      have alive : A ≤ c k := by
        have pos : 0 < (s+A)^(2*s-k) := Nat.pow_pos (by omega)
        apply (Nat.mul_le_mul_right_iff pos).mp
        exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans prev
      have move := step k (by omega) alive
      let d := 2*s-(k+1)
      rw [show 2*s-k=d+1 by unfold d;omega,pow_succ,pow_succ] at prev
      apply (Nat.mul_le_mul_right_iff (by omega : 0 < 2*s)).mp
      calc
        A*(2*s)^d*(2*s) = A*((2*s)^d*(2*s)) := by ring
        _ ≤ c k*((s+A)^d*(s+A)) := prev
        _ = (s+A)*c k*(s+A)^d := by ring
        _ ≤ (2*s)*c (k+1)*(s+A)^d := Nat.mul_le_mul_right _ move
        _ = c (k+1)*(s+A)^d*(2*s) := by ring
  simpa only [Nat.sub_self,pow_zero,mul_one] using inv (2*s) le_rfl

/-- At the last box even the unreduced direction to the later
endpoint of any putative blocking secant lies inside the box. -/
theorem last_box (v s : ℕ) :
    let G := fun k : ℕ => (range (2^(2*s))).filter fun n =>
        ∀ p ∈ Icc (1:ℕ) (3 * (2^k)^2), ∀ q ∈ Icc (1:ℕ) (2^k),
          ((range n).filter fun i =>
            (q:ℤ) * ((u i:ℤ) - v) = (p:ℤ) * ((n:ℤ) - i)).card < 2
    ∀ n ∈ G (2*s), ∀ j < n, ∀ i < j, 0 ≤ i → v < u j → u j < u i →
      ((u j:ℤ)-u i)*((n:ℤ)-j) ≠ ((v:ℤ)-u j)*((j:ℤ)-i) := by
  intro G n hn j hj i hi _ high _ hit
  simp only [G,mem_filter,mem_range] at hn
  obtain ⟨len,good⟩ := hn
  let p := u j - v
  let q := n - j
  have hp : p ∈ Icc 1 (3 * (2^(2*s))^2) := by
    have le := (square_height j).trans (Nat.pow_le_pow_left (hj.trans len).le 2)
    exact mem_Icc.mpr ⟨by unfold p;omega,by unfold p;omega⟩
  have hq : q ∈ Icc 1 (2^(2*s)) := mem_Icc.mpr ⟨by unfold q;omega,by unfold q;omega⟩
  have hp' : (p:ℤ) = (u j:ℤ)-v := Nat.cast_sub high.le
  have hq' : (q:ℤ) = (n:ℤ)-j := Nat.cast_sub hj.le
  have small := Nat.le_of_lt_succ (good p hp q hq)
  apply hi.ne
  apply card_le_one.mp small
  · simp only [mem_filter,mem_range]
    refine ⟨hi.trans hj,?_⟩
    rw [hp',hq']
    linear_combination -hit
  simp only [mem_filter,mem_range]
  exact ⟨hj,by rw [hp',hq'];ring⟩

/-- The box population cannot collapse at an untested small
population. This gives arbitrarily late unblocked columns. -/
theorem main : H1 → H2 → OMA.R_mo_338528_R2_H2_R1.H2 := by
  intro first enlarge v hv
  refine ⟨v,0,le_rfl,?_⟩
  intro M _
  let A := M+6480
  have large : 6480 ≤ A := by unfold A;omega
  obtain ⟨s,hs,step⟩ := enlarge v hv A (by omega)
  let G := fun k : ℕ => (range (2^(2*s))).filter fun n =>
        ∀ p ∈ Icc (1:ℕ) (3 * (2^k)^2), ∀ q ∈ Icc (1:ℕ) (2^k),
          ((range n).filter fun i =>
            (q:ℤ) * ((u i:ℤ) - v) = (p:ℤ) * ((n:ℤ) - i)).card < 2
  have len : 48 ≤ (2:ℕ)^(2*s) :=
    le_trans (by decide : 48 ≤ (2:ℕ)^6) (Nat.pow_le_pow_right (by decide) (by omega))
  have card : A ≤ (G (2*s)).card :=
    population (fun k => (G k).card) s A large hs (first_box first v s len) step
  have ex : ∃ n ∈ G (2*s), M ≤ n := by
    by_contra! h
    have sub : G (2*s) ⊆ range M := fun n hn => mem_range.mpr (h n hn)
    have le := card.trans (card_le_card sub)
    rw [card_range] at le
    unfold A at le
    omega
  obtain ⟨n,hn,le⟩ := ex
  exact ⟨n,le,(LatticeRay.card_iff u v v 0 n le_rfl).mp (last_box v s n hn)⟩

end OMA.R_mo_338528_R2_H2_R1_H2_R1
