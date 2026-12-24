import OMAReductions.R_oeis_a364131_R2
import Mathlib

/-!
Reduction of oeis-a364131.R2.H1.

The least prime divisor of a nontrivial quotient gives a stronger
inequality than comparing the sizes of the two sides. In the squarefree
case this removes every support with at most three primes. It also
bounds the least prime in terms of the number of primes in the support.
For repeated factors we retain the local obstruction at 3.
-/

namespace OMA.R_oeis_a364131_R2_H1_R1

open Finset ArithmeticFunction

/-- Squarefree supports after the congruence and quotient bounds. -/
def H1 : Prop :=
  ∀ S : Finset ℕ, 4 ≤ S.card →
    (∀ p ∈ S, p.Prime ∧ 17 ≤ p ∧ p % 3 ≠ 1) →
    (∃ m ∈ S, (∀ p ∈ S, m ≤ p) ∧
      m^2+m+1 ≤ Nat.nth Nat.Prime (Nat.primeCounting' m + 1) * 4^(S.card-1)) →
    ¬ (∏ p ∈ S, (p^2+p+1)) ∣
      ∏ p ∈ S, (Nat.nth Nat.Prime (Nat.primeCounting' p + 1))^2

/-- The remaining configurations have at least one repeated prime.
No geometric factor can have a factor of 3. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ) (e : ℕ → ℕ),
    (∀ p ∈ S, p.Prime ∧ 2 < p ∧ 0 < e p) →
    (∃ p ∈ S, 2 ≤ e p) →
    (∀ p ∈ S, ¬ 3 ∣ ∑ i ∈ range (2*e p+1), p^i) →
    ¬ (∏ p ∈ S, ∑ i ∈ range (2*e p+1), p^i) ∣
      ∏ p ∈ S, (Nat.nth Nat.Prime (Nat.primeCounting' p + 1))^(2*e p)

-- Adapted from the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a364131.R2.lean#L200-L220 (via LTS Wiki)
theorem successor_bounds {p : ℕ} (hp : p.Prime) :
    let q := Nat.nth Nat.Prime (Nat.primeCounting' p + 1)
    q.Prime ∧ p < q ∧ q ≤ 2*p ∧ (∀ t : ℕ, t.Prime → p < t → q ≤ t) := by
  let q := Nat.nth Nat.Prime (Nat.primeCounting' p + 1)
  have hmon := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have h0 : Nat.nth Nat.Prime p.primeCounting' = p := Nat.nth_count hp
  have hlt : p < q := h0 ▸ hmon (Nat.lt_succ_self p.primeCounting')
  have least (t : ℕ) (htp : t.Prime) (ht : p < t) : q ≤ t := by
    have htidx : Nat.nth Nat.Prime t.primeCounting' = t := Nat.nth_count htp
    have idx : p.primeCounting' < t.primeCounting' := hmon.lt_iff_lt.mp (by rwa [h0,htidx])
    exact htidx ▸ hmon.monotone idx
  obtain ⟨t,htp,ht,htt⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  exact ⟨Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _,hlt,
    (least t htp ht).trans htt,least⟩

theorem factor_origin {S : Finset ℕ} {e : ℕ → ℕ}
    (pr : ∀ p ∈ S, p.Prime) {z : ℕ} (hz : z.Prime)
    (h : z ∣ ∏ p ∈ S, (Nat.nth Nat.Prime (Nat.primeCounting' p + 1))^(e p)) :
    ∃ v ∈ S, Nat.nth Nat.Prime (Nat.primeCounting' v + 1) = z := by
  obtain ⟨v,hv,w⟩ := (hz.prime.dvd_finsetProd_iff _).mp h
  exact ⟨v,hv,((Nat.prime_dvd_prime_iff_eq hz (successor_bounds (pr v hv)).1).mp
    (hz.dvd_of_dvd_pow w)).symm⟩

-- The short forced chain from 3 was used for the related A350072 problem.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a350072.R1.lean#L238-L305 (via LTS Wiki)
theorem squarefree_base {S : Finset ℕ}
    (pr : ∀ p ∈ S, p.Prime) (no3 : ∀ p ∈ S, ¬3 ∣ p^2+p+1)
    (div : (∏ p ∈ S, (p^2+p+1)) ∣
      ∏ u ∈ S, (Nat.nth Nat.Prime (Nat.primeCounting' u + 1))^2) :
    ∀ p ∈ S, p.Prime ∧ 17 ≤ p ∧ p % 3 ≠ 1 := by
  have force {p u z : ℕ} (hp : p ∈ S) (hu : u.Prime) (huz : u < z)
      (hz : z.Prime) (gap : ∀ k ∈ Ioo u z, ¬ k.Prime)
      (factor : z ∣ p^2+p+1) : u ∈ S := by
    have dv := (factor.trans (dvd_prod_of_mem (fun v => v^2+v+1) hp)).trans div
    obtain ⟨v,hv,eq⟩ := factor_origin (e := fun _ => 2) pr hz dv
    have hs := successor_bounds (pr v hv)
    have vlt : v < z := lt_of_lt_of_eq hs.2.1 eq
    have vu : v = u := by
      rcases lt_trichotomy v u with h|h|h
      · exact False.elim (Nat.not_le_of_lt huz (eq.symm.le.trans (hs.2.2.2 u hu h)))
      · exact h
      · exact False.elim (gap v (mem_Ioo.mpr ⟨h,vlt⟩) (pr v hv))
    exact vu ▸ hv
  have n29 (h : 29 ∈ S) : False := by
    have h61 : 61 ∈ S := force (z := 67) h (by decide) (by decide)
      (by decide) (by decide) (by decide)
    exact no3 61 h61 (by decide)
  have n5 (h : 5 ∈ S) : False :=
    n29 (force (z := 31) h (by decide) (by decide) (by decide) (by decide) (by decide))
  have n11 (h : 11 ∈ S) : False :=
    n5 (force (z := 7) h (by decide) (by decide) (by decide) (by decide) (by decide))
  have n3 (h : 3 ∈ S) : False :=
    n11 (force (z := 13) h (by decide) (by decide) (by decide) (by decide) (by decide))
  have n2 (h : 2 ∈ S) : False :=
    n5 (force (z := 7) h (by decide) (by decide) (by decide) (by decide) (by decide))
  intro p hp
  have ne : p % 3 ≠ 1 := by
    intro he
    have hr : p ≡ 1 [MOD 3] := he
    exact no3 p hp (Nat.modEq_zero_iff_dvd.mp
      ((((hr.pow 2).add hr).add (Nat.ModEq.refl 1)).trans (by decide)))
  refine ⟨pr p hp, ?_, ne⟩
  by_contra! small
  have h := pr p hp
  have classify : ∀ j ∈ range 17, Nat.Prime j → j % 3 ≠ 1 →
      j = 2 ∨ j = 3 ∨ j = 5 ∨ j = 11 := by decide
  rcases classify p (mem_range.mpr small) h ne with rfl|rfl|rfl|rfl
  · exact n2 hp
  · exact n3 hp
  · exact n5 hp
  · exact n11 hp

/-- Any nontrivial quotient costs at least one copy of the smallest
shifted prime. The remaining factors together increase by at most d. -/
theorem size_constraint {m q x y d c : Nat}
    (mp : 1 < m) (mq : m < q)
    (xp : 0 < x) (xy : x ≤ y) (bound : y ≤ d*x)
    (large : 1 < c → q ≤ c)
    (eq : q^2*y = (m^2+m+1)*x*c) : m^2+m+1 ≤ q*d := by
  have qp : 0 < q := by omega
  have lt : m^2+m+1 < q^2 := by
    have h := Nat.mul_le_mul (show m+1 ≤ q from mq) (show m+1 ≤ q from mq)
    rw [Nat.succ_mul, Nat.mul_succ] at h
    rw [Nat.pow_two, Nat.pow_two]
    omega
  have cl : 1 < c := by
    have gt := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right lt xp)
      (Nat.mul_le_mul_left (q^2) xy)
    rw [eq] at gt
    by_cases h : c ≤ 1
    · have v := Nat.mul_le_mul_left ((m^2+m+1)*x) h
      rw [Nat.mul_one] at v
      omega
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos qp xp)
  calc
    q*x*(m^2+m+1) = (m^2+m+1)*x*q := by
      rw [Nat.mul_comm q x, Nat.mul_comm _ (m^2+m+1), ← Nat.mul_assoc]
    _ ≤ (m^2+m+1)*x*c := Nat.mul_le_mul_left _ (large cl)
    _ = q^2*y := eq.symm
    _ ≤ q^2*(d*x) := Nat.mul_le_mul_left _ bound
    _ = q*x*(q*d) := by
      rw [Nat.pow_two]
      ac_rfl

/-- Bertrand's bound suffices from 32 on. In the short gaps below 32
use the explicit comparison primes 19, 23, 31 and 37. -/
theorem small_ratio {m q : Nat} (lo : 17 ≤ m) (bertrand : q ≤ 2*m)
    (b19 : m < 19 → q ≤ 19) (b23 : m < 23 → q ≤ 23)
    (b31 : m < 31 → q ≤ 31) (b37 : m < 37 → q ≤ 37) :
    q*16 < m^2+m+1 := by
  rw [Nat.pow_two]
  by_cases a : m < 19
  · have := Nat.mul_le_mul lo lo
    have := b19 a
    omega
  by_cases b : m < 23
  · have h : 19 ≤ m := by omega
    have := Nat.mul_le_mul h h
    have := b23 b
    omega
  by_cases c : m < 31
  · have h : 23 ≤ m := by omega
    have := Nat.mul_le_mul h h
    have := b31 c
    omega
  by_cases e : m < 37
  · have h : 31 ≤ m := by omega
    have := Nat.mul_le_mul h h
    have := b37 e
    omega
  have := Nat.mul_le_mul_right m (show 32 ≤ m by omega)
  omega


/-- Remove the factor for the least prime, then bound each remaining
shifted square by four times its quadratic factor. -/
theorem squarefree_bound {S : Finset ℕ} (ne : S.Nonempty)
    (pr : ∀ p ∈ S, p.Prime)
    (facts : ∀ p ∈ S, p.Prime ∧ 17 ≤ p ∧ p % 3 ≠ 1)
    (div : (∏ p ∈ S, (p^2+p+1)) ∣
      ∏ p ∈ S, (Nat.nth Nat.Prime (Nat.primeCounting' p + 1))^2) :
    4 ≤ S.card ∧ ∃ m ∈ S, (∀ p ∈ S, m ≤ p) ∧
      m^2+m+1 ≤ Nat.nth Nat.Prime (Nat.primeCounting' m + 1) * 4^(S.card-1) := by
  let f := fun p : ℕ => Nat.nth Nat.Prime (Nat.primeCounting' p + 1)
  let g := fun p : ℕ => p^2+p+1
  let m := S.min' ne
  have hm : m ∈ S := min'_mem _ _
  have least : ∀ v ∈ S, m ≤ v := fun v hv => min'_le _ _ hv
  have spec := successor_bounds (pr m hm)
  let T := S.erase m
  let x := ∏ p ∈ T, g p
  let y := ∏ p ∈ T, f p ^ 2
  have xp : 0 < x := by
    apply Finset.prod_pos
    intro p _
    exact Nat.succ_pos _
  have xy : x ≤ y := by
    apply Finset.prod_le_prod'
    intro p hp
    have h : p + 1 ≤ f p := (successor_bounds (pr p (mem_of_mem_erase hp))).2.1
    change p^2+p+1 ≤ f p ^ 2
    nlinarith only [Nat.pow_le_pow_left h 2, Nat.zero_le p]
  have bound : y ≤ 4^(S.card-1)*x := by
    calc
      y ≤ ∏ p ∈ T, (4*g p) := by
        apply Finset.prod_le_prod'
        intro p hp
        have h : f p ≤ 2*p := (successor_bounds (pr p (mem_of_mem_erase hp))).2.2.1
        change f p ^ 2 ≤ 4*(p^2+p+1)
        nlinarith only [Nat.pow_le_pow_left h 2, Nat.zero_le p]
      _ = 4^(S.card-1)*x := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, show T.card = S.card-1 from card_erase_of_mem hm]
  obtain ⟨c,hc⟩ := div
  have large (h : 1 < c) : f m ≤ c := by
    have cp := Nat.minFac_prime (by omega : c ≠ 1)
    have dc := Nat.minFac_dvd c
    have du : c.minFac ∣ ∏ p ∈ S, f p ^ 2 := by
      change c.minFac ∣ ∏ p ∈ S, (Nat.nth Nat.Prime (Nat.primeCounting' p + 1))^2
      rw [hc]
      exact dc.trans (dvd_mul_left _ _)
    obtain ⟨v,hv,ev⟩ := factor_origin (e := fun _ => 2) pr cp du
    have hmv : f m ≤ f v :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
        (Nat.succ_le_succ (Nat.monotone_primeCounting' (least v hv)))
    change f v = c.minFac at ev
    exact hmv.trans (ev.le.trans (Nat.le_of_dvd (by omega) dc))
  have eq : f m ^ 2 * y = g m * x * c := by
    unfold y x T
    rw [Finset.mul_prod_erase _ (fun p => f p ^ 2) hm, Finset.mul_prod_erase _ g hm]
    exact hc
  have est := size_constraint (pr m hm).one_lt spec.2.1 xp xy bound large eq
  refine ⟨?_,m,hm,least,est⟩
  have lb := small_ratio (facts m hm).2.1 spec.2.2.1
    (spec.2.2.2 19 (by decide)) (spec.2.2.2 23 (by decide))
    (spec.2.2.2 31 (by decide)) (spec.2.2.2 37 (by decide))
  by_contra! hs
  have pow : 4^(S.card-1) ≤ (16 : ℕ) :=
    Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : S.card-1 ≤ 2)
  exact (not_le_of_gt lb) (est.trans (Nat.mul_le_mul_left _ pow))

-- The expansion into prime factors follows the related A350072 reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a350072.R2.lean#L51-L101 (via LTS Wiki)
theorem main : H1 → H2 → OMA.R_oeis_a364131_R2.H1 := by
  intro squarefree repeated s odd hs _ hd
  have sn : s ≠ 0 := by omega
  let S := s.primeFactors
  let e := fun p : ℕ => s.factorization p
  let g := fun p : ℕ => ∑ i ∈ range (2*e p+1), p^i
  let f := fun p : ℕ => Nat.nth Nat.Prime (Nat.primeCounting' p + 1)
  have pr (p : ℕ) (hp : p ∈ S) : p.Prime := Nat.prime_of_mem_primeFactors hp
  have props (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 2 < p ∧ 0 < e p := by
    have prime := pr p hp
    have dvd := Nat.dvd_of_mem_primeFactors hp
    have ne : p ≠ 2 := by
      rintro rfl
      exact Nat.not_even_iff_odd.mpr odd (even_iff_two_dvd.mpr dvd)
    exact ⟨prime,lt_of_le_of_ne prime.two_le ne.symm,prime.factorization_pos_of_dvd sn dvd⟩
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
    (pow_ne_zero _ sn), Nat.primeFactors_pow s (by decide : 2 ≠ 0), Nat.factorization_pow] at hd
  simp only [mul_one, Finsupp.smul_apply, smul_eq_mul] at hd
  change (∏ p ∈ S, g p) ∣ (∏ p ∈ S, f p ^ e p)^2 at hd
  have prod_eq : (∏ p ∈ S, f p ^ e p)^2 = ∏ p ∈ S, f p ^ (2*e p) := by
    rw [pow_two, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rw [two_mul, pow_add]
  rw [prod_eq] at hd
  have no3 (p : ℕ) (hp : p ∈ S) : ¬ 3 ∣ g p := by
    intro h3
    have sh := (h3.trans (dvd_prod_of_mem g hp)).trans hd
    obtain ⟨v,hv,hv3⟩ := factor_origin (e := fun u => 2*e u) pr Nat.prime_three sh
    have a : 3 ≤ v := (props v hv).2.1
    have b := (successor_bounds (pr v hv)).2.1
    exact (not_le_of_gt (lt_of_le_of_lt a b)) hv3.le
  by_cases rep : ∃ p ∈ S, 2 ≤ e p
  · exact repeated S e props rep no3 hd
  have one (p : ℕ) (hp : p ∈ S) : e p = 1 := by
    have a := (props p hp).2.2
    have b : ¬ 2 ≤ e p := fun h => rep ⟨p,hp,h⟩
    omega
  have geom (p : ℕ) (hp : p ∈ S) : g p = p^2+p+1 := by
    dsimp only [g]
    rw [one p hp]
    change (∑ i ∈ range (2+1), p^i) = p^2+p+1
    simp [sum_range_succ] <;> ring
  have src : (∏ p ∈ S, g p) = ∏ p ∈ S, (p^2+p+1) := Finset.prod_congr rfl geom
  have tgt : (∏ p ∈ S, f p ^ (2*e p)) = ∏ p ∈ S, f p ^ 2 :=
    Finset.prod_congr rfl (fun p hp => by rw [one p hp, mul_one])
  rw [src,tgt] at hd
  have clean (p : ℕ) (hp : p ∈ S) : ¬ 3 ∣ p^2+p+1 := by
    rw [← geom p hp]
    exact no3 p hp
  have facts := squarefree_base pr clean hd
  obtain ⟨size,least⟩ := squarefree_bound (Nat.nonempty_primeFactors.mpr hs) pr facts hd
  exact squarefree S size facts least hd

end OMA.R_oeis_a364131_R2_H1_R1
