import OMAStatements.S_mo_485131
import Mathlib.Tactic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
An unconditional relative-density theorem for the two Jacobi averages in MO-485131.
We cover almost all denominators by multiples of medium-size prime divisors.
For a fixed cofactor, the remaining characters have different prime moduli.
Orthogonality over complete periods bounds their correlations on the possibly
different initial intervals. Partial summation of Chebyshev's lower bound
supplies the reciprocal-prime mass needed for the cover.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology

namespace JacobiDensityProgress
open OMA.S_mo_485131

/-- A fixed progression of odd nonsquares supplies the denominator in the site's density. -/
theorem denominator_lower_bound (Q : ℕ) : Q / 4 ≤ (denominators Q).card := by
  classical
  let f : ℕ ↪ ℕ := ⟨fun j => 4*j+3, by intro i j hij; dsimp at hij; omega⟩
  have inc : (range (Q / 4)).map f ⊆ denominators Q := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hn
    have hj' := mem_range.mp hj
    change 4*j+3 ∈ denominators Q
    simp only [denominators, mem_filter, mem_Icc]
    refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩
    rintro ⟨r, hr⟩
    have hmod := congrArg (fun x : ℕ => x % 4) hr
    rw [Nat.mul_mod r r 4] at hmod
    have h : r % 4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases e : r % 4 <;> simp_all <;> omega
  simpa using card_le_card inc

end JacobiDensityProgress

end

noncomputable section
open Finset
open scoped BigOperators
namespace JacobiDivisorCover

private def hit (p n : ℕ) : ℝ := if p ∣ n then 1 else 0

private theorem total_hit (Q p : ℕ) :
    ∑ n ∈ Ioc 0 Q, hit p n = (Q / p : ℕ) := by
  classical
  simp [hit, Nat.Ioc_filter_dvd_card_eq_div]

private theorem floor_bounds (Q p : ℕ) (hp : 0 < p) :
    ((Q / p : ℕ) : ℝ) ≤ Q/(p : ℝ) ∧ Q/(p : ℝ) ≤ (Q / p : ℕ)+1 := by
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  constructor
  · apply (le_div_iff₀ hpr).mpr
    exact_mod_cast Nat.div_mul_le_self Q p
  · apply (div_le_iff₀ hpr).mpr
    exact_mod_cast (Nat.lt_mul_div_succ Q hp).le.trans_eq (Nat.mul_comm p (Q/p+1))

/-- The number of integers missing a set of prime factors, with the rounding error retained. -/
theorem missed_primes (Q : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (((Ioc 0 Q).filter (fun n => ∀ p ∈ s, ¬p ∣ n)).card : ℝ) * (∑ p ∈ s, (p : ℝ)⁻¹)^2 ≤
      ((Q : ℝ) + 2*s.card)*(∑ p ∈ s, (p : ℝ)⁻¹) := by
  classical
  let S := ∑ p ∈ s, (p : ℝ)⁻¹
  let w (n : ℕ) := ∑ p ∈ s, hit p n
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have first : Q*S ≤ (∑ n ∈ Ioc 0 Q, w n) + s.card := by
    dsimp [w,S]
    rw [Finset.mul_sum, sum_comm (s := Ioc 0 Q)]
    calc
      _ ≤ ∑ p ∈ s, ((∑ n ∈ Ioc 0 Q, hit p n) + 1) := by
        apply sum_le_sum
        intro p hp
        simpa [total_hit, div_eq_mul_inv] using (floor_bounds Q p (hs p hp).pos).2
      _ = _ := by simp [sum_add_distrib]
  have second : ∑ n ∈ Ioc 0 Q, (w n)^2 ≤ Q*S*S + Q*S := by
    calc
      _ = ∑ p ∈ s, ∑ r ∈ s, ∑ n ∈ Ioc 0 Q, hit p n * hit r n := by
        simp only [w, sq, Finset.sum_mul, Finset.mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro p hp
        rw [sum_comm]
        apply sum_congr rfl
        intro r hr
        apply sum_congr rfl
        intros
        exact mul_comm _ _
      _ ≤ ∑ p ∈ s, ∑ r ∈ s,
          ((Q : ℝ)*(p : ℝ)⁻¹*(r : ℝ)⁻¹ + if p=r then (Q : ℝ)*(p : ℝ)⁻¹ else 0) := by
        apply sum_le_sum
        intro p hp
        apply sum_le_sum
        intro r hr
        by_cases h : p=r
        · subst r
          have diag (n : ℕ) : hit p n * hit p n = hit p n := by
            by_cases hh : p ∣ n <;> simp [hit,hh]
          simp [diag, total_hit]
          <;> try assumption
          have hh := (floor_bounds Q p (hs p hp).pos).1
          rw [div_eq_mul_inv] at hh
          linarith [show 0 ≤ (Q : ℝ)*(p : ℝ)⁻¹*(p : ℝ)⁻¹ by positivity]
        · have cop := (Nat.coprime_primes (hs p hp) (hs r hr)).mpr h
          have joint (n : ℕ) : hit p n * hit r n = hit (p*r) n := by
            have iff' : p*r ∣ n ↔ p ∣ n ∧ r ∣ n :=
              ⟨fun h => ⟨(dvd_mul_right p r).trans h, (dvd_mul_left r p).trans h⟩,
                fun h => Nat.Coprime.mul_dvd_of_dvd_of_dvd cop h.1 h.2⟩
            by_cases a : p ∣ n <;> by_cases b : r ∣ n <;> simp [hit, iff', a, b]
          simp only [joint, total_hit, if_neg h, add_zero]
          simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
            (floor_bounds Q (p*r) (Nat.mul_pos (hs p hp).pos (hs r hr).pos)).1
      _ = _ := by
        simp [S, sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
  let bad := (Ioc 0 Q).filter (fun n => ∀ p ∈ s, ¬p ∣ n)
  change (bad.card : ℝ)*S^2 ≤ _
  have included : (bad.card : ℝ)*S^2 ≤ ∑ n ∈ Ioc 0 Q, (w n-S)^2 := by
    calc
      _ = ∑ _n ∈ bad, S^2 := by simp
      _ = ∑ n ∈ bad, (w n-S)^2 := by
        apply sum_congr rfl
        intro n hn
        have hh := (mem_filter.mp hn).2
        have hz : w n = 0 := sum_eq_zero fun p hp => by simp [hit, hh p hp]
        simp [hz]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
  have expand : ∑ n ∈ Ioc 0 Q, (w n-S)^2 =
      (∑ n ∈ Ioc 0 Q, (w n)^2) - 2*(∑ n ∈ Ioc 0 Q, w n)*S + Q*S^2 := by
    simp_rw [sub_sq]
    simp [sum_add_distrib, sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [expand] at included
  change _ ≤ ((Q : ℝ)+2*s.card)*S
  nlinarith only [included,second,mul_le_mul_of_nonneg_right first hS]

end JacobiDivisorCover

end

noncomputable section
open Finset
open scoped BigOperators
namespace JacobiIntervals

/-- Casting the integers 0 through m-1 enumerates the residue ring once. -/
private noncomputable def residues (m : ℕ) [NeZero m] : Fin m ≃ ZMod m :=
  Equiv.ofBijective (fun i : Fin m => (i.val : ZMod m)) (by
    constructor
    · intro i j h
      apply Fin.ext
      have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mp h
      simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using hh
    · intro x
      exact ⟨⟨x.val, x.val_lt⟩, ZMod.natCast_zmod_val x⟩)

/-- Each full translated period of the product of two distinct odd prime characters sums to zero. -/
theorem full_period (p r M : ℕ) [hp : Fact p.Prime] [hr : Fact r.Prime]
    (hne : p ≠ r) (hp2 : p ≠ 2) :
    ∑ j ∈ range (p*r), jacobiSym ((M+j : ℕ) : ℤ) p * jacobiSym ((M+j : ℕ) : ℤ) r = 0 := by
  classical
  have hc : p.Coprime r := (Nat.coprime_primes hp.out hr.out).mpr hne
  let e := ((residues (p*r)).trans (Equiv.addLeft (M : ZMod (p*r)))).trans
    (ZMod.chineseRemainder hc).toEquiv
  let g : ZMod p × ZMod r → ℤ := fun x => quadraticChar (ZMod p) x.1 * quadraticChar (ZMod r) x.2
  have eval (i : Fin (p*r)) :
      g (e i) = jacobiSym ((M+i.val : ℕ) : ℤ) p * jacobiSym ((M+i.val : ℕ) : ℤ) r := by
    change g (ZMod.chineseRemainder hc ((M : ZMod (p*r)) + (i.val : ZMod (p*r)))) = _
    rw [← Nat.cast_add, map_natCast]
    simp [g, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym]
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [← eval]
  rw [e.sum_comp g, Fintype.sum_prod_type]
  simp only [g, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [quadraticChar_sum_zero (by rwa [ZMod.ringChar_zmod_n] : ringChar (ZMod p) ≠ 2), zero_mul]

/-- The exact boundary cost on any interval is less than one full period. -/
theorem interval_bound (p r M N : ℕ) [hp : Fact p.Prime] [hr : Fact r.Prime]
    (hne : p ≠ r) (hp2 : p ≠ 2) :
    |∑ j ∈ range N, jacobiSym ((M+j : ℕ) : ℤ) p * jacobiSym ((M+j : ℕ) : ℤ) r| < (p*r : ℕ) := by
  classical
  revert M
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro M
    by_cases hsmall : N < p*r
    · calc
        _ ≤ ∑ j ∈ range N, |jacobiSym ((M+j : ℕ) : ℤ) p * jacobiSym ((M+j : ℕ) : ℤ) r| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ range N, (1 : ℤ) := by
          apply sum_le_sum
          intro j hj
          rcases jacobiSym.trichotomy ((M+j : ℕ) : ℤ) p with h|h|h <;>
            rcases jacobiSym.trichotomy ((M+j : ℕ) : ℤ) r with k|k|k <;>
              rw [h,k] <;> norm_num
        _ < _ := by simpa using (show (N : ℤ) < ((p*r : ℕ) : ℤ) by exact_mod_cast hsmall)
    · let d := p*r
      have hd : 0 < d := Nat.mul_pos hp.out.pos hr.out.pos
      have hdN : d ≤ N := Nat.le_of_not_gt hsmall
      have rest := ih (N-d) (by omega) (M+d)
      conv_lhs => arg 1; rw [show N = d+(N-d) by omega, sum_range_add]
      rw [show (∑ j ∈ range d, jacobiSym ((M+j : ℕ) : ℤ) p * jacobiSym ((M+j : ℕ) : ℤ) r) = 0
        from full_period p r M hne hp2, zero_add]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using rest

/-- A finite dual large sieve with a diagonal bound and uniform off-diagonal correlations. -/
theorem gram_bound {ι ν : Type*} (s : Finset ι) (t : Finset ν)
    (A : ι → ν → ℝ) (b : ν → ℝ) (L K : ℝ) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hd : ∀ i ∈ s, ∑ n ∈ t, A i n * A i n ≤ L)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → |∑ n ∈ t, A i n * A j n| ≤ K) :
    ∑ i ∈ s, (∑ n ∈ t, b n * A i n)^2 ≤
      (L + K*s.card) * ∑ n ∈ t, (b n)^2 := by
  classical
  let u (i : ι) := ∑ n ∈ t, b n * A i n
  let z (n : ν) := ∑ i ∈ s, u i * A i n
  let U := ∑ i ∈ s, (u i)^2
  let C (i j : ι) := ∑ n ∈ t, A i n * A j n
  have pair (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      u i * u j * C i j ≤ K/2*(u i)^2 + K/2*(u j)^2 + (if i=j then (u i)^2 * L else 0) := by
    by_cases he : i = j
    · subst j
      rw [if_pos rfl]
      have h := mul_le_mul_of_nonneg_left (hd i hi) (sq_nonneg (u i))
      change (u i)^2 * C i i ≤ _ at h
      nlinarith only [h, mul_nonneg hK (sq_nonneg (u i))]
    · rw [if_neg he, add_zero]
      have h : |C i j| ≤ K := ho i hi j hj he
      calc
        _ ≤ |u i * u j * C i j| := le_abs_self _
        _ ≤ |u i| * |u j| * K := by
          simpa only [abs_mul] using mul_le_mul_of_nonneg_left h (mul_nonneg (abs_nonneg (u i)) (abs_nonneg (u j)))
        _ ≤ _ := by
          have hh := mul_nonneg hK (sq_nonneg (|u i| - |u j|))
          nlinarith [sq_abs (u i), sq_abs (u j), hh]
  have energy : ∑ n ∈ t, (z n)^2 ≤ (L + K*s.card)*U := by
    calc
      _ = ∑ i ∈ s, ∑ j ∈ s, u i * u j * C i j := by
        simp only [z, C, sq, Finset.sum_mul, Finset.mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro i hi
        rw [sum_comm]
        apply sum_congr rfl
        intro j hj
        apply sum_congr rfl
        intros
        ring
      _ ≤ ∑ i ∈ s, ∑ j ∈ s, (K/2*(u i)^2 + K/2*(u j)^2 + (if i=j then (u i)^2 * L else 0)) :=
        sum_le_sum fun i hi => sum_le_sum fun j hj => pair i hi j hj
      _ = _ := by
        simp only [sum_add_distrib]
        simp [U, ← Finset.mul_sum, ← Finset.sum_mul, sum_ite_eq]
        ring
  have dual : ∑ n ∈ t, b n * z n = U := by
    simp only [z, Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    calc
      _ = ∑ n ∈ t, u i * (b n * A i n) := by apply sum_congr rfl; intros; ring
      _ = _ := by rw [← Finset.mul_sum, sq]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq t b z
  rw [dual] at cs
  have hsum : 0 ≤ ∑ n ∈ t, (b n)^2 := by positivity
  have bound := cs.trans (mul_le_mul_of_nonneg_left energy hsum)
  change U ≤ _
  by_cases hu : U = 0
  · rw [hu]
    positivity
  · have hu' : 0 < U := lt_of_le_of_ne (by dsimp [U]; positivity) (Ne.symm hu)
    exact le_of_mul_le_mul_right (show U*U ≤ (L+K*s.card)*(∑ n ∈ t, (b n)^2)*U by nlinarith only [bound]) hu'

/-- Each denominator has its own truncation. It costs no extra logarithmic factor. -/
theorem moving_jacobi_sieve (s : Finset ℕ) (Y B : ℕ) (cut : ℕ → ℕ) (b : ℕ → ℝ)
    (hs : ∀ r ∈ s, r.Prime ∧ r ≠ 2 ∧ r ≤ B) :
    ∑ r ∈ s, (∑ n ∈ range Y, b n * (if n < cut r then (jacobiSym (n : ℤ) r : ℝ) else 0))^2
      ≤ ((Y : ℝ) + (B : ℝ)^2*s.card) * ∑ n ∈ range Y, (b n)^2 := by
  classical
  let A (r n : ℕ) : ℝ := if n < cut r then (jacobiSym (n : ℤ) r : ℝ) else 0
  apply gram_bound s (range Y) A b Y ((B : ℝ)^2) (by positivity) (by positivity)
  · intro r hr
    calc
      _ ≤ ∑ _n ∈ range Y, (1 : ℝ) := by
        apply sum_le_sum
        intro n hn
        by_cases h : n < cut r
        · simp only [A, h, if_pos]
          rcases jacobiSym.trichotomy (n : ℤ) r with h|h|h <;> rw [h] <;> norm_num
        · simp [A,h]
      _ = _ := by simp
  · intro i hi j hj hij
    let m := min Y (min (cut i) (cut j))
    have hm : m ≤ Y := min_le_left _ _
    have trunc : ∑ n ∈ range Y, A i n*A j n = ∑ n ∈ range m, A i n*A j n := by
      symm
      apply sum_subset (range_mono hm)
      intro n hn hnot
      simp only [mem_range] at hn hnot
      by_cases h : n < cut i
      · have k : ¬n < cut j := fun h' => hnot (lt_min hn (lt_min h h'))
        simp [A,k]
      · simp [A,h]
    have uncut : ∑ n ∈ range m, A i n*A j n =
        ((∑ n ∈ range m, jacobiSym (n : ℤ) i*jacobiSym (n : ℤ) j : ℤ) : ℝ) := by
      push_cast
      apply sum_congr rfl
      intro n hn
      have h : n < min Y (min (cut i) (cut j)) := mem_range.mp hn
      obtain ⟨_, h', h''⟩ := lt_min_iff.mp h |>.imp_right lt_min_iff.mp
      simp [A,h',h'']
    have hi' := hs i hi
    have hj' := hs j hj
    let : Fact i.Prime := ⟨hi'.1⟩
    let : Fact j.Prime := ⟨hj'.1⟩
    have bound := interval_bound i j 0 m hij hi'.2.1
    simp only [Nat.zero_add] at bound
    rw [trunc, uncut, ← Int.cast_abs]
    have hprod : i*j ≤ B^2 := by simpa [sq] using Nat.mul_le_mul hi'.2.2 hj'.2.2
    exact_mod_cast bound.le.trans (by exact_mod_cast hprod : (i*j : ℕ) ≤ ((B^2 : ℕ) : ℤ))

def primesBelow (Y : ℕ) := (range Y).filter Nat.Prime

noncomputable def raw (q k : ℕ) : ℝ :=
  ∑ p ∈ primesBelow k, (jacobiSym (p : ℤ) q : ℝ)

/-- Specialize the row-dependent sieve to the actual numerator in each prime average. -/
theorem cofactor_moment (s : Finset ℕ) (Y B d : ℕ) (cut : ℕ → ℕ) (hd : d ≠ 0)
    (hs : ∀ r ∈ s, r.Prime ∧ r ≠ 2 ∧ r ≤ B ∧ cut r ≤ Y) :
    ∑ r ∈ s, (raw (r*d) (cut r))^2 ≤
      ((Y : ℝ)+(B : ℝ)^2*s.card)*(primesBelow Y).card := by
  classical
  let b (n : ℕ) : ℝ := if n.Prime then (jacobiSym (n : ℤ) d : ℝ) else 0
  have row (r : ℕ) (hr : r ∈ s) : raw (r*d) (cut r) =
      ∑ n ∈ range Y, b n * (if n < cut r then (jacobiSym (n : ℤ) r : ℝ) else 0) := by
    let f (n : ℕ) := b n * (if n < cut r then (jacobiSym (n : ℤ) r : ℝ) else 0)
    calc
      _ = ∑ n ∈ range (cut r), f n := by
        simp only [raw, primesBelow, sum_filter]
        apply sum_congr rfl
        intro n hn
        have hlt := mem_range.mp hn
        by_cases hp : n.Prime
        · simp only [f,b,hlt,hp,if_true,jacobiSym.mul_right' _ (hs r hr).1.ne_zero hd,Int.cast_mul]
          ring
        · simp [f,b,hlt,hp]
      _ = _ := by
        apply sum_subset (range_mono (hs r hr).2.2.2)
        intro n hn hnot
        simp [f, show ¬n < cut r from fun h => hnot (mem_range.mpr h)]
  have energy : ∑ n ∈ range Y, (b n)^2 ≤ ((primesBelow Y).card : ℝ) := by
    calc
      _ ≤ ∑ n ∈ range Y, if n.Prime then (1 : ℝ) else 0 := by
        apply sum_le_sum
        intro n hn
        by_cases hp : n.Prime
        · simp only [b, hp, if_true]
          rcases jacobiSym.trichotomy (n : ℤ) d with h|h|h <;> rw [h] <;> norm_num
        · simp [b,hp]
      _ = _ := by simp [primesBelow]
  calc
    _ = _ := sum_congr rfl fun r hr => congrArg (fun x : ℝ => x^2) (row r hr)
    _ ≤ _ := moving_jacobi_sieve s Y B cut b (fun r hr => ⟨(hs r hr).1,(hs r hr).2.1,(hs r hr).2.2.1⟩)
    _ ≤ _ := mul_le_mul_of_nonneg_left energy (by positivity)

/-- Count all bad prime divisors for one cofactor with the site's actual moving average. -/
theorem bad_rows (s : Finset ℕ) (Y B d : ℕ) (x : ℕ → ℝ) (hd : d ≠ 0)
    (δ H : ℝ) (hδ : 0 < δ) (hH : 0 ≤ H)
    (hs : ∀ r ∈ s, r.Prime ∧ r ≠ 2 ∧ r ≤ B ∧ ⌊x (r*d)⌋₊+1 ≤ Y)
    (hm : ∀ r ∈ s, H ≤ ((primesBelow (⌊x (r*d)⌋₊+1)).card : ℝ)) :
    ((s.filter (fun r => δ ≤ |OMA.S_mo_485131.average (r*d) (x (r*d))|)).card : ℝ) * (δ*H)^2 ≤
      ((Y : ℝ)+(B : ℝ)^2*s.card)*(primesBelow Y).card := by
  classical
  let cut (r : ℕ) := ⌊x (r*d)⌋₊+1
  let bad := s.filter (fun r => δ ≤ |OMA.S_mo_485131.average (r*d) (x (r*d))|)
  calc
    _ = ∑ _r ∈ bad, (δ*H)^2 := by simp [bad]
    _ ≤ ∑ r ∈ bad, (raw (r*d) (cut r))^2 := by
      apply sum_le_sum
      intro r hr
      obtain ⟨hr',ex⟩ := mem_filter.mp hr
      change δ ≤ |raw (r*d) (cut r) / ((primesBelow (cut r)).card : ℝ)| at ex
      have hpos : (0 : ℝ) < (primesBelow (cut r)).card := by
        by_contra! hn
        have hz : ((primesBelow (cut r)).card : ℝ) = 0 := le_antisymm hn (by positivity)
        rw [hz, div_zero, abs_zero] at ex
        linarith
      rw [abs_div, abs_of_pos hpos] at ex
      have h := (mul_le_mul_of_nonneg_left (hm r hr') hδ.le).trans ((le_div_iff₀ hpos).mp ex)
      simpa only [sq_abs] using pow_le_pow_left₀ (mul_nonneg hδ.le hH) h 2
    _ ≤ ∑ r ∈ s, (raw (r*d) (cut r))^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
    _ ≤ _ := cofactor_moment s Y B d cut hd hs

/-- Sum the per-cofactor bound over every positive denominator through Q with a prime in s. -/
theorem covered_bad_count (s : Finset ℕ) (Q P Y B : ℕ) (x : ℕ → ℝ)
    (hP : 0 < P) (hs : ∀ r ∈ s, P ≤ r ∧ r.Prime ∧ r ≠ 2 ∧ r ≤ B)
    (δ H : ℝ) (hδ : 0 < δ) (hH : 0 ≤ H) :
    (((Ioc 0 Q).filter (fun q => (∃ r ∈ s, r ∣ q) ∧ ⌊x q⌋₊+1 ≤ Y ∧
      H ≤ ((primesBelow (⌊x q⌋₊+1)).card : ℝ) ∧ δ ≤ |OMA.S_mo_485131.average q (x q)|)).card : ℝ)
      * (δ*H)^2 ≤ ((Q/P : ℕ) : ℝ) *
        (((Y : ℝ)+(B : ℝ)^2*s.card)*(primesBelow Y).card) := by
  classical
  let V := (Ioc 0 Q).filter (fun q => (∃ r ∈ s, r ∣ q) ∧ ⌊x q⌋₊+1 ≤ Y ∧
      H ≤ ((primesBelow (⌊x q⌋₊+1)).card : ℝ) ∧ δ ≤ |OMA.S_mo_485131.average q (x q)|)
  let rows (d : ℕ) := s.filter (fun r => ⌊x (r*d)⌋₊+1 ≤ Y ∧
    H ≤ ((primesBelow (⌊x (r*d)⌋₊+1)).card : ℝ))
  let bad (d : ℕ) := (rows d).filter (fun r => δ ≤ |OMA.S_mo_485131.average (r*d) (x (r*d))|)
  let D := Ioc 0 (Q/P)
  have card_bound : V.card ≤ ∑ d ∈ D, (bad d).card := by
    have sub : V ⊆ D.biUnion (fun d => (bad d).image (fun r => r*d)) := by
      intro q hq
      obtain ⟨hq',⟨r,hr,⟨d,rfl⟩⟩,hy,hm,ha⟩ := mem_filter.mp hq
      obtain ⟨hqpos,hqle⟩ := mem_Ioc.mp hq'
      have dpos : 0 < d := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hqpos)
      have dle : d ≤ Q/P := (Nat.le_div_iff_mul_le hP).mpr (by
        calc d*P ≤ d*r := Nat.mul_le_mul_left _ (hs r hr).1
             _ = r*d := Nat.mul_comm _ _
             _ ≤ Q := hqle)
      exact mem_biUnion.mpr ⟨d,mem_Ioc.mpr ⟨dpos,dle⟩,
        mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_filter.mpr ⟨hr,hy,hm⟩,ha⟩,rfl⟩⟩
    exact (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))
  have row_limit (d : ℕ) (hd : d ∈ D) :
      ((bad d).card : ℝ)*(δ*H)^2 ≤ ((Y : ℝ)+(B : ℝ)^2*s.card)*(primesBelow Y).card := by
    have hsub : (rows d).card ≤ s.card := card_le_card (filter_subset _ _)
    have row_hyp (r : ℕ) (h : r ∈ rows d) := (hs r (mem_filter.mp h).1).2
    have bound := bad_rows (rows d) Y B d x (mem_Ioc.mp hd).1.ne' δ H hδ hH
      (fun r h => ⟨(row_hyp r h).1,(row_hyp r h).2.1,(row_hyp r h).2.2,(mem_filter.mp h).2.1⟩)
      (fun _ h => (mem_filter.mp h).2.2)
    refine bound.trans ?_
    gcongr
  change (V.card : ℝ)*(δ*H)^2 ≤ _
  calc
    _ ≤ ((∑ d ∈ D, (bad d).card : ℕ) : ℝ)*(δ*H)^2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card_bound) (sq_nonneg _)
    _ = ∑ d ∈ D, ((bad d).card : ℝ)*(δ*H)^2 := by simp [Finset.sum_mul]
    _ ≤ ∑ _d ∈ D, (((Y : ℝ)+(B : ℝ)^2*s.card)*(primesBelow Y).card) :=
      sum_le_sum row_limit
    _ = _ := by simp [D]

end JacobiIntervals

end

noncomputable section
open Finset Filter MeasureTheory Real
open scoped Topology BigOperators
namespace MOPrimeEstimates

def count (t : ℝ) : ℝ := Nat.primeCounting ⌊t⌋₊
def window (p b : ℕ) := (Ioc p b).filter Nat.Prime
def mass (s : Finset ℕ) : ℝ := ∑ p ∈ s, (p : ℝ)⁻¹

theorem lower_count : ∀ᶠ t : ℝ in atTop, (log 2 / 2) * t / log t ≤ count t := by
  have he := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).bound
    (show 0 < log 2/4 by positivity)
  filter_upwards [he,eventually_ge_atTop (8:ℝ)] with t ht ht8
  have ht0 : 0 < t := by linarith
  have h1 : 1<t := by linarith
  simp only [Real.norm_eq_abs, abs_of_nonneg (log_nonneg h1.le), Real.rpow_one, abs_of_pos ht0] at ht
  have hh := Real.log_le_log (by linarith : 0<t+2) (by linarith : t+2≤2*t)
  rw [Real.log_mul (by norm_num) ht0.ne'] at hh
  refine le_trans ((div_le_div_iff_of_pos_right (log_pos h1)).mpr ?_) (Chebyshev.pi_ge' h1)
  nlinarith [mul_nonneg (by linarith : 0 ≤ t-8) (log_nonneg (by norm_num : (1:ℝ)≤2))]

private def ip (n : ℕ) : ℝ := if n.Prime then 1 else 0

private theorem sum_ip (t : ℝ) : ∑ n ∈ Icc 0 ⌊t⌋₊, ip n = count t := by
  simp [ip, count, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range, Nat.range_succ_eq_Icc_zero]

theorem mass_interval {p b : ℕ} (hp : 1 < p) (hb : p ≤ b)
    (hc : ∀ t : ℝ, p ≤ t → (log 2/2)*t/log t ≤ count t) :
    (log 2/2)*(log (log b) - log (log p)) - 1 ≤ mass (window p b) := by
  let a : ℝ := p
  let z : ℝ := b
  have ha : 1 < a := by dsimp [a]; exact_mod_cast hp
  have haz : a ≤ z := by dsimp [a,z]; exact_mod_cast hb
  have pos (t : ℝ) (ht : t ∈ Set.Icc a z) : 0 < t := by linarith [ht.1]
  have d (t : ℝ) (ht : t ∈ Set.Icc a z) :
      HasDerivAt (fun x : ℝ => x⁻¹) (-(t^2)⁻¹) t := by
    simpa using (hasDerivAt_inv (pos t ht).ne')
  have df : ∀ t ∈ Set.Icc a z, DifferentiableAt ℝ (fun x : ℝ => x⁻¹) t :=
    fun t ht => (d t ht).differentiableAt
  have cont : ContinuousOn (fun t : ℝ => (t^2)⁻¹) (Set.Icc a z) := by
    intro t ht; apply ContinuousAt.continuousWithinAt; fun_prop (disch := positivity [pos t ht])
  have di : IntegrableOn (deriv (fun t : ℝ => t⁻¹)) (Set.Icc a z) :=
    (cont.neg.congr (fun t ht => (d t ht).deriv)).integrableOn_Icc
  have ab := sum_mul_eq_sub_sub_integral_mul' ip hb df di
  have lhs : ∑ n ∈ Ioc p b, (n : ℝ)⁻¹ * ip n = mass (window p b) := by
    simp only [mass,window,sum_filter,ip]; apply sum_congr rfl
    intro n hn; split_ifs <;> simp
  have sum_nat (n : ℕ) : ∑ k ∈ Icc 0 n, ip k = count n := by simpa using sum_ip (n:ℝ)
  rw [lhs, sum_nat, sum_nat] at ab
  let g (t : ℝ) := (t^2)⁻¹ * count t
  have eqi : (∫ t in Set.Ioc a z, deriv (fun x : ℝ => x⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, ip k) = -(∫ t in Set.Ioc a z, g t) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht; dsimp only; rw [(d t ⟨ht.1.le,ht.2⟩).deriv, sum_ip]; simp [g]
  rw [eqi, sub_neg_eq_add] at ab
  have gi : IntegrableOn g (Set.Ioc a z) := by
    have h := integrableOn_mul_sum_Icc (m := 0) ip (le_of_lt (by linarith : 0<a)) cont.integrableOn_Icc
    simpa only [sum_ip] using h.mono_set Set.Ioc_subset_Icc_self
  let f (t : ℝ) := (log 2 / 2) / (t * log t)
  have cf : ContinuousOn f (Set.Icc a z) := by
    intro t ht; apply ContinuousAt.continuousWithinAt
    have h := pos t ht; have h' : 0 < log t := log_pos (ha.trans_le ht.1)
    dsimp [f]; fun_prop (disch := positivity)
  have cmp : (∫ t in Set.Ioc a z, f t) ≤ ∫ t in Set.Ioc a z, g t := by
    apply setIntegral_mono_on (cf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) gi measurableSet_Ioc
    intro t ht
    have hp0 := pos t ⟨ht.1.le,ht.2⟩
    have hlog := log_pos (ha.trans ht.1)
    have hh := mul_le_mul_of_nonneg_left (hc t ht.1.le) (inv_nonneg.mpr (sq_nonneg t))
    convert hh using 1 <;> dsimp [f,g] <;> field_simp <;> ring
  have val : (∫ t in Set.Ioc a z, f t) = (log 2/2)*(log (log z)-log (log a)) := by
    rw [← intervalIntegral.integral_of_le haz, mul_sub]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => (log 2/2)*log (log t))
    · intro t ht
      rw [Set.uIcc_of_le haz] at ht
      have h := pos t ht; have h' := log_pos (ha.trans_le ht.1)
      have hh := (((Real.hasDerivAt_log h.ne').log h'.ne').const_mul (log 2/2))
      convert hh using 1 <;> first | rfl | (unfold f; field_simp; try ring)
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le haz).mpr cf.integrableOn_Icc
  have cp : count a ≤ a := by
    simp only [a,count,Nat.floor_natCast, ← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Ioc_zero]
    exact_mod_cast ((card_filter_le _ _).trans (by simp : (Ioc 0 p).card ≤ p))
  have hcp : a⁻¹ * count a ≤ 1 := by
    calc _ ≤ a⁻¹*a := mul_le_mul_of_nonneg_left cp (by positivity)
         _ = 1 := inv_mul_cancel₀ (by linarith)
  have cz : 0 ≤ z⁻¹ * count z := by dsimp [count]; positivity
  change _ ≤ mass (window p b)
  rw [val] at cmp
  change mass (window p b) = z⁻¹*count z - a⁻¹*count a + _ at ab
  linarith

theorem mass_grows (M : ℝ) : ∃ m : ℕ, 0<m ∧ ∀ᶠ p : ℕ in atTop,
    M ≤ mass (window p (p^m)) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨m,hm,hm'⟩ := ((hlog.eventually_ge_atTop ((M+1)/(log 2/2))).and (eventually_gt_atTop 0)).exists
  refine ⟨m,hm',?_⟩
  obtain ⟨t,ht⟩ := eventually_atTop.mp lower_count
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop t,eventually_gt_atTop 1] with p hp hp1
  have hp0 : 0<p := by omega
  have hpb : p ≤ p^m := by simpa using (Nat.pow_le_pow_right hp0 (show 1≤m by omega))
  have hx := mass_interval hp1 hpb (fun x hx => ht _ (hp.trans hx))
  rw [Nat.cast_pow,Real.log_pow,Real.log_mul (by exact_mod_cast hm'.ne') (Real.log_pos (by exact_mod_cast hp1)).ne'] at hx
  have hh := (div_le_iff₀ (show 0<log 2/2 by positivity)).mp hm
  simp only [Function.comp_apply] at hh
  nlinarith

theorem count_scaled (C : ℝ) (hC : 1≤C) :
    ∀ᶠ t : ℝ in atTop, t / (log t)^2 ≤ count (t/C) := by
  have hC0 : 0<C := by linarith
  have grow : Tendsto (fun t : ℝ => t/C) atTop atTop := tendsto_id.atTop_div_const hC0
  filter_upwards [grow.eventually lower_count, grow.eventually_gt_atTop 1, eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (C/(log 2/2))] with t hlo htc ht hbig
  have hlog := log_pos ht
  have hc := (div_le_iff₀ (show 0<log 2/2 by positivity)).mp hbig
  have hl := log_le_log (by linarith : 0<t/C) (div_le_self (by linarith : 0≤t) hC)
  calc
    _ ≤ (log 2/2)*(t/C)/log t := by
      apply (div_le_div_iff₀ (sq_pos_of_pos hlog) hlog).mpr
      rw [mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hC0]
      nlinarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg (by linarith : 0≤t) (le_of_lt hlog))]
    _ ≤ (log 2/2)*(t/C)/log (t/C) := div_le_div_of_nonneg_left (by positivity) (log_pos htc) hl
    _ ≤ _ := hlo

end MOPrimeEstimates

end

noncomputable section
open Real Filter
open scoped Topology
namespace MOScales

def P (t:ℝ) : ℕ := ⌈(log t)^6⌉₊

theorem log_large : Tendsto (fun t : ℝ => log t) atTop atTop := Real.tendsto_log_atTop

theorem P_large : Tendsto P atTop atTop :=
  tendsto_nat_ceil_atTop.comp ((tendsto_pow_atTop (by decide : 6 ≠ 0)).comp log_large)

theorem Ppow_le (k : ℕ) {a : ℝ} (ha : 0<a) :
    ∀ᶠ t : ℝ in atTop, ((P t : ℝ)^k) ≤ t^a := by
  have h := (isLittleO_log_rpow_rpow_atTop ((6*k : ℕ) : ℝ) ha).bound
      (by positivity : 0 < ((2:ℝ)^k)⁻¹)
  filter_upwards [h, log_large.eventually_ge_atTop 1, eventually_gt_atTop (0:ℝ)] with t ht hl ht0
  simp only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ log t) _),
    abs_of_pos (Real.rpow_pos_of_pos ht0 a)] at ht
  have hp : (P t:ℝ) ≤ 2*(log t)^6 := by
    have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ (log t)^6)
    have h1 : 1 ≤ (log t)^6 := one_le_pow₀ hl
    change (⌈(log t)^6⌉₊ : ℝ) ≤ _
    linarith
  calc
    _ ≤ (2*(log t)^6)^k := pow_le_pow_left₀ (by positivity) hp _
    _ = 2^k * (log t)^(6*k) := by rw [mul_pow,pow_mul]
    _ ≤ 2^k * (((2:ℝ)^k)⁻¹ * t^a) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by field_simp

/-- A small lower bound that absorbs any fixed ratio of two cutoffs. -/
def H (t:ℝ) := t/(log t)^2

/-- Elementary cutoff properties required by the finite denominator estimates. -/
structure Regular (x : ℕ → ℝ) : Prop where
  grows : Tendsto x atTop atTop
  poly : ∃ D : ℕ, 0 < D ∧ ∀ᶠ Q : ℕ in atTop, x Q ≤ (Q : ℝ)^D
  increasing : ∀ {q Q : ℕ}, 0<q → q≤Q → x q ≤ x Q
  scale : ∀ K : ℕ, 0<K → ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ Q : ℕ in atTop,
    ∀ q : ℕ, 0<q → Q ≤ K*q → x Q ≤ C*x q

theorem power_regular (ε : ℝ) (he : 0 < ε) : Regular (fun q => (q:ℝ)^ε) := by
  refine ⟨(tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop, ?_, ?_, ?_⟩
  · obtain ⟨n,hn⟩ := exists_nat_gt ε
    refine ⟨n, by exact_mod_cast (he.trans hn), ?_⟩
    filter_upwards [eventually_ge_atTop 1] with Q hQ
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hQ : (1:ℝ)≤Q) hn.le
  · intro q Q hq hqQ
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hqQ) he.le
  · intro K hK
    refine ⟨(K:ℝ)^ε,Real.one_le_rpow (by exact_mod_cast (show 1≤K by omega)) he.le, ?_⟩
    filter_upwards with Q q hq hk
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hk) he.le

theorem logpower_regular (a : ℝ) (ha : 0 < a) : Regular (fun q => (log q)^a) := by
  have hnat : Tendsto (fun q : ℕ => (q:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨(tendsto_rpow_atTop ha).comp (log_large.comp hnat), ?_, ?_, ?_⟩
  · obtain ⟨n,hn⟩ := exists_nat_gt a
    refine ⟨n, by exact_mod_cast (ha.trans hn), ?_⟩
    filter_upwards [eventually_ge_atTop 1] with Q hQ
    have hQr : (1:ℝ) ≤ Q := by exact_mod_cast hQ
    calc
      _ ≤ (Q:ℝ)^a := Real.rpow_le_rpow (log_nonneg hQr) (log_le_self (by positivity)) ha.le
      _ ≤ _ := by simpa using Real.rpow_le_rpow_of_exponent_le hQr hn.le
  · intro q Q hq hqQ
    apply Real.rpow_le_rpow (log_nonneg (by exact_mod_cast (show 1≤q by omega))) _ ha.le
    exact log_le_log (by exact_mod_cast hq) (by exact_mod_cast hqQ)
  · intro K hK
    refine ⟨(2:ℝ)^a,Real.one_le_rpow (by norm_num) ha.le,?_⟩
    filter_upwards [eventually_ge_atTop (K*K)] with Q hQ q hq hk
    have hkq : K ≤ q := by nlinarith only [hQ,hk,show 0<K by omega]
    have hQpos : 0<Q := (Nat.mul_pos hK hK).trans_le hQ
    have hQQ : Q ≤ q^2 := by nlinarith only [hk, Nat.mul_le_mul_right q hkq]
    have hh := log_le_log (by exact_mod_cast hQpos : (0:ℝ)<Q) (by exact_mod_cast hQQ : (Q:ℝ) ≤ (q:ℝ)^2)
    rw [Real.log_pow] at hh
    have hq1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
    rw [← Real.mul_rpow (by norm_num) (log_nonneg hq1)]
    exact Real.rpow_le_rpow (log_nonneg (by exact_mod_cast (show 1≤Q by omega))) hh ha.le

end MOScales

end

noncomputable section
open Finset Filter Real
open scoped Topology BigOperators
open OMA.S_mo_485131 JacobiIntervals
namespace MODensity

theorem step (Q K P Y B : ℕ) (s : Finset ℕ) (x : ℕ → ℝ) (δ H v : ℝ)
    (hQ : 8 ≤ Q) (hK : 0<K) (hP : 0<P) (hδ : 0<δ) (hH : 0<H) (hv : 0≤v)
    (hs : ∀ r ∈ s, P ≤ r ∧ r.Prime ∧ r ≠ 2 ∧ r ≤ B)
    (hrange : ∀ q ∈ Ioc 0 Q, Q ≤ K*q →
      ⌊x q⌋₊+1 ≤ Y ∧ H ≤ ((primesBelow (⌊x q⌋₊+1)).card : ℝ))
    (hsmall : ((Q/K : ℕ):ℝ) ≤ v*Q)
    (hS : 0 < ∑ p ∈ s, (p:ℝ)⁻¹)
    (hmiss : (Q:ℝ)+2*s.card ≤ v*Q*(∑ p ∈ s, (p:ℝ)⁻¹))
    (hcover : ((Q/P : ℕ):ℝ)*(((Y:ℝ)+(B:ℝ)^2*s.card)*(primesBelow Y).card) ≤ v*Q*(δ*H)^2) :
    ((((denominators Q).filter (fun q => δ ≤ |average q (x q)|)).card : ℝ) /
      (denominators Q).card) ≤ 24*v := by
  classical
  let bad := (denominators Q).filter fun q => δ ≤ |average q (x q)|
  let miss := (Ioc 0 Q).filter (fun q => ∀ r ∈ s, ¬r ∣ q)
  let cov := (Ioc 0 Q).filter (fun q => (∃ r ∈ s, r ∣ q) ∧ ⌊x q⌋₊+1 ≤ Y ∧
       H ≤ ((primesBelow (⌊x q⌋₊+1)).card : ℝ) ∧ δ ≤ |average q (x q)|)
  have sub : bad ⊆ (Ioc 0 (Q/K) ∪ miss) ∪ cov := by
    intro q hq
    obtain ⟨hd,ha⟩ := mem_filter.mp hq
    have hd' := (mem_filter.mp (mem_filter.mp hd).1).1
    obtain ⟨h1,h2⟩ := mem_Icc.mp hd'
    have hi : q ∈ Ioc 0 Q := mem_Ioc.mpr ⟨by omega,h2⟩
    by_cases hk : Q ≤ K*q
    · by_cases h : ∃ r ∈ s, r ∣ q
      · exact mem_union_right _ (mem_filter.mpr ⟨hi,h,(hrange q hi hk).1,(hrange q hi hk).2,ha⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,by simpa using h⟩))
    · apply mem_union_left; apply mem_union_left
      exact mem_Ioc.mpr ⟨by omega,(Nat.le_div_iff_mul_le hK).mpr (by rw [Nat.mul_comm]; omega)⟩
  have nm : (miss.card:ℝ) ≤ v*Q := by
    have z := JacobiDivisorCover.missed_primes Q s (fun r h => (hs r h).2.1)
    let S := ∑ p ∈ s, (p:ℝ)⁻¹
    change (miss.card:ℝ)*S^2 ≤ ((Q:ℝ)+2*s.card)*S at z
    have hz := z.trans (mul_le_mul_of_nonneg_right hmiss hS.le)
    exact le_of_mul_le_mul_right (by simpa [sq,mul_assoc,S] using hz) (show 0<S*S from mul_pos hS hS)
  have nc : (cov.card:ℝ) ≤ v*Q := le_of_mul_le_mul_right
    ((covered_bad_count s Q P Y B x hP hs δ H hδ hH.le).trans hcover) (sq_pos_of_pos (mul_pos hδ hH))
  have nb : bad.card ≤ Q/K + miss.card + cov.card := by
    have h := (card_le_card sub).trans <| (card_union_le _ _).trans <| Nat.add_le_add_right (card_union_le _ _) _
    simpa using h
  have n := JacobiDensityProgress.denominator_lower_bound Q
  have d : (0:ℝ) < (denominators Q).card := by exact_mod_cast (show 0 < (denominators Q).card by omega)
  have d8 : (Q:ℝ) ≤ 8*(denominators Q).card := by exact_mod_cast (show Q ≤ 8*(denominators Q).card by omega)
  change (bad.card:ℝ)/(denominators Q).card ≤ _
  apply (div_le_iff₀ d).mpr
  have hh : (bad.card:ℝ) ≤ ((Q/K:ℕ):ℝ)+miss.card+cov.card := by exact_mod_cast nb
  linarith [mul_le_mul_of_nonneg_left d8 hv]

end MODensity

end

noncomputable section
open Filter Real Finset
open scoped Topology BigOperators
open MOPrimeEstimates MOScales JacobiIntervals OMA.S_mo_485131
namespace MODensityLimit

private theorem numeric {t L p v δ : ℝ} (hL : 0<L) (hp : 0<p) (hv : 0≤v)
    (hpL : L^6 ≤ p) (h6 : 6 ≤ v*δ^2*L^2) :
    6*t^2/p ≤ v*(δ*(t/L^2))^2 := by
  have hg : 6*L^4 ≤ v*δ^2*p := calc
    _ ≤ (v*δ^2*L^2)*L^4 := mul_le_mul_of_nonneg_right h6 (by positivity)
    _ = (v*δ^2)*L^6 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpL (by positivity)
  rw [show v*(δ*(t/L^2))^2 = (v*δ^2*t^2)/L^4 by field_simp <;> ring]
  apply (div_le_div_iff₀ hp (pow_pos hL 4)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hg (sq_nonneg t)]

private theorem card_count (z : ℝ) : ((primesBelow (⌊z⌋₊+1)).card : ℝ) = count z := by
  simp [primesBelow, count, ← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range]

theorem regular_almostAll (x : ℕ → ℝ) (hx : Regular x) : almostAll x := by
  classical
  intro δ hδ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let v := ε / 32
  have hv : 0<v := by dsimp [v]; positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (1/v)
  have hK0r : 0<(K:ℝ) := (by positivity : 0<1/v).trans hK
  have hK0 : 0<K := by exact_mod_cast hK0r
  have hKv := ((div_lt_iff₀ hv).mp hK).le
  obtain ⟨C,hC,hscale⟩ := hx.scale K hK0
  obtain ⟨D,hD,hpoly⟩ := hx.poly
  have hDr : 0<(D:ℝ) := by exact_mod_cast hD
  obtain ⟨m,hm,hmass⟩ := mass_grows (3/v+1)
  have hpinf := P_large.comp hx.grows
  have hl := log_large.comp hx.grows
  have hc0 : 0<C := by linarith
  filter_upwards [eventually_ge_atTop 8,hscale,hpoly,hx.grows.eventually_gt_atTop 1,
    hpinf.eventually_gt_atTop 2,hpinf.eventually hmass,
    hx.grows.eventually (count_scaled C hC),
    hx.grows.eventually (Ppow_le (m*3) (a:=1) zero_lt_one),
    hx.grows.eventually (Ppow_le m (inv_pos.mpr hDr)),
    hl.eventually_ge_atTop 1, hl.eventually_ge_atTop (6/(v*δ^2))] with Q hQ hsc hpol ht hP hmassQ hcount hcube hsize hlog hbig
  let t := x Q
  let p := P t
  let b := p^m
  let s := window p b
  let y := ⌊t⌋₊+1
  let L := log t
  change 1 < t at ht
  change 2 < p at hP
  change 3/v+1 ≤ mass s at hmassQ
  change t/L^2 ≤ count (t/C) at hcount
  change (p:ℝ)^(m*3) ≤ t^(1:ℝ) at hcube
  change (p:ℝ)^m ≤ t^(D:ℝ)⁻¹ at hsize
  change 1 ≤ L at hlog
  change 6/(v*δ^2) ≤ L at hbig
  have hL : 0<L := by linarith
  have hpr : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have htr : 0<t := by linarith
  have hQn : 0≤(Q:ℝ) := by positivity
  have hb3 : (b:ℝ)^3 ≤ t := by simpa [b,pow_mul] using hcube
  have hbQ : (b:ℝ) ≤ Q := calc
    _ ≤ t^(D:ℝ)⁻¹ := by simpa [b] using hsize
    _ ≤ ((Q:ℝ)^D)^(D:ℝ)⁻¹ := Real.rpow_le_rpow htr.le hpol (inv_nonneg.mpr hDr.le)
    _ = Q := by rw [← Real.rpow_natCast, ← Real.rpow_mul hQn, mul_inv_cancel₀ hDr.ne', Real.rpow_one]
  have hcard : s.card ≤ b := (card_filter_le _ _).trans (by simp : (Ioc p b).card ≤ b)
  have hcardr : (s.card:ℝ) ≤ b := by exact_mod_cast hcard
  have hy : (y:ℝ) ≤ 2*t := by
    have hfloor := Nat.floor_le htr.le
    change ((⌊t⌋₊+1:ℕ):ℝ) ≤ _
    push_cast
    linarith
  have hyc : (primesBelow y).card ≤ y := (card_filter_le _ _).trans (by simp)
  have hycr : ((primesBelow y).card:ℝ) ≤ 2*t := (by exact_mod_cast hyc : ((primesBelow y).card:ℝ) ≤ y).trans hy
  have hsub : (b:ℝ)^2*s.card ≤ t := calc
    _ ≤ (b:ℝ)^2*b := mul_le_mul_of_nonneg_left hcardr (sq_nonneg _)
    _ = (b:ℝ)^3 := by ring
    _ ≤ t := hb3
  have hprod : ((y:ℝ)+(b:ℝ)^2*s.card)*(primesBelow y).card ≤ 6*t^2 := calc
    _ ≤ (3*t)*(2*t) := mul_le_mul (by linarith) hycr (by positivity) (by positivity)
    _ = _ := by ring
  have h6 : 6 ≤ v*δ^2*L^2 := by
    have hh := (div_le_iff₀ (mul_pos hv (sq_pos_of_pos hδ))).mp hbig
    have hLL : L ≤ L^2 := by nlinarith [mul_nonneg hL.le (sub_nonneg.mpr hlog)]
    nlinarith only [hh,mul_le_mul_of_nonneg_left hLL (mul_nonneg hv.le (sq_nonneg δ))]
  have hnum := numeric (t:=t) hL hpr hv.le (Nat.le_ceil (L^6)) h6
  have hcover : ((Q/p:ℕ):ℝ)*(((y:ℝ)+(b:ℝ)^2*s.card)*(primesBelow y).card) ≤ v*Q*(δ*(t/L^2))^2 := calc
    _ ≤ ((Q:ℝ)/p)*(6*t^2) := mul_le_mul (Nat.cast_div_le) hprod (by positivity) (by positivity)
    _ = (Q:ℝ)*(6*t^2/p) := by ring
    _ ≤ (Q:ℝ)*(v*(δ*(t/L^2))^2) := mul_le_mul_of_nonneg_left hnum hQn
    _ = _ := by ring
  have hsmall : ((Q/K:ℕ):ℝ) ≤ v*Q := calc
    _ ≤ (Q:ℝ)/K := Nat.cast_div_le
    _ ≤ v*Q := by apply (div_le_iff₀ hK0r).mpr; nlinarith only [mul_le_mul_of_nonneg_right hKv hQn]
  have hmass3 : 3 ≤ v*mass s := by
    have hh : 3/v ≤ mass s := by linarith
    linarith [(div_le_iff₀ hv).mp hh]
  have hmass0 : 0<mass s := by linarith [show 0<3/v by positivity]
  have hmiss : (Q:ℝ)+2*s.card ≤ v*Q*mass s := by
    nlinarith only [hcardr.trans hbQ,mul_le_mul_of_nonneg_right hmass3 hQn]
  have hs : ∀ r∈s, p≤r ∧ r.Prime ∧ r≠2 ∧ r≤b := by
    intro r hr
    obtain ⟨hi,hr'⟩ := mem_filter.mp hr
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hi
    exact ⟨h1.le,hr',by omega,h2⟩
  have hrange : ∀ q∈Ioc 0 Q, Q≤K*q → ⌊x q⌋₊+1 ≤ y ∧ t/L^2 ≤ ((primesBelow (⌊x q⌋₊+1)).card:ℝ) := by
    intro q hq hk
    obtain ⟨hq0,hqQ⟩ := mem_Ioc.mp hq
    refine ⟨Nat.succ_le_succ (Nat.floor_le_floor (hx.increasing hq0 hqQ)),?_⟩
    rw [card_count]
    apply hcount.trans
    unfold count
    exact_mod_cast Nat.monotone_primeCounting (Nat.floor_le_floor ((div_le_iff₀ hc0).mpr (by simpa [mul_comm] using hsc q hq0 hk)))
  have hres := MODensity.step Q K p y b s x δ (t/L^2) v hQ hK0 (by omega) hδ (by positivity) hv.le hs hrange hsmall hmass0 hmiss hcover
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  exact hres.trans_lt (by dsimp [v]; linarith)

end MODensityLimit

theorem OMA.solution : type_of% @OMA.S_mo_485131.main := by
  intro ε hε
  exact ⟨MODensityLimit.regular_almostAll _ (MOScales.power_regular ε hε),
    MODensityLimit.regular_almostAll _ (MOScales.logpower_regular (2+ε) (by linarith))⟩

end
