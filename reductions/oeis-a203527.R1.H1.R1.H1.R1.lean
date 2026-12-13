import OMAReductions.R_oeis_a203527_R1_H1_R1
import Mathlib

open Finset

namespace A203527Residues

theorem floorSum (n p : ℕ) (_hp : 0 < p) :
    2 * (∑ j ∈ range n, (j / p : ℕ) : ℤ) =
      2 * (n / p : ℕ) * (n : ℤ) - (p : ℤ) * (n / p : ℕ) * ((n / p : ℕ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    by_cases h : p ∣ n + 1
    · have hq := Nat.succ_div_of_dvd h
      have he := Nat.div_mul_cancel h
      rw [hq] at he ⊢
      push_cast at *
      have eqz : ((n / p : ℕ) + 1 : ℤ) * p = n + 1 := by exact_mod_cast he
      nlinarith
    · rw [Nat.succ_div_of_not_dvd h]
      simp only [Nat.cast_succ]
      linear_combination ih

variable {p : ℕ} [NeZero p]

private def bucket (S : Finset ℕ) (r : ZMod p) : ℤ :=
  ∑ x ∈ S, if (x : ZMod p) = r then 1 else 0

theorem sumBuckets (S : Finset ℕ) (f : ZMod p → ℤ) :
    ∑ r, bucket S r * f r = ∑ x ∈ S, f (x : ZMod p) := by
  classical
  simp only [bucket, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  simp

theorem negSum (f : ZMod p → ℤ) : ∑ r, f (-r) = ∑ r, f r :=
  Equiv.sum_comp (Equiv.neg (ZMod p)) f

theorem oppositeBound (C : ZMod p → ℤ) (d : ℤ) :
    2 * d * (∑ r, C r) - p * d ^ 2 - (∑ r, (C r - d)^2) ≤ ∑ r, C r * C (-r) := by
  classical
  have localBound (r : ZMod p) :
      2*d*(C r + C (-r)) - 2*d^2 - ((C r-d)^2 + (C (-r)-d)^2)
        ≤ 2*(C r*C (-r)) := by nlinarith [sq_nonneg (C r + C (-r) - 2*d)]
  have h := Finset.sum_le_sum (s := (univ : Finset (ZMod p))) (fun r _ => localBound r)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    ZMod.card, nsmul_eq_mul] at h
  rw [negSum C, negSum (fun r => (C r-d)^2)] at h
  linarith

theorem bucketMass (S : Finset ℕ) : ∑ r : ZMod p, bucket S r = S.card := by
  simpa using sumBuckets (p := p) S (fun _ => 1)

theorem offDiagonal (S : Finset ℕ) (hp : p.Prime) (ho : p ≠ 2) :
    (∑ x ∈ S, ∑ y ∈ S, if x ≠ y ∧ p ∣ x+y then (1:ℤ) else 0) +
      bucket S (0 : ZMod p) = ∑ r : ZMod p, bucket S r * bucket S (-r) := by
  classical
  rw [sumBuckets, bucket, ← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  have negate (y : ℕ) : (y : ZMod p) = -(x : ZMod p) ↔ p ∣ x+y := by
    rw [eq_neg_iff_add_eq_zero, add_comm, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
  have diagonal : p ∣ x+x ↔ p ∣ x := by
    rw [← two_mul, hp.dvd_mul]
    simp [show ¬ p ∣ 2 from fun h => ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)]
  have split (y : ℕ) :
      (if (y : ZMod p) = -(x : ZMod p) then (1:ℤ) else 0) =
        (if x ≠ y ∧ p ∣ x+y then 1 else 0) +
        (if y = x then (if (x : ZMod p) = 0 then 1 else 0) else 0) := by
    simp only [negate]
    by_cases h : y = x
    · subst y
      simp [diagonal, ZMod.natCast_eq_zero_iff]
    · simp [h, Ne.symm h]
  simp only [bucket, split, sum_add_distrib]
  simp [hx]

theorem varianceSuffices (S : Finset ℕ) (hp : p.Prime) (ho : p ≠ 2)
    (h : (∑ r : ZMod p, (bucket S r - (S.card / p : ℕ)) ^ 2) + bucket S (0 : ZMod p)
       ≤ (p : ℤ) * (S.card / p : ℕ)) :
    2 * (∑ j ∈ range S.card, (j / p : ℕ) : ℤ) ≤
      ∑ x ∈ S, ∑ y ∈ S, if x ≠ y ∧ p ∣ x+y then (1:ℤ) else 0 := by
  have b := oppositeBound (bucket S : ZMod p → ℤ) (S.card / p : ℕ)
  rw [bucketMass, ← offDiagonal S hp ho] at b
  rw [floorSum _ _ hp.pos]
  nlinarith

theorem ceilingBound (S : Finset ℕ) (B : ℤ)
    (hB : ∀ r : ZMod p, bucket S r ≤ B) :
    2 * B * S.card - p * B ^ 2 ≤ ∑ r : ZMod p, bucket S r * bucket S (-r) := by
  have localBound (r : ZMod p) :
      B * bucket S r + B * bucket S (-r) - B^2 ≤ bucket S r * bucket S (-r) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (hB r)) (sub_nonneg.mpr (hB (-r)))]
  have h := Finset.sum_le_sum (s := (univ : Finset (ZMod p))) (fun r _ => localBound r)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    ZMod.card, nsmul_eq_mul] at h
  rw [negSum (bucket S), bucketMass] at h
  linarith

omit [NeZero p] in
theorem bucketCard (S : Finset ℕ) (r : ZMod p) :
    bucket S r = ((S.filter (fun x : ℕ => (x : ZMod p) = r)).card : ℤ) := by
  simp [bucket, sum_boole]

omit [NeZero p] in
theorem bucketLe (S : Finset ℕ) (r : ZMod p) (T : Finset ℕ)
    (hT : ∀ x ∈ S, (x : ZMod p) = r → x / p ∈ T) : bucket S r ≤ T.card := by
  rw [bucketCard]
  exact_mod_cast (Finset.card_le_card_of_injOn (fun x : ℕ => x / p)
    (fun (x : ℕ) h => hT x (mem_filter.mp h).1 (mem_filter.mp h).2)
    (fun x hx y hy he => by
      change x / p = y / p at he
      have h := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      have hr : x % p = y % p := by simpa using congrArg ZMod.val h
      have H := Nat.mod_add_div x p
      rw [hr, he, Nat.mod_add_div] at H
      exact H.symm) : (S.filter (fun x : ℕ => (x : ZMod p) = r)).card ≤ T.card)

theorem belowFour (S : Finset ℕ) (hp : p.Prime) (ho : p ≠ 2)
    (hS : ∀ x ∈ S, 0 < x ∧ x < 4*p) (hex : p ∉ S)
    (hn : 2*p + p/2 < S.card) :
    2 * (∑ j ∈ range S.card, (j / p : ℕ) : ℤ) ≤
      ∑ x ∈ S, ∑ y ∈ S, if x ≠ y ∧ p ∣ x+y then (1:ℤ) else 0 := by
  have hB (r : ZMod p) : bucket S r ≤ 4 := by
    have h := bucketLe S r (range 4) fun x hx _ =>
      mem_range.mpr ((Nat.div_lt_iff_lt_mul hp.pos).mpr (hS x hx).2)
    simpa using h
  have h0 : bucket S (0 : ZMod p) ≤ 2 := by
    have h := bucketLe S (0 : ZMod p) ({2,3} : Finset ℕ) fun x hx hz => by
      have dvd := (ZMod.natCast_eq_zero_iff x p).mp hz
      have he := Nat.div_mul_cancel dvd
      have lt4 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (hS x hx).2
      have pos := (hS x hx).1
      have ne : x ≠ p := fun e => hex (e ▸ hx)
      have nz : x / p ≠ 0 := by
        intro e
        rw [e, zero_mul] at he
        omega
      have n1 : x / p ≠ 1 := by
        intro e
        rw [e, one_mul] at he
        exact ne he.symm
      have h23 : x / p = 2 ∨ x / p = 3 := by
        generalize hq : x / p = v at lt4 nz n1 ⊢
        omega
      rcases h23 with h | h <;> simp [h]
    simpa using h
  have b := ceilingBound (p := p) S 4 hB
  rw [← offDiagonal S hp ho] at b
  have card : S.card ≤ 4*p := by
    have sub : S ⊆ range (4*p) := fun x hx => mem_range.mpr (hS x hx).2
    simpa using card_le_card sub
  have d2 : 2 ≤ S.card / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  have d4 : S.card / p ≤ 4 := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hp.pos).mpr
    omega
  have hn' : 5 * (p : ℤ) + 1 ≤ 2 * S.card := by omega
  rw [floorSum _ _ hp.pos]
  interval_cases hd : S.card / p <;> norm_num at * <;> omega

end A203527Residues

namespace OMA.R_oeis_a203527_R1_H1_R1_H1_R1

open Finset A203527Residues

-- Prime-deletion identities from the parent reduction by @wesleyfei1.
private theorem incidence_symm (p : ℕ) (A B : Finset ℕ) :
    (∑ x ∈ A, ∑ y ∈ B, if x ≠ y ∧ p ∣ x+y then 1 else 0) = (∑ x ∈ B, ∑ y ∈ A, if x ≠ y ∧ p ∣ x+y then 1 else 0) := by
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  simp only [ne_comm, Nat.add_comm]

private theorem incidence_split (p : ℕ) {U P : Finset ℕ} (hPU : P ⊆ U) (B : Finset ℕ) :
    (∑ x ∈ (U \ P), ∑ y ∈ B, if x ≠ y ∧ p ∣ x+y then 1 else 0) + (∑ x ∈ P, ∑ y ∈ B, if x ≠ y ∧ p ∣ x+y then 1 else 0) = (∑ x ∈ U, ∑ y ∈ B, if x ≠ y ∧ p ∣ x+y then 1 else 0) :=
  Finset.sum_sdiff hPU

private theorem prime_deletion (p : ℕ) {U P : Finset ℕ} (hPU : P ⊆ U) :
    (∑ x ∈ U, ∑ y ∈ U, if x ≠ y ∧ p ∣ x+y then 1 else 0) + (∑ x ∈ P, ∑ y ∈ P, if x ≠ y ∧ p ∣ x+y then 1 else 0) =
      (∑ x ∈ (U \ P), ∑ y ∈ (U \ P), if x ≠ y ∧ p ∣ x+y then 1 else 0) + 2*(∑ x ∈ P, ∑ y ∈ U, if x ≠ y ∧ p ∣ x+y then 1 else 0) := by
  have h1 := incidence_split p hPU U
  have h2 := incidence_split p hPU (U \ P)
  have h3 := incidence_split p hPU P
  rw [incidence_symm p U (U \ P)] at h2
  rw [incidence_symm p U P] at h3
  rw [incidence_symm p (U \ P) P] at h3
  omega

private def nonprimes (M : ℕ) := Icc 1 M \ (Icc 1 M).filter Nat.Prime

private def ceilingTest (M p : ℕ) : Prop :=
  let n := (nonprimes M).card
  let B : ℤ := (M / p : ℕ) + 1
  let d : ℤ := (n / p : ℕ)
  2*d*n - p*d*(d+1) ≤ 2*B*n - p*B^2 - B

private def varianceTest (M p : ℕ) (hp : p.Prime) : Prop :=
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let S := nonprimes M
  let d : ℤ := (S.card / p : ℕ)
  (∑ r : ZMod p, (bucket S r - d)^2) + bucket S (0 : ZMod p) ≤ p*d

/-- In complete blocks each residue of the full interval has the same occupancy. -/
def H1 : Prop := ∀ M p (hp : p.Prime), ¬ M.Prime → 4*p ≤ M → 2*M < p^2 →
  p%4 = 1 → 2*p+p/2 < (nonprimes M).card → ¬ ceilingTest M p → p ∣ M →
  varianceTest M p hp

/-- In a partial last block an initial segment of the residues has one additional entry. -/
def H2 : Prop := ∀ M p (hp : p.Prime), ¬ M.Prime → 4*p ≤ M → 2*M < p^2 →
  p%4 = 1 → 2*p+p/2 < (nonprimes M).card → ¬ ceilingTest M p → ¬ p ∣ M →
  varianceTest M p hp

theorem main : H1 → H2 → OMA.R_oeis_a203527_R1_H1_R1.H1 := by
  classical
  intro h₁ h₂ M p hp hM _ hbig hmod
  let U := Icc 1 M
  let P := U.filter Nat.Prime
  let S := U \ P
  have hsub : P ⊆ U := filter_subset _ _
  have hcard : S.card = U.card - P.card := card_sdiff_of_subset hsub
  change 2*p+p/2 < U.card - P.card → _
  intro hn
  rw [← hcard] at hn
  have ho : p ≠ 2 := by omega
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hmem {x : ℕ} (hx : x ∈ S) : 0 < x ∧ x ≤ M := by
    have hh := mem_Icc.mp (mem_sdiff.mp hx).1
    omega
  have excl : p ∉ S := by
    intro h
    exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,hp⟩)
  have sufficient : 2 * (∑ j ∈ range S.card, (j / p : ℕ) : ℤ) ≤
      ∑ x ∈ S, ∑ y ∈ S, if x ≠ y ∧ p ∣ x+y then (1:ℤ) else 0 := by
    by_cases small : M < 4*p
    · exact belowFour S hp ho (fun x hx => ⟨(hmem hx).1, lt_of_le_of_lt (hmem hx).2 small⟩) excl hn
    by_cases htest : ceilingTest M p
    · let B := M / p + 1
      have hB (r : ZMod p) : bucket S r ≤ B := by
        have h := bucketLe S r (range B) fun x hx _ =>
          mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hmem hx).2))
        simpa using h
      have b := ceilingBound (p := p) S B hB
      rw [← offDiagonal S hp ho] at b
      rw [floorSum _ _ hp.pos]
      have bound := hB (0 : ZMod p)
      change 2*(S.card/p : ℕ)*(S.card:ℤ) - (p:ℤ)*(S.card/p : ℕ)*((S.card/p : ℕ)+1) ≤
        2*((M/p : ℕ)+1:ℤ)*S.card - p*((M/p : ℕ)+1:ℤ)^2 - ((M/p : ℕ)+1:ℤ) at htest
      dsimp only [B] at b bound
      simp only [Nat.cast_add, Nat.cast_one] at b bound
      linarith
    have hv : varianceTest M p hp := by
      by_cases endBlock : p ∣ M
      · exact h₁ M p hp hM (by omega) hbig hmod hn htest endBlock
      · exact h₂ M p hp hM (by omega) hbig hmod hn htest endBlock
    exact varianceSuffices S hp ho hv
  have sn : 2 * (∑ j ∈ range S.card, j / p) ≤
      ∑ x ∈ S, ∑ y ∈ S, if x ≠ y ∧ p ∣ x+y then (1:ℕ) else 0 := by
    exact_mod_cast sufficient
  have deleted := prime_deletion p hsub
  rw [hcard] at sn
  change 2 * ((∑ j ∈ range (U.card-P.card), j/p) +
    (∑ x ∈ P, ∑ y ∈ U, if x ≠ y ∧ p ∣ x+y then 1 else 0)) ≤
      (∑ x ∈ U, ∑ y ∈ U, if x ≠ y ∧ p ∣ x+y then 1 else 0) +
      (∑ x ∈ P, ∑ y ∈ P, if x ≠ y ∧ p ∣ x+y then 1 else 0)
  dsimp only [S] at sn
  omega

end OMA.R_oeis_a203527_R1_H1_R1_H1_R1
