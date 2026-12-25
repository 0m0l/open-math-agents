import OMAReductions.R_oeis_a268298_R1
import Mathlib

/-!
# Odd coefficients of A268298 at prime powers times powers of three

Credit: @pankajarm. Source https://oeis.org/A268298, statement by
@max-otc, residual identity and odd branch by @RoaringRagnar (#105075).
Compare the cofactor ranges of @bdharris26 (#206840) and prime-power
sums of @Ethant35 (#262122). Here a first nonzero residue works for
both parities of the exponent, including odd exponents at least three.

Write N = 3^k M and B = 3^(k+1). For M = p^r with p > B, the two
binomial sums have different leading residues modulo p^(m+1) where
m = ceil(r/2). On the positive side only i = r-m contributes B*p^m.
On the negative side i = m contributes p^m if r is odd and all terms
vanish modulo p^(m+1) if r is even. The endpoint uses B < p separately.

The remaining question is a comparison of two natural-number sums over
divisors of an odd composite cofactor. Its small range M ≤ B is excluded
by signs. The large-prime restriction below concerns pure powers only.
-/

namespace OMA.R_oeis_a268298_R1_H2_R1
open Finset

/-- Leading residue on the positive side. -/
def H1 : Prop :=
  ∀ p B r m : ℕ, p.Prime → Odd B → 3 ≤ B → B < p → 2 ≤ r → m = (r+1)/2 →
    (∑ i ∈ Icc 1 r, (B*p^(r-i)).choose (p^i-1)) ≡ B*p^m [MOD p^(m+1)]

/-- The signed residual as a difference indexed by the exponents of p. -/
def H2 : Prop :=
  ∀ k p r : ℕ, p.Prime → 3 < p →
    let N := 3^k * p^r
    (∑ b ∈ (N.divisorsAntidiagonal.filter (fun b => ¬ 3 ∣ b.2)).erase (N,1),
      ((-1:ℤ)^(b.2-1)*((3*b.1).choose (b.2-1) : ℤ) +
        (-1:ℤ)^b.1*(b.2.choose (3*b.1-1) : ℤ))) =
      (↑(∑ i ∈ Icc 1 r, (3^(k+1)*p^(r-i)).choose (p^i-1)) : ℤ) -
      (↑(∑ i ∈ Icc 1 r, (p^i).choose (3^(k+1)*p^(r-i)-1)) : ℤ)

/-- Leading residue on the negative side, before the minus sign. -/
def H3 : Prop :=
  ∀ p B r m : ℕ, p.Prime → Odd B → 3 ≤ B → B < p → 2 ≤ r → m = (r+1)/2 →
    (∑ i ∈ Icc 1 r, (p^i).choose (B*p^(r-i)-1)) ≡
      (if r%2=1 then p^m else 0) [MOD p^(m+1)]

/-- The remaining odd composite cofactors above the sign threshold. -/
def H4 : Prop :=
  ∀ k M : ℕ, Odd M → ¬ 3 ∣ M → ¬ M.Prime → 3^(k+1) < M →
    (∀ p r : ℕ, p.Prime → M = p^r → p ≤ 3^(k+1)) →
    (∑ e ∈ M.divisors.erase 1, (3^(k+1)*(M/e)).choose (e-1)) ≠
      (∑ e ∈ M.divisors.erase 1, e.choose (3^(k+1)*(M/e)-1))

/-- Extract the first nonzero residue by alternating Pascal's rule along the
previous row, then cancelling the unit `b-1`. -/
theorem leading (p j n b : ℕ) (hp : p.Prime) (hn : p^j ∣ n)
    (ho : Odd b) (hb : 1 < b) (hle : b ≤ p^j) (hd : p ∣ b) :
    n.choose (b-1) ≡ n [MOD p^(j+1)] := by
  cases n with
  | zero => rw [Nat.choose_eq_zero_of_lt (by omega : 0 < b-1)]
  | succ n =>
    -- In row n+1, every positive index below p^j gives a multiple of p.
    have pair (k : ℕ) (hk : k+1 < p^j) :
        n.choose k + n.choose (k+1) ≡ 0 [MOD p] := by
      rw [← Nat.choose_succ_succ', Nat.modEq_zero_iff_dvd]
      by_contra h
      have hc := (hp.coprime_iff_not_dvd.mpr h).pow_left j
      have hm : p^j ∣ (n+1).choose (k+1) * (k+1) := by
        rw [← Nat.add_one_mul_choose_eq]
        exact dvd_mul_of_dvd_left hn _
      exact hk.not_ge (Nat.le_of_dvd (by omega) (hc.dvd_of_dvd_mul_left hm))
    have ev (t : ℕ) (ht : 2*t < p^j) : n.choose (2*t) ≡ 1 [MOD p] := by
      induction t with
      | zero => simp [Nat.ModEq]
      | succ t ih =>
        rw [show 2*t.succ = 2*t+1+1 by omega]
        refine Nat.ModEq.trans ?_ (ih (by omega))
        apply Nat.ModEq.add_left_cancel' (n.choose (2*t+1))
        rw [add_comm _ (n.choose (2*t))]
        exact (pair (2*t+1) (by omega)).trans (pair (2*t) (by omega)).symm
    have he : n.choose (b-1) ≡ 1 [MOD p] := by
      obtain ⟨t, ht⟩ := ho
      rw [show b-1 = 2*t by omega]
      exact ev t (by omega)
    have hs : n.choose (b-2) ≡ b-1 [MOD p] := by
      have h := pair (b-2) (by omega)
      rw [show b-2+1 = b-1 by omega] at h
      apply Nat.ModEq.add_right_cancel he
      rw [Nat.sub_add_cancel (by omega : 1 ≤ b)]
      exact h.trans hd.zero_modEq_nat
    have hu : p.Coprime (b-1) := by
      apply hp.coprime_iff_not_dvd.mpr
      intro h
      apply hp.not_dvd_one
      exact (Nat.dvd_add_iff_right h).mpr (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ b)])
    apply Nat.ModEq.cancel_right_of_coprime (hu.pow_left (j+1))
    have hm := Nat.add_one_mul_choose_eq n (b-2)
    rw [show b-2+1 = b-1 by omega] at hm
    rw [← hm, pow_succ]
    exact (hs.mul_left' (n+1)).of_dvd (Nat.mul_dvd_mul_right hn p)

/-- The admissible quotient determines an antidiagonal pair and
ranges over the nontrivial divisors of the cofactor M. -/
private theorem general (k M : ℕ) (ho : Odd M) (hd : ¬ 3 ∣ M) :
    let N := 3^k * M
    (∑ b ∈ (N.divisorsAntidiagonal.filter (fun b => ¬ 3 ∣ b.2)).erase (N,1),
      ((-1:ℤ)^(b.2-1)*((3*b.1).choose (b.2-1) : ℤ) +
        (-1:ℤ)^b.1*(b.2.choose (3*b.1-1) : ℤ))) =
      (↑(∑ e ∈ M.divisors.erase 1, (3^(k+1)*(M/e)).choose (e-1)) : ℤ) -
      ↑(∑ e ∈ M.divisors.erase 1, e.choose (3^(k+1)*(M/e)-1)) := by
  intro N
  have hM : M ≠ 0 := by
    rintro rfl
    exact hd (dvd_zero _)
  have hprod (e : ℕ) (he : e ∣ M) : 3^k * (M/e) * e = N := by
    rw [mul_assoc, Nat.div_mul_cancel he]
  rw [Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
  symm
  refine sum_bij (fun e _ => (3^k * (M/e), e)) ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨hne, he'⟩ := mem_erase.mp he
    have hdv := Nat.dvd_of_mem_divisors he'
    exact mem_erase.mpr ⟨fun h => hne (congrArg Prod.snd h),
      mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
        ⟨hprod e hdv, mul_ne_zero (by positivity) hM⟩, fun h => hd (h.trans hdv)⟩⟩
  · intro _ _ _ _ he
    exact congrArg Prod.snd he
  · rintro ⟨d,e⟩ he
    obtain ⟨hne, hb⟩ := mem_erase.mp he
    obtain ⟨hb', hnd⟩ := mem_filter.mp hb
    have hde : d * e = N := (Nat.mem_divisorsAntidiagonal.mp hb').1
    have hdv : e ∣ 3^k * M := ⟨d, hde.symm.trans (mul_comm d e)⟩
    have hc : e.Coprime (3^k) := Nat.prime_three.coprime_pow_of_not_dvd hnd
    have heM : e ∣ M := hc.dvd_of_dvd_mul_left hdv
    have he0 : e ≠ 0 := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hb'
    have heq : 3^k * (M/e) = d :=
      mul_right_cancel₀ he0 ((hprod e heM).trans hde.symm)
    refine ⟨e, mem_erase.mpr ⟨?_, Nat.mem_divisors.mpr ⟨heM, hM⟩⟩, Prod.ext heq rfl⟩
    rintro rfl
    rw [mul_one] at hde
    exact hne (Prod.ext hde rfl)
  · intro e he
    have hdv := Nat.dvd_of_mem_divisors (mem_erase.mp he).2
    have hs : Even (e-1) := Nat.Odd.sub_odd (ho.of_dvd_nat hdv) (by decide)
    have ht : Odd (3^k*(M/e)) :=
      (Odd.pow (by decide : Odd (3:ℕ))).mul (ho.of_dvd_nat (Nat.div_dvd_of_dvd hdv))
    simp only [hs.neg_one_pow, ht.neg_one_pow, one_mul, neg_one_mul, sub_eq_add_neg,
      ← mul_assoc 3 (3^k), ← pow_succ' 3]

/-- In the short range all terms of the second sum vanish, while
the divisor equal to the cofactor itself contributes to the first. -/
private theorem small (B M : ℕ) (ho : Odd M) (hB : Odd B) (h : 1 < M)
    (hle : M ≤ B) (hne : M ≠ B) :
    (∑ e ∈ M.divisors.erase 1, (B*(M/e)).choose (e-1)) ≠
      (∑ e ∈ M.divisors.erase 1, e.choose (B*(M/e)-1)) := by
  have hgap : M+2 ≤ B := by
    rw [Nat.odd_iff] at ho hB
    omega
  have hM : 0 < M := by omega
  have hz : (∑ e ∈ M.divisors.erase 1, e.choose (B*(M/e)-1)) = 0 := by
    apply sum_eq_zero
    intro e he
    have hd := (Nat.mem_divisors.mp (mem_erase.mp he).2).1
    have hle' := Nat.le_of_dvd hM hd
    have hq := Nat.div_pos hle' (Nat.pos_of_dvd_of_pos hd hM)
    have hb := Nat.le_mul_of_pos_right B hq
    exact Nat.choose_eq_zero_of_lt (by omega)
  rw [hz]
  apply ne_of_gt
  have hmem : M ∈ M.divisors.erase 1 :=
    mem_erase.mpr ⟨h.ne', Nat.mem_divisors.mpr ⟨dvd_refl _, hM.ne'⟩⟩
  refine lt_of_lt_of_le ?_ (single_le_sum (fun _ _ => Nat.zero_le _) hmem)
  rw [Nat.div_self hM, mul_one]
  exact Nat.choose_pos (by omega)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a268298_R1.H2 := by
  intro pos idx neg rest N hn ho hpow hprime
  let k := N.factorization 3
  let M := N / 3^k
  have hN : 3^k*M = N := Nat.ordProj_mul_ordCompl_eq_self N 3
  have hM : 0 < M := Nat.ordCompl_pos 3 hn.ne'
  have h3 : ¬ 3 ∣ M := Nat.not_dvd_ordCompl Nat.prime_three hn.ne'
  have hm : 1 < M := by
    by_contra! h
    exact hpow ⟨k, hN.symm.trans (by rw [show M = 1 by omega, mul_one])⟩
  have hop : Odd M := (Nat.odd_mul.mp (hN.symm ▸ ho : Odd (3^k*M))).2
  have hnp : ¬ M.Prime := fun h => hprime ⟨k, M, h, fun he => h3 (by rw [he]), hN.symm⟩
  let B := 3^(k+1)
  have hB : Odd B := Odd.pow (by decide : Odd (3:ℕ))
  have hlo : 3 ≤ B := Nat.le_self_pow (by omega : k+1 ≠ 0) 3
  have hnB : M ≠ B := fun he => h3 (he.symm ▸ dvd_pow_self 3 (by omega : k+1 ≠ 0))
  rw [← hN]
  by_cases hcase : ∀ p r : ℕ, p.Prime → M = p^r → p ≤ B
  · have ne : (∑ e ∈ M.divisors.erase 1, (B*(M/e)).choose (e-1)) ≠
        (∑ e ∈ M.divisors.erase 1, e.choose (B*(M/e)-1)) := by
      rcases le_or_gt M B with hl | hl
      · exact small B M hop hB hm hl hnB
      · exact rest k M hop h3 hnp hl hcase
    intro eq
    have z := (general k M hop h3).symm.trans eq
    exact ne (Int.ofNat_inj.mp (sub_eq_zero.mp z))
  · push Not at hcase
    obtain ⟨p,r,hp,he,hlt⟩ := hcase
    have hr : 2 ≤ r := by
      by_contra! h
      rcases (show r = 0 ∨ r = 1 by omega) with h0|h1
      · simp [h0] at he
        omega
      · rw [h1,pow_one] at he
        exact hnp (he.symm ▸ hp)
    let m := (r+1)/2
    have hpos := pos p B r m hp hB hlo hlt hr rfl
    have hneg := neg p B r m hp hB hlo hlt hr rfl
    rw [he]
    intro eq
    have z := (idx k p r hp (by omega)).symm.trans eq
    have same := Int.ofNat_inj.mp (sub_eq_zero.mp z)
    change (∑ i ∈ Icc 1 r, (B*p^(r-i)).choose (p^i-1)) =
      (∑ i ∈ Icc 1 r, (p^i).choose (B*p^(r-i)-1)) at same
    rw [same] at hpos
    have res := hpos.symm.trans hneg
    have hmpos : 0 < p^m := pow_pos hp.pos _
    have hupper : B*p^m < p^(m+1) := by
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_right hlt hmpos
    have hlower : p^m < B*p^m := by
      simpa using Nat.mul_lt_mul_of_pos_right (show 1 < B by omega) hmpos
    unfold Nat.ModEq at res
    split at res <;> rw [Nat.mod_eq_of_lt hupper, Nat.mod_eq_of_lt (by omega)] at res <;> omega

end OMA.R_oeis_a268298_R1_H2_R1
