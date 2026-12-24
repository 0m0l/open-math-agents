import OMAReductions.R_oeis_a247190_R1

-- Reduction oeis-a247190.R1.H2.R2 of step oeis-a247190.R1.H2
-- Credit: @bravehon8690

namespace OMA.R_oeis_a247190_R1_H2_R2

open Finset

/-- Multiplication by a nonzero scalar permutes the field. -/
theorem field_sum {p : ℕ} [Fact p.Prime] (k : ℕ) (t : ZMod p)
    (ht : t ≠ 0) (hk : t^k ≠ 1) : ∑ x : ZMod p, x^k = 0 := by
  have h : t^k * (∑ x : ZMod p, x^k) = ∑ x : ZMod p, x^k := by
    rw [Finset.mul_sum]
    simp_rw [← mul_pow]
    exact Equiv.sum_comp (Equiv.mulLeft₀ t ht) (fun x => x^k)
  apply (mul_eq_zero.mp (show (t^k - 1) * (∑ x : ZMod p, x^k) = 0 by
    rw [sub_mul,one_mul,h,sub_self])).resolve_left
  exact sub_ne_zero.mpr hk

theorem missing_moments {p : ℕ} [Fact p.Prime] (hp : 5 < p)
    (inj : Set.InjOn (fun i : ℕ => (i.factorial : ZMod p)) ↑(Icc 2 (p-1))) :
    ∃ m : ZMod p, m ≠ 0 ∧ (∀ i ∈ Icc 2 (p-1), (i.factorial : ZMod p) ≠ m) ∧
      ∀ k : ℕ, 0 < k → ∀ t : ZMod p, t ≠ 0 → t^k ≠ 1 →
        (∑ i ∈ Icc 2 (p-1), (i.factorial : ZMod p)^k) = -(m^k) := by
  let f (i : ℕ) := (i.factorial : ZMod p)
  let A := (Icc 2 (p-1)).image f
  have nz : (0 : ZMod p) ∉ A := by
    intro h
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    have hi' := mem_Icc.mp hi
    have hle := (Fact.out : p.Prime).dvd_factorial.mp
      ((ZMod.natCast_eq_zero_iff _ _).mp he)
    omega
  have ca : A.card = p-2 := by
    unfold A
    rw [card_image_iff.mpr inj,Nat.card_Icc]
    omega
  have cb : (insert 0 A).card = p-1 := by rw [card_insert_of_notMem nz,ca]; omega
  have lt : (insert 0 A).card < (univ : Finset (ZMod p)).card := by
    rw [cb,card_univ,ZMod.card]
    omega
  obtain ⟨m,_,hm⟩ := exists_mem_notMem_of_card_lt_card lt
  have hall : insert m (insert 0 A) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_insert_of_notMem hm,cb,card_univ,ZMod.card]
    omega
  rw [mem_insert,not_or] at hm
  refine ⟨m,hm.1,?_,?_⟩
  · intro i hi he
    exact hm.2 (mem_image.mpr ⟨i,hi,he⟩)
  intro k hk t ht htk
  have h := field_sum k t ht htk
  rw [← hall,sum_insert (by simp [hm.1,hm.2]),sum_insert nz,zero_pow hk.ne',zero_add] at h
  unfold A at h
  rw [sum_image inj] at h
  exact eq_neg_of_add_eq_zero_right h

/-- The classical missing-residue condition via Wilson reflection.
See Andrejic, Bostan and Tatarevic (arXiv:1904.09196) for the left factorial test. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 < p → p % 4 = 1 →
    Set.InjOn (fun i : ℕ => (i.factorial : ZMod p)) ↑(Icc 2 (p-1)) →
    ∀ m : ZMod p, m ≠ 0 → (∀ i ∈ Icc 2 (p-1), (i.factorial : ZMod p) ≠ m) →
      m^2 = -1

/-- Only the exceptional primes passing three low moments remain.
Seek any higher power for which the geometric pattern fails. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 < p → p % 4 = 1 →
    let S := fun k : ℕ => ∑ i ∈ Icc 2 (p-1), (i.factorial : ZMod p)^k
    S 1 ^ 2 = -1 → S 2 = 1 → S 3 = -S 1 →
      ∃ k : ℕ, 4 ≤ k ∧ ∃ t : ZMod p, t ≠ 0 ∧ t^k ≠ 1 ∧ S k ≠ -((-S 1)^k)

theorem main : H1 → H2 → OMA.R_oeis_a247190_R1.H2 := by
  intro root detect p hp h5 h4
  letI : Fact p.Prime := ⟨hp⟩
  by_contra! none
  have inj : Set.InjOn (fun i : ℕ => (i.factorial : ZMod p)) ↑(Icc 2 (p-1)) := by
    intro i hi j hj he
    have hi' := mem_Icc.mp hi
    have hj' := mem_Icc.mp hj
    have e := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
    rcases lt_trichotomy i j with hl | heq | hg
    · exact (none i j hi'.1 hl hj'.2 e).elim
    · exact heq
    exact (none j i hj'.1 hg hi'.2 e.symm).elim
  obtain ⟨m,hm,miss,mom⟩ := missing_moments h5 inj
  have sq := root p hp h5 h4 inj m hm miss
  have small (a : ℕ) (ha : 0 < a) (hb : a ≤ 7) : (a : ZMod p) ≠ 0 := by
    intro he
    have := Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff _ _).mp he)
    omega
  have two : (2 : ZMod p) ≠ 0 := by simpa using small 2 (by decide) (by decide)
  have one := mom 1 (by decide) 2 two (by
    apply sub_ne_zero.mp
    convert small 1 (by decide) (by decide) using 1 <;> norm_num)
  have second := mom 2 (by decide) 2 two (by
    apply sub_ne_zero.mp
    convert small 3 (by decide) (by decide) using 1 <;> norm_num <;> ring)
  have third := mom 3 (by decide) 2 two (by
    apply sub_ne_zero.mp
    convert small 7 (by decide) (by decide) using 1 <;> norm_num <;> ring)
  rw [pow_one m] at one
  obtain ⟨k,hk,t,ht,htk,fail⟩ := detect p hp h5 h4
    (by dsimp only; rw [one,neg_sq,sq]) (by dsimp only; rw [second,sq,neg_neg])
    (by dsimp only; rw [third,one,pow_succ,sq]; ring)
  apply fail
  dsimp only
  rw [one,neg_neg]
  exact mom k (by omega) t ht htk

end OMA.R_oeis_a247190_R1_H2_R2
