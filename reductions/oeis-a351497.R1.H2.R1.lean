import OMAReductions.R_oeis_a351497_R1
import Mathlib

/-!
# A351497, joint eligibility from two closure properties of the values

Credit: @William7743 with OpenAI Codex. Source: https://oeis.org/A351497 .
The reduction uses @pat198707's parent definitions. The change of maximum
argument also appears in @mariebks's board note 2435763, following
@aukaukauk's observations about the two leaders.

Look only at the set of positive divisors of terms. The two open questions
are whether one can adjoin a new odd prime to an odd divisor already seen,
and whether every odd term has an even multiple among the terms. Neither
question refers to recurrence, order, the two leaders or a joint gcd test.

Start with an arbitrarily large odd term. Adjoin the odd prime factors of
the requested m, ignoring repetitions. Each is witnessed individually by
the assumption in the parent step. The parity step now supplies one large
term containing every prime of m. At that term the previous maximum must
be coprime to m. The first such maximum after a contact with the lower
leader gives joint eligibility. The forward argument only uses validity
once the two closure hypotheses have been specialized.
-/

namespace OMA.R_oeis_a351497_R1_H2_R1

open Finset Function OMA.S_oeis_a351497
open OMA.R_oeis_a351497_R1 (largest_succ largest_mem le_largest second_succ)

/-- Adjoin one new odd prime. Both inputs already divide terms. -/
def H1 : Prop :=
  ∀ c : ℕ → ℕ, Valid c → LexLeast c → ∀ d p : ℕ,
    Odd d → p.Prime → p ≠ 2 → ¬p ∣ d →
      (∃ i, d ∣ c i) → (∃ j, p ∣ c j) → ∃ k, d*p ∣ c k

/-- Every odd term has an even multiple among the terms. -/
def H2 : Prop :=
  ∀ c : ℕ → ℕ, Valid c → LexLeast c → ∀ i, Odd (c i) → ∃ j, 2*c i ∣ c j

variable {c : ℕ → ℕ}

lemma pos (h : Valid c) (i : ℕ) : 0 < c i := h.2.2.2.1 i

lemma inj (h : Valid c) : Injective c := h.2.2.2.2.1

lemma rule (h : Valid c) {i : ℕ} (hi : 3 ≤ i) :
    1 < Nat.gcd (c i) (second c i) ∧ Nat.Coprime (c i) (largest c i) :=
  h.2.2.2.2.2 i hi

lemma distinct (h : Valid c) (k : ℕ) : ∀ j < k, c j ≠ c k :=
  fun _ hj => (inj h).ne hj.ne

lemma increasing (c : ℕ → ℕ) : Monotone (largest c) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [largest_succ]
  exact le_max_left _ _

lemma rank_bound (h : Valid c) (k : ℕ) : k ≤ largest c k := by
  have sub : (range k).image c ⊆ Icc 1 (largest c k) := by
    intro x hx
    obtain ⟨j,hj,hx⟩ := mem_image.mp hx
    rw [← hx]
    exact mem_Icc.mpr ⟨pos h _,le_largest c (mem_range.mp hj)⟩
  have b := card_le_card sub
  rwa [card_image_of_injective _ (inj h),card_range,Nat.card_Icc,Nat.add_sub_cancel] at b

lemma record_second {j : ℕ} (h : Valid c) (hj : 0 < j) (step : largest c j < c j) :
    second c (j+1) = largest c j := by
  rw [second_succ c j hj (distinct h j),if_pos step]

lemma on_change {j : ℕ} (h : Valid c) (hj : 0 < j)
    (step : largest c j ≠ largest c (j+1)) :
    largest c (j+1) = c j ∧ second c (j+1) = largest c j := by
  have r : largest c j < c j := by rw [largest_succ] at step;omega
  exact ⟨(largest_succ c j).trans (max_eq_right r.le),record_second h hj r⟩

lemma next_record (valid : Valid c) {i : ℕ} (hi : 0 < i) :
    ∃ k ≥ i, largest c k = largest c i ∧ largest c k < c k ∧ k ≤ largest c i := by
  have ex : ∃ k, largest c i < largest c k :=
    ⟨largest c i+1,(show largest c i < largest c i+1 by omega).trans_le (rank_bound valid _)⟩
  let t := Nat.find ex
  have more : largest c i < largest c t := Nat.find_spec ex
  have it : i < t := lt_of_not_ge (fun h => more.not_ge (increasing c h))
  have bound : t ≤ largest c i+1 :=
    Nat.find_min' ex ((show largest c i < largest c i+1 by omega).trans_le (rank_bound valid _))
  have same : largest c (t-1)=largest c i := le_antisymm
    (le_of_not_gt (Nat.find_min ex (show t-1<t by omega))) (increasing c (by omega))
  have h := largest_succ c (t-1)
  rw [Nat.sub_add_cancel (by omega)] at h
  exact ⟨t-1,by omega,same,by omega,by omega⟩

lemma first_clean {m i j : ℕ} (valid : Valid c) (mp : 0 < m) (lo : 0 < i) (le : i ≤ j)
    (touch : 1 < Nat.gcd m (second c i)) (clean : Nat.Coprime m (largest c j)) :
    ∃ k ∈ Icc i j, 1 < Nat.gcd m (second c k) ∧ Nat.Coprime m (largest c k) := by
  have ex : ∃ k, i ≤ k ∧ Nat.Coprime m (largest c k) := ⟨j,le,clean⟩
  let k := Nat.find ex
  obtain ⟨ik,cl⟩ : i ≤ k ∧ Nat.Coprime m (largest c k) := Nat.find_spec ex
  have kj : k ≤ j := Nat.find_min' ex ⟨le,clean⟩
  refine ⟨k,mem_Icc.mpr ⟨ik,kj⟩,?_,cl⟩
  rcases eq_or_lt_of_le ik with e|lt
  · rwa [← e]
  have dirty : ¬Nat.Coprime m (largest c (k-1)) :=
    fun h => Nat.find_min ex (show k-1 < k by omega) ⟨by omega,h⟩
  have ne : largest c (k-1) ≠ largest c (k-1+1) := by
    rw [Nat.sub_add_cancel (by omega)]
    exact fun e => dirty (e.symm ▸ cl)
  have b := (on_change valid (by omega) ne).2
  rw [Nat.sub_add_cancel (by omega)] at b
  rw [b]
  have := Nat.gcd_pos_of_pos_left (largest c (k-1)) mp
  rw [Nat.coprime_iff_gcd_eq_one] at dirty
  omega

lemma large_odd (valid : Valid c) (L : ℕ) : ∃ i, L < c i ∧ Odd (c i) := by
  let t := L+4
  have cap : L < largest c t := (show L < t by unfold t;omega).trans_le (rank_bound valid t)
  obtain ⟨i,_,e⟩ := mem_image.mp (largest_mem c t (by omega))
  by_cases h : Odd (c i)
  · exact ⟨i,by omega,h⟩
  obtain ⟨k,le,eq,r,_⟩ := next_record valid (by omega : 0 < t)
  refine ⟨k,by omega,?_⟩
  rw [Nat.odd_iff] at h ⊢
  by_contra bad
  have cp := (rule valid (by unfold t at le;omega : 3 ≤ k)).2
  have even : 2 ∣ Nat.gcd (c k) (largest c k) := Nat.dvd_gcd (by omega) (by omega)
  rw [Nat.coprime_iff_gcd_eq_one.mp cp] at even
  omega

lemma seen_on_lower (valid : Valid c) {p k : ℕ} (late : 4 ≤ k)
    (d : p ∣ second c k) : ∃ j, p ∣ c j := by
  let S := ((range k).image c).erase (largest c k)
  have cap := rank_bound valid k
  have mem : c 0 ∈ S :=
    mem_erase.mpr ⟨by have := valid.1;omega,mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩⟩
  obtain ⟨a,ha,eq⟩ := S.exists_mem_eq_sup ⟨_,mem⟩ id
  obtain ⟨j,_,e⟩ := mem_image.mp (mem_of_mem_erase ha)
  have h : second c k = a := eq
  exact ⟨j,by rwa [e,← h]⟩

/-- The seed d can be arbitrarily large. It stays a divisor throughout
the induction, so a witness cannot be confined to a fixed prefix. -/
lemma extend_seed (one : H1) (valid : Valid c) (lex : LexLeast c)
    (m : ℕ) (mp : 0 < m)
    (seen : ∀ p : ℕ, p.Prime → p ∣ m → ∃ j, p ∣ c j)
    (d : ℕ) (odd : Odd d) (seed : ∃ j, d ∣ c j) :
    ∃ i, d ∣ c i ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ≠ 2 → p ∣ c i := by
  induction m using Nat.strong_induction_on generalizing d with
  | h m ih =>
    by_cases small : m=1
    · obtain ⟨i,di⟩ := seed
      refine ⟨i,di,fun p pp pm _ => ?_⟩
      exact (pp.not_dvd_one (small ▸ pm)).elim
    obtain ⟨p,pp,pm⟩ := Nat.exists_prime_and_dvd small
    have rest := ih (m/p) (Nat.div_lt_self mp pp.one_lt)
      (Nat.div_pos (Nat.le_of_dvd mp pm) pp.pos)
      (fun q qp qm => seen q qp (qm.trans (Nat.div_dvd_of_dvd pm)))
    have step : ∃ z, Odd z ∧ d ∣ z ∧ (p ≠ 2 → p ∣ z) ∧ ∃ j, z ∣ c j := by
      by_cases two : p=2
      · exact ⟨d,odd,dvd_refl _,fun ne => (ne two).elim,seed⟩
      by_cases old : p ∣ d
      · exact ⟨d,odd,dvd_refl _,fun _ => old,seed⟩
      exact ⟨d*p,odd.mul (pp.odd_of_ne_two two),dvd_mul_right _ _,
        fun _ => dvd_mul_left _ _,one c valid lex d p odd pp two old seed (seen p pp pm)⟩
    obtain ⟨z,hz,dz,pz,sz⟩ := step
    obtain ⟨i,zi,good⟩ := rest z hz sz
    refine ⟨i,dz.trans zi,fun q qp qm ne => ?_⟩
    rw [← Nat.mul_div_cancel' pm] at qm
    rcases qp.dvd_mul.mp qm with dv|dv
    · have eq := (pp.dvd_iff_eq qp.ne_one).mp dv
      subst q
      exact (pz ne).trans zi
    exact good q qp dv ne

lemma cover_late (one : H1) (two : H2) (valid : Valid c) (lex : LexLeast c)
    (m : ℕ) (mp : 0 < m) (seen : ∀ p : ℕ, p.Prime → p ∣ m → ∃ j, p ∣ c j)
    (K : ℕ) : ∃ k ≥ K, Nat.Coprime m (largest c k) := by
  obtain ⟨i,big,odd⟩ := large_odd valid (largest c (K+3))
  obtain ⟨j,dj,u⟩ := extend_seed one valid lex m mp seen (c i) odd ⟨i,dvd_refl _⟩
  have ev : ∃ k, c j ∣ c k ∧ 2 ∣ c k := by
    by_cases h : Odd (c j)
    · obtain ⟨k,e⟩ := two c valid lex j h
      exact ⟨k,(dvd_mul_left _ _).trans e,(dvd_mul_right _ _).trans e⟩
    rw [Nat.odd_iff] at h
    exact ⟨j,dvd_refl _,by omega⟩
  obtain ⟨k,jk,hk⟩ := ev
  have later : K+3 ≤ k := by
    have high := big.trans_le (Nat.le_of_dvd (pos valid k) (dj.trans jk))
    exact le_of_not_gt fun h => high.not_ge (le_largest c h)
  refine ⟨k,by omega,?_⟩
  apply Nat.coprime_of_dvd'
  intro p pp pm pd
  have dv : p ∣ c k := by
    by_cases h : p=2
    · rwa [h]
    exact (u p pp pm h).trans jk
  have cp := (rule valid (by omega : 3 ≤ k)).2
  rw [← Nat.coprime_iff_gcd_eq_one.mp cp]
  exact Nat.dvd_gcd dv pd

theorem main : H1 → H2 → OMA.R_oeis_a351497_R1.H2 := by
  intro one two c valid lex m hm repeatPrime K
  obtain ⟨p,pp,pm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  obtain ⟨i,hi,d⟩ := repeatPrime p pp pm (K+1)
  have seen : ∀ q : ℕ, q.Prime → q ∣ m → ∃ j, q ∣ c j := by
    intro q qp qm
    obtain ⟨k,hk,dv⟩ := repeatPrime q qp qm 4
    exact seen_on_lower valid hk dv
  obtain ⟨j,hj,clean⟩ := cover_late one two valid lex m (by omega) seen i
  have touch := pp.one_lt.trans_le (Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_left _ (by omega : 0 < m)) (Nat.dvd_gcd pm d))
  obtain ⟨k,hk,g⟩ := first_clean valid (by omega) (by omega) hj touch clean
  exact ⟨k,le_trans (by omega : K ≤ i) (mem_Icc.mp hk).1,g⟩

end OMA.R_oeis_a351497_R1_H2_R1
