import OMAReductions.R_Erdos11_erdos_11_variants_two_pow_two_R1

-- Credit: @pRizz

/-!
# Counting square divisors by the order of 2

Once small prime squares and Wieferich prime squares are removed, a remaining
prime can obstruct at most one exponent in the entire search window. This
gives a cardinality criterion for a squarefree remainder.
-/

namespace OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R3

open Nat

/-- A prime larger than the separation of two blocked exponents is Wieferich. -/
theorem repeated_blocker {n p i j : ℕ} (hp : p.Prime) (hodd : 2 < p) (hij : i < j)
    (hgap : j - i < p) (hi : 2 ^ i ≤ n) (hj : 2 ^ j ≤ n)
    (hdi : p ^ 2 ∣ n - 2 ^ i) (hdj : p ^ 2 ∣ n - 2 ^ j) :
    p ^ 2 ∣ 2 ^ (p - 1) - 1 := by
  let : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hu : Coprime 2 (p ^ 2) :=
    hp.coprime_pow_of_not_dvd (fun h => (not_le_of_gt hodd) (Nat.le_of_dvd (by decide) h))
  let u : (ZMod (p ^ 2))ˣ := ZMod.unitOfCoprime 2 hu
  have hmod : 2 ^ i ≡ 2 ^ j [MOD p ^ 2] :=
    ((Nat.modEq_iff_dvd' hi).mpr hdi).trans ((Nat.modEq_iff_dvd' hj).mpr hdj).symm
  have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  have hupow : u ^ i = u ^ j := by
    apply Units.ext
    simpa [u, Nat.cast_pow] using hcast
  have huone : u ^ (j - i) = 1 := by
    apply mul_right_cancel (b := u ^ i)
    rw [← pow_add, Nat.sub_add_cancel hij.le, one_mul, hupow]
  have hd := orderOf_dvd_iff_pow_eq_one.mpr huone
  have hnodvd : ¬ p ∣ orderOf u := fun h =>
    (not_le_of_gt hgap) (Nat.le_of_dvd (Nat.sub_pos_of_lt hij) (h.trans hd))
  have horder : orderOf u ∣ p * (p - 1) := by
    have ht := orderOf_dvd_card (x := u)
    have hφ : (p ^ 2).totient = p * (p - 1) := by
      simpa only [pow_one] using Nat.totient_prime_pow_succ hp 1
    rwa [ZMod.card_units_eq_totient, hφ] at ht
  have hdiv : orderOf u ∣ p - 1 :=
    ((hp.coprime_iff_not_dvd.mpr hnodvd).symm.dvd_mul_left).mp horder
  have hc := congrArg (fun x : (ZMod (p ^ 2))ˣ => (x : ZMod (p ^ 2)))
    (orderOf_dvd_iff_pow_eq_one.mp hdiv).symm
  have hmod' : 1 ≡ 2 ^ (p - 1) [MOD p ^ 2] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa [u, Nat.cast_pow] using hc
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0 < 2))).mp hmod'

/-- The finite range combines the published bound with a congruence-restricted extension. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 →
    ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e

/-- After removing small and Wieferich primes, there are more remaining
exponents than large ordinary prime squares that divide their remainders. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 8 = 1 → 2 ^ 50 + 2 ^ 30 ≤ n →
    let L := Nat.log 2 (n - 1)
    let E := (Finset.range (L + 1)).filter fun e => 0 < e ∧ 2 ^ e < n ∧
      ∀ p : Fin (n + 1), (p : ℕ).Prime →
        ((p : ℕ) ≤ L ∨ (p : ℕ) ^ 2 ∣ 2 ^ ((p : ℕ) - 1) - 1) →
        ¬ (p : ℕ) ^ 2 ∣ n - 2 ^ e
    let P := (Finset.range (n + 1)).filter fun p =>
      p.Prime ∧ L < p ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1 ∧ ∃ e ∈ E, p ^ 2 ∣ n - 2 ^ e
    P.card < E.card

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1.H1 := by
  classical
  intro finite criterion n hn hn₁
  by_cases hcut : n < 2 ^ 50 + 2 ^ 30
  · exact finite n hn hn₁ hcut
  let L := Nat.log 2 (n - 1)
  let E := (Finset.range (L + 1)).filter fun e => 0 < e ∧ 2 ^ e < n ∧
    ∀ p : Fin (n + 1), (p : ℕ).Prime →
        ((p : ℕ) ≤ L ∨ (p : ℕ) ^ 2 ∣ 2 ^ ((p : ℕ) - 1) - 1) →
        ¬ (p : ℕ) ^ 2 ∣ n - 2 ^ e
  let P := (Finset.range (n + 1)).filter fun p =>
    p.Prime ∧ L < p ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1 ∧ ∃ e ∈ E, p ^ 2 ∣ n - 2 ^ e
  have hcard : P.card < E.card := criterion n hn (le_of_not_gt hcut)
  have hL : 2 ≤ L := Nat.le_log_of_pow_le (by decide : 1 < 2) (by
    norm_num at hcut ⊢
    omega)
  by_contra! fail
  have blocker (e : ℕ) (he : e ∈ E) : ∃ p ∈ P, p ^ 2 ∣ n - 2 ^ e := by
    obtain ⟨_, _, hfits, hclear⟩ := Finset.mem_filter.mp he
    have hnot : ¬ Squarefree (n - 2 ^ e) := by
      intro hs
      exact fail (n - 2 ^ e) e hs (by omega)
    rw [Nat.squarefree_iff_prime_squarefree] at hnot
    push Not at hnot
    obtain ⟨p, hp, hd⟩ := hnot
    have hd' : p ^ 2 ∣ n - 2 ^ e := by simpa only [pow_two] using hd
    have hpbound : p ≤ n :=
      (Nat.le_of_dvd (Nat.sub_pos_of_lt hfits) ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hd')).trans
        (Nat.sub_le _ _)
    have hs := not_or.mp (fun hexc => hclear ⟨p, Nat.lt_succ_of_le hpbound⟩ hp hexc hd')
    exact ⟨p, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpbound), hp, lt_of_not_ge hs.1, hs.2, e, he, hd'⟩, hd'⟩
  choose! f hf hfd using blocker
  have distinct (i : ℕ) (hi : i ∈ E) (j : ℕ) (hj : j ∈ E) (hij : i < j)
      (same : f i = f j) : False := by
    obtain ⟨_, hp, hpL, hnW, _⟩ := Finset.mem_filter.mp (hf i hi)
    obtain ⟨_, _, hifits, _⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjrange, _, hjfits, _⟩ := Finset.mem_filter.mp hj
    have hjL : j ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjrange)
    have hdj := hfd j hj
    rw [← same] at hdj
    exact hnW (repeated_blocker hp (by omega) hij (by omega) hifits.le hjfits.le (hfd i hi) hdj)
  have hle : E.card ≤ P.card := by
    apply Finset.card_le_card_of_injOn f hf
    intro i hi j hj same
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (distinct i hi j hj hij same).elim
    · rfl
    · exact (distinct j hj i hi hji same.symm).elim
  exact (not_le_of_gt hcard) hle

end OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R3
