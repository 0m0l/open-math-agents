import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2_H3_R1

/-!
# A bounded repeated prime in the fixed-count branch of Erdős 1052

Write a for the exponent of two in n. For a ≥ 48, H1 asserts the
existence of a repeated odd prime below 2^76. For a fixed count bound
K, H2 asks for an upper bound on the odd cofactor with such a prime
dividing 2^a+1 and its binary order class fixed. H3 treats the case
where every repeated divisor of 2^a+1 is at least 2^76. In that case
the parent hypotheses force a second repeated prime of even multiplicity.

The finite maxima are taken after fixing K. The order calculation follows
TwoRepeated.order_bound in the merged R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R2
branch. Related work on this target in PR #82963 divides the exponent
by its 2-adic valuation. PR #87370 bounds the repeated-prime count in
the narrower 19-core family.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2_H3_R1_H2_R2

/-- A large binary exponent forces a repeated odd prime of bounded size. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    48 ≤ padicValNat 2 n →
    ∃ z ∈ S, z < 2^76

/-- Bound the odd cofactor with a small binary divisor and its order class fixed. -/
def H2 : Prop :=
  ∀ K z : ℕ, z < 2^76 → ∀ t : ℕ, t < 75 → ∃ C : ℕ,
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    3 ≤ ordCompl[2] (padicValNat 2 n) → Odd (ordCompl[2] (padicValNat 2 n)) →
    n.factorization 3 = 1 →
    2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1 ∣ 2 ^ padicValNat 2 n + 1 →
    2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1 ∣ n / 2 ^ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧
      z ∣ 2 ^ padicValNat 2 n + 1 ∧ Even (n.factorization z) ∧
      (1 + z ^ n.factorization z).factorization 2 = 1) →
    48 ≤ padicValNat 2 n → S.card ≤ K → z ∈ S →
    z ∣ 2^(padicValNat 2 n)+1 → (padicValNat 2 n).factorization 2 = t →
    padicValNat 2 n / 2^t ≤ C

/-- Bound the binary exponent when every repeated divisor of the binary block is large. -/
def H3 : Prop :=
  ∀ K p : ℕ, p < 2^76 → ∃ C : ℕ,
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    3 ≤ ordCompl[2] (padicValNat 2 n) → Odd (ordCompl[2] (padicValNat 2 n)) →
    n.factorization 3 = 1 →
    2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1 ∣ 2 ^ padicValNat 2 n + 1 →
    2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1 ∣ n / 2 ^ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧
      z ∣ 2 ^ padicValNat 2 n + 1 ∧ Even (n.factorization z) ∧
      (1 + z ^ n.factorization z).factorization 2 = 1) →
    48 ≤ padicValNat 2 n → S.card ≤ K → p ∈ S →
    (∀ z ∈ S, z ∣ 2^(padicValNat 2 n)+1 → 2^76 ≤ z) →
    (∃ q ∈ S, p ≠ q ∧ 2^76 ≤ q ∧ q % 3 = 2 ∧ Even (n.factorization q) ∧
      q ∣ 2^(padicValNat 2 n)+1) →
    padicValNat 2 n ≤ C

theorem seed_order_bound {z a t : ℕ} (hp : z.Prime) (large : 2 < z)
    (val : 2^t ∣ a) (seed : z ∣ 2^a+1) : 2^(t+1) ≤ z := by
  letI : Fact z.Prime := ⟨hp⟩
  letI : NeZero z := ⟨hp.ne_zero⟩
  obtain ⟨k,rfl⟩ := val
  have distinct : (-1 : ZMod z) ≠ 1 := by
    intro e
    have eq : (2 : ZMod z) = 0 := by linear_combination -e
    have d := (ZMod.natCast_eq_zero_iff 2 z).mp (by exact_mod_cast eq)
    exact (not_le_of_gt large) (Nat.le_of_dvd (by decide) d)
  have neg : ((2 : ZMod z)^k)^(2^t) = -1 := by
    have b := (ZMod.natCast_eq_zero_iff _ z).mpr seed
    push_cast at b
    rw [← pow_mul,mul_comm]
    exact eq_neg_of_add_eq_zero_left b
  have ord : orderOf ((2 : ZMod z)^k) = 2^(t+1) :=
    orderOf_eq_prime_pow (p:=2) (n:=t) (by rw [neg]; exact distinct)
      (by rw [pow_succ (2:ℕ),pow_mul,neg]; norm_num)
  have bound := orderOf_le_card_univ (x := (2 : ZMod z)^k)
  simpa only [ord,ZMod.card] using bound

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2_H3_R1.H2 := by
  classical
  intro small near far K
  choose f hf using (fun p : Fin (2^76) => fun t : Fin 75 => near K p.val p.isLt t.val t.isLt)
  choose g hg using (fun p : Fin (2^76) => far K p.val p.isLt)
  let C := (Finset.univ : Finset (Fin (2^76))).sup
    (fun p => (Finset.univ : Finset (Fin 75)).sup (f p))
  let D := (Finset.univ : Finset (Fin (2^76))).sup g
  refine ⟨max 47 (max (2^75*C) D),?_⟩
  intro n hn nonSq S spec large adm amin four umin uodd three fermat odddiv sum seeddata card
  by_cases hi : 48 ≤ padicValNat 2 n
  · obtain ⟨p,hp,plim⟩ := small n hn S spec large adm hi
    by_cases has : ∃ z ∈ S, z < 2^76 ∧ z ∣ 2^(padicValNat 2 n)+1
    · obtain ⟨z,hz,lim,seed⟩ := has
      let a := padicValNat 2 n
      let t := a.factorization 2
      have div : 2^t ∣ a := Nat.ordProj_dvd a 2
      have order := seed_order_bound ((spec z).mp hz).1
        (by have := (large z hz).1; omega) div seed
      have tlim : t < 75 := by
        by_contra! big
        have le : 2^76 ≤ 2^(t+1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      let i : Fin (2^76) := ⟨z,lim⟩
      let j : Fin 75 := ⟨t,tlim⟩
      have oddPart := hf i j n hn nonSq S spec large adm amin four umin uodd three fermat odddiv sum seeddata hi card hz seed rfl
      have f1 := Finset.le_sup (f:=f i) (Finset.mem_univ j)
      have f2 := Finset.le_sup (f:=fun x => (Finset.univ : Finset (Fin 75)).sup (f x)) (Finset.mem_univ i)
      have oddBound : a / 2^t ≤ C := le_trans oddPart (le_trans f1 f2)
      have powBound : 2^t ≤ (2:ℕ)^75 := Nat.pow_le_pow_right (by decide) tlim.le
      have bound : a ≤ 2^75*C := by
        calc a = 2^t*(a/2^t) := (Nat.mul_div_cancel' div).symm
             _ ≤ _ := Nat.mul_le_mul powBound oddBound
      exact le_trans bound (le_trans (Nat.le_max_left ..) (Nat.le_max_right ..))
    · have big (z) (hz : z ∈ S) (d : z ∣ 2^(padicValNat 2 n)+1) : 2^76 ≤ z := by
        by_contra! smaller
        exact has ⟨z,hz,smaller,d⟩
      obtain ⟨q,hq,_,_,class24,d,even,_⟩ := id seeddata
      have mod3 : q%3=2 := by omega
      have qlim := big q hq d
      let i : Fin (2^76) := ⟨p,plim⟩
      have bound := hg i n hn nonSq S spec large adm amin four umin uodd three fermat odddiv sum seeddata hi card hp big
        ⟨q,hq,by omega,qlim,mod3,even,d⟩
      have cum : g i ≤ D := Finset.le_sup (f:=g) (Finset.mem_univ i)
      exact le_trans bound (le_trans cum (le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)))
  · exact le_trans (by omega : padicValNat 2 n ≤ 47) (Nat.le_max_left ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2_H3_R1_H2_R2
