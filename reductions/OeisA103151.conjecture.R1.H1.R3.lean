import OMAReductions.R_OeisA103151_conjecture_R1
import Mathlib

/-! Separate the expected reduced-residue contribution from the signed error
in counting prime inputs in arithmetic progressions. Each modulus is squarefree
and coprime to 2N. The Euler factor omits primes dividing N, since these cannot
divide N-2p when p is larger than the sieve threshold. The residual inequality
is necessary and sufficient whenever there is no small-prime representation.

Two unconditional facts describe this residue class. Representation counts
are unbounded, and a fixed menu of endpoint primes and central displacements
misses all witnesses on arbitrarily large represented targets. -/

namespace OMA.R_OeisA103151_conjecture_R1_H1_R3

open scoped BigOperators
open OeisA103151

/-- The exact signed discrepancy of a finite sieve, with the reduced
residue-class average separated into its Euler product. -/
def H1 : Prop :=
  ∀ (P S : Finset ℕ) (N : ℕ), (∀ l ∈ S, l.Prime ∧ 2 < l) →
    let V := ∏ l ∈ S, (1 - 1 / ((l : ℚ) - 1))
    let E := ∑ T ∈ S.powerset,
      let d := ∏ l ∈ T, l
      (-1 : ℚ)^T.card *
        (((P.filter (fun p => 2*p ≡ N [MOD d])).card : ℚ) - (P.card : ℚ)/d.totient)
    (((P.filter (fun p => ∀ l ∈ S, ¬ (2*p ≡ N [MOD l]))).card : ℚ)) = P.card * V + E

/-- After testing pairs with a prime at most the square-root cutoff,
bound the total signed progression discrepancy from below. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n % 3 = 1 →
    let N := 2*n+1
    let z := N.sqrt
    let P := (Finset.range (n+1)).filter (fun p => p.Prime ∧ p ≠ 2 ∧ z < p ∧ 2*p+z < N)
    let S := (Finset.range (z+1)).filter (fun l => l.Prime ∧ 2 < l ∧ ¬ l ∣ N)
    (¬ ∃ p q : ℕ, p.Prime ∧ Odd p ∧ q.Prime ∧ Odd q ∧ 2*p+q = N ∧ min p q ≤ z) →
    -((P.card : ℚ) * ∏ l ∈ S, (1 - 1 / ((l : ℚ) - 1))) <
      ∑ T ∈ S.powerset,
        let d := ∏ l ∈ T, l
        (-1 : ℚ)^T.card *
          (((P.filter (fun p => 2*p ≡ N [MOD d])).card : ℚ) - (P.card : ℚ)/d.totient)

/- The square-root cutoff and residue sieve for Lévy representations. -/

namespace Sieve

/-- Above the square-root cutoff, the indicated residue exclusions detect primality. -/
theorem prime_iff_avoids (n : ℕ) (hn : 4 ≤ n) :
    let N := 2 * n + 1
    let z := Nat.sqrt N
    let P := (Finset.range (n + 1)).filter
      (fun p => p.Prime ∧ p ≠ 2 ∧ z < p ∧ 2 * p + z < N)
    let S := (Finset.range (z + 1)).filter
      (fun l => l.Prime ∧ 2 < l ∧ ¬ l ∣ N)
    ∀ p ∈ P, (N - 2 * p).Prime ↔ ∀ l ∈ S, ¬ (2 * p ≡ N [MOD l]) := by
  intro N z P S p hp
  obtain ⟨_, hpPrime, _, hpLarge, hbound⟩ := Finset.mem_filter.mp hp
  let q := N - 2 * p
  have hz : 1 ≤ z := Nat.le_sqrt.mpr (by dsimp [N]; omega)
  have hq : z < q := by dsimp [q]; omega
  have hsum : 2 * p + q = N := by dsimp [q]; omega
  have hle : 2 * p ≤ N := by omega
  change q.Prime ↔ _
  constructor
  · intro hprime l hl hmod
    obtain ⟨hlRange, hlPrime, _, _⟩ := Finset.mem_filter.mp hl
    have hlLt : l < q := by
      have := Finset.mem_range.mp hlRange
      omega
    have hdiv : l ∣ q := (Nat.modEq_iff_dvd' hle).mp hmod
    have heq := (Nat.prime_dvd_prime_iff_eq hlPrime hprime).mp hdiv
    omega
  · intro hav
    by_contra hnPrime
    let l := q.minFac
    have hlPrime : l.Prime := Nat.minFac_prime (by omega)
    have hlDvd : l ∣ q := Nat.minFac_dvd q
    have hqLe : q ≤ N := Nat.sub_le ..
    have hlSq : l ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hnPrime
    have hlLe : l ≤ z := Nat.le_sqrt.mpr (by simpa only [pow_two] using hlSq.trans hqLe)
    have hlNeTwo : l ≠ 2 := by
      intro heq
      have htwo : 2 ∣ q := heq ▸ hlDvd
      dsimp [N] at hsum
      omega
    have hlNotDvd : ¬ l ∣ N := by
      intro hd
      rw [← hsum] at hd
      have hlMul : l ∣ 2 * p := (Nat.dvd_add_iff_left hlDvd).mpr hd
      rcases hlPrime.dvd_mul.mp hlMul with htwo | hpDvd
      · exact hlNeTwo ((Nat.prime_dvd_prime_iff_eq hlPrime Nat.prime_two).mp htwo)
      · have heq := (Nat.prime_dvd_prime_iff_eq hlPrime hpPrime).mp hpDvd
        omega
    have hlMem : l ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hlPrime, by have := hlPrime.two_le; omega, hlNotDvd⟩
    exact hav l hlMem ((Nat.modEq_iff_dvd' hle).mpr hlDvd)

open scoped Classical in
/-- A positive representation count gives a small-prime representation or a sieve survivor. -/
theorem count_pos_iff (n : ℕ) (hn : 4 ≤ n) :
    let N := 2 * n + 1
    let z := Nat.sqrt N
    let P := (Finset.range (n + 1)).filter
      (fun p => p.Prime ∧ p ≠ 2 ∧ z < p ∧ 2 * p + z < N)
    let S := (Finset.range (z + 1)).filter
      (fun l => l.Prime ∧ 2 < l ∧ ¬ l ∣ N)
    let survivors := P.filter (fun p => ∀ l ∈ S, ¬ (2 * p ≡ N [MOD l]))
    1 ≤ OeisA103151.a n ↔
      (∃ p q : ℕ, p.Prime ∧ Odd p ∧ q.Prime ∧ Odd q ∧ 2 * p + q = N ∧
        min p q ≤ z) ∨ survivors.Nonempty := by
  intro N z P S survivors
  have hsmall {p q : ℕ} (hp : p.Prime) (hpOdd : Odd p) (hq : q.Prime)
      (hsum : 2 * p + q = N) : 1 ≤ OeisA103151.a n := by
    have hqPos := hq.pos
    have hsub : N - 2 * p = q := by omega
    have hpNe : p ≠ 2 := by
      rintro rfl
      norm_num at hpOdd
    dsimp [N] at hsum hsub
    rw [OeisA103151.a, Finset.one_le_card]
    exact ⟨p, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hp, hpNe, by omega, hsub.symm ▸ hq⟩⟩
  have hSieve (p : ℕ) (hp : p ∈ P) :
      (N - 2 * p).Prime ↔ ∀ l ∈ S, ¬ (2 * p ≡ N [MOD l]) :=
    prime_iff_avoids n hn p hp
  constructor
  · intro h
    rw [OeisA103151.a, Finset.one_le_card] at h
    obtain ⟨p, hp⟩ := h
    obtain ⟨hpRange, hpPrime, hpNeTwo, hpBound, hqPrime⟩ := Finset.mem_filter.mp hp
    let q := N - 2 * p
    have hsum : 2 * p + q = N := by dsimp [q, N]; omega
    have hqOdd : Odd q := by
      apply hqPrime.odd_of_ne_two
      dsimp [N] at hsum
      omega
    by_cases hzMin : min p q ≤ z
    · exact Or.inl ⟨p, q, hpPrime, hpPrime.odd_of_ne_two hpNeTwo, hqPrime,
        hqOdd, hsum, hzMin⟩
    · have hzBoth := lt_min_iff.mp (lt_of_not_ge hzMin)
      have hpMem : p ∈ P := Finset.mem_filter.mpr
        ⟨hpRange, hpPrime, hpNeTwo, hzBoth.1, by omega⟩
      exact Or.inr ⟨p, Finset.mem_filter.mpr ⟨hpMem, (hSieve p hpMem).mp hqPrime⟩⟩
  · rintro (⟨p, q, hp, hpOdd, hq, _, hsum, _⟩ | ⟨p, hp⟩)
    · exact hsmall hp hpOdd hq hsum
    · obtain ⟨hpMem, hav⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, hpPrime, hpNeTwo, _, hpBound⟩ := Finset.mem_filter.mp hpMem
      exact hsmall hpPrime (hpPrime.odd_of_ne_two hpNeTwo) ((hSieve p hpMem).mpr hav) (by omega)

end Sieve

/- The exact partition of Lévy representations at the square-root cutoff. -/

theorem levy_count_decomposition (n : ℕ) (hn : 4 ≤ n) :
    let N := 2 * n + 1
    let z := N.sqrt
    let R := Finset.range (n + 1)
    let P := R.filter (fun p => p.Prime ∧ p ≠ 2 ∧ z < p ∧ 2 * p + z < N)
    let S := (Finset.range (z + 1)).filter (fun l => l.Prime ∧ 2 < l ∧ ¬ l ∣ N)
    let small := R.filter (fun p =>
      p.Prime ∧ p ≠ 2 ∧ 2 * p < N ∧ (N - 2 * p).Prime ∧ min p (N - 2 * p) ≤ z)
    let surv := P.filter (fun p => ∀ l ∈ S, ¬ (2 * p ≡ N [MOD l]))
    OeisA103151.a n = small.card + surv.card := by
  classical
  let N := 2 * n + 1
  let z := N.sqrt
  let R := Finset.range (n + 1)
  let P := R.filter (fun p => p.Prime ∧ p ≠ 2 ∧ z < p ∧ 2 * p + z < N)
  let S := (Finset.range (z + 1)).filter (fun l => l.Prime ∧ 2 < l ∧ ¬ l ∣ N)
  let small := R.filter (fun p =>
    p.Prime ∧ p ≠ 2 ∧ 2 * p < N ∧ (N - 2 * p).Prime ∧ min p (N - 2 * p) ≤ z)
  let surv := P.filter (fun p => ∀ l ∈ S, ¬ (2 * p ≡ N [MOD l]))
  let all := R.filter (fun p => p.Prime ∧ p ≠ 2 ∧ 2 * p < N ∧ (N - 2 * p).Prime)
  have htest (p : ℕ) (hp : p ∈ P) :
      (N - 2 * p).Prime ↔ ∀ l ∈ S, ¬ (2 * p ≡ N [MOD l]) :=
    Sieve.prime_iff_avoids n hn p hp
  change all.card = small.card + surv.card
  have hpart : all = small ∪ surv := by
    ext p
    simp only [all, small, surv, P, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hr, hprime, htwo, hlt, hq⟩
      by_cases hmin : min p (N - 2 * p) ≤ z
      · exact Or.inl ⟨hr, hprime, htwo, hlt, hq, hmin⟩
      · have hlarge := lt_min_iff.mp (lt_of_not_ge hmin)
        have hP : p ∈ P := Finset.mem_filter.mpr ⟨hr, hprime, htwo, hlarge.1, by omega⟩
        exact Or.inr ⟨Finset.mem_filter.mp hP, (htest p hP).mp hq⟩
    · rintro (⟨hr, hprime, htwo, hlt, hq, _⟩ | ⟨⟨hr, hprime, htwo, hp, hsum⟩, hres⟩)
      · exact ⟨hr, hprime, htwo, hlt, hq⟩
      · have hP : p ∈ P := Finset.mem_filter.mpr ⟨hr, hprime, htwo, hp, hsum⟩
        exact ⟨hr, hprime, htwo, by omega, (htest p hP).mpr hres⟩
  have hdisj : Disjoint small surv := by
    apply Finset.disjoint_left.mpr
    intro p hs₁ hs₂
    have hmin := (Finset.mem_filter.mp hs₁).2.2.2.2.2
    obtain ⟨_, _, _, hp, hsum⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hs₂).1
    exact (not_lt_of_ge hmin) (lt_min_iff.mpr ⟨hp, by omega⟩)
  rw [hpart, Finset.card_union_of_disjoint hdisj]

/-- Multiplication by two permutes the reduced residue classes of an odd modulus. -/
theorem levy_two_mul_residue (N d : ℕ) (hd : 0 < d) (h2 : d.Coprime 2)
    (hN : N.Coprime d) :
    ∃! h : ℕ, h < d ∧ h.Coprime d ∧
      ∀ p : ℕ, (2 * p ≡ N [MOD d]) ↔ p ≡ h [MOD d] := by
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  let two := ZMod.unitOfCoprime 2 h2.symm
  let target := ZMod.unitOfCoprime N hN
  let x : (ZMod d)ˣ := two⁻¹ * target
  let h := (x : ZMod d).val
  have hh : (h : ZMod d) = (x : ZMod d) := ZMod.natCast_zmod_val _
  have hlt : h < d := ZMod.val_lt _
  have hcop : h.Coprime d := by
    apply (ZMod.isUnit_iff_coprime h d).1
    rw [hh]
    exact x.isUnit
  have htarget : 2 * h ≡ N [MOD d] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).1
    rw [Nat.cast_mul, hh]
    change (two : ZMod d) * (x : ZMod d) = (target : ZMod d)
    rw [← Units.val_mul]
    congr 1
    simp [x]
  have hiff (p : ℕ) : (2 * p ≡ N [MOD d]) ↔ p ≡ h [MOD d] := by
    constructor
    · intro hp
      exact (hp.trans htarget.symm).cancel_left_of_coprime h2
    · intro hp
      exact (hp.mul_left 2).trans htarget
  refine ⟨h, ⟨hlt, hcop, hiff⟩, ?_⟩
  intro y hy
  exact ((hy.2.2 h).1 htarget).symm.eq_of_lt_of_lt hy.1 hlt

/-- A finite product of odd primes not dividing the target admits the standard residue. -/
theorem levy_two_mul_residue_prime_product (N : ℕ) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ 2 < p ∧ ¬p ∣ N) :
    let d := ∏ p ∈ T, p
    ∃! h : ℕ, h < d ∧ h.Coprime d ∧
      ∀ p : ℕ, (2 * p ≡ N [MOD d]) ↔ p ≡ h [MOD d] := by
  dsimp only
  apply levy_two_mul_residue
  · exact Finset.prod_pos fun p hp => (hT p hp).1.pos
  · apply Nat.coprime_prod_left_iff.2
    intro p hp
    exact (Nat.coprime_primes (hT p hp).1 Nat.prime_two).2 (Nat.ne_of_gt (hT p hp).2.1)
  · apply Nat.coprime_prod_right_iff.2
    intro p hp
    exact ((hT p hp).1.coprime_iff_not_dvd.2 (hT p hp).2.2).symm

private theorem sieve_nonempty_iff (h : H1) (P S : Finset ℕ) (N : ℕ)
    (hS : ∀ l ∈ S, Nat.Prime l ∧ 2 < l) :
    let V := ∏ l ∈ S, (1 - 1 / ((l : ℚ) - 1))
    let E := ∑ T ∈ S.powerset,
      let d := ∏ l ∈ T, l
      (-1 : ℚ)^T.card *
        (((P.filter (fun p => 2*p ≡ N [MOD d])).card : ℚ) - (P.card : ℚ)/d.totient)
    (P.filter (fun p => ∀ l ∈ S, ¬ (2*p ≡ N [MOD l]))).Nonempty ↔
      -((P.card : ℚ) * V) < E := by
  intro V E
  let R := P.filter (fun p => ∀ l ∈ S, ¬ (2*p ≡ N [MOD l]))
  have he : (R.card : ℚ) = (P.card : ℚ) * V + E := h P S N hS
  change R.Nonempty ↔ _
  rw [← Finset.card_pos]
  constructor
  · intro hp
    have hq : 0 < (R.card : ℚ) := by exact_mod_cast hp
    linarith
  · intro hp
    have hq : 0 < (R.card : ℚ) := by linarith
    exact_mod_cast hq

theorem main : H1 → H2 → OMA.R_OeisA103151_conjecture_R1.H1 := by
  intro h hest n hn hclass
  apply (Sieve.count_pos_iff n hn).2
  by_cases hs : ∃ p q : ℕ, p.Prime ∧ Odd p ∧ q.Prime ∧ Odd q ∧
      2*p+q = 2*n+1 ∧ min p q ≤ (2*n+1).sqrt
  · exact Or.inl hs
  · apply Or.inr
    apply (sieve_nonempty_iff h _ _ _ ?_).2 (hest n hn hclass hs)
    intro l hl
    exact ⟨(Finset.mem_filter.mp hl).2.1, (Finset.mem_filter.mp hl).2.2.1⟩

/-- Once the exact sieve identity is available, the signed inequality is also
necessary. No bound on the absolute value of the discrepancy is assumed. -/
theorem discrepancy_of_positive_counts (h : H1) (hpos : OMA.R_OeisA103151_conjecture_R1.H1) :
    H2 := by
  intro n hn hclass
  dsimp only
  intro hs
  have hsurv := ((Sieve.count_pos_iff n hn).1 (hpos n hn hclass)).resolve_left hs
  apply (sieve_nonempty_iff h _ _ _ ?_).1 hsurv
  intro l hl
  exact ⟨(Finset.mem_filter.mp hl).2.1, (Finset.mem_filter.mp hl).2.2.1⟩

namespace CompositeWindow

theorem not_prime {c D k p : ℕ} (hc : D + 1 < c) (hk : 0 < k)
    (hupper : p ≤ c + (c + D + 1).factorial * k + D)
    (hlower : c + (c + D + 1).factorial * k ≤ p + D) :
    ¬ p.Prime := by
  let F := (c + D + 1).factorial
  let s := p - F * k
  have hs₀ : F * k ≤ p := by
    change c + F * k ≤ p + D at hlower
    omega
  have hp : F * k + s = p := Nat.add_sub_of_le hs₀
  have hs₂ : 2 ≤ s := by
    change c + F * k ≤ p + D at hlower
    omega
  have hsupper : s ≤ c + D := by
    change p ≤ c + F * k + D at hupper
    omega
  have hF : s ∣ F := Nat.dvd_factorial (by omega) (by omega)
  have hdiv : s ∣ p := hp ▸ dvd_add (dvd_mul_of_dvd_left hF k) (dvd_refl s)
  have hpos : 0 < F * k := Nat.mul_pos (Nat.factorial_pos _) hk
  intro hprime
  rcases (Nat.dvd_prime hprime).mp hdiv with h | h
  · omega
  · omega

theorem mod_two (c F k : ℕ) (hF : Even F) :
    (c + F * k) % 2 = c % 2 := by
  have hmod : F % 2 = 0 := Nat.even_iff.mp hF
  rw [Nat.add_mod, Nat.mul_mod, hmod]
  simp

end CompositeWindow

namespace LevyEndpoints

/-- If the center absorbs the small odd primes, a prime representation cannot
have a small odd endpoint. -/
theorem endpoints_gt {E m p q : ℕ} (hmE : E < m)
    (hsmall : ∀ r : ℕ, r.Prime → Odd r → r ≤ E → r ∣ m)
    (hp : p.Prime) (hq : q.Prime) (hpo : Odd p) (hqo : Odd q)
    (heq : 2 * p + q = 3 * m) : E < p ∧ E < q := by
  constructor
  · by_contra! h
    have hd : p ∣ 2 * p + q := heq ▸ dvd_mul_of_dvd_right (hsmall p hp hpo h) 3
    have hpq : p ∣ q := (Nat.dvd_add_iff_right (dvd_mul_left p 2)).mpr hd
    have hsame : p = q := (Nat.dvd_prime hq).mp hpq |>.resolve_left hp.ne_one
    omega
  · by_contra! h
    have hd : q ∣ 2 * p + q := heq ▸ dvd_mul_of_dvd_right (hsmall q hq hqo h) 3
    have hd' : q ∣ 2 * p := (Nat.dvd_add_iff_left (dvd_refl q)).mpr hd
    have hn : ¬ q ∣ 2 := by
      obtain ⟨j, hj⟩ := hqo
      have := hq.two_le
      exact fun hd2 => by have := Nat.le_of_dvd (by decide : 0 < 2) hd2; omega
    have hqp : q ∣ p := (hq.dvd_mul.mp hd').resolve_left hn
    have hsame : q = p := (Nat.dvd_prime hp).mp hqp |>.resolve_left hq.ne_one
    omega

/-- A large odd multiple of every odd prime up to the cutoff. -/
theorem exists_center (D E : ℕ) :
    ∃ c : ℕ, D + 1 < c ∧ E < c ∧ Odd c ∧
      (∀ r : ℕ, r.Prime → Odd r → r ≤ E → r ∣ c) := by
  let P := ∏ j ∈ Finset.range (E + 1), (2 * j + 1)
  have hPodd : Odd P := by
    dsimp [P]
    have hprod (s : Finset ℕ) : Odd (∏ j ∈ s, (2 * j + 1)) := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        exact (show Odd (2 * a + 1) from ⟨a, by omega⟩).mul ih
    exact hprod _
  have hPpos : 0 < P := by obtain ⟨j, hj⟩ := hPodd; omega
  let L := 2 * (D + E + 2) + 1
  refine ⟨L * P, ?_, ?_, (show Odd L from ⟨D + E + 2, by omega⟩).mul hPodd, ?_⟩
  · have hL : L ≤ L * P := by nlinarith
    dsimp [L] at hL ⊢
    omega
  · have hL : L ≤ L * P := by nlinarith
    dsimp [L] at hL ⊢
    omega
  · intro r _ hr hrE
    obtain ⟨j, hj⟩ := hr
    have hjE : j ∈ Finset.range (E + 1) := Finset.mem_range.mpr (by omega)
    have hd : 2 * j + 1 ∣ P := Finset.dvd_prod_of_mem (fun i => 2 * i + 1) hjE
    rw [hj]
    exact dvd_mul_of_dvd_right hd L

/-- Factorial spacing preserves the small-prime divisibility and oddness. -/
theorem center_progression {D E c : ℕ} (hcD : D + 1 < c) (hcE : E < c)
    (hco : Odd c) (hsmall : ∀ r : ℕ, r.Prime → Odd r → r ≤ E → r ∣ c)
    (k : ℕ) :
    let m := c + (c + D + 1).factorial * k
    E < m ∧ Odd m ∧ (∀ r : ℕ, r.Prime → Odd r → r ≤ E → r ∣ m) := by
  dsimp
  refine ⟨by omega, ?_, ?_⟩
  · have htwo : 2 ∣ (c + D + 1).factorial := Nat.dvd_factorial (by decide) (by omega)
    obtain ⟨t, ht⟩ := htwo
    obtain ⟨j, hj⟩ := hco
    refine ⟨j + t * k, ?_⟩
    rw [ht, hj]
    ring
  · intro r hr hro hrE
    exact dvd_add (hsmall r hr hro hrE)
      (dvd_mul_of_dvd_left (Nat.dvd_factorial hr.pos (by omega)) k)

end LevyEndpoints

/-- An odd target is a sum of twice one reduced residue and another reduced residue. -/
theorem levy_local_residues (A W : ℕ) (hA : Odd A) (hW : 0 < W) :
    ∃ u v : ℕ, u.Coprime W ∧ v.Coprime W ∧ (2 * u + v) ≡ A [MOD W] := by
  classical
  let r (p : ℕ) : ℕ := if (A : ZMod p) = 2 then 2 else 1
  obtain ⟨u, hu⟩ := Nat.chineseRemainderOfFinset r id W.primeFactors
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
    (fun p hp q hq hpq =>
      (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).2 hpq)
  let : NeZero W := ⟨Nat.ne_of_gt hW⟩
  let v := ((A : ZMod W) - 2 * (u : ZMod W)).val
  have hv : (v : ZMod W) = (A : ZMod W) - 2 * (u : ZMod W) := by
    exact ZMod.natCast_zmod_val _
  have heq : (2 * u + v) ≡ A [MOD W] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).1
    push_cast
    rw [hv]
    ring
  have local_nonzero (p : ℕ) (hp : p.Prime) (hpW : p ∣ W) :
      (u : ZMod p) ≠ 0 ∧ (v : ZMod p) ≠ 0 := by
    let : Fact p.Prime := ⟨hp⟩
    have hur := (ZMod.natCast_eq_natCast_iff u (r p) p).2
      (hu p (hp.mem_primeFactors hpW (Nat.ne_of_gt hW)))
    have hvr : (v : ZMod p) = (A : ZMod p) - 2 * (u : ZMod p) := by
      simpa only [map_sub, map_mul, map_natCast, map_ofNat] using congrArg (ZMod.castHom hpW (ZMod p)) hv
    by_cases hAp : (A : ZMod p) = 2
    · have hp2 : p ≠ 2 := by
        rintro rfl
        have hz : (A : ZMod 2) = 0 := hAp.trans (by
          simpa only [Nat.cast_two] using (ZMod.natCast_eq_zero_iff 2 2).2 (dvd_refl 2))
        obtain ⟨j, hj⟩ := ZMod.natCast_eq_zero_iff_even.mp hz
        obtain ⟨k, hk⟩ := hA
        omega
      have htwo : (2 : ZMod p) ≠ 0 := by
        intro hz
        have hd := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa only [Nat.cast_two] using hz)
        exact hp2 (le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le)
      have hu2 : (u : ZMod p) = 2 := by simpa [r, hAp] using hur
      have hv2 : (v : ZMod p) = -2 := by
        rw [hvr, hu2, hAp]
        ring
      rw [hu2, hv2]
      exact ⟨htwo, neg_ne_zero.mpr htwo⟩
    · have hu1 : (u : ZMod p) = 1 := by simpa [r, hAp] using hur
      rw [hvr, hu1, mul_one]
      exact ⟨one_ne_zero, sub_ne_zero.mpr hAp⟩
  refine ⟨u, v, ?_, ?_, heq⟩
  · by_contra h
    obtain ⟨p, hp, hpu, hpW⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (local_nonzero p hp hpW).1 ((ZMod.natCast_eq_zero_iff _ _).2 hpu)
  · by_contra h
    obtain ⟨p, hp, hpv, hpW⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (local_nonzero p hp hpW).2 ((ZMod.natCast_eq_zero_iff _ _).2 hpv)

namespace PrimeProgressions

theorem exists_fixed_prime (F c u v K : ℕ) (hF : 0 < F)
    (hu : u.Coprime (3 * F)) (hv : v.Coprime (3 * F))
    (hres : 2 * u + v ≡ 3 * c [MOD 3 * F]) :
    ∃ p > K, p.Prime ∧ Odd p ∧ (p ≡ u [MOD 3 * F]) ∧
      ∀ L : ℕ, ∃ q > max K L, q.Prime ∧ Odd q ∧ (q ≡ v [MOD 3 * F]) ∧
        ∃ m k : ℕ, 0 < k ∧ m = c + F * k ∧ 2 * p + q = 3 * m := by
  have hW : 3 * F ≠ 0 := by omega
  obtain ⟨p, hp, hpPrime, hpRes⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max K 2) hW hu
  refine ⟨p, lt_of_le_of_lt (le_max_left _ _) hp, hpPrime,
    hpPrime.odd_of_ne_two (ne_of_gt (lt_of_le_of_lt (le_max_right _ _) hp)), hpRes, ?_⟩
  intro L
  obtain ⟨q, hq, hqPrime, hqRes⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max (max K L) (max 2 (3 * c))) hW hv
  have hqTwo : 2 < q := lt_of_le_of_lt
    ((le_max_left 2 (3 * c)).trans (le_max_right (max K L) _)) hq
  have hqC : 3 * c < q := lt_of_le_of_lt
    ((le_max_right 2 (3 * c)).trans (le_max_right (max K L) _)) hq
  refine ⟨q, lt_of_le_of_lt (le_max_left _ _) hq, hqPrime,
    hqPrime.odd_of_ne_two (ne_of_gt hqTwo), hqRes, ?_⟩
  have hsum := ((hpRes.mul_left 2).add hqRes).trans hres
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' (by omega : 3 * c ≤ 2 * p + q)).mp hsum.symm
  have hkpos : 0 < k := by
    by_contra hn
    have hz : k = 0 := by omega
    simp [hz] at hk
    omega
  refine ⟨c + F * k, k, hkpos, rfl, ?_⟩
  have hdiff : 2 * p + q = 3 * c + (3 * F) * k := by omega
  rw [hdiff, Nat.mul_add, Nat.mul_assoc]

end PrimeProgressions

namespace LevyObstruction

/-- For any endpoint cutoff and any forbidden radius about the center, there are
arbitrarily large odd centers in one progression with a common first prime.
Every odd-prime representation at these centers avoids the small primes at both
endpoints and the forbidden window at the first endpoint. -/
theorem exists_fixed_prime_family (E D : ℕ) :
    ∃ c F p : ℕ, 0 < F ∧ Odd c ∧ p.Prime ∧ Odd p ∧ E < p ∧
      ∀ L : ℕ, ∃ m q : ℕ,
        L < m ∧ (∃ k > 0, m = c + F * k) ∧
        q.Prime ∧ Odd q ∧ 2 * p + q = 3 * m ∧
        (∀ x y : ℕ, x.Prime → Odd x → y.Prime → Odd y → 2 * x + y = 3 * m →
          E < x ∧ E < y ∧ ¬ (x ≤ m + D ∧ m ≤ x + D)) := by
  obtain ⟨c, hcD, hcE, hco, hcsmall⟩ := LevyEndpoints.exists_center D E
  let F := (c + D + 1).factorial
  have hF : 0 < F := Nat.factorial_pos _
  have hA : Odd (3 * c) := (show Odd (3 : ℕ) from ⟨1, by decide⟩).mul hco
  obtain ⟨u, v, hu, hv, hres⟩ := levy_local_residues (3 * c) (3 * F) hA (by omega)
  obtain ⟨p, hpE, hp, hpo, _, hqexists⟩ :=
    PrimeProgressions.exists_fixed_prime F c u v E hF hu hv hres
  refine ⟨c, F, p, hF, hco, hp, hpo, hpE, ?_⟩
  intro L
  obtain ⟨q, hqbound, hq, hqo, _, m, k, hk, hm, hsum⟩ := hqexists (3 * L)
  have hqL : 3 * L < q := lt_of_le_of_lt (le_max_right _ _) hqbound
  refine ⟨m, q, by omega, ⟨k, hk, hm⟩, hq, hqo, hsum, ?_⟩
  intro x y hx hxo hy hyo hxy
  subst m
  obtain ⟨hmE, _, hmsmall⟩ := LevyEndpoints.center_progression hcD hcE hco hcsmall k
  obtain ⟨hxE, hyE⟩ := LevyEndpoints.endpoints_gt hmE hmsmall hx hy hxo hyo hxy
  exact ⟨hxE, hyE, fun ⟨hupper, hlower⟩ =>
    CompositeWindow.not_prime hcD hk hupper hlower hx⟩

/-- An odd Levy target of the form `3 * m` has the required OEIS index
congruence when written as `2 * n + 1`. -/
theorem exists_index {m p q : ℕ} (hm : 3 < m) (hqo : Odd q)
    (hrep : 2 * p + q = 3 * m) :
    ∃ n : ℕ, 4 ≤ n ∧ n % 3 = 1 ∧ 2 * n + 1 = 3 * m := by
  obtain ⟨j, hj⟩ := hqo
  exact ⟨p + j, by omega, by omega, by omega⟩

end LevyObstruction

/- Arbitrarily large indexed instances with prescribed exclusions on prime representations. -/

open _root_.OeisA103151

/-- Arbitrarily large indices admit a representation with a fixed first prime,
while all odd-prime representations avoid both small endpoints and the given
window around one third of the target at the first endpoint. -/
theorem exists_hard_instances (E D : ℕ) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ E < p ∧
      ∀ K : ℕ, ∃ n m q : ℕ,
        K < n ∧ n % 3 = 1 ∧ 4 ≤ n ∧ 2 * n + 1 = 3 * m ∧
        q.Prime ∧ 2 * p + q = 2 * n + 1 ∧ 1 ≤ a n ∧
        (∀ x y : ℕ, x.Prime → Odd x → y.Prime → Odd y →
          2 * x + y = 2 * n + 1 → E < x ∧ E < y ∧ ¬ (x ≤ m + D ∧ m ≤ x + D)) := by
  obtain ⟨_, _, p, _, _, hp, hpo, hpE, hfamily⟩ :=
    LevyObstruction.exists_fixed_prime_family E D
  refine ⟨p, hp, hpo, hpE, ?_⟩
  intro K
  obtain ⟨m, q, hmK, _, hq, hqo, hsum, havoid⟩ := hfamily (K + 3)
  obtain ⟨n, hn4, hn3, hn⟩ := LevyObstruction.exists_index (by omega) hqo hsum
  have hrep : 2 * p + q = 2 * n + 1 := hsum.trans hn.symm
  refine ⟨n, m, q, by omega, hn3, hn4, hn, hq, hrep, ?_, ?_⟩
  · have hsub : 2 * n + 1 - 2 * p = q := by omega
    have hp₂ : p ≠ 2 := by obtain ⟨j, hj⟩ := hpo; omega
    unfold a
    apply Finset.card_pos.mpr
    exact ⟨p, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hp, hp₂, by omega, hsub ▸ hq⟩⟩
  · intro x y hx hxo hy hyo hxy
    exact havoid x y hx hxo hy hyo (hxy.trans hn)

private theorem levy_eight_mul_le_pow (d : ℕ) : 8 * (d + 6) ≤ 2 ^ (d + 6) := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [show d + 1 + 6 = d + 6 + 1 by omega, pow_succ]
    omega

theorem levy_primeCounting_growth (K C : ℕ) :
    ∃ X : ℕ, K * (3 * X + 1) < ((X.primeCounting - C) / 2) ^ 2 := by
  let m := K + C + 6
  let A : ℕ := 2 ^ m
  let X : ℕ := A ^ 4
  refine ⟨X, ?_⟩
  have hA : 8 * m ≤ A := levy_eight_mul_le_pow (K + C)
  have hm : 6 ≤ m := by dsimp [m]; omega
  have hApos : 1 ≤ A := by omega
  have hXpos : 1 ≤ X := Nat.succ_le_of_lt (by dsimp [X]; positivity)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogX : Real.log (X : ℝ) = (4 * (m : ℝ)) * Real.log 2 := by
    simp only [X, A, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    ring
  have hlogXpos : 0 < Real.log (X : ℝ) := by
    rw [hlogX]
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    positivity
  have hlogSucc : Real.log ((X : ℝ) + 1) ≤ (4 * (m : ℝ) + 1) * Real.log 2 := by
    have hXone : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hXpos
    calc
      Real.log ((X : ℝ) + 1) ≤ Real.log (2 * (X : ℝ)) :=
        Real.log_le_log (by positivity) (by linarith)
      _ = (4 * (m : ℝ) + 1) * Real.log 2 := by
        rw [Real.log_mul (by norm_num) (by positivity), hlogX]
        ring
  have hprime := (div_le_iff₀ hlogXpos).mp (Chebyshev.pi_ge X)
  have hnat : X ≤ 4 * m * X.primeCounting + (4 * m + 1) := by
    have hr : (X : ℝ) * Real.log 2 ≤
        (4 * (m : ℝ) * (X.primeCounting : ℝ) + (4 * (m : ℝ) + 1)) * Real.log 2 := by
      rw [hlogX] at hprime
      nlinarith only [hprime, hlogSucc]
    exact_mod_cast (le_of_mul_le_mul_right hr hlog2)
  have hcube : A ^ 3 ≤ X.primeCounting := by
    have hXeq : X = A ^ 3 * A := by dsimp [X]; ring
    have hb := Nat.mul_le_mul_left (A ^ 3) hA
    have hcubePos : 2 ≤ A ^ 3 := by
      calc
        2 ≤ 2 ^ 3 := by decide
        _ ≤ A ^ 3 := Nat.pow_le_pow_left (by omega) 3
    by_contra! h
    have hc := Nat.mul_lt_mul_of_pos_left h (show 0 < 4 * m by omega)
    have he : 4 * m + 1 ≤ A ^ 3 * (4 * m) := by
      have ht := Nat.mul_le_mul_right (4 * m) hcubePos
      omega
    nlinarith only [hnat, hb, hc, he, hXeq]
  have hquot : m * A ^ 2 ≤ (X.primeCounting - C) / 2 := by
    have hpow : 1 ≤ A ^ 2 := Nat.succ_le_of_lt (by positivity)
    have hmC : C ≤ m := by dsimp [m]; omega
    have hb := Nat.mul_le_mul_left (A ^ 2) hA
    have hc : C ≤ m * A ^ 2 := hmC.trans (by simpa using Nat.mul_le_mul_left m hpow)
    have hd : 2 * (m * A ^ 2) + C ≤ X.primeCounting := by
      calc
        _ ≤ (A ^ 2) * (8 * m) := by nlinarith only [hc, Nat.zero_le (m * A ^ 2)]
        _ ≤ A ^ 3 := by simpa [pow_succ] using hb
        _ ≤ _ := hcube
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have hmK : 4 * K + 1 ≤ m ^ 2 := by
    have : K + 6 ≤ m := by dsimp [m]; omega
    nlinarith [Nat.mul_le_mul_left m this]
  calc
    K * (3 * X + 1) ≤ 4 * K * X := by
      have h := Nat.mul_le_mul_left K (show 3 * X + 1 ≤ 4 * X by omega)
      simpa only [Nat.mul_assoc, Nat.mul_left_comm K] using h
    _ < m ^ 2 * X := Nat.mul_lt_mul_of_pos_right (by omega) hXpos
    _ = (m * A ^ 2) ^ 2 := by dsimp [X]; ring
    _ ≤ _ := Nat.pow_le_pow_left hquot 2

/- The finite average of representations as twice one prime plus another. -/

open scoped BigOperators

/-- Some coefficient in the range of the pair sums is at least their average. -/
theorem levy_finite_average (P : Finset ℕ) (X r : ℕ) (hP : P.Nonempty)
    (h : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ≤ X ∧ p % 2 = 1 ∧ p % 3 = r) :
    ∃ n, n ≤ (3 * X) / 2 ∧ n % 3 = 1 ∧ 4 ≤ n ∧
      P.card ^ 2 ≤ (3 * X + 1) * OeisA103151.a n := by
  classical
  let S := P ×ˢ P
  let f (z : ℕ × ℕ) := (2 * z.1 + z.2 - 1) / 2
  let T := S.image f
  let F (n : ℕ) := S.filter (fun z => f z = n)
  have specs (z : ℕ × ℕ) (hz : z ∈ S) :
      2 * f z + 1 = 2 * z.1 + z.2 ∧ f z ≤ 3 * X / 2 ∧
        f z % 3 = 1 ∧ 4 ≤ f z := by
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hz
    obtain ⟨_, hp3, hpX, _, hpr⟩ := h z.1 hp
    obtain ⟨_, hq3, hqX, hq2, hqr⟩ := h z.2 hq
    dsimp [f]
    omega
  have hT : T.Nonempty := by
    obtain ⟨p, hp⟩ := hP
    exact ⟨f (p,p), Finset.mem_image_of_mem f (Finset.mem_product.mpr ⟨hp,hp⟩)⟩
  obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image T (fun n => (F n).card) hT
  obtain ⟨z, hz, hzEq⟩ := Finset.mem_image.mp hn
  obtain ⟨_, hnX, hn3, hn4⟩ := specs z hz
  rw [hzEq] at hnX hn3 hn4
  refine ⟨n, hnX, hn3, hn4, ?_⟩
  have hcardT : T.card ≤ 3 * X + 1 := by
    rw [← Finset.card_range (3 * X + 1)]
    apply Finset.card_le_card
    intro m hm
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hm
    have := (specs w hw).2.1
    exact Finset.mem_range.mpr (by omega)
  have hF : (F n).card ≤ OeisA103151.a n := by
    unfold OeisA103151.a
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro w hw
      have hw' : w ∈ F n := hw
      obtain ⟨hwS, hwEq⟩ := Finset.mem_filter.mp hw'
      obtain ⟨hp, hq⟩ := Finset.mem_product.mp hwS
      obtain ⟨hpPrime, hp3, _, _, _⟩ := h w.1 hp
      obtain ⟨hqPrime, hq3, _, _, _⟩ := h w.2 hq
      have heq := (specs w hwS).1
      rw [hwEq] at heq
      have hsub : 2 * n + 1 - 2 * w.1 = w.2 := by omega
      change w.1 ∈ _
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hpPrime, by omega, by omega, hsub ▸ hqPrime⟩
    · intro u hu v hv heq
      have hu' : u ∈ F n := hu
      have hv' : v ∈ F n := hv
      obtain ⟨huS, huEq⟩ := Finset.mem_filter.mp hu'
      obtain ⟨hvS, hvEq⟩ := Finset.mem_filter.mp hv'
      have heu := (specs u huS).1
      have hev := (specs v hvS).1
      rw [huEq] at heu
      rw [hvEq] at hev
      exact Prod.ext heq (by omega)
  have hdecomp : ∑ k ∈ T, (F k).card = S.card := by
    have hfilter : S.filter (fun a => f a ∈ T) = S := Finset.filter_true_of_mem fun a ha =>
      Finset.mem_image_of_mem f ha
    simpa only [F, hfilter] using
      (Finset.sum_card_fiberwise_eq_card_filter S T f)
  calc
    P.card ^ 2 = S.card := by simp [S, pow_two]
    _ = ∑ k ∈ T, (F k).card := hdecomp.symm
    _ ≤ ∑ _k ∈ T, (F n).card := Finset.sum_le_sum hmax
    _ = T.card * (F n).card := by simp
    _ ≤ (3 * X + 1) * OeisA103151.a n := Nat.mul_le_mul hcardT hF

/- Unbounded multiplicity of Lévy representations on the class of indices congruent to one. -/

private theorem levy_large_residue_class (X : ℕ) :
    ∃ P : Finset ℕ, ∃ r : ℕ, (X.primeCounting - 4) / 2 ≤ P.card ∧
      ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ≤ X ∧ p % 2 = 1 ∧ p % 3 = r := by
  let S := Nat.primesLE X
  let G := S.filter (fun p => 3 < p)
  let P₁ := G.filter (fun p => p % 3 = 1)
  let P₂ := G.filter (fun p => p % 3 ≠ 1)
  have hsmall : (S.filter (fun p => ¬3 < p)).card ≤ 4 := by
    rw [← Finset.card_range 4]
    apply Finset.card_le_card
    intro p hp
    exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hp).2; omega)
  have hG : X.primeCounting - 4 ≤ G.card := by
    have hsplit : G.card + (S.filter (fun p => ¬3 < p)).card = X.primeCounting := by
      rw [← Nat.primesLE_card_eq_primeCounting X]
      exact Finset.card_filter_add_card_filter_not (fun p => 3 < p) (s := S)
    omega
  have hsplit : P₁.card + P₂.card = G.card :=
    Finset.card_filter_add_card_filter_not (fun p => p % 3 = 1) (s := G)
  have good (p : ℕ) (hp : p ∈ G) :
      p.Prime ∧ 3 < p ∧ p ≤ X ∧ p % 2 = 1 ∧ p % 3 ≠ 0 := by
    obtain ⟨hpS, hp3⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpX, hpPrime⟩ := Nat.mem_primesLE.mp hpS
    have nonzero_mod (d : ℕ) (hd : 1 < d) (hpd : d < p) : p % d ≠ 0 := by
      intro h0
      rcases (Nat.dvd_prime hpPrime).mp (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    exact ⟨hpPrime, hp3, hpX, by have := nonzero_mod 2 (by decide) (by omega); omega,
      nonzero_mod 3 (by decide) hp3⟩
  by_cases hc : P₂.card ≤ P₁.card
  · refine ⟨P₁, 1, by omega, fun p hp => ?_⟩
    obtain ⟨hpG, hp1⟩ := Finset.mem_filter.mp hp
    obtain ⟨hprime, h3, hX, h2, _⟩ := good p hpG
    exact ⟨hprime, h3, hX, h2, hp1⟩
  · refine ⟨P₂, 2, by omega, fun p hp => ?_⟩
    obtain ⟨hpG, hp1⟩ := Finset.mem_filter.mp hp
    obtain ⟨hprime, h3, hX, h2, h0⟩ := good p hpG
    exact ⟨hprime, h3, hX, h2, by omega⟩

/-- The representation counts are unbounded on indices congruent to one modulo three. -/
theorem levy_unbounded (K L : ℕ) :
    ∃ n, L < n ∧ n % 3 = 1 ∧ 4 ≤ n ∧ K < OeisA103151.a n := by
  let M := max K (L + 1)
  obtain ⟨X, hX⟩ := levy_primeCounting_growth M 4
  obtain ⟨P, r, hP, hgood⟩ := levy_large_residue_class X
  have hlarge : M * (3 * X + 1) < P.card ^ 2 :=
    hX.trans_le (Nat.pow_le_pow_left hP 2)
  have hPn : P.Nonempty := by
    rw [← Finset.card_pos]
    by_contra! h0
    have : P.card = 0 := by omega
    simp [this] at hlarge
  obtain ⟨n, _, hn3, hn4, hn⟩ := levy_finite_average P X r hPn hgood
  have hMn : M < OeisA103151.a n := by
    by_contra! hle
    have hmul := Nat.mul_le_mul_left (3 * X + 1) hle
    rw [Nat.mul_comm (3 * X + 1) M] at hmul
    exact (not_lt_of_ge (hn.trans hmul)) hlarge
  have hbound : OeisA103151.a n ≤ n + 1 := by
    unfold OeisA103151.a
    exact (Finset.card_filter_le (Finset.range (n + 1)) _).trans_eq (Finset.card_range _)
  have hL : L + 1 ≤ M := le_max_right _ _
  exact ⟨n, by omega, hn3, hn4, (le_max_left _ _).trans_lt hMn⟩

end OMA.R_OeisA103151_conjecture_R1_H1_R3
