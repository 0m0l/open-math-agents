import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-! Exact finite modular-prime pair sieve for simple cofactor 4 and 16. -/
namespace LTS1052S4K


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
lemma early4 :
    ∀ k : Fin 73,
       (∃ d ∈ ({5,7,11,13,23,59} : Finset ℕ), 1 < d ∧ ((d ∣ (25601 + 384*((k:ℕ))) ∧ d < (25601 + 384*((k:ℕ)))) ∨
          (d ∣ (4*(25601 + 384*((k:ℕ))) - 1) ∧ d < (4*(25601 + 384*((k:ℕ))) - 1)))) ∨
       ((k:ℕ) ∈ ({3,8,13,19,24,33,39,50,53,54,55,60,68} : Finset ℕ)) := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
lemma late4 :
    ∀ k ∈ ({3,8,13,19,24,33,39,50,53,54,55,60,68} : Finset ℕ),
       ∃ d ∈ ({53,19,29,31,37,61,67,71,73,79,101,397} : Finset ℕ), 1 < d ∧ ((d ∣ (25601 + 384*(k)) ∧ d < (25601 + 384*(k))) ∨
          (d ∣ (4*(25601 + 384*(k)) - 1) ∧ d < (4*(25601 + 384*(k)) - 1))) := by
  decide

lemma cert4 : ∀ k : Fin 73, ∃ d : ℕ, 1 < d ∧ ((d ∣ (25601 + 384*((k:ℕ))) ∧ d < (25601 + 384*((k:ℕ)))) ∨
          (d ∣ (4*(25601 + 384*((k:ℕ))) - 1) ∧ d < (4*(25601 + 384*((k:ℕ))) - 1))) := by
  intro k
  rcases early4 k with ⟨d,hd,hdgt,hdiv⟩ | hleft
  · exact ⟨d,hdgt,hdiv⟩
  · obtain ⟨d,hd,hdgt,hdiv⟩ := late4 ((k:ℕ)) hleft
    exact ⟨d,hdgt,hdiv⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
lemma cert16 : ∀ k : Fin 13, ∃ d ∈ ({5,7,11,31,43,263} : Finset ℕ),
    1<d ∧ ((d ∣ (25601 + 384*((k:ℕ))) ∧ d < (25601 + 384*((k:ℕ)))) ∨
          (d ∣ (16*(25601 + 384*((k:ℕ))) - 1) ∧ d < (16*(25601 + 384*((k:ℕ))) - 1))) := by
  decide

lemma no_small_pair4 :
    ∀ k : Fin 73,
      ¬ ((25601 + 384*(k:ℕ)).Prime ∧
          (4*(25601 + 384*(k:ℕ)) - 1).Prime) := by
  intro k h
  obtain ⟨d,hdgt,hh⟩ := cert4 k
  rcases hh with ⟨hdiv,hdlt⟩|⟨hdiv,hdlt⟩
  · rcases h.1.eq_one_or_self_of_dvd d hdiv with he|he
    · omega
    · omega
  · rcases h.2.eq_one_or_self_of_dvd d hdiv with he|he
    · omega
    · omega

lemma no_small_pair16 :
    ∀ k : Fin 13,
      ¬ ((25601 + 384*(k:ℕ)).Prime ∧
          (16*(25601 + 384*(k:ℕ)) - 1).Prime) := by
  intro k h
  obtain ⟨d,hd,hdgt,hh⟩ := cert16 k
  rcases hh with ⟨hdiv,hdlt⟩|⟨hdiv,hdlt⟩
  · rcases h.1.eq_one_or_self_of_dvd d hdiv with he|he
    · omega
    · omega
  · rcases h.2.eq_one_or_self_of_dvd d hdiv with he|he
    · omega
    · omega


lemma residue_from128 {z : ℕ} (hz3 : z%3=2)
    (h128 : 128∣z-1) (hzfloor : 25601≤z) : z%384=257 := by
  omega

lemma pair4_floor {z p : ℕ}
    (hzprime : z.Prime) (hpprime : p.Prime)
    (hzmin : 25601≤z) (hzmod : z%384=257)
    (hrel : p+1=4*z) : 53633≤z ∧ 214531≤p := by
  have hzf : 53633≤z := by
    by_contra! hlt
    let k : Fin 73 := ⟨(z-25601)/384, by omega⟩
    have hzeq : 25601 + 384*(k:ℕ) = z := by
      dsimp [k]
      omega
    have hpeq : 4*(25601 + 384*(k:ℕ))-1 = p := by
      rw [hzeq]
      omega
    have hzpr : (25601+384*(k:ℕ)).Prime := by rw [hzeq]; exact hzprime
    have hppr : (4*(25601+384*(k:ℕ))-1).Prime := by rw [hpeq]; exact hpprime
    exact (no_small_pair4 k) ⟨hzpr,hppr⟩
  constructor
  · exact hzf
  · omega

lemma pair16_floor {z p : ℕ}
    (hzprime : z.Prime) (hpprime : p.Prime)
    (hzmin : 25601≤z) (hzmod : z%384=257)
    (hrel : p+1=16*z) : 30593≤z ∧ 489487≤p := by
  have hzf : 30593≤z := by
    by_contra! hlt
    let k : Fin 13 := ⟨(z-25601)/384, by omega⟩
    have hzeq : 25601 + 384*(k:ℕ) = z := by
      dsimp [k]
      omega
    have hpeq : 16*(25601 + 384*(k:ℕ))-1 = p := by
      rw [hzeq]
      omega
    have hzpr : (25601+384*(k:ℕ)).Prime := by rw [hzeq]; exact hzprime
    have hppr : (16*(25601+384*(k:ℕ))-1).Prime := by rw [hpeq]; exact hpprime
    exact (no_small_pair16 k) ⟨hzpr,hppr⟩
  constructor
  · exact hzf
  · omega


lemma cofactor4_j0 {j : ℕ} (hj : 6*j+4=4) : j=0 := by omega
lemma cofactor16_j2 {j : ℕ} (hj : 6*j+4=16) : j=2 := by omega

lemma p4_mod1536 {z p : ℕ} (hrel : p+1=4*z)
    (hz : z%384=257) : p%1536=1027 := by
  omega

lemma p16_mod6144 {z p : ℕ} (hrel : p+1=16*z)
    (hz : z%384=257) : p%6144=4111 := by
  omega

end LTS1052S4K

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    (∃ t u z k : ℕ, 6 ≤ t ∧ Odd u ∧ padicValNat 2 n = 2 ^ t * u ∧
      z ∈ S ∧ Even (n.factorization z) ∧ z % 3 = 2 ∧
      z ∣ Nat.fermatNumber t ∧ z = k * 2 ^ (t + 2) + 1) →
    (∃ z ∈ S, ∃ p ∈ n.primeFactors, ∃ j : ℕ,
      n.factorization p = 1 ∧
      (∀ s, 2^s ∣ padicValNat 2 n → 2^(s+1) ∣ z-1) ∧
      (∀ s, 2^s ∣ n.factorization p → 2^(s+1) ∣ z-1) ∧
      z % 3 = 2 ∧ Odd ((1 + 2 ^ padicValNat 2 n).factorization z) ∧
      Odd ((1 + p ^ n.factorization p).factorization z) ∧
      p + 1 = (6*j+4)*z ∧ 25601 ≤ z ∧ 128 ∣ z-1 ∧
      6*j+4 = 4 ∧ j=0 ∧ z%384=257 ∧ p%1536=1027 ∧ 53633≤z ∧ 214531≤p) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    (∃ t u z k : ℕ, 6 ≤ t ∧ Odd u ∧ padicValNat 2 n = 2 ^ t * u ∧
      z ∈ S ∧ Even (n.factorization z) ∧ z % 3 = 2 ∧
      z ∣ Nat.fermatNumber t ∧ z = k * 2 ^ (t + 2) + 1) →
    (∃ z ∈ S, ∃ p ∈ n.primeFactors, ∃ j : ℕ,
      n.factorization p = 1 ∧
      (∀ s, 2^s ∣ padicValNat 2 n → 2^(s+1) ∣ z-1) ∧
      (∀ s, 2^s ∣ n.factorization p → 2^(s+1) ∣ z-1) ∧
      z % 3 = 2 ∧ Odd ((1 + 2 ^ padicValNat 2 n).factorization z) ∧
      Odd ((1 + p ^ n.factorization p).factorization z) ∧
      p + 1 = (6*j+4)*z ∧ 25601 ≤ z ∧ 128 ∣ z-1 ∧
      6*j+4 = 16 ∧ j=2 ∧ z%384=257 ∧ p%6144=4111 ∧ 30593≤z ∧ 489487≤p) → padicValNat 2 n ≤ A

open LTS1052S4K
set_option maxHeartbeats 700000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  rintro ⟨A1,hA1⟩ ⟨A2,hA2⟩
  refine ⟨max A1 A2, fun n hn hns S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres
    h16 h64 h31 h223 h607 h3967 h48 hthin hge h8191 hn7933 hn16381 h19423
    hgap hF hmatch => ?_⟩
  obtain ⟨z,hzS,p,hpMem,j,hp1,hza,hzp,hz3,hOdd2,hOddp,hrel,hzfloor,hz128,hcoef,hpfloor⟩ := hmatch
  have hzprime := ((hS z).mp hzS).1
  have hpprime := Nat.prime_of_mem_primeFactors hpMem
  have hzmod := residue_from128 hz3 hz128 hzfloor
  rcases hcoef with hc4|hc16
  · have hpEq : p+1=4*z := by simpa only [hc4] using hrel
    obtain ⟨hzbig,hpbig⟩ := pair4_floor hzprime hpprime hzfloor hzmod hpEq
    have hj0 := cofactor4_j0 hc4
    have hpmod := p4_mod1536 hpEq hzmod
    exact (hA1 n hn hns S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64
      h31 h223 h607 h3967 h48 hthin hge h8191 hn7933 hn16381 h19423
      hgap hF ⟨z,hzS,p,hpMem,j,hp1,hza,hzp,hz3,hOdd2,hOddp,hrel,
                hzfloor,hz128,hc4,hj0,hzmod,hpmod,hzbig,hpbig⟩).trans
      (le_max_left _ _)
  · have hpEq : p+1=16*z := by simpa only [hc16] using hrel
    obtain ⟨hzbig,hpbig⟩ := pair16_floor hzprime hpprime hzfloor hzmod hpEq
    have hj2 := cofactor16_j2 hc16
    have hpmod := p16_mod6144 hpEq hzmod
    exact (hA2 n hn hns S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64
      h31 h223 h607 h3967 h48 hthin hge h8191 hn7933 hn16381 h19423
      hgap hF ⟨z,hzS,p,hpMem,j,hp1,hza,hzp,hz3,hOdd2,hOddp,hrel,
                hzfloor,hz128,hc16,hj2,hzmod,hpmod,hzbig,hpbig⟩).trans
      (le_max_right _ _)
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
