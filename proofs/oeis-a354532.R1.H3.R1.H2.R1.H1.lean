import OMAReductions.R_oeis_a354532_R1_H3_R1_H2_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a354532

private theorem excludeSmooth (k d p r : ℕ) (hd : d ∣ k) (hp : p.Prime)
    (hpD : p ∣ 2 ^ d - 1) (hr : 1 < r)
    (hrD : r ∣ 2 ^ (k + 1) + (p - 2)) (hc : Nat.Coprime r p.factorial) :
    ¬ A354532 k := by
  intro h
  have hpK : p ∣ 2 ^ k - 1 := hpD.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hd)
  have hs := h.2.2 p hp (dvd_mul_of_dvd_right hpK 2)
  have he : 2 * (2 ^ k - 1) + p = 2 ^ (k + 1) + (p - 2) := by
    rw [pow_succ]
    have ht := Nat.one_le_two_pow (n := k)
    have hp2 := hp.two_le
    omega
  rw [he] at hs
  have hq := Nat.minFac_prime (by omega : r ≠ 1)
  have hle := hs r.minFac hq ((Nat.minFac_dvd r).trans hrD)
  have hdiv : r.minFac ∣ 1 := by
    rw [← hc.gcd_eq_one]
    exact Nat.dvd_gcd (Nat.minFac_dvd r) ((Nat.Prime.dvd_factorial hq).mpr hle)
  exact hq.not_dvd_one hdiv

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem smallCases : ∀ k : Fin 289, 50 ≤ k.val → Odd k.val →
    ¬ 3 ∣ k.val → ¬ 5 ∣ k.val → k.val.Prime ∨
    k.val ∈ ([77, 91, 119, 121, 133, 143, 161, 169, 187, 203, 209, 217, 221, 247, 253, 259, 287] : List ℕ) := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem result : OMA.R_oeis_a354532_R1_H3_R1_H2_R1.H1 := by
  intro k hlo hhi ho h3 h5 ha
  have hc := smallCases ⟨k, by omega⟩ hlo ho h3 h5
  change k.Prime ∨ k ∈ ([77, 91, 119, 121, 133, 143, 161, 169, 187, 203, 209, 217, 221, 247, 253, 259, 287] : List ℕ) at hc
  rcases hc with hp | hc
  · exact hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (excludeSmooth 77 7 127 187931393466150869 (by decide) (by norm_num)
      (by decide) (by decide) (by decide) (by decide +kernel) ha).elim
  · exact (excludeSmooth 91 7 127 12996745819269084250909441 (by decide) (by norm_num)
      (by decide) (by decide) (by decide) (by decide +kernel) ha).elim
  · exact (excludeSmooth 119 7 127 166132732881504296075966386736701 (by decide) (by norm_num)
      (by decide) (by decide) (by decide) (by decide +kernel) ha).elim
  · exact (excludeSmooth 121 11 23 9246803448938545202809092593254571 (by decide) (by norm_num)
      (by decide) (by decide) (by decide) (by decide +kernel) ha).elim
  · exact (excludeSmooth 133 7 127 57160292606141894125081298886176287489 (by decide) (by norm_num)
      (by decide) (by decide) (by decide) (by decide +kernel) ha).elim
  · exact (excludeSmooth 143 11 23 969597617327418397458074707506450500260019 (by decide) (by norm_num)
      (by decide) (by decide) (by decide) (by decide +kernel) ha).elim
  · exact (excludeSmooth 161 7 127 730659486229672750008091404932524944209940029 (by decide) (by norm_num)
      (by decide) (by decide) (by decide) (by decide +kernel) ha).elim
  · exact (excludeSmooth 169 13 8191 38767241276077377113267058875497347324451211 (by decide) (by norm_num)
      (by decide) (by decide) (by decide) (by decide +kernel) ha).elim
  · exact (excludeSmooth 187 11 23 17057341672246415119118992997846919608973791968652267699 (by decide) (by norm_num)
      (by decide) (by decide) (by decide) (by decide +kernel) ha).elim
  · exact (excludeSmooth 203 7 127 4301839898550807723444106547835904989847361432653027703 (by decide) (by norm_num)
      (by decide) (by decide) (by decide) (by decide +kernel) ha).elim
  · exact (excludeSmooth 209 11 23 1300794116459451416723295796488024114610858391805201473002853 (by decide) (by norm_num)
      (by decide) (by decide) (by decide) (by decide +kernel) ha).elim
  · exact (excludeSmooth 217 7 127 1105640857412673876093627587230135772376851395281355498732923649 (by decide) (by norm_num)
      (by decide) (by decide) (by decide) (by decide +kernel) ha).elim
  · exact (excludeSmooth 221 13 8191 52036471545553044664734826378115582144618288337756273240871 (by decide) (by norm_num)
      (by decide) (by decide) (by decide) (by decide +kernel) ha).elim
  · exact (excludeSmooth 247 13 8191 18687212041909990696872084242111596630937049582510227096230260051049 (by decide) (by norm_num)
      (by decide) (by decide) (by decide) (by decide +kernel) ha).elim
  · exact (excludeSmooth 253 11 23 14807172536741201460814703965305359060520458397140737089444703837329044711 (by decide) (by norm_num)
      (by decide) (by decide) (by decide) (by decide +kernel) ha).elim
  · exact (excludeSmooth 259 7 127 211419996325123716395884487063677567688271112022166954767924380249527567527 (by decide) (by norm_num)
      (by decide) (by decide) (by decide) (by decide +kernel) ha).elim
  · exact (excludeSmooth 287 7 127 62157634846867471835443350599527664054550200074659132288521931870161166980694085181 (by decide) (by norm_num)
      (by decide) (by decide) (by decide) (by decide +kernel) ha).elim

theorem OMA.solution : OMA.R_oeis_a354532_R1_H3_R1_H2_R1.H1 := result
