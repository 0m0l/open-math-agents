import OMAReductions.R_OeisA135508_conjecture_R1_H2_R2
import Mathlib.Tactic

/-!
# A finite witness table and the remaining semiprime tail

A prime q at most 256 has a verified prime-index witness strictly below q².
For larger q through 10⁸ the required witness condition is the j=1 portion
of Backman's published finite certificate. The other hypothesis treats
semiprime predecessors whose least factor exceeds that range.
-/

namespace OMA.R_OeisA135508_conjecture_R1_H2_R2_H1_R2

open OeisA135508
open OMA.R_OeisA135508_conjecture_R1

private abbrev ValidWitness (q r : ℕ) : Prop :=
  7 ≤ r ∧ r.Prime ∧ 3 ∣ r-2 ∧ q ∣ r+2 ∧ r < q^2


set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
private theorem explicit_witness {q : ℕ} (hq : q.Prime) (hf : 5 ≤ q) (hbound : q ≤ 256) :
    ∃ r : ℕ, ValidWitness q r := by
  interval_cases q
  · exact ⟨23, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 6) hq)
  · exact ⟨47, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 8) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 9) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 10) hq)
  · exact ⟨53, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 12) hq)
  · exact ⟨11, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 14) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 15) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 16) hq)
  · exact ⟨83, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 18) hq)
  · exact ⟨17, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 20) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 21) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 22) hq)
  · exact ⟨113, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 24) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 25) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 26) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 27) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 28) hq)
  · exact ⟨317, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 30) hq)
  · exact ⟨29, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 32) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 33) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 34) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 35) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 36) hq)
  · exact ⟨257, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 38) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 39) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 40) hq)
  · exact ⟨449, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 42) hq)
  · exact ⟨41, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 44) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 45) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 46) hq)
  · exact ⟨233, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 48) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 49) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 50) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 51) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 52) hq)
  · exact ⟨263, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 54) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 55) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 56) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 57) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 58) hq)
  · exact ⟨293, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 60) hq)
  · exact ⟨59, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 62) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 63) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 64) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 65) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 66) hq)
  · exact ⟨467, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 68) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 69) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 70) hq)
  · exact ⟨353, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 72) hq)
  · exact ⟨71, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 74) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 75) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 76) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 77) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 78) hq)
  · exact ⟨1499, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 80) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 81) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 82) hq)
  · exact ⟨911, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 84) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 85) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 86) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 87) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 88) hq)
  · exact ⟨443, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 90) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 91) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 92) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 93) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 94) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 95) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 96) hq)
  · exact ⟨677, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 98) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 99) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 100) hq)
  · exact ⟨503, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 102) hq)
  · exact ⟨101, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 104) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 105) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 106) hq)
  · exact ⟨2459, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 108) hq)
  · exact ⟨107, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 110) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 111) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 112) hq)
  · exact ⟨563, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 114) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 115) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 116) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 117) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 118) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 119) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 120) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 121) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 122) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 123) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 124) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 125) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 126) hq)
  · exact ⟨887, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 128) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 129) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 130) hq)
  · exact ⟨653, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 132) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 133) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 134) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 135) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 136) hq)
  · exact ⟨683, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 138) hq)
  · exact ⟨137, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 140) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 141) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 142) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 143) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 144) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 145) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 146) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 147) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 148) hq)
  · exact ⟨743, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 150) hq)
  · exact ⟨149, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 152) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 153) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 154) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 155) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 156) hq)
  · exact ⟨1097, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 158) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 159) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 160) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 161) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 162) hq)
  · exact ⟨4073, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 164) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 165) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 166) hq)
  · exact ⟨2837, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 168) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 169) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 170) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 171) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 172) hq)
  · exact ⟨863, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 174) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 175) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 176) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 177) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 178) hq)
  · exact ⟨3041, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 180) hq)
  · exact ⟨179, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 182) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 183) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 184) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 185) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 186) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 187) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 188) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 189) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 190) hq)
  · exact ⟨953, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 192) hq)
  · exact ⟨191, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 194) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 195) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 196) hq)
  · exact ⟨983, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 198) hq)
  · exact ⟨197, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 200) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 201) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 202) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 203) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 204) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 205) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 206) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 207) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 208) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 209) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 210) hq)
  · exact ⟨2741, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 212) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 213) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 214) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 215) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 216) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 217) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 218) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 219) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 220) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 221) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 222) hq)
  · exact ⟨1559, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 224) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 225) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 226) hq)
  · exact ⟨6581, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 228) hq)
  · exact ⟨227, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 230) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 231) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 232) hq)
  · exact ⟨1163, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 234) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 235) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 236) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 237) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 238) hq)
  · exact ⟨1193, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 240) hq)
  · exact ⟨239, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 242) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 243) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 244) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 245) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 246) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 247) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 248) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 249) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 250) hq)
  · exact ⟨8783, by norm_num [ValidWitness]⟩
  · exact False.elim ((by norm_num : ¬ Nat.Prime 252) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 253) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 254) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 255) hq)
  · exact False.elim ((by norm_num : ¬ Nat.Prime 256) hq)


private theorem stock_three : OMA.R_OeisA135508_conjecture_R1.H1 :=
  Nat.le_induction (by decide) (fun n hn h => h.trans (x_dvd_succ n (by omega)))

private theorem factor_enters {N q r : ℕ} (hq : q.Prime) (hN : q^2 ≤ N)
    (hd : q ∣ N) (hw : ValidWitness q r) : ¬ Nat.Coprime (x (N-1)) N := by
  obtain ⟨hr7, hp, h3, hq2, hb⟩ := hw
  have hz := Nat.dvd_iff_mod_eq_zero.mp h3
  have ha : a (r-1) = r :=
    prime_mod_three_two stock_three hp (by omega) (by omega)
  have hx : q ∣ x (N-1) :=
    OMA.R_OeisA135508_conjecture_R1_H2_R2.dvd_x_of_value (by omega)
      (by omega) ha hq2
  intro hc
  have hdiv := Nat.dvd_gcd hx hd
  rw [hc.gcd_eq_one] at hdiv
  exact hq.not_dvd_one hdiv

/-- The remaining finite part of the published early-witness certificate. -/
def H1 : Prop := ∀ q : ℕ, 256 < q → q ≤ 100000000 → q.Prime →
  ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r-2 ∧ q ∣ r+2 ∧ r < q^2

/-- The original obstruction for semiprimes with larger least prime factor. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → p % 3 = 1 → ¬ (p - 2).Prime →
  (∃ u v : ℕ, u.Prime ∧ v.Prime ∧ p - 2 = u * v) →
  (¬ ∃ d : ℕ, 2 ≤ d ∧ d < p - 2 ∧ (∀ q : ℕ, q.Prime → q ∣ d → q ∣ p - 2) ∧
    1 < Nat.gcd (d + 2) (p - 2)) → 100000000 < (p-2).minFac →
  ¬ Nat.Coprime (x (p-3)) (p-2)

theorem main : H1 → H2 → OMA.R_OeisA135508_conjecture_R1_H2_R2.H1 := by
  intro hfinite hlarge p hp hp5 hp3 hcomp hsemi hsmooth
  by_cases hbig : 100000000 < (p-2).minFac
  · exact hlarge p hp hp5 hp3 hcomp hsemi hsmooth hbig
  let N := p-2
  let q := N.minFac
  have hq : q.Prime := Nat.minFac_prime (by dsimp [N]; omega)
  have hd : q ∣ N := Nat.minFac_dvd N
  have hple := hp.mod_two_eq_one_iff_ne_two.mpr (by omega : p ≠ 2)
  have hq5 : 5 ≤ q := by
    have ht := hq.two_le
    by_contra! h
    have hcases : q=2 ∨ q=3 ∨ q=4 := by omega
    rcases hcases with he | he | he
    · rw [he, Nat.dvd_iff_mod_eq_zero] at hd
      dsimp [N] at hd
      omega
    · rw [he, Nat.dvd_iff_mod_eq_zero] at hd
      dsimp [N] at hd
      omega
    · have hn : ¬ Nat.Prime 4 := by decide
      exact hn (he ▸ hq)
  obtain ⟨u, v, hu, hv, hn⟩ := hsemi
  have hsplit : N=u*v := hn
  have hqu : q ≤ u := Nat.minFac_le_of_dvd hu.two_le (hsplit ▸ dvd_mul_right u v)
  have hqv : q ≤ v := Nat.minFac_le_of_dvd hv.two_le (hsplit ▸ dvd_mul_left v u)
  have hsq : q^2 ≤ N := by rw [pow_two, hsplit]; exact Nat.mul_le_mul hqu hqv
  have hw : ∃ r : ℕ, ValidWitness q r := by
    by_cases hsmall : q ≤ 256
    · exact explicit_witness hq hq5 hsmall
    · exact hfinite q (by omega) (Nat.le_of_not_gt hbig) hq
  obtain ⟨r, hr⟩ := hw
  have hout := factor_enters hq hsq hd hr
  simpa only [N, Nat.sub_sub] using hout

end OMA.R_OeisA135508_conjecture_R1_H2_R2_H1_R2
