import OMAReductions.R_OeisA233864_conjecture_2_R1_H2_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
For n divisible by three, an odd prime input other than three
must be 5 modulo 6. If seven divides n, the same prime condition
excludes j = 1 mod 3 and r = 2 or 4 mod 7. After exact small
witnesses and the cases r=1,3, the residual cases use these restrictions.

For every finite prime set S, a prime input to j=0 can avoid all
primes of S in the shifted value. Choose 1 or -1 at each prime >=5,
then use the Chinese remainder theorem and Dirichlet's theorem.
Choosing a prime for each n residue modulo the product gives a
uniform bound on r, making r^2<2*n for all sufficiently large n.
This establishes local admissibility with the required height.

Explicit factors of all 147 candidates with j<8 prove that
n=48174 requires j>=8. Index j=8 and r=1 give the prime 227419.
Credit to @Alewawa for the parent step.
-/

namespace SigmaPrime

set_option maxHeartbeats 0 in
theorem finite_witness {n : ℕ} (hlo : 400 < n) (hhi : n ≤ 1024) (h3 : 3∣n) :
    ∃ j r : ℕ, (r=1 ∨ r.Prime ∧ Odd r) ∧
      2^(2*j)*r^2 < 2*n ∧ Nat.Prime (2*n+(2^(2*j+1)-1)*(if r=1 then 1 else 1+r+r^2)) := by
  obtain ⟨b,hb⟩ := h3
  have blo : 134 ≤ b := by omega
  have bhi : b ≤ 341 := by omega
  subst n
  interval_cases b
  · exact ⟨0,11,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,11,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,5,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,11,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,29,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,11,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,17,by decide,by decide,by norm_num⟩
  · exact ⟨1,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,5,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,17,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,5,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,17,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,23,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,5,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨5,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,11,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,11,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,17,by decide,by decide,by norm_num⟩
  · exact ⟨0,5,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,11,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,5,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,17,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨1,5,by decide,by decide,by norm_num⟩
  · exact ⟨0,5,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,5,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,29,by decide,by decide,by norm_num⟩
  · exact ⟨0,11,by decide,by decide,by norm_num⟩
  · exact ⟨2,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,5,by decide,by decide,by norm_num⟩
  · exact ⟨0,11,by decide,by decide,by norm_num⟩
  · exact ⟨0,17,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨1,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,5,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨1,5,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,11,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,11,by decide,by decide,by norm_num⟩
  · exact ⟨0,5,by decide,by decide,by norm_num⟩
  · exact ⟨0,29,by decide,by decide,by norm_num⟩
  · exact ⟨0,5,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,11,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,11,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,17,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,5,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,29,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,5,by decide,by decide,by norm_num⟩
  · exact ⟨0,5,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨1,17,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,17,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,5,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,23,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,17,by decide,by decide,by norm_num⟩
  · exact ⟨0,29,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,17,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,5,by decide,by decide,by norm_num⟩
  · exact ⟨0,5,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,11,by decide,by decide,by norm_num⟩
  · exact ⟨0,41,by decide,by decide,by norm_num⟩
  · exact ⟨0,11,by decide,by decide,by norm_num⟩
  · exact ⟨0,5,by decide,by decide,by norm_num⟩
  · exact ⟨0,41,by decide,by decide,by norm_num⟩
  · exact ⟨0,17,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,29,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,17,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,5,by decide,by decide,by norm_num⟩
  · exact ⟨0,5,by decide,by decide,by norm_num⟩
  · exact ⟨0,5,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,5,by decide,by decide,by norm_num⟩
  · exact ⟨0,1,by decide,by decide,by norm_num⟩
  · exact ⟨0,17,by decide,by decide,by norm_num⟩
  · exact ⟨0,3,by decide,by decide,by norm_num⟩
  · exact ⟨0,11,by decide,by decide,by norm_num⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem factor_certificates_48174 :
    ∃ T : List ((ℕ×ℕ)×ℕ), ∀ (j : Fin 8) (r : Fin 311),
      (r.val=1 ∨ (r.val%2=1 ∧ 2≤r.val ∧ ∀ d : Fin 18, 2≤d.val → d.val < r.val → ¬d.val∣r.val)) →
      2^(2*j.val)*r.val^2 < 96348 →
      let P := 96348+(2^(2*j.val+1)-1)*(if r.val=1 then 1 else 1+r.val+r.val^2)
      let d := ((T.find? (fun row => row.1 == (j.val,r.val))).map Prod.snd).getD 0
      1 < d ∧ d < P ∧ d ∣ P := by
  refine ⟨[
      ((0,1),11), ((0,3),173), ((0,5),31), ((0,7),3), ((0,11),7), ((0,13),3), ((0,17),5), ((0,19),3), ((0,23),7),
      ((0,29),191), ((0,31),3), ((0,37),3), ((0,41),101), ((0,43),3), ((0,47),5), ((0,53),7), ((0,59),23), ((0,61),3),
      ((0,67),3), ((0,71),241), ((0,73),3), ((0,79),3), ((0,83),277), ((0,89),79), ((0,97),3), ((0,101),23), ((0,103),3),
      ((0,107),5), ((0,109),3), ((0,113),19), ((0,127),3), ((0,131),11), ((0,137),5), ((0,139),3), ((0,149),7), ((0,151),3),
      ((0,157),3), ((0,163),3), ((0,167),5), ((0,173),13), ((0,179),7), ((0,181),3), ((0,191),7), ((0,193),3), ((0,197),5),
      ((0,199),3), ((0,211),3), ((0,223),3), ((0,227),5), ((0,229),3), ((0,233),7), ((0,239),23), ((0,241),3), ((0,251),13),
      ((0,257),5), ((0,263),7), ((0,269),37), ((0,271),3), ((0,277),3), ((0,281),13), ((0,283),3), ((0,293),41), ((0,307),3),
      ((1,1),5), ((1,3),7), ((1,5),5), ((1,7),3), ((1,11),7), ((1,13),3), ((1,17),7), ((1,19),3), ((1,23),7),
      ((1,29),5), ((1,31),3), ((1,37),3), ((1,41),7), ((1,43),3), ((1,47),7), ((1,53),7), ((1,59),5), ((1,61),3),
      ((1,67),3), ((1,71),7), ((1,73),3), ((1,79),3), ((1,83),7), ((1,89),5), ((1,97),3), ((1,101),7), ((1,103),3),
      ((1,107),7), ((1,109),3), ((1,113),7), ((1,127),3), ((1,131),7), ((1,137),7), ((1,139),3), ((1,149),5), ((1,151),3),
      ((2,1),31), ((2,3),31), ((2,5),31), ((2,7),3), ((2,11),7), ((2,13),3), ((2,17),5), ((2,19),3), ((2,23),7),
      ((2,29),23), ((2,31),3), ((2,37),3), ((2,41),31), ((2,43),3), ((2,47),5), ((2,53),7), ((2,59),31), ((2,61),3),
      ((2,67),3), ((2,71),31), ((2,73),3), ((3,1),5), ((3,3),11), ((3,5),5), ((3,7),3), ((3,11),7), ((3,13),3),
      ((3,17),17), ((3,19),3), ((3,23),7), ((3,29),5), ((3,31),3), ((3,37),3), ((4,1),7), ((4,3),7), ((4,5),7),
      ((4,7),3), ((4,11),7), ((4,13),3), ((4,17),5), ((4,19),3), ((5,1),5), ((5,3),41), ((5,5),5), ((5,7),3),
      ((6,1),107), ((6,3),43), ((7,1),5)],?_⟩
  decide +kernel

private theorem no_small_scale_for_48174 (j : Fin 8) (r : Fin 311)
    (hr : r.val=1 ∨ r.val.Prime ∧ Odd r.val) (hb : 2^(2*j.val)*r.val^2 < 96348) :
    ¬ Nat.Prime (96348+(2^(2*j.val+1)-1)*(if r.val=1 then 1 else 1+r.val+r.val^2)) := by
  have ha : r.val=1 ∨ (r.val%2=1 ∧ 2≤r.val ∧ ∀ d : Fin 18, 2≤d.val → d.val < r.val → ¬d.val∣r.val) := by
    rcases hr with h | ⟨hp,ho⟩
    · exact Or.inl h
    · refine Or.inr ⟨Nat.odd_iff.mp ho,hp.two_le,?_⟩
      intro d hd2 hdlt hdiv
      rcases (Nat.dvd_prime hp).mp hdiv with h | h <;> omega
  obtain ⟨T,ht⟩ := factor_certificates_48174
  obtain ⟨hd1,hdlt,hdiv⟩ := ht j r ha hb
  intro hp
  rcases (Nat.dvd_prime hp).mp hdiv with h | h <;> omega

theorem eight_is_first_scale :
    2^(2*8)*(1:ℕ)^2 < 96348 ∧ Nat.Prime (96348+(2^(2*8+1)-1)) ∧
    ∀ j r : ℕ, (r=1 ∨ r.Prime ∧ Odd r) → 2^(2*j)*r^2 < 96348 →
      Nat.Prime (96348+(2^(2*j+1)-1)*(if r=1 then 1 else 1+r+r^2)) → 8 ≤ j := by
  refine ⟨by decide,by norm_num,?_⟩
  intro j r hr hb hp
  by_contra! h
  have hr2 : r^2 < 96348 := by
    exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^(2*j))).trans_lt hb
  have hrlt : r < 311 := by
    by_contra! hle
    have hh : 311^2 ≤ r^2 := Nat.pow_le_pow_left hle 2
    norm_num at hh
    omega
  exact no_small_scale_for_48174 ⟨j,h⟩ ⟨r,hrlt⟩ hr hb hp

end SigmaPrime

namespace SigmaPrime

open Finset

private theorem residue_avoiding_one_prime (n p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ b : ℕ, b.Coprime p ∧ ¬ p ∣ 2*n+(b^2+b+1) := by
  by_cases h : p ∣ 2*n+3
  · have hb : (p-1).Coprime p := by
      apply (hp.coprime_iff_not_dvd.mpr ?_).symm
      intro hd
      have hh := Nat.le_of_dvd (show 0 < p-1 by omega) hd
      omega
    refine ⟨p-1,hb,?_⟩
    have H : (p-1)^2+(p-1)+1 = p*(p-1)+1 := by
      zify [hp.one_le]
      ring
    intro hbad
    rw [H,← add_assoc,add_comm (2*n) (p*(p-1)),add_assoc] at hbad
    have hd : p ∣ 2*n+1 := (Nat.dvd_add_iff_right (dvd_mul_right p (p-1))).mpr hbad
    have hh := Nat.dvd_sub h hd
    have hp2 : p ∣ 2 := by simpa only [show (2*n+3)-(2*n+1)=2 by omega] using hh
    exact (by omega : ¬ p ≤ 2) (Nat.le_of_dvd (by decide) hp2)
  · exact ⟨1,by simp,by simpa using h⟩

private theorem polynomial_congr {n p x y : ℕ} (h : x≡y [MOD p]) :
    2*n+(x^2+x+1)≡2*n+(y^2+y+1) [MOD p] :=
  (Nat.ModEq.refl (2*n)).add (((h.pow 2).add h).add (Nat.ModEq.refl 1))

private theorem wheel_residue (S : Finset ℕ) (n : ℕ)
    (hS : ∀ p∈S, p.Prime ∧ 5 ≤ p) :
    ∃ a : ℕ, a.Coprime (6*∏ p ∈ S,p) ∧ a≡5 [MOD 6] ∧
      ∀ p∈S, ¬ p ∣ 2*n+(a^2+a+1) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨5,by decide,Nat.ModEq.refl _,by simp⟩
  | @insert p S hpS ih =>
    have hp := (hS p (mem_insert_self _ _)).1
    have hp5 := (hS p (mem_insert_self _ _)).2
    have hS' q (hq : q∈S) := hS q (mem_insert_of_mem hq)
    obtain ⟨a,ha,ha6,havoid⟩ := ih hS'
    obtain ⟨b,hb,hbavoid⟩ := residue_avoiding_one_prime n p hp hp5
    let M := 6*∏ q∈S,q
    have hp6 : p.Coprime 6 := by
      apply hp.coprime_iff_not_dvd.mpr
      intro hd
      rcases hp.dvd_mul.mp (show p ∣ 2*3 from hd) with h2 | h3
      · have hh := Nat.le_of_dvd (by decide : 0 < 2) h2
        omega
      · have hh := Nat.le_of_dvd (by decide : 0 < 3) h3
        omega
    have hpM : p.Coprime M := hp6.mul_right (Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hp (hS' q hq).1).mpr (fun e => hpS (e.symm ▸ hq)))
    let z := Nat.chineseRemainder hpM b a
    have hzp : z.val≡b [MOD p] := z.property.1
    have hzM : z.val≡a [MOD M] := z.property.2
    have hc1 : z.val.Coprime p := by
      rwa [Nat.coprime_iff_gcd_eq_one,hzp.gcd_eq,← Nat.coprime_iff_gcd_eq_one]
    have hc2 : z.val.Coprime M := by
      rwa [Nat.coprime_iff_gcd_eq_one,hzM.gcd_eq,← Nat.coprime_iff_gcd_eq_one]
    refine ⟨z.val,?_,(hzM.of_dvd (dvd_mul_right _ _)).trans ha6,?_⟩
    · rw [prod_insert hpS,← Nat.mul_assoc,Nat.mul_comm 6 p,Nat.mul_assoc]
      exact hc1.mul_right hc2
    · intro q hq hdiv
      rcases mem_insert.mp hq with rfl | hqS
      · exact hbavoid (Nat.modEq_zero_iff_dvd.mp
          ((polynomial_congr (n := n) hzp).symm.trans (Nat.modEq_zero_iff_dvd.mpr hdiv)))
      · have hqM : q ∣ M := (dvd_prod_of_mem (fun z : ℕ => z) hqS).trans (dvd_mul_left _ _)
        exact havoid q hqS (Nat.modEq_zero_iff_dvd.mp
          ((polynomial_congr (n := n) (hzM.of_dvd hqM)).symm.trans
            (Nat.modEq_zero_iff_dvd.mpr hdiv)))

theorem prime_input_avoiding (S : Finset ℕ) (n : ℕ)
    (hS : ∀ p∈S, p.Prime ∧ 5 ≤ p) :
    ∃ r : ℕ, r.Prime ∧ r%6=5 ∧ ∀ p∈S, ¬ p ∣ 2*n+(r^2+r+1) := by
  let M := 6*∏ q∈S,q
  have hM : 0 < M := Nat.mul_pos (by decide) (prod_pos fun q hq => (hS q hq).1.pos)
  obtain ⟨a,hac,ha6,hnot⟩ := wheel_residue S n hS
  obtain ⟨r,_,hr,hra⟩ := Nat.forall_exists_prime_gt_and_modEq 5 hM.ne' hac
  refine ⟨r,hr,(hra.of_dvd (dvd_mul_right _ _)).trans ha6,?_⟩
  intro p hp hdiv
  have hpM : p ∣ M := (dvd_prod_of_mem (fun z : ℕ => z) hp).trans (dvd_mul_left _ _)
  exact hnot p hp (Nat.modEq_zero_iff_dvd.mp
    ((polynomial_congr (n := n) (hra.of_dvd hpM)).symm.trans
      (Nat.modEq_zero_iff_dvd.mpr hdiv)))

theorem bounded_prime_input_avoiding (S : Finset ℕ)
    (hS : ∀ p∈S, p.Prime ∧ 5 ≤ p) :
    ∃ B : ℕ, ∀ n > B, ∃ r : ℕ, r.Prime ∧ r%6=5 ∧ r^2 < 2*n ∧
      ∀ p∈S, ¬ p ∣ 2*n+(r^2+r+1) := by
  classical
  let M := ∏ q∈S,q
  have hM : 0 < M := prod_pos fun q hq => (hS q hq).1.pos
  have hchoose (a : Fin M) := prime_input_avoiding S a.val hS
  choose r hr h6 havoid using hchoose
  let B := (univ : Finset (Fin M)).sup fun a => (r a)^2
  refine ⟨B,?_⟩
  intro n hn
  let a : Fin M := ⟨n%M,Nat.mod_lt _ hM⟩
  have hB : (r a)^2 ≤ B := le_sup (f := fun a => (r a)^2) (mem_univ a)
  refine ⟨r a,hr a,h6 a,by omega,?_⟩
  intro p hp hd
  have hpM : p ∣ M := dvd_prod_of_mem (fun z : ℕ => z) hp
  have hres : n≡a.val [MOD p] := Nat.ModEq.of_dvd hpM (Nat.mod_modEq _ _).symm
  have hpol := (hres.mul_left 2).add (Nat.ModEq.refl ((r a)^2+r a+1))
  exact havoid a p hp (Nat.modEq_zero_iff_dvd.mp (hpol.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)))

theorem bounded_witness_avoids_any_finite_primes (S : Finset ℕ)
    (hS : ∀ p∈S, p.Prime) :
    ∃ B : ℕ, ∀ n > B, 3∣n → ∃ r : ℕ, r.Prime ∧ r%6=5 ∧ r^2 < 2*n ∧
      ∀ p∈S, ¬p∣2*n+(r^2+r+1) := by
  let T := S.filter (5≤·)
  obtain ⟨B,hB⟩ := bounded_prime_input_avoiding T
    (fun p hp => ⟨hS p (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩)
  refine ⟨B,?_⟩
  intro n hn h3
  obtain ⟨r,hp,hr6,hr2,havoid⟩ := hB n hn
  refine ⟨r,hp,hr6,hr2,?_⟩
  intro q hq hdiv
  by_cases hq5 : 5 ≤ q
  · exact havoid q (mem_filter.mpr ⟨hq,hq5⟩) hdiv
  have hql : q=2 ∨ q=3 := by
    have hqp := hS q hq
    have hlo := hqp.two_le
    have hhi : q < 5 := by omega
    interval_cases q
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact ((by decide : ¬ Nat.Prime 4) hqp).elim
  rcases hql with rfl | rfl
  · have hc : r≡5 [MOD 6] := hr6
    have hpoly := polynomial_congr (n := n) (hc.of_dvd (by decide : 2∣6))
    have hbad := Nat.modEq_zero_iff_dvd.mp (hpoly.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdiv))
    omega
  · have hN3 : 2*n≡0 [MOD 3] := Nat.modEq_zero_iff_dvd.mpr (h3.trans (dvd_mul_left _ _))
    have hc : r≡5 [MOD 6] := hr6
    have hR := hc.of_dvd (by decide : 3∣6)
    have hpoly := hN3.add (((hR.pow 2).add hR).add (Nat.ModEq.refl 1))
    have hbad := Nat.modEq_zero_iff_dvd.mp (hpoly.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdiv))
    norm_num at hbad

end SigmaPrime

namespace SigmaPrime

theorem witness_coprime_coefficient {N B C : ℕ} (hN : 0 < N) (hB : 0 < B) (hC : 0 < C)
    (hp : (N+B*C).Prime) : N.Coprime B ∧ N.Coprime C := by
  have simple {p : ℕ} (hpp : p.Prime) (hdN : p ∣ N) (hdB : p ∣ B*C) : False := by
    have hd := dvd_add hdN hdB
    rcases (Nat.dvd_prime hp).mp hd with hh | hh
    · exact hpp.ne_one hh
    · have hle := Nat.le_of_dvd hN hdN
      have hpos := Nat.mul_pos hB hC
      omega
  exact ⟨Nat.coprime_of_dvd (fun _ hp hu hv => simple hp hu (hv.trans (dvd_mul_right _ _))),
    Nat.coprime_of_dvd (fun _ hp hu hv => simple hp hu (hv.trans (dvd_mul_left _ _)))⟩

theorem prime_input_mod_six {n r B : ℕ} (hn : 0 < n) (h3 : 3 ∣ n) (hr : r.Prime) (ho : Odd r)
    (hr3 : r≠3) (hB : 0 < B) (hp : (2*n+B*(1+r+r^2)).Prime) : r%6=5 := by
  have hr0 : r%3≠0 := by
    intro hz
    rcases (Nat.dvd_prime hr).mp (Nat.dvd_of_mod_eq_zero hz) with ho | he
    · omega
    · exact hr3 he.symm
  have hr1 : r%3≠1 := by
    intro h
    have hc : r≡1 [MOD 3] := h
    have hq := (Nat.ModEq.refl 1).add (hc.add (hc.pow 2))
    have hz : (1:ℕ)+(1+1^2)≡0 [MOD 3] := by decide
    have hq3 : 3 ∣ 1+r+r^2 := Nat.modEq_zero_iff_dvd.mp
      (by simpa only [add_assoc] using hq.trans hz)
    have hN3 : 3 ∣ 2*n := h3.trans (dvd_mul_left _ _)
    have hcp := (witness_coprime_coefficient (N := 2*n) (C := 1+r+r^2) (by positivity) hB
      (by positivity) hp).2
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3) hN3 hq3) hcp
  have h2 := Nat.odd_iff.mp ho
  have hu := Nat.mod_mod_of_dvd r (by decide : 2 ∣ 6)
  have hv := Nat.mod_mod_of_dvd r (by decide : 3 ∣ 6)
  omega

private theorem two_pow_period_seven (k : ℕ) :
    2^k ≡ 2^(k%3) [MOD 7] := by
  have h3 : 2^3≡1 [MOD 7] := by decide
  have hk : k=k%3+3*(k/3) := (Nat.mod_add_div k 3).symm
  calc
    2^k = 2^(k%3+3*(k/3)) := congrArg (fun t : ℕ => 2^t) hk
    _ = 2^(k%3)*(2^3)^(k/3) := by rw [pow_add,pow_mul]
    _ ≡ 2^(k%3) [MOD 7] := by
      simpa only [one_pow,mul_one] using (h3.pow (k/3)).mul_left (2^(k%3))

theorem seven_divides_coefficient (j : ℕ) :
    7 ∣ 2^(2*j+1)-1 ↔ j%3=1 := by
  have hpos : 1 ≤ 2^(2*j+1) := Nat.one_le_pow _ _ (by decide)
  rw [← Nat.modEq_iff_dvd' hpos]
  have hpow := two_pow_period_seven (2*j+1)
  have hf : (1≡2^(2*j+1) [MOD 7]) ↔ (1≡2^((2*j+1)%3) [MOD 7]) :=
    ⟨fun h => h.trans hpow, fun h => h.trans hpow.symm⟩
  rw [hf]
  have hB := Nat.mod_lt (2*j+1) (by decide : 0 < 3)
  have h0 : ((2*j+1)%3=0) ↔ j%3=1 := by omega
  rw [← h0]
  generalize (2*j+1)%3=z at *
  interval_cases z <;> decide

theorem seven_restrictions {n r j : ℕ} (hn : 0 < n) (h7 : 7 ∣ n)
    (hp : (2*n+(2^(2*j+1)-1)*(1+r+r^2)).Prime) :
    j%3≠1 ∧ r%7≠2 ∧ r%7≠4 := by
  have hpow : 2 ≤ 2^(2*j+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ 2*j+1)
  have hpos : 0 < 2^(2*j+1)-1 := by omega
  have hcp := witness_coprime_coefficient (N := 2*n) (C := 1+r+r^2) (by positivity) hpos
    (by positivity) hp
  have hN7 : 7 ∣ 2*n := h7.trans (dvd_mul_left _ _)
  have hbadB : ¬7 ∣ 2^(2*j+1)-1 :=
    fun h => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 7) hN7 h) hcp.1
  have hbadC : ¬7 ∣ 1+r+r^2 :=
    fun h => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 7) hN7 h) hcp.2
  refine ⟨fun h => hbadB ((seven_divides_coefficient j).mpr h),?_ ,?_⟩
  · intro h
    have hr : r≡2 [MOD 7] := h
    have hh := (Nat.ModEq.refl 1).add (hr.add (hr.pow 2))
    have hz : (1:ℕ)+(2+2^2)≡0 [MOD 7] := by decide
    exact hbadC (Nat.modEq_zero_iff_dvd.mp (by simpa only [add_assoc] using hh.trans hz))
  · intro h
    have hr : r≡4 [MOD 7] := h
    have hh := (Nat.ModEq.refl 1).add (hr.add (hr.pow 2))
    have hz : (1:ℕ)+(4+4^2)≡0 [MOD 7] := by decide
    exact hbadC (Nat.modEq_zero_iff_dvd.mp (by simpa only [add_assoc] using hh.trans hz))

end SigmaPrime

namespace OMA.R_OeisA233864_conjecture_2_R1_H2_R1_H1_R1

open SigmaPrime

def H1 : Prop := ∀ n : ℕ, 1024 < n → 3 ∣ n → 7 ∣ n →
    (¬ ∃ j r : ℕ, (r=1 ∨ r=3) ∧ 2^(2*j)*r^2 < 2*n ∧
      Nat.Prime (2*n+(2^(2*j+1)-1)*(if r=1 then 1 else 1+r+r^2))) →
    ∃ j r : ℕ, r.Prime ∧ r%6=5 ∧ j%3≠1 ∧ r%7≠2 ∧ r%7≠4 ∧
      2^(2*j)*r^2 < 2*n ∧ Nat.Prime (2*n+(2^(2*j+1)-1)*(1+r+r^2))

def H2 : Prop := ∀ n : ℕ, 1024 < n → 3 ∣ n → ¬ 7 ∣ n →
    (¬ ∃ j r : ℕ, (r=1 ∨ r=3) ∧ 2^(2*j)*r^2 < 2*n ∧
      Nat.Prime (2*n+(2^(2*j+1)-1)*(if r=1 then 1 else 1+r+r^2))) →
    ∃ j r : ℕ, r.Prime ∧ r%6=5 ∧
      2^(2*j)*r^2 < 2*n ∧ Nat.Prime (2*n+(2^(2*j+1)-1)*(1+r+r^2))

theorem main : H1 → H2 → OMA.R_OeisA233864_conjecture_2_R1_H2_R1.H1 := by
  intro hseven hother n hn h3
  change ∃ j r : ℕ, (r=1 ∨ r.Prime ∧ Odd r) ∧
    2^(2*j)*r^2 < 2*n ∧ Nat.Prime (2*n+(2^(2*j+1)-1)*(if r=1 then 1 else 1+r+r^2))
  by_cases hb : n ≤ 1024
  · exact finite_witness hn hb h3
  by_cases hsmall : ∃ j r : ℕ, (r=1 ∨ r=3) ∧ 2^(2*j)*r^2 < 2*n ∧
    Nat.Prime (2*n+(2^(2*j+1)-1)*(if r=1 then 1 else 1+r+r^2))
  · obtain ⟨j,r,he,hbound,hp⟩ := hsmall
    rcases he with rfl | rfl
    · exact ⟨j,1,Or.inl rfl,hbound,hp⟩
    · exact ⟨j,3,Or.inr ⟨Nat.prime_three,by decide⟩,hbound,hp⟩
  have large {j r : ℕ} (hr : r.Prime) (hr6 : r%6=5) (hs : 2^(2*j)*r^2 < 2*n)
      (hp : (2*n+(2^(2*j+1)-1)*(1+r+r^2)).Prime) :
      ∃ j r : ℕ, (r=1 ∨ r.Prime ∧ Odd r) ∧
        2^(2*j)*r^2 < 2*n ∧ Nat.Prime (2*n+(2^(2*j+1)-1)*(if r=1 then 1 else 1+r+r^2)) := by
    have hod : Odd r := by
      have hh := Nat.mod_mod_of_dvd r (by decide : 2 ∣ 6)
      rw [hr6] at hh
      exact Nat.odd_iff.mpr hh.symm
    exact ⟨j,r,Or.inr ⟨hr,hod⟩,hs,by simpa [hr.ne_one] using hp⟩
  by_cases h7 : 7 ∣ n
  · obtain ⟨j,r,hp,h6,_,_,_,hbound,hprime⟩ := hseven n (by omega) h3 h7 hsmall
    exact large hp h6 hbound hprime
  · obtain ⟨j,r,hp,h6,hbound,hprime⟩ := hother n (by omega) h3 h7 hsmall
    exact large hp h6 hbound hprime

end OMA.R_OeisA233864_conjecture_2_R1_H2_R1_H1_R1
