import OMAReductions.R_oeis_a066868_R2

/-!
OEIS A066868, local obstructions. Credit @Deldor14.
Statement by @Dugongue, https://oeis.org/A066868.
We extend the 210*p sieve in PR #250611 by another arbitrary prime.

The only unbounded task left here is to separate two prefix residues
at a single prime p, after sieving just by smaller primes. For each
translation modulo the smaller primorial one need only separate the
first survivor from one later survivor. The converse follows by CRT.
Increasing the sieve bound absorbs any prescribed lower cutoff on k.
-/
namespace OMA.R_oeis_a066868_R2_H1_R1
open OMA.S_oeis_a066868 Finset

/-- Two arbitrary additional primes. The uniform prefix length 40 is optimal. -/
def H1 : Prop := ∀ n p q : ℕ, p.Prime → q.Prime → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 40 ∧
  (n+∑ i ∈ range k, Nat.nth IsSafePrime i).Coprime (210*p*q)

/-- For each smaller wheel, the first survivor has a differently colored successor. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 17 ≤ p → ∀ a : ℕ, a < primorial (p-1) →
  let S := fun k => ∑ i ∈ range k, Nat.nth IsSafePrime i
  let hit := fun k => 1 ≤ k ∧ (a+S k).Coprime (primorial (p-1))
  ∀ i : ℕ, hit i → (∀ t : ℕ, hit t → i ≤ t) →
    ∃ j : ℕ, i < j ∧ hit j ∧ ¬ S i ≡ S j [MOD p]

theorem wheel {x b : ℕ} : x.Coprime (primorial b) ↔ x.Coprime b.factorial := by
  rw [← not_iff_not, Nat.Prime.not_coprime_iff_dvd, Nat.Prime.not_coprime_iff_dvd]
  constructor
  · rintro ⟨p,hp,hx,hb⟩
    exact ⟨p,hp,hx,hp.dvd_factorial.mpr (hp.dvd_primorial_iff.mp hb)⟩
  · rintro ⟨p,hp,hx,hb⟩
    exact ⟨p,hp,hx,hp.dvd_primorial_iff.mpr (hp.dvd_factorial.mp hb)⟩

theorem necessary (h : OMA.R_oeis_a066868_R2.H1) : H2 := by
  intro p hp big a _ S hit i _ _
  have co : p.Coprime (primorial (p-1)) := hp.coprime_iff_not_dvd.mpr
    (fun d => by have := hp.dvd_primorial_iff.mp d; omega)
  obtain ⟨n,hna,hni⟩ := Nat.chineseRemainder co.symm a (p - S i % p)
  have dz : p ∣ n + S i := by
    have H := hni.add (Nat.mod_modEq (S i) p).symm
    rw [Nat.sub_add_cancel (Nat.mod_lt _ hp.pos).le] at H
    exact Nat.modEq_zero_iff_dvd.mp (H.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  obtain ⟨j,hj,hc⟩ := h n p i
  have hy : (n + S j).Coprime (primorial p) := wheel.mpr hc
  have hy' := hy.of_dvd_right (primorial_dvd_primorial (Nat.sub_le p 1))
  refine ⟨j,hj,⟨by omega,?_⟩,?_⟩
  · rw [Nat.coprime_iff_gcd_eq_one, ← (hna.add_right (S j)).gcd_eq]
    exact hy'
  · intro eq
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,hp,((eq.add_left n).dvd_iff (dvd_refl p)).mp dz,hp.dvd_primorial⟩) hy

theorem finiteSieve (small : H1) (separate : H2) (n b : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ (n+∑ i ∈ range k, Nat.nth IsSafePrime i).Coprime (primorial b) := by
  classical
  let S := fun k => ∑ i ∈ range k, Nat.nth IsSafePrime i
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases big : 17 ≤ b
    · obtain ⟨u,hu,cu⟩ := ih (b-1) (by omega)
      by_cases prime : b.Prime
      · let a := n % primorial (b-1)
        let hit := fun k => 1 ≤ k ∧ (a+S k).Coprime (primorial (b-1))
        have lift (k : ℕ) : hit k ↔ 1 ≤ k ∧ (n+S k).Coprime (primorial (b-1)) := by
          simp only [hit,a,Nat.coprime_iff_gcd_eq_one,((Nat.mod_modEq n (primorial (b-1))).add_right (S k)).gcd_eq]
        have ex : ∃ k, hit k := ⟨u,(lift u).mpr ⟨hu,cu⟩⟩
        let i := Nat.find ex
        have hi : hit i := Nat.find_spec ex
        have extend (k : ℕ) (hk : hit k) (nd : ¬ b ∣ n+S k) :
            1 ≤ k ∧ (n+S k).Coprime (primorial b) := by
          obtain ⟨pos,c⟩ := (lift k).mp hk
          refine ⟨pos,?_⟩
          by_contra fail
          obtain ⟨p,hp,hx,d⟩ := Nat.Prime.not_coprime_iff_dvd.mp fail
          have le := hp.dvd_primorial_iff.mp d
          have ne : p ≠ b := by rintro rfl; exact nd hx
          exact (Nat.Prime.not_coprime_iff_dvd.mpr
            ⟨p,hp,hx,hp.dvd_primorial_iff.mpr (by omega)⟩) c
        by_cases div : b ∣ n+S i
        · obtain ⟨j,_,hj,ne⟩ := separate b prime big a (Nat.mod_lt _ (primorial_pos _))
            i hi (fun _ ht => Nat.find_min' ex ht)
          refine ⟨j,extend j hj (fun d => ne ?_)⟩
          exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl n)
            ((Nat.modEq_zero_iff_dvd.mpr div).trans (Nat.modEq_zero_iff_dvd.mpr d).symm)
        · exact ⟨i,extend i hi div⟩
      · refine ⟨u,hu,?_⟩
        by_contra fail
        obtain ⟨p,hp,hx,d⟩ := Nat.Prime.not_coprime_iff_dvd.mp fail
        have le := hp.dvd_primorial_iff.mp d
        have ne : p ≠ b := by rintro rfl; exact prime hp
        exact (Nat.Prime.not_coprime_iff_dvd.mpr
          ⟨p,hp,hx,hp.dvd_primorial_iff.mpr (by omega)⟩) cu
    · obtain ⟨k,hk,_,hc⟩ := small n 11 13 (by decide) (by decide)
      exact ⟨k,hk,hc.of_dvd_right ((primorial_dvd_primorial (show b ≤ 16 by omega)).trans
        (show primorial 16 ∣ 210*11*13 by decide +kernel))⟩

theorem main : H1 → H2 → OMA.R_oeis_a066868_R2.H1 := by
  intro small separate n b K
  let S := fun k => ∑ i ∈ range k, Nat.nth IsSafePrime i
  let B := max b (n+S K)
  obtain ⟨k,hk,good⟩ := finiteSieve small separate n B
  refine ⟨k,?_,wheel.mp (good.of_dvd_right (primorial_dvd_primorial (le_max_left _ _)))⟩
  by_contra! h
  have hsum : S k ≤ S K := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h); intros; positivity
  have hfirst : 1 < S k := by
    have hx : IsSafePrime 5 := ⟨by decide,2,by decide,rfl⟩
    classical
    have hsafe : IsSafePrime (Nat.nth IsSafePrime 0) := by
      have ex : ∃ t, IsSafePrime t := ⟨5,hx⟩
      rw [Nat.nth_zero_of_exists ex]
      exact Nat.find_spec ex
    exact lt_of_lt_of_le hsafe.1.one_lt (Finset.single_le_sum (f:=Nat.nth IsSafePrime)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk))
  change (n+S k).Coprime (primorial B) at good
  have one : n+S k = 1 := (wheel.mp good).eq_one_of_dvd
    (Nat.dvd_factorial (by omega) (le_trans (Nat.add_le_add_left hsum n) (le_max_right _ _)))
  omega

end OMA.R_oeis_a066868_R2_H1_R1
