import OMAReductions.R_mo_516513_R2
import Mathlib

open OMA.S_mo_516513

/-! Divisor-sum intervals for primitive abundant integers with repeated prime
factors. The four seeds divisible by 105 and the other coprime-layer seeds
are checked by an exact binary subset-sum certificate. Compared to the
squarefree 105 construction of @YizhiJiao (PR 114342), this permits arbitrary
new prime powers, as well as other starting products. -/
namespace OMA.R_mo_516513_R2_H1_R1
open Finset

private def Band (m A B : ℕ) : Prop :=
  ∀ x : ℕ, A ≤ x → x ≤ B → ∃ s ⊆ m.divisors, ∑ d ∈ s,d = x

private def reachable : List ℕ → ℕ
  | [] => 1
  | x :: xs => let z := reachable xs; z ||| (z <<< x)

private theorem reachable_sound {l : List ℕ} (hd : l.Nodup) {x : ℕ}
    (hx : (reachable l).testBit x = true) :
    ∃ s ⊆ l.toFinset, ∑ d ∈ s,d=x := by
  induction l generalizing x with
  | nil =>
    have hx0 : x=0 := by
      cases x with
      | zero => rfl
      | succ x => simp [reachable,Nat.testBit_succ] at hx
    subst x
    exact ⟨∅, empty_subset _, by simp⟩
  | cons a l ih =>
    rw [reachable,Nat.testBit_lor,Bool.or_eq_true] at hx
    have htail := (List.nodup_cons.mp hd).2
    rcases hx with hx | hx
    · obtain ⟨s,hs,hv⟩ := ih htail hx
      exact ⟨s,hs.trans (by simp),hv⟩
    · rw [Nat.testBit_shiftLeft] at hx
      have hax : a ≤ x := by
        by_contra! h
        simp [h.not_ge] at hx
      simp [hax] at hx
      obtain ⟨s,hs,hv⟩ := ih htail hx
      have ha : a ∉ s := fun hm => (List.nodup_cons.mp hd).1 (List.mem_toFinset.mp (hs hm))
      refine ⟨insert a s, ?_, ?_⟩
      · simpa using (insert_subset_insert a hs)
      · rw [sum_insert ha,hv]
        omega

private theorem band_from_bits (m A B : ℕ) (l : List ℕ) (hn : 0 < m)
    (hd : l.Nodup) (hm : ∀ x ∈ l, x ∣ m)
    (test : (reachable l / 2^A) % 2^(B-A+1) = 2^(B-A+1)-1) :
    Band m A B := by
  intro x hlo hhi
  have hbit := congrArg (fun s : ℕ => s.testBit (x-A)) test
  rw [Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,Nat.testBit_two_pow_sub_one,
    Nat.sub_add_cancel hlo] at hbit
  simp [show x-A < B-A+1 by omega] at hbit
  obtain ⟨s,hs,hv⟩ := reachable_sound hd hbit
  exact ⟨s,fun d h => Nat.mem_divisors.mpr ⟨hm d (List.mem_toFinset.mp (hs h)), hn.ne'⟩,hv⟩

private theorem seed0 : Band 105 18 69 :=
  band_from_bits 105 18 69 [1, 3, 5, 7, 15, 21, 35, 105] (by decide) (by decide) (by decide)
    (by decide +kernel)

private theorem seed1 : Band 315 3 306 :=
  band_from_bits 315 3 306 [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315] (by decide) (by decide) (by decide)
    (by decide +kernel)

private theorem seed2 : Band 525 18 449 :=
  band_from_bits 525 18 449 [1, 3, 5, 7, 15, 21, 25, 35, 75, 105, 175, 525] (by decide) (by decide) (by decide)
    (by decide +kernel)

private theorem seed3 : Band 735 123 510 :=
  band_from_bits 735 123 510 [1, 3, 5, 7, 15, 21, 35, 49, 105, 147, 245, 735] (by decide) (by decide) (by decide)
    (by decide +kernel)

private theorem seed4 : Band 495 23 418 :=
  band_from_bits 495 23 418 [1, 3, 5, 9, 11, 15, 33, 45, 55, 99, 165, 495] (by decide) (by decide) (by decide)
    (by decide +kernel)

private theorem seed5 : Band 585 36 471 :=
  band_from_bits 585 36 471 [1, 3, 5, 9, 13, 15, 39, 45, 65, 117, 195, 585] (by decide) (by decide) (by decide)
    (by decide +kernel)

private theorem seed6 : Band 693 60 495 :=
  band_from_bits 693 60 495 [1, 3, 7, 9, 11, 21, 33, 63, 77, 99, 231, 693] (by decide) (by decide) (by decide)
    (by decide +kernel)

private theorem seed7 : Band 819 79 558 :=
  band_from_bits 819 79 558 [1, 3, 7, 9, 13, 21, 39, 63, 91, 117, 273, 819] (by decide) (by decide) (by decide)
    (by decide +kernel)

private theorem seed8 : Band 825 23 640 :=
  band_from_bits 825 23 640 [1, 3, 5, 11, 15, 25, 33, 55, 75, 165, 275, 825] (by decide) (by decide) (by decide)
    (by decide +kernel)

private theorem seed9 : Band 855 57 648 :=
  band_from_bits 855 57 648 [1, 3, 5, 9, 15, 19, 45, 57, 95, 171, 285, 855] (by decide) (by decide) (by decide)
    (by decide +kernel)

private theorem seed10 : Band 2145 11 1876 :=
  band_from_bits 2145 11 1876 [1, 3, 5, 11, 13, 15, 33, 39, 55, 65, 143, 165, 195, 429, 715, 2145] (by decide) (by decide) (by decide)
    (by decide +kernel)

private def seedChoices : List (ℕ × ℕ × ℕ) := [(105, 18, 69), (315, 3, 306), (525, 18, 449), (735, 123, 510), (495, 23, 418), (585, 36, 471), (693, 60, 495), (819, 79, 558), (825, 23, 640), (855, 57, 648), (2145, 11, 1876)]

private theorem seed_valid {b A B : ℕ} (h : (b,A,B) ∈ seedChoices) :
    2 ≤ b ∧ A ≤ B ∧ 4*A ≤ b ∧ b+1 ≤ 2*B ∧ Band b A B := by
  simp only [seedChoices,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with e | e | e | e | e | e | e | e | e | e | e

  · cases e; exact ⟨by decide,by decide,by decide,by decide,seed0⟩

  · cases e; exact ⟨by decide,by decide,by decide,by decide,seed1⟩

  · cases e; exact ⟨by decide,by decide,by decide,by decide,seed2⟩

  · cases e; exact ⟨by decide,by decide,by decide,by decide,seed3⟩

  · cases e; exact ⟨by decide,by decide,by decide,by decide,seed4⟩

  · cases e; exact ⟨by decide,by decide,by decide,by decide,seed5⟩

  · cases e; exact ⟨by decide,by decide,by decide,by decide,seed6⟩

  · cases e; exact ⟨by decide,by decide,by decide,by decide,seed7⟩

  · cases e; exact ⟨by decide,by decide,by decide,by decide,seed8⟩

  · cases e; exact ⟨by decide,by decide,by decide,by decide,seed9⟩

  · cases e; exact ⟨by decide,by decide,by decide,by decide,seed10⟩

private theorem overlap {A B a b v x : ℕ} (hAB : A ≤ B) (hab : a ≤ b) (hv : 0 < v)
    (hwidth : A+v ≤ B+1) (hlo : A+v*a ≤ x) (hhi : x ≤ B+v*b) :
    ∃ y z, A ≤ y ∧ y ≤ B ∧ a ≤ z ∧ z ≤ b ∧ x=y+v*z := by
  let z := min b ((x-A)/v)
  have hzd : z ≤ (x-A)/v := min_le_right _ _
  have hzB : z ≤ b := min_le_left _ _
  have hza : a ≤ z := le_min hab ((Nat.le_div_iff_mul_le hv).mpr (by
    rw [Nat.mul_comm a v]
    omega))
  have hzx : v*z ≤ x-A := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hv).mp hzd
  let y := x-v*z
  have hylo : A ≤ y := by dsimp [y]; omega
  have hyhi : y ≤ B := by
    by_cases hz : z=b
    · dsimp [y]
      rw [hz]
      omega
    · have he : z=(x-A)/v := by
        dsimp [z] at *
        omega
      have hmm := Nat.mod_lt (x-A) hv
      have hd := Nat.mod_add_div (x-A) v
      rw [← he] at hd
      dsimp [y]
      omega
  exact ⟨y,z,hylo,hyhi,hza,hzB,by dsimp [y]; omega⟩

private abbrev geo (p e : ℕ) : ℕ := ∑ i ∈ range (e+1), p^i

private theorem geo_telescopes (p e : ℕ) (hp : 1 ≤ p) :
    (p-1)*geo p e+1=p^(e+1) := by
  induction e with
  | zero => simp [geo]; omega
  | succ e ih =>
    have he : geo p (e+1)=geo p e+p^(e+1) := by simp [geo,sum_range_succ]
    rw [he,Nat.mul_add,pow_succ p (e+1)]
    calc
      _ = (p-1)*p^(e+1)+p^(e+1) := by omega
      _ = p^(e+1)*p := by
        calc
          _ = ((p-1)+1)*p^(e+1) := by ring
          _ = _ := by rw [show p-1+1=p by omega, Nat.mul_comm]

/-- Each p-adic layer is disjoint; the old filled band eventually spans one
more digit-place than the scale of the next layer. -/
private theorem prime_power_band {m p A B : ℕ}
    (hm : 0 < m) (hp : p.Prime) (hnp : ¬ (p ∣ m)) (hAB : A ≤ B)
    (hwidth : p ≤ B-A+1) (hband : Band m A B) (e : ℕ) :
    Band (m*p^e) (A*geo p e) (B*geo p e) := by
  induction e with
  | zero => simpa [geo] using hband
  | succ e ih =>
    intro x hL hU
    let v := p^(e+1)
    have hv : 0 < v := pow_pos hp.pos _
    have he : geo p (e+1)=geo p e+v := by simp [geo,v,sum_range_succ]
    rw [he,Nat.mul_add,mul_comm A v] at hL
    rw [he,Nat.mul_add,mul_comm B v] at hU
    have hwidth' : A*geo p e+v ≤ B*geo p e+1 := by
      have he' := geo_telescopes p e hp.one_lt.le
      change (p-1)*geo p e+1=v at he'
      have hmono := Nat.mul_le_mul_right (geo p e) (show A+(p-1) ≤ B by omega)
      rw [Nat.add_mul] at hmono
      omega
    obtain ⟨y,z,yl,yu,zl,zu,hxz⟩ := overlap (Nat.mul_le_mul_right _ hAB) hAB hv hwidth' hL hU
    obtain ⟨s,hs,hy⟩ := ih y yl yu
    obtain ⟨t,ht,hz⟩ := hband z zl zu
    have hdis : Disjoint s (t.image (v*·)) := by
      rw [Finset.disjoint_left]
      intro d hd he
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp he
      have hdvd := (Nat.mem_divisors.mp (hs hd)).1
      have hcanc : p^e*p ∣ p^e*m := by
        rw [← pow_succ,mul_comm (p^e) m]
        exact (dvd_mul_right v c).trans hdvd
      exact hnp (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) hcanc)
    refine ⟨s ∪ t.image (v*·), union_subset ?_ ?_, ?_⟩
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp (hs hd)).1.trans
        (Nat.mul_dvd_mul_left m (pow_dvd_pow p (by omega))), (Nat.mul_pos hm hv).ne'⟩
    · intro d hd
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hd
      have hdvd : v*c ∣ m*v := by
        rw [mul_comm m v]
        exact Nat.mul_dvd_mul_left v (Nat.mem_divisors.mp (ht hc)).1
      exact Nat.mem_divisors.mpr ⟨hdvd, (Nat.mul_pos hm hv).ne'⟩
    · rw [sum_union hdis, sum_image, ← mul_sum,hy,hz,← hxz]
      intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_left hv h

private inductive Trail (seed width : ℕ) : ℕ → ℕ → Prop
  | nil : Trail seed width 1 1
  | step {q C p e : ℕ} : Trail seed width q C → p.Prime →
      ¬ (p ∣ seed*q) → p ≤ width*C+1 → 0 < e →
      Trail seed width (q*p^e) (C*geo p e)

open ArithmeticFunction

private theorem trail_sigma {seed width q C : ℕ} (h : Trail seed width q C) :
    0 < q ∧ (sigma 1 q)=C := by
  induction h with
  | nil => simp
  | @step q C p e _ hp hnot _ _ ih =>
    have coP : p.Coprime _ :=
      hp.coprime_iff_not_dvd.mpr (fun hd => hnot (dvd_mul_of_dvd_right hd _))
    refine ⟨Nat.mul_pos ih.1 (pow_pos hp.pos _),?_⟩
    rw [isMultiplicative_sigma.map_mul_of_coprime (coP.symm.pow_right _),
      ih.2,sigma_one_apply_prime_pow hp]

private theorem trail_band {seed A B q C : ℕ} (hm : 0 < seed) (hAB : A ≤ B)
    (start : Band seed A B) (h : Trail seed (B-A) q C) :
    Band (seed*q) (A*C) (B*C) := by
  induction h with
  | nil => simpa using start
  | @step q C p e hd hp hnot hw he ih =>
    have hn : 0 < seed*q := Nat.mul_pos hm ((trail_sigma hd).1)
    have hw' : p ≤ B*C-A*C+1 := by rwa [← Nat.sub_mul]
    have hi := prime_power_band hn hp hnot (Nat.mul_le_mul_right C hAB) hw' ih e
    simpa only [mul_assoc] using hi

private theorem half_from_trail {seed A B q C : ℕ}
    (hseed : 2 ≤ seed) (hAB : A ≤ B) (hlo : 4*A ≤ seed) (hhi : seed+1 ≤ 2*B)
    (band : Band seed A B) (trail : Trail seed (B-A) q C)
    (primitive : ∀ d ∈ (seed*q).properDivisors, ¬ IsAbundant d) :
    ∃ s ⊆ (seed*q).divisors, ∑ d ∈ s,d=(seed*q+1)/2 := by
  obtain ⟨hq,hC⟩ := trail_sigma trail
  have hsmall : q < seed*q := by nlinarith
  have hproper := Nat.mem_properDivisors.mpr ⟨dvd_mul_left q seed,hsmall⟩
  have hp := primitive q hproper
  unfold IsAbundant at hp
  have hbound : C ≤ 2*q := by
    rw [← hC,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hC' : q ≤ C := by
    rw [← hC,sigma_one_apply]
    exact Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_refl q,hq.ne'⟩)
  refine (trail_band (by omega) hAB band trail) _ ?_ ?_
  · have hl1 := Nat.mul_le_mul_left A hbound
    have hl2 := Nat.mul_le_mul_right q hlo
    have he : 2*(A*C) ≤ seed*q+1 := by nlinarith
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by simpa [Nat.mul_comm] using he)
  · have hu1 := Nat.mul_le_mul_left B hC'
    have hu2 := Nat.mul_le_mul_right q hhi
    have he : seed*q+1 ≤ 2*(B*C) := by nlinarith
    omega

private def Certified (n : ℕ) : Prop :=
  ∃ b A B q C : ℕ, (b,A,B) ∈ seedChoices ∧ n=b*q ∧ Trail b (B-A) q C

private theorem half_certified {n : ℕ} (h : Certified n)
    (primitive : ∀ d ∈ n.properDivisors, ¬ IsAbundant d) :
    ∃ s ⊆ n.divisors, ∑ d ∈ s,d=(n+1)/2 := by
  obtain ⟨b,A,B,q,C,hS,rfl,ht⟩ := h
  obtain ⟨hseed,hAB,hlo,hhi,hb⟩ := seed_valid hS
  exact half_from_trail hseed hAB hlo hhi hb ht primitive

/-- Remaining multiples of 105: none of the certified bands grows all the way
to this primitive abundant integer. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → IsAbundant n → (∀ d ∈ n.properDivisors, ¬ IsAbundant d) →
    6 ≤ n.primeFactors.card → 105 ∣ n → ¬ Certified n →
    ∃ s ⊆ n.divisors, ∑ d ∈ s,d=(n+1)/2

/-- Remaining multiples of 3 that do not contain 105: the other certified
seeds have already removed their reachable families. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → IsAbundant n → (∀ d ∈ n.properDivisors, ¬ IsAbundant d) →
    6 ≤ n.primeFactors.card → 3 ∣ n → ¬ (105 ∣ n) → ¬ Certified n →
    ∃ s ⊆ n.divisors, ∑ d ∈ s,d=(n+1)/2

theorem main : H1 → H2 → OMA.R_mo_516513_R2.H1 := by
  intro h1 h2 n ho ha hp hc h3
  by_cases h : Certified n
  · exact half_certified h hp
  · by_cases h105 : 105 ∣ n
    · exact h1 n ho ha hp hc h105 h
    · exact h2 n ho ha hp hc h3 h105 h

end OMA.R_mo_516513_R2_H1_R1
