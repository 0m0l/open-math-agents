import OMAReductions.R_Erdos287_erdos_287_R1_H2_R1_H1_R1

/-!
A reciprocal sum equal to one excludes primes whose possible multiples have
a sufficiently small common-denominator numerator. Consecutive exclusions
confine the support for the small exponents.
-/

namespace OMA.R_Erdos287_erdos_287_R1_H2_R1_H1_R1_H2_R2

open Finset
open scoped BigOperators

private theorem exclude_prime {p m M : ℕ} {R : Finset ℕ}
    (hp : p.Prime) (hM : 0 < M)
    (hMd : ∀ j ∈ Icc 1 m, j ∣ M)
    (hMp : (∑ j ∈ Icc 1 m, M / j) < p)
    (hb : ∀ d ∈ R, 0 < d ∧ d < (m+1)*p)
    (hs : (∑ d ∈ R, 1/(d:ℝ)) = 1) :
    ∀ d ∈ R, ¬ p ∣ d := by
  classical
  intro d hd hpd
  let A := (Icc 1 m).filter fun j => p*j ∈ R
  let B := R.filter fun x => ¬ p ∣ x
  let L := B.lcm id
  let K := ∑ j ∈ A, M/j
  let T := ∑ x ∈ B, L/x
  have hquot (j : ℕ) (hj : p*j ∈ R) : j ∈ Icc 1 m := by
    have bounds := hb (p*j) hj
    apply mem_Icc.mpr
    constructor
    · by_contra! hj0
      have hz : j = 0 := by omega
      simp [hz] at bounds
    · by_contra! hjm
      have hle := Nat.mul_le_mul_left p (show m+1 ≤ j by omega)
      rw [Nat.mul_comm p (m+1)] at hle
      exact (not_le_of_gt bounds.2) hle
  have hdisj : Disjoint (A.image (fun j => p*j)) B := by
    apply Finset.disjoint_left.mpr
    intro x hx hxB
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hxB).2 ⟨j, rfl⟩
  have hcover : A.image (fun j => p*j) ∪ B = R := by
    ext x
    constructor
    · intro hx
      rcases mem_union.mp hx with hx | hx
      · obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp hj).2
      · exact (mem_filter.mp hx).1
    · intro hx
      apply mem_union.mpr
      by_cases hpx : p ∣ x
      · left
        obtain ⟨j, rfl⟩ := hpx
        exact mem_image.mpr ⟨j, mem_filter.mpr ⟨hquot j hx, hx⟩, rfl⟩
      · exact Or.inr (mem_filter.mpr ⟨hx, hpx⟩)
  have himage :
      (∑ x ∈ A.image (fun j => p*j), 1/(x:ℝ)) =
        ∑ j ∈ A, 1/((p*j:ℕ):ℝ) := by
    apply Finset.sum_image
    intro a ha b hb' hab
    exact mul_left_cancel₀ hp.ne_zero hab
  have hsplit :
      (∑ j ∈ A, 1/((p*j:ℕ):ℝ)) + (∑ x ∈ B, 1/(x:ℝ)) = 1 := by
    calc
      _ = (∑ x ∈ A.image (fun j => p*j), 1/(x:ℝ)) +
          (∑ x ∈ B, 1/(x:ℝ)) := by rw [himage]
      _ = ∑ x ∈ A.image (fun j => p*j) ∪ B, 1/(x:ℝ) :=
        (Finset.sum_union hdisj).symm
      _ = 1 := by rw [hcover, hs]
  have hL : ¬ p ∣ L := by
    have aux (S : Finset ℕ) (hS : ∀ x ∈ S, ¬ p ∣ x) :
        ¬ p ∣ S.lcm id := by
      induction S using Finset.induction_on with
      | empty => simpa using hp.not_dvd_one
      | @insert x S hx ih =>
        rw [Finset.lcm_insert, id_eq]
        change ¬ p ∣ Nat.lcm x (S.lcm id)
        rw [hp.dvd_lcm]
        exact not_or.mpr ⟨hS x (mem_insert_self _ _),
          ih (fun y hy => hS y (mem_insert_of_mem hy))⟩
    exact aux B (fun x hx => (mem_filter.mp hx).2)
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hclearA :
      (p:ℝ)*(M:ℝ)*(∑ j ∈ A, 1/((p*j:ℕ):ℝ)) = (K:ℝ) := by
    dsimp only [K]
    rw [Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := (mem_filter.mp hj).1
    have hjn : j ≠ 0 := by
      have hj1 := (mem_Icc.mp hj').1
      omega
    have hj0 : (j:ℝ) ≠ 0 := by exact_mod_cast hjn
    rw [Nat.cast_mul, Nat.cast_div (hMd j hj') hj0]
    field_simp [hp0, hj0]
  have hclearB : (L:ℝ)*(∑ x ∈ B, 1/(x:ℝ)) = (T:ℝ) := by
    dsimp only [T]
    rw [Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    have hxn : x ≠ 0 := (hb x (mem_filter.mp hx).1).1.ne'
    have hx0 : (x:ℝ) ≠ 0 := by exact_mod_cast hxn
    have hdiv : x ∣ L := dvd_lcm hx
    rw [Nat.cast_div hdiv hx0]
    field_simp [hx0]
  have hclear : L*K + (p*M)*T = (p*M)*L := by
    apply Nat.cast_injective (R := ℝ)
    push_cast
    rw [← hclearA, ← hclearB]
    calc
      _ = ((p:ℝ)*(M:ℝ)*(L:ℝ)) *
          ((∑ j ∈ A, 1/((p*j:ℕ):ℝ)) + (∑ x ∈ B, 1/(x:ℝ))) := by ring
      _ = _ := by rw [hsplit, mul_one]
  have hpK : p ∣ K := by
    have hr : p ∣ (p*M)*L := ⟨M*L, by ring⟩
    have ht : p ∣ (p*M)*T := ⟨M*T, by ring⟩
    rw [← hclear] at hr
    exact (hp.dvd_mul.mp ((Nat.dvd_add_left ht).mp hr)).resolve_left hL
  obtain ⟨j, rfl⟩ := hpd
  have hj := hquot j hd
  have hjA : j ∈ A := mem_filter.mpr ⟨hj, hd⟩
  have hjM : j ≤ M := Nat.le_of_dvd hM (hMd j hj)
  have hj0 : 0 < j := (mem_Icc.mp hj).1
  have hK0 : 0 < K := by
    have hle : M/j ≤ ∑ i ∈ A, M/i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (M/i)) hjA
    exact (Nat.div_pos hjM hj0).trans_le hle
  have hKle : K ≤ ∑ j ∈ Icc 1 m, M/j :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun j _ _ => Nat.zero_le (M/j))
  exact (not_le_of_gt (hKle.trans_lt hMp)) (Nat.le_of_dvd hK0 hpK)

private theorem exclude_between_gaps {R : Finset ℕ} {a b t : ℕ}
    (ht : t ∈ R) (ha : a+1 < t) (hb : t ≤ b)
    (hshort : (Icc (a+2) (b-1)).card < a+2)
    (ha0 : a ∉ R) (ha1 : a+1 ∉ R) (hb0 : b ∉ R) (hb1 : b+1 ∉ R)
    (hgap : ∀ u ∈ R, ∀ v ∈ R, ∀ x, u ≤ x → x < v → x ∈ R ∨ x+1 ∈ R) :
    (∑ d ∈ R, 1/(d:ℝ)) ≠ 1 := by
  intro hs
  have hsub : R ⊆ Icc (a+2) (b-1) := by
    intro d hd
    apply mem_Icc.mpr
    constructor
    · by_contra! hlo
      have hda : d ≤ a := by
        by_contra! h
        have he : d = a+1 := by omega
        exact ha1 (by simpa only [he] using hd)
      exact (hgap d hd t ht a hda (by omega)).elim ha0 ha1
    · by_contra! hhi
      have hd0 : d ≠ b := fun h => hb0 (by simpa only [h] using hd)
      have hd1 : d ≠ b+1 := fun h => hb1 (by simpa only [h] using hd)
      exact (hgap t ht d hd b hb (by omega)).elim hb0 hb1
  have hcard : R.card < a+2 := (Finset.card_le_card hsub).trans_lt hshort
  have hcardR : (R.card : ℝ) < ((a+2:ℕ):ℝ) := by exact_mod_cast hcard
  have hpos : 0 < ((a+2:ℕ):ℝ) := by
    exact_mod_cast (show 0 < a+2 by omega)
  have hle : (∑ d ∈ R, 1/(d:ℝ)) ≤ ∑ _d ∈ R, (1:ℝ)/((a+2:ℕ):ℝ) := by
    apply Finset.sum_le_sum
    intro d hd
    have hdR : ((a+2:ℕ):ℝ) ≤ (d:ℝ) := by
      exact_mod_cast (mem_Icc.mp (hsub hd)).1
    exact one_div_le_one_div_of_le hpos hdR
  rw [hs, Finset.sum_const, nsmul_eq_mul] at hle
  have hratio : (R.card : ℝ) / ((a+2:ℕ):ℝ) < 1 :=
    (div_lt_iff₀ hpos).2 (by simpa only [one_mul] using hcardR)
  exact (not_lt_of_ge hle) (by simpa only [div_eq_mul_inv, one_mul] using hratio)

def H1 : Prop :=
  ∀ e : ℕ, 15 ≤ e → Odd e → let q := 2^e
    ∀ R : Finset ℕ,
    (∀ d ∈ R, q < d ∧ d < 4*q ∧ (¬ q ∣ d) ∧
      (∀ p : ℕ, p.Prime → p ∣ d → 11*p < 4*q)) →
    2*q-1 ∈ R → 2*q+1 ∈ R →
    (∀ a ∈ R, ∀ b ∈ R, ∀ x, a ≤ x → x < b → x ∈ R ∨ x+1 ∈ R) →
    (∑ d ∈ R, 1/(d:ℝ)) ≠ 1

def H2 : Prop :=
  ∀ e : ℕ, 15 ≤ e → Odd e → let q := 2^e
    ∀ R : Finset ℕ,
    (∀ d ∈ R, 2 ≤ d ∧ d < 4*q ∧ (¬ q ∣ d) ∧
      (∀ p : ℕ, p.Prime → p ∣ d → 11*p < 4*q)) →
    2*q-1 ∈ R → 2*q+1 ∈ R → q-1 ∈ R → q+1 ∈ R →
    (∀ a ∈ R, ∀ b ∈ R, ∀ x, a ≤ x → x < b → x ∈ R ∨ x+1 ∈ R) →
    (∑ d ∈ R, 1/(d:ℝ)) ≠ 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos287_erdos_287_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 e he heodd
  dsimp only
  let q : ℕ := 2^e
  intro hminus hplus R hb hm hp hgap hs
  change ∀ d ∈ R, 2 ≤ d ∧ d < 4*q ∧ ¬ q ∣ d at hb
  change 2*q-1 ∈ R at hm
  change 2*q+1 ∈ R at hp
  have ban {m M p d : ℕ}
      (hM : 0 < M) (hw : ∀ j ∈ Icc 1 m, j ∣ M)
      (ht : (∑ j ∈ Icc 1 m, M/j) < p) (hprime : p.Prime)
      (hN : 4*q ≤ (m+1)*p) (hdiv : p ∣ d) : d ∉ R := by
    intro hd
    exact exclude_prime hprime hM hw ht
      (fun x hx => ⟨(by have := (hb x hx).1; omega), (hb x hx).2.1.trans_le hN⟩)
      hs d hd hdiv
  by_cases hlarge : 15 ≤ e
  · have hq : 32768 ≤ q := by
      change (2:ℕ)^15 ≤ 2^e
      exact Nat.pow_le_pow_right (by decide) hlarge
    have hw : ∀ j ∈ Icc 1 10, j ∣ (2520 : ℕ) := by
      intro j hj
      obtain ⟨hj1, hj10⟩ := mem_Icc.mp hj
      interval_cases j <;> decide
    have ht : (∑ j ∈ Icc 1 10, (2520 : ℕ)/j) = 7381 := by decide
    have hsupport (d : ℕ) (hd : d ∈ R) (p : ℕ)
        (hprime : p.Prime) (hdiv : p ∣ d) : 11*p < 4*q := by
      by_contra! hbound
      have hgt : 7381 < p := by omega
      exact ban (m := 10) (M := 2520) (by decide) hw
        (by rwa [ht]) hprime hbound hdiv hd
    by_cases hright : ∀ d ∈ R, q < d
    · exact h1 e hlarge heodd R
        (fun d hd => ⟨hright d hd, (hb d hd).2.1, (hb d hd).2.2, hsupport d hd⟩)
        hm hp hgap hs
    · push Not at hright
      obtain ⟨d, hd, hdq⟩ := hright
      have hqnot : q ∉ R := fun h => (hb q h).2.2 (dvd_refl q)
      have hdne : d ≠ q := fun h => hqnot (by simpa only [h] using hd)
      have hqm : q-1 ∈ R := by
        have h := hgap d hd (2*q-1) hm (q-1) (by omega) (by omega)
        rw [show q-1+1 = q by omega] at h
        exact h.resolve_right hqnot
      have hqp : q+1 ∈ R :=
        (hgap d hd (2*q-1) hm q hdq (by omega)).resolve_left hqnot
      exact h2 e hlarge heodd R
        (fun x hx => ⟨(hb x hx).1, (hb x hx).2.1, (hb x hx).2.2, hsupport x hx⟩)
        hm hp hqm hqp hgap hs
  · have hsmall : e = 1 ∨ e = 3 ∨ e = 5 ∨ e = 7 ∨ e = 9 ∨ e = 11 ∨ e = 13 := by
      obtain ⟨k, hk⟩ := heodd
      omega
    have hw6 : ∀ j ∈ Icc 1 6, j ∣ (60 : ℕ) := by
      intro j hj
      obtain ⟨hj1, hj6⟩ := mem_Icc.mp hj
      interval_cases j <;> decide
    have ht6 : (∑ j ∈ Icc 1 6, (60 : ℕ)/j) = 147 := by decide
    have ban6 (p d : ℕ) (hprime : p.Prime) (hN : 4*q ≤ 7*p)
        (hgt : 147 < p) (hdiv : p ∣ d) : d ∉ R :=
      ban (m := 6) (M := 60) (by decide) hw6 (by rwa [ht6]) hprime hN hdiv
    rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hminus (by decide)
    · exact hplus (by decide)
    · have hw4 : ∀ j ∈ Icc 1 4, j ∣ (12 : ℕ) := by
        intro j hj
        obtain ⟨hj1, hj4⟩ := mem_Icc.mp hj
        interval_cases j <;> decide
      have ht4 : (∑ j ∈ Icc 1 4, (12 : ℕ)/j) = 25 := by decide
      have ban4 (p d : ℕ) (hprime : p.Prime) (hN : 128 ≤ 5*p)
          (hgt : 25 < p) (hdiv : p ∣ d) : d ∉ R :=
        ban (m := 4) (M := 12) (by decide) hw4 (by rwa [ht4]) hprime hN hdiv
      exact exclude_between_gaps (a := 61) (b := 73) (t := 63)
        hm (by decide) (by decide) (by decide)
        (ban4 61 61 (by decide) (by decide) (by decide) (by decide))
        (ban4 31 62 (by decide) (by decide) (by decide) (by decide))
        (ban4 73 73 (by decide) (by decide) (by decide) (by decide))
        (ban4 37 74 (by decide) (by decide) (by decide) (by decide)) hgap hs
    · apply hplus
      change Nat.Prime 257
      first | (norm_num <;> done) | decide
    · exact exclude_between_gaps (a := 1018) (b := 1041) (t := 1023)
        hm (by decide) (by decide) (by decide)
        (ban6 509 1018 (by first | (norm_num <;> done) | decide)
          (by decide) (by decide) (by decide))
        (ban6 1019 1019 (by first | (norm_num <;> done) | decide)
          (by decide) (by decide) (by decide))
        (ban6 347 1041 (by first | (norm_num <;> done) | decide)
          (by decide) (by decide) (by decide))
        (ban6 521 1042 (by first | (norm_num <;> done) | decide)
          (by decide) (by decide) (by decide)) hgap hs
    · exact exclude_between_gaps (a := 4078) (b := 4126) (t := 4095)
        hm (by decide) (by decide) (by decide)
        (ban6 2039 4078 (by first | (norm_num <;> done) | decide)
          (by decide) (by decide) (by decide))
        (ban6 4079 4079 (by first | (norm_num <;> done) | decide)
          (by decide) (by decide) (by decide))
        (ban6 2063 4126 (by first | (norm_num <;> done) | decide)
          (by decide) (by decide) (by decide))
        (ban6 4127 4127 (by first | (norm_num <;> done) | decide)
          (by decide) (by decide) (by decide)) hgap hs
    · exact exclude_between_gaps (a := 16381) (b := 16417) (t := 16383)
        hm (by decide) (by decide) (by decide)
        (ban6 16381 16381 (by first | (norm_num <;> done) | decide)
          (by decide) (by decide) (by decide))
        (ban6 8191 16382 (by first | (norm_num <;> done) | decide)
          (by decide) (by decide) (by decide))
        (ban6 16417 16417 (by first | (norm_num <;> done) | decide)
          (by decide) (by decide) (by decide))
        (ban6 8209 16418 (by first | (norm_num <;> done) | decide)
          (by decide) (by decide) (by decide)) hgap hs

end OMA.R_Erdos287_erdos_287_R1_H2_R1_H1_R1_H2_R2
