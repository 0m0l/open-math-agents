import OMAReductions.R_oeis_a000961_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @anuragbhatnagar
-- Builds on the factor-3 reduction by @Corcholog and the deletion identity by @Dolcruz.

open Finset

namespace OMA.R_oeis_a000961_R1_H2_R1_H2_R1_H1_R1

/-- An upper bound for the reciprocal mass of at most 100 trillion eligible primes. -/
def H1 : Prop := ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → 2 ∉ s →
    (∀ p ∈ s, p = 3 ∨ p % 3 = 2) → s.card ≤ 100000000000000 →
    (∑ p ∈ s, 1 / (p : ℚ)) < 2.945

/-- Compute the only possible last prime from the smaller primes. -/
def H2 : Prop := ∀ T : Finset ℕ, 100000000000000 ≤ T.card → Even T.card → 3 ∈ T →
    (∀ p ∈ T, p.Prime) → (∀ p ∈ T, ∀ r ∈ T, ¬ p ∣ r-1) →
    let N := ∏ r ∈ T, (r : ℤ)
    let A := ∏ r ∈ T, ((r : ℤ)-1)
    let B := A + ∑ r ∈ T, ∏ a ∈ T.erase r, (a : ℤ)
    let D := N - B % N
    let q := ((N-A) / D).toNat
    ¬ (D ∣ N-A ∧ q.Prime ∧ ∀ r ∈ T, r < q)

theorem adjoining_last_factor {N B C q : ℤ} (hC : 0 < C) (hCN : C < N) (hq : 0 < q) :
    N * q ∣ B * q + C ↔ C = q * (N - B % N) := by
  have hN : 0 < N := by omega
  have hdiv := Int.emod_add_mul_ediv B N
  constructor
  · rintro ⟨k, hk⟩
    have hgap : (k * N - B) * q = C := by linear_combination -hk
    have hpos : 0 < k * N - B := pos_of_mul_pos_left (hgap ▸ hC) hq.le
    have hlt : k * N - B < N := by
      nlinarith only [hgap, hCN, mul_nonneg hpos.le (show 0 ≤ q - 1 by omega)]
    have hfloor : B / N = k - 1 := (Int.ediv_eq_iff_of_pos hN).mpr
      ⟨by nlinarith, by nlinarith⟩
    rw [hfloor] at hdiv
    have hd : N - B % N = k * N - B := by linarith
    rw [hd, mul_comm q]
    exact hgap.symm
  · intro hc
    refine ⟨B / N + 1, ?_⟩
    linear_combination hc - q * hdiv

private lemma envelope_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x + Real.exp (-x) ≤ y + Real.exp (-y) := by
  have hx' : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x - y)) (Real.exp_nonneg (-x))
  rw [← Real.exp_add, show -x + (x - y) = -y by ring] at h
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hx')]

private lemma score_le {α : Type*} (s : Finset α) (w : α → ℝ)
    (hw : ∀ p ∈ s, w p ≤ 1) :
    (∑ p ∈ s, w p) + ∏ p ∈ s, (1 - w p) ≤
      (∑ p ∈ s, w p) + Real.exp (-(∑ p ∈ s, w p)) := by
  apply add_le_add_right
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod (fun p hp => sub_nonneg.mpr (hw p hp))
  intro p _
  linarith [Real.add_one_le_exp (-w p)]

private lemma score_threshold {α : Type*} (s : Finset α) (w : α → ℝ)
    {level boundary : ℝ} (hw0 : ∀ p ∈ s, 0 ≤ w p) (hw1 : ∀ p ∈ s, w p ≤ 1)
    (hs : level ≤ (∑ p ∈ s, w p) + ∏ p ∈ s, (1 - w p))
    (hb : boundary + Real.exp (-boundary) < level) : boundary < ∑ p ∈ s, w p := by
  by_contra! h
  exact (not_lt_of_ge (hs.trans ((score_le s w hw1).trans
    (envelope_mono (Finset.sum_nonneg hw0) h)))) hb

theorem sum_gt_at_three {α : Type*} (s : Finset α) (w : α → ℝ)
    (hw0 : ∀ p ∈ s, 0 ≤ w p) (hw1 : ∀ p ∈ s, w p ≤ 1)
    (h : 3 ≤ (∑ p ∈ s, w p) + ∏ p ∈ s, (1 - w p)) :
    2.945 < ∑ p ∈ s, w p := by
  apply score_threshold s w hw0 hw1 h
  have series := Real.sum_le_exp_of_nonneg (x := (2.945 : ℝ)) (by norm_num) 9
  norm_num [Finset.sum_range_succ, Nat.factorial] at series
  rw [Real.exp_neg]
  have hi : (Real.exp 2.945)⁻¹ < 0.055 := (inv_lt_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
  linarith


theorem score_eq_of_support_identity {s : Finset ℕ} (hprime : ∀ p ∈ s, p.Prime)
    {a : ℕ} (ha : (∏ p ∈ s, (p - 1)) + ∑ p ∈ s, ∏ q ∈ s.erase p, q = (∏ p ∈ s, p) * a) :
    (∑ r ∈ s, 1 / (r : ℚ)) + (∏ r ∈ s, (1 - 1 / (r : ℚ))) = (a : ℚ) := by
  let N := ∏ r ∈ s, (r : ℚ)
  have hN : N ≠ 0 := prod_ne_zero_iff.mpr (fun r hr => Nat.cast_ne_zero.mpr (hprime r hr).ne_zero)
  have hdel (p : ℕ) (hp : p ∈ s) : (1 / (p : ℚ)) * N = ∏ q ∈ s.erase p, (q : ℚ) := by
    have hn : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hprime p hp).ne_zero
    dsimp only [N]
    rw [← mul_prod_erase s (fun r => (r : ℚ)) hp]
    field_simp
  have hA : (∏ r ∈ s, (1 - 1 / (r : ℚ))) * N = ∏ p ∈ s, ((p - 1 : ℕ) : ℚ) := by
    unfold N
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have hn : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hprime p hp).ne_zero
    rw [Nat.cast_sub (hprime p hp).one_le, Nat.cast_one]
    field_simp
  apply mul_right_cancel₀ hN
  have hh := congrArg (fun n : ℕ => (n : ℚ)) ha
  push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_prod] at hh
  rw [add_mul, sum_mul, sum_congr rfl hdel, hA]
  dsimp only [N]
  simpa only [add_comm, mul_comm] using hh

theorem score_quotient_parity {s : Finset ℕ} (hs : s.Nonempty)
    (hodd : ∀ p ∈ s, Odd p) {k : ℕ}
    (hk : (∏ p ∈ s, (p-1)) + ∑ p ∈ s, ∏ r ∈ s.erase p, r = (∏ p ∈ s, p) * k) : k ≡ s.card [MOD 2] := by
  have hone (u : Finset ℕ) (hu : u ⊆ s) : (∏ p ∈ u, (p : ZMod 2)) = 1 :=
    (Finset.prod_congr rfl (fun p hp => (hodd p (hu hp)).natCast_zmod_two)).trans
      (Finset.prod_const_one)
  obtain ⟨p, hp⟩ := hs
  have hz : (∏ q ∈ s, ((q - 1 : ℕ) : ZMod 2)) = 0 := by
    have hp' : 1 ≤ p := by obtain ⟨t, ht⟩ := hodd p hp; omega
    rw [← Finset.mul_prod_erase s (fun q => ((q - 1 : ℕ) : ZMod 2)) hp,
      Nat.cast_sub hp', (hodd p hp).natCast_zmod_two, Nat.cast_one, sub_self, zero_mul]
  have h := congrArg (fun n : ℕ => (n : ZMod 2)) hk
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_prod, hz,
    hone s Subset.rfl, hone _ (erase_subset _ _), zero_add, one_mul, Finset.sum_const,
    nsmul_one] at h
  exact (ZMod.natCast_eq_natCast_iff ..).mp h.symm

theorem main : H1 → H2 → OMA.R_oeis_a000961_R1_H2_R1_H2_R1.H1 := by
  intro hsmall hlast S hsize hodd h3 hp hn hlarge hd
  obtain ⟨k,hk⟩ := hd
  have h2 : 2 ∉ S := fun h => hn 2 h 3 h3 (by decide)
  have ho (r : ℕ) (hr : r ∈ S) : Odd r := (hp r hr).odd_of_ne_two (fun e => h2 (e ▸ hr))
  have hres (r : ℕ) (hr : r ∈ S) : r=3 ∨ r%3=2 := by
    by_cases he : r=3
    · exact Or.inl he
    have hr0 : ¬ 3 ∣ r := fun h => he ((Nat.prime_dvd_prime_iff_eq (by decide) (hp r hr)).mp h).symm
    have hr1 := hn 3 h3 r hr
    have hrp := (hp r hr).pos
    exact Or.inr (by omega)
  by_cases hs : S.card ≤ 100000000000000
  · have upper := hsmall S hp h2 hres hs
    have hpos := Finset.prod_pos (s := S) (f := id) (fun r hr => (hp r hr).pos)
    rw [hk,mul_comm (∏ p ∈ S, p)] at hlarge
    have hk2 : 2 ≤ k := Nat.le_of_mul_le_mul_right hlarge hpos
    have hkmod := score_quotient_parity ⟨3,h3⟩ ho hk
    change k%2=S.card%2 at hkmod
    have hk3 : 3 ≤ k := by obtain ⟨j,hj⟩ := hodd; omega
    have hw1 (r : ℕ) (hr : r ∈ S) : 1/(r : ℝ) ≤ 1 :=
      (div_le_one (by exact_mod_cast (hp r hr).pos : (0 : ℝ) < r)).mpr
        (by exact_mod_cast (hp r hr).one_le)
    have he := score_eq_of_support_identity hp hk
    have he' : (∑ r ∈ S, 1/(r : ℝ))+(∏ r ∈ S, (1 - 1/(r : ℝ)))=k := by
      simpa using congrArg (fun a : ℚ => (a : ℝ)) he
    have lower := sum_gt_at_three S (fun r => 1/(r : ℝ))
      (fun r _ => by positivity) hw1 (by rw [he']; exact_mod_cast hk3)
    have upper' : (∑ r ∈ S, 1 / (r : ℝ)) < 2.945 := by
      simpa [Rat.cast_ofScientific] using (Rat.cast_lt (K := ℝ)).mpr upper
    exact (not_lt_of_ge lower.le) upper'
  · let q := S.max' ⟨3,h3⟩
    have hq : q ∈ S := max'_mem ..
    let T := S.erase q
    have hT (r : ℕ) (hr : r ∈ T) := mem_of_mem_erase hr
    have hrlt (r : ℕ) (hr : r ∈ T) : r < q :=
      lt_of_le_of_ne (le_max' S r (hT r hr)) (mem_erase.mp hr).1
    have hcard : T.card = S.card-1 := card_erase_of_mem hq
    have hq3 : 3 < q := by
      by_contra! h
      have hsub : S ⊆ range 4 := fun r hr => mem_range.mpr (by have := le_max' S r hr; change r ≤ q at this; omega)
      have hh := card_le_card hsub
      rw [card_range] at hh
      omega
    have ht3 : 3 ∈ T := mem_erase.mpr ⟨by omega,h3⟩
    have htprime (r : ℕ) (hr : r ∈ T) := hp r (hT r hr)
    have htEven : Even T.card := by
      obtain ⟨j,hj⟩ := hodd
      exact ⟨j,by omega⟩
    have excl := hlast T (by omega) htEven ht3 htprime
      (fun p hp r hr => hn p (hT p hp) r (hT r hr))
    let N := ∏ r ∈ T, (r : ℤ)
    let A := ∏ r ∈ T, ((r : ℤ)-1)
    let B := A + ∑ r ∈ T, ∏ a ∈ T.erase r, (a : ℤ)
    let D := N-B%N
    have hqt : q ∉ T := notMem_erase _ _
    have heq : S = insert q T := (insert_erase hq).symm
    have hA (r : ℕ) (hr : r ∈ T) : 0 < (r : ℤ)-1 := by
      have := (htprime r hr).two_le
      omega
    have hC : A < N := prod_lt_prod_of_nonempty hA (fun _ _ => by omega) ⟨3,ht3⟩
    have ha0 : 0 < A := prod_pos hA
    have castA : ((∏ a ∈ S, (a-1) : ℕ) : ℤ)=∏ a ∈ S, ((a : ℤ)-1) := by
      rw [Nat.cast_prod]
      exact prod_congr rfl fun a ha => by rw [Nat.cast_sub (hp a ha).one_le,Nat.cast_one]
    have eq := congrArg (fun n : ℕ => (n : ℤ)) hk
    push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_sum] at eq
    rw [castA] at eq
    push_cast only [Nat.cast_prod] at eq
    rw [heq,OMA.R_oeis_a000961_R1_H2_R1.deletion_sum_insert _ q hqt] at eq
    simp only [prod_insert hqt] at eq
    have hdiv : N*(q : ℤ) ∣ B*q+(N-A) := by
      refine ⟨k,?_⟩
      dsimp [N,A,B]
      linear_combination eq
    have hh : N-A=(q : ℤ)*D := (adjoining_last_factor (by omega) (by omega) (by omega)).mp hdiv
    have hD : D ≠ 0 := fun he => by rw [he,mul_zero] at hh; omega
    have hval : ((N-A)/D).toNat=q := by rw [hh,Int.mul_ediv_cancel _ hD,Int.toNat_natCast]
    change ¬ (D ∣ N-A ∧ ((N-A)/D).toNat.Prime ∧ ∀ r ∈ T, r < ((N-A)/D).toNat) at excl
    rw [hval] at excl
    exact excl ⟨⟨q,by rw [hh,mul_comm]⟩,hp q hq,hrlt⟩

end OMA.R_oeis_a000961_R1_H2_R1_H2_R1_H1_R1
