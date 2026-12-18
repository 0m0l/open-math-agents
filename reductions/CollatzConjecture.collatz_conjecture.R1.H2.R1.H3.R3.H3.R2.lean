import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! # A sixth-power bound using the distinct odd values of a Collatz cycle

The exponent six reflects spacing two between odd values. Multiplying over the
image removes repetitions even if the given return time is not primitive.
-/
open Function Finset CollatzConjecture
namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R2

private lemma gap (x : ℕ) (hx : 1 < x) :
    (3*x+1)^6 * (x-1) ≤ (3*x)^6 * (x+1) := by
  apply Nat.le_of_sub_eq_zero
  generalize hz : x - 1 = z
  have h : x = z + 1 := by omega
  rw [h, Nat.sub_eq_zero_iff_le]
  ring_nf
  omega

private lemma spaced (S : Finset ℕ) (m : ℕ) (hm : 1 < m)
    (hs : ∀ x ∈ S, m ≤ x ∧ x % 2 = 1) :
    (∏ x ∈ S, (3*x+1)^6) * (m-1) ≤
      (∏ x ∈ S, (3*x)^6) * (m-1 + 2*S.card) := by
  induction S using Finset.strongInductionOn generalizing m with
  | _ S ih =>
    by_cases h : S.Nonempty
    · let a := S.min' h
      have ha := hs a (S.min'_mem h)
      have ht := ih (S.erase a) (erase_ssubset (S.min'_mem h)) (m+2) (by omega) (by
        intro x hx
        obtain ⟨hne,hx⟩ := mem_erase.mp hx
        have hh : a ≤ x := S.min'_le x hx
        have := hs x hx
        omega)
      have hg : (3*a+1)^6 * (m-1) ≤ (3*a)^6 * (m+2-1) := by
        have h1 := gap a (by omega)
        have h2 := Nat.mul_le_mul_right ((3*a+1)^6 - (3*a)^6) (show m-1 ≤ a-1 by omega)
        have h3 : (3*a)^6 ≤ (3*a+1)^6 := Nat.pow_le_pow_left (by omega) _
        rw [Nat.mul_sub, Nat.mul_sub] at h2
        have ha1 := Nat.mul_le_mul_left (m-1) h3
        have ha2 := Nat.mul_le_mul_left (a-1) h3
        rw [mul_comm (m-1), mul_comm (m-1), mul_comm (a-1), mul_comm (a-1)] at h2
        have h4 : a+1 = a-1+2 := by omega
        rw [h4, Nat.mul_add] at h1
        rw [show m+2-1=m-1+2 by omega, Nat.mul_add]
        omega
      have hc : (S.erase a).card + 1 = S.card := card_erase_add_one (S.min'_mem h)
      rw [← mul_prod_erase S (fun x => (3*x+1)^6) (S.min'_mem h),
          ← mul_prod_erase S (fun x => (3*x)^6) (S.min'_mem h)]
      change (3*a+1)^6 * _ * _ ≤ (3*a)^6 * _ * _
      rw [mul_right_comm, mul_assoc ((3*a)^6), show m-1+2*S.card=m+2-1+2*(S.erase a).card by omega]
      refine (Nat.mul_le_mul_right _ hg).trans ?_
      rw [mul_assoc, mul_comm (m+2-1)]
      exact Nat.mul_le_mul_left _ ht
    · simp [not_nonempty_iff_eq_empty.mp h]

theorem cycle_bound (S : Finset ℕ) (m : ℕ) (hm : 1 < m)
    (hnon : S.Nonempty) (hs : ∀ x ∈ S, m ≤ x) (hi : S.image collatzStep = S) :
    let O := S.filter (fun x => x % 2 = 1)
    let E := S.filter (fun x => ¬ x % 2 = 1)
    3^O.card < 2^E.card ∧ (2^E.card)^6 * (m-1) ≤ (3^O.card)^6 * (m-1+2*O.card) := by
  intro O E
  have hprod : (∏ x ∈ S, collatzStep x) = ∏ x ∈ S, x := by
    have hi' : Set.InjOn collatzStep S := injOn_of_card_image_eq (by rw [hi])
    simpa only [hi] using (prod_image (f := fun x => x) hi').symm
  have ho : (∏ x ∈ O, collatzStep x) = ∏ x ∈ O, (3*x+1) := by
    apply prod_congr rfl
    intro x hx
    have := (mem_filter.mp hx).2
    exact if_neg (by rw [Nat.even_iff]; omega)
  have he : 2^E.card * (∏ x ∈ E, collatzStep x) = ∏ x ∈ E, x := by
    rw [← prod_const, ← prod_mul_distrib]
    apply prod_congr rfl
    intro x hx
    have := (mem_filter.mp hx).2
    unfold collatzStep
    rw [if_pos (show Even x by rw [Nat.even_iff]; omega)]
    omega
  have hp : 0 < ∏ x ∈ S, x := Finset.prod_pos fun x hx => lt_trans Nat.zero_lt_one (hm.trans_le (hs x hx))
  have heq : (∏ x ∈ O, (3*x+1)) * (∏ x ∈ E, x) = 2^E.card * (∏ x ∈ S, x) := by
    rw [← ho, ← he, mul_left_comm, ← hprod]
    exact congrArg _ (prod_filter_mul_prod_filter_not S (fun x => x % 2 = 1) collatzStep)
  have hg := spaced O m hm (fun x hx => ⟨hs x (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩)
  rw [prod_pow, prod_pow, prod_mul_distrib, prod_const] at hg
  have hall : (∏ x ∈ O, x) * (∏ x ∈ E, x) = ∏ x ∈ S, x :=
    prod_filter_mul_prod_filter_not S (fun x => x % 2 = 1) (fun x => x)
  constructor
  · have hne : O.Nonempty := by
      by_contra hem
      have hzero : O = ∅ := not_nonempty_iff_eq_empty.mp hem
      have hE : E.Nonempty := by
        obtain ⟨x,hx⟩ := hnon
        exact ⟨x, mem_filter.mpr ⟨hx, fun hh => hem ⟨x, mem_filter.mpr ⟨hx,hh⟩⟩⟩⟩
      rw [hzero, prod_empty, one_mul] at hall heq
      rw [hall] at heq
      have hbad : 1 * (∏ x ∈ S, x) < 2^E.card * (∏ x ∈ S, x) :=
        Nat.mul_lt_mul_of_pos_right (Nat.one_lt_two_pow (by exact (card_pos.mpr hE).ne')) hp
      rw [← heq, one_mul] at hbad
      omega
    have hlt : (∏ x ∈ O, 3*x) < ∏ x ∈ O, (3*x+1) := by
      apply prod_lt_prod_of_nonempty _ (fun x _ => Nat.lt_succ_self _) hne
      intro x hx
      have := hs x (mem_filter.mp hx).1
      omega
    have hpE : 0 < ∏ x ∈ E, x := Finset.prod_pos fun x hx =>
      lt_trans Nat.zero_lt_one (hm.trans_le (hs x (mem_filter.mp hx).1))
    have hl := Nat.mul_lt_mul_of_pos_right hlt hpE
    rw [heq, prod_mul_distrib, prod_const, mul_assoc, hall] at hl
    exact Nat.lt_of_mul_lt_mul_right hl
  have h := Nat.mul_le_mul_right ((∏ x ∈ E, x)^6) hg
  rw [mul_right_comm, mul_right_comm _ (m-1+2*O.card), ← mul_pow, ← mul_pow,
      heq, mul_assoc, hall, mul_pow, mul_pow, mul_comm ((2^E.card)^6), mul_comm ((3^O.card)^6),
      mul_assoc, mul_assoc ((∏ x ∈ S, x)^6)] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos hp)

lemma orbit_invariant (n k : ℕ) (hk : 0 < k) (hr : collatzStep^[k] n = n) :
    let S := (range k).image (fun i => collatzStep^[i] n)
    S.image collatzStep = S := by
  intro S
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have := mem_range.mp hi
    rw [← iterate_succ_apply' collatzStep]
    by_cases he : i.succ = k
    · rw [he, hr]
      exact mem_image.mpr ⟨0, mem_range.mpr hk, rfl⟩
    exact mem_image.mpr ⟨i+1, mem_range.mpr (by omega), rfl⟩
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := mem_range.mp hi
    cases i with
    | zero =>
      refine mem_image.mpr ⟨_, mem_image.mpr ⟨k-1,mem_range.mpr (by omega),rfl⟩, ?_⟩
      rw [← iterate_succ_apply' collatzStep, show (k-1).succ=k by omega,hr,iterate_zero_apply]
    | succ i =>
      exact mem_image.mpr ⟨_,mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩,
        (iterate_succ_apply' _ _ _).symm⟩

def H1 : Prop :=
  ∀ n O E : ℕ, 100000 ≤ n → 3^O < 2^E →
    (2^E)^6 * (n-1) ≤ (3^O)^6 * (n-1+2*O) → 971 ≤ O

def H2 : Prop :=
  ∀ n k o e : ℕ,
    100000 ≤ n →
    n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ) →
    971 ≤ o → 1539 ≤ e → 2510 ≤ k → o + e = k →
    3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o →
    collatzStep^[k] n = n →
    let S := (range k).image (fun i => collatzStep^[i] n)
    let O := (S.filter (fun x => x % 2 = 1)).card
    let E := (S.filter (fun x => ¬ x % 2 = 1)).card
    971 ≤ O → 3^O < 2^E →
    (2^E)^6 * (n-1) ≤ (3^O)^6 * (n-1+2*O) →
    ∃ i : ℕ, collatzStep^[i] n < n

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3.H3 := by
  intro har h n k o e hn hr ho he hk hsum hl hu hcyc
  by_contra hbad
  let S := (range k).image (fun i => collatzStep^[i] n)
  have hs : ∀ x ∈ S, n ≤ x := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact le_of_not_gt (fun hi => hbad ⟨i,hi⟩)
  have hne : S.Nonempty := ⟨n, mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩⟩
  have hb := cycle_bound S n (by omega) hne hs (orbit_invariant n k (by omega) hcyc)
  exact hbad (h n k o e hn hr ho he hk hsum hl hu hcyc (har n _ _ hn hb.1 hb.2) hb.1 hb.2)

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R2
