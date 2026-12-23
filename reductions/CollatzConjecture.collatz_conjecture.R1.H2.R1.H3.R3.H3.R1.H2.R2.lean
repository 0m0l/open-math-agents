import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! # A parameterized Farey bound for distinct Collatz cycle terms
The two odd residue classes modulo six telescope separately. A determinant-one
pair then gives a bound independent of how many times the cycle was traversed.
-/
open Function Finset CollatzConjecture
namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R2
private lemma gap18 (x : ℕ) (hx : 3 < x) :
    (3*x+1)^18 * (x-3) ≤ (3*x)^18 * (x+3) := by
  apply Nat.le_of_sub_eq_zero
  generalize hz : x - 3 = z
  have h : x = z + 3 := by omega
  rw [h, Nat.sub_eq_zero_iff_le]
  ring_nf
  omega

private lemma spaced18 (r : ℕ) (S : Finset ℕ) (m : ℕ) (hm : 3 < m)
    (hs : ∀ x ∈ S, m ≤ x ∧ x % 6 = r) :
    (∏ x ∈ S, (3*x+1)^18) * (m-3) ≤
      (∏ x ∈ S, (3*x)^18) * (m-3 + 6*S.card) := by
  induction S using Finset.strongInductionOn generalizing m with
  | _ S ih =>
    by_cases h : S.Nonempty
    · let a := S.min' h
      have ha := hs a (S.min'_mem h)
      have ht := ih (S.erase a) (erase_ssubset (S.min'_mem h)) (m+6) (by omega) (by
        intro x hx
        obtain ⟨hne,hx⟩ := mem_erase.mp hx
        have hh : a ≤ x := S.min'_le x hx
        have := hs x hx
        omega)
      have hg : (3*a+1)^18 * (m-3) ≤ (3*a)^18 * (m+6-3) := by
        have h1 := gap18 a (by omega)
        have h2 := Nat.mul_le_mul_right ((3*a+1)^18 - (3*a)^18) (show m-3 ≤ a-3 by omega)
        have h3 : (3*a)^18 ≤ (3*a+1)^18 := Nat.pow_le_pow_left (by omega) _
        rw [Nat.mul_sub, Nat.mul_sub] at h2
        have ha1 := Nat.mul_le_mul_left (m-3) h3
        have ha2 := Nat.mul_le_mul_left (a-3) h3
        rw [mul_comm (m-3), mul_comm (m-3), mul_comm (a-3), mul_comm (a-3)] at h2
        have h4 : a+3 = a-3+6 := by omega
        rw [h4, Nat.mul_add] at h1
        rw [show m+6-3=m-3+6 by omega, Nat.mul_add]
        omega
      have hc : (S.erase a).card + 1 = S.card := card_erase_add_one (S.min'_mem h)
      rw [← mul_prod_erase S (fun x => (3*x+1)^18) (S.min'_mem h),
          ← mul_prod_erase S (fun x => (3*x)^18) (S.min'_mem h)]
      change (3*a+1)^18 * _ * _ ≤ (3*a)^18 * _ * _
      rw [mul_right_comm, mul_assoc ((3*a)^18), show m-3+6*S.card=m+6-3+6*(S.erase a).card by omega]
      refine (Nat.mul_le_mul_right _ hg).trans ?_
      rw [mul_assoc, mul_comm (m+6-3)]
      exact Nat.mul_le_mul_left _ ht
    · simp [not_nonempty_iff_eq_empty.mp h]

private lemma balance (u a b : ℕ) :
    (u+6*a)*(u+6*b) ≤ (u+3*(a+b))^2 := by
  rcases le_total a b with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    ring_nf
    omega
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    ring_nf
    omega

private lemma spaced9 (S : Finset ℕ) (m : ℕ) (hm : 3 < m)
    (hs : ∀ x ∈ S, m ≤ x ∧ x % 2 = 1 ∧ x % 3 ≠ 0) :
    (∏ x ∈ S, (3*x+1)^9) * (m-3) ≤
      (∏ x ∈ S, (3*x)^9) * (m-3 + 3*S.card) := by
  let A := S.filter fun x => x%6=1
  let B := S.filter fun x => ¬x%6=1
  have hA := spaced18 1 A m hm (by
    intro x hx
    obtain ⟨h,h'⟩ := mem_filter.mp hx
    exact ⟨(hs x h).1,h'⟩)
  have hB := spaced18 5 B m hm (by
    intro x hx
    obtain ⟨h,h'⟩ := mem_filter.mp hx
    have := hs x h
    omega)
  have hc : A.card + B.card = S.card := card_filter_add_card_filter_not (fun x => x%6=1)
  have h := Nat.mul_le_mul hA hB
  rw [mul_mul_mul_comm, mul_mul_mul_comm _ (m-3+6*A.card)] at h
  have hp (f : ℕ → ℕ) : (∏ x ∈ A, f x) * (∏ x ∈ B, f x) = ∏ x ∈ S, f x :=
    prod_filter_mul_prod_filter_not S (fun x => x%6=1) f
  rw [hp (fun x => (3*x+1)^18), hp (fun x => (3*x)^18)] at h
  have h' := h.trans (Nat.mul_le_mul_left _ (balance (m-3) A.card B.card))
  rw [hc, ← sq, prod_pow, prod_pow, show 18=9*2 by decide, pow_mul, pow_mul, ← mul_pow, ← mul_pow] at h'
  rw [prod_pow,prod_pow]
  exact le_of_not_gt (fun hn => (Nat.not_le_of_gt (Nat.pow_lt_pow_left hn (by decide : 2 ≠ 0))) h')

private lemma avoidThree (S : Finset ℕ) (hi : S.image collatzStep = S)
    (hs : ∀ x ∈ S, 0 < x) : ∀ x ∈ S, x%3 ≠ 0 := by
  intro x hx he
  let T := S.filter fun z => z%3=0
  have ht : T.Nonempty := ⟨x,mem_filter.mpr ⟨hx,he⟩⟩
  let a := T.max' ht
  obtain ⟨ha,h3⟩ := mem_filter.mp (show a ∈ T from T.max'_mem ht)
  have hp := hs a ha
  have him : a ∈ S.image collatzStep := hi.symm ▸ ha
  obtain ⟨y,hy,heq⟩ := mem_image.mp him
  unfold collatzStep at heq
  split at heq
  · rename_i h
    rw [Nat.even_iff] at h
    have hyt : y ∈ T := mem_filter.mpr ⟨hy, by omega⟩
    have : y ≤ a := T.le_max' y hyt
    omega
  · omega


theorem cycle_bound (S : Finset ℕ) (m : ℕ) (hm : 3 < m)
    (hnon : S.Nonempty) (hs : ∀ x ∈ S, m ≤ x) (hi : S.image collatzStep = S) :
    let O := S.filter (fun x => x % 2 = 1)
    let E := S.filter (fun x => ¬ x % 2 = 1)
    3^O.card < 2^E.card ∧ (2^E.card)^9 * (m-3) ≤ (3^O.card)^9 * (m-3+3*O.card) := by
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
  have hp : 0 < ∏ x ∈ S, x := Finset.prod_pos fun x hx => by have := hs x hx; omega
  have heq : (∏ x ∈ O, (3*x+1)) * (∏ x ∈ E, x) = 2^E.card * (∏ x ∈ S, x) := by
    rw [← ho, ← he, mul_left_comm, ← hprod]
    exact congrArg _ (prod_filter_mul_prod_filter_not S (fun x => x % 2 = 1) collatzStep)
  have h3 := avoidThree S hi (by intro x hx; have := hs x hx; omega)
  have hg := spaced9 O m hm (fun x hx => ⟨hs x (mem_filter.mp hx).1, (mem_filter.mp hx).2, h3 x (mem_filter.mp hx).1⟩)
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
      by have := hs x (mem_filter.mp hx).1; omega
    have hl := Nat.mul_lt_mul_of_pos_right hlt hpE
    rw [heq, prod_mul_distrib, prod_const, mul_assoc, hall] at hl
    exact Nat.lt_of_mul_lt_mul_right hl
  have h := Nat.mul_le_mul_right ((∏ x ∈ E, x)^9) hg
  rw [mul_right_comm, mul_right_comm _ (m-3+3*O.card), ← mul_pow, ← mul_pow,
      heq, mul_assoc, hall, mul_pow, mul_pow, mul_comm ((2^E.card)^9), mul_comm ((3^O.card)^9),
      mul_assoc, mul_assoc ((∏ x ∈ S, x)^9)] at h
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

private lemma linBound (M o : ℕ) :
    (M+3*o)*M^o ≤ M*(M+3)^o := by
  induction o with
  | zero => simp
  | succ o ih =>
    rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    refine le_trans ?_ (Nat.mul_le_mul_right (M+3) ih)
    rw [mul_right_comm, mul_right_comm _ _ (M+3)]
    apply Nat.mul_le_mul_right
    ring_nf
    omega

theorem arithmetic (M n o e a b c d : ℕ) (hm : 0 < M) (hb : 0 < b) (hd : 0 < d)
    (det : a*d = b*c+1) (low : 2^c ≤ (3:ℕ)^d)
    (hc : (3^b)^9 * (M+3)^b < (2^a)^9 * M^b) (hn : (M+3) ≤ n) (hl : 3^o < 2^e)
    (hu : (2^e)^9 * (n-3) ≤ (3^o)^9 * (n-3+3*o)) : b+d ≤ o := by
  have h1 : c*o < d*e := by
    have ht : (2:ℕ)^(c*o) < 2^(e*d) := by
      rw [pow_mul, pow_mul]
      refine lt_of_le_of_lt (Nat.pow_le_pow_left low o) ?_
      rw [← pow_mul, Nat.mul_comm d, pow_mul]
      exact Nat.pow_lt_pow_left hl hd.ne'
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ht
    rwa [Nat.mul_comm e] at this
  have h2 : b*e < a*o := by
    by_contra h
    have he : a*o ≤ b*e := by omega
    have ho : 0 < o := by
      by_contra hz
      have : o = 0 := by omega
      subst o
      simp only [pow_zero, one_pow, mul_zero, add_zero, one_mul] at hu hl
      have hh : 1 < (2^e)^9 := Nat.one_lt_pow (by decide) hl
      have := Nat.mul_lt_mul_of_pos_right hh (show 0 < n-3 by omega)
      omega
    have hp : (3^o)^9 * (M+3)^o < (2^e)^9 * (M:ℕ)^o := by
      apply (Nat.pow_lt_pow_iff_left hb.ne').mp
      rw [mul_pow, mul_pow]
      have hh := Nat.pow_lt_pow_left hc ho.ne'
      rw [mul_pow, mul_pow] at hh
      simp only [← pow_mul] at hh ⊢
      rw [show o*9*b=b*9*o by ring, show o*b=b*o by ring]
      refine hh.trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ?_))
      simpa only [Nat.mul_right_comm, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using Nat.mul_le_mul_left 9 he
    have ha : (2^e)^9 * M ≤ (3^o)^9 * (M+3*o) := by
      have hh := Nat.pow_le_pow_left hl.le 9
      have hsub := Nat.mul_le_mul_right ((n-3)-M) hh
      have hx : n-3 = M + (n-3-M) := by omega
      rw [hx, Nat.add_right_comm M, Nat.mul_add, Nat.mul_add _ (M+3*o)] at hu
      exact Nat.le_of_add_le_add_right (hu.trans (Nat.add_le_add_left hsub ((3^o)^9*(M+3*o))))
    have ht := Nat.mul_le_mul_right (M^o) ha
    rw [mul_assoc _ (M+3*o)] at ht
    have hb := ht.trans (Nat.mul_le_mul_left _ (linBound M o))
    rw [mul_right_comm, ← mul_assoc, mul_right_comm _ M] at hb
    exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right hp hm)) hb
  have u := Nat.mul_le_mul_left d h2
  have v := Nat.mul_le_mul_left b h1
  have heq : d*(a*o) = b*(c*o)+o := by
    rw [← Nat.mul_assoc, Nat.mul_comm d a, det, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  rw [Nat.mul_succ] at u v
  rw [Nat.mul_left_comm d b e,heq] at u
  omega

def H1 : Prop :=
  ∀ n k o e : ℕ,
    350000 ≤ n → n < 80497519 →
    n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ) →
    1636 ≤ o → 2593 ≤ e → 4229 ≤ k → o + e = k →
    1054 * o < 665 * e →
    971 * e < 1539 * o →
    3 ^ o < 2 ^ e →
    2 ^ e * n ^ o ≤ (3 * n + 1) ^ o →
    collatzStep^[k] n = n →
    ∃ i : ℕ, collatzStep^[i] n < n

def H2 : Prop :=
  ∀ n k o e : ℕ,
    80497519 ≤ n →
    n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ) →
    1636 ≤ o → 2593 ≤ e → 4229 ≤ k → o + e = k →
    1054 * o < 665 * e →
    971 * e < 1539 * o →
    3 ^ o < 2 ^ e →
    2 ^ e * n ^ o ≤ (3 * n + 1) ^ o →
    collatzStep^[k] n = n →
    let S := (range k).image (fun i => collatzStep^[i] n)
    let O := (S.filter (fun x => x % 2 = 1)).card
    let E := (S.filter (fun x => ¬ x % 2 = 1)).card
    15601 ≤ O → 3^O < 2^E →
    (2^E)^9 * (n-3) ≤ (3^O)^9 * (n-3+3*O) →
    ∃ i : ℕ, collatzStep^[i] n < n

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1.H2 := by
  intro small large n k o e hn hr ho he hk hsum hf hg hl hu hcyc
  by_cases cut : n < 80497519
  · exact small n k o e hn cut hr ho he hk hsum hf hg hl hu hcyc
  have hlarge : 80497519 ≤ n := by omega
  by_contra hbad
  let S := (range k).image (fun i => collatzStep^[i] n)
  have hs : ∀ x ∈ S, n ≤ x := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact le_of_not_gt (fun hi => hbad ⟨i,hi⟩)
  have hne : S.Nonempty := ⟨n, mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩⟩
  have hb := cycle_bound S n (by omega) hne hs (orbit_invariant n k (by omega) hcyc)
  have hcount := arithmetic 80497516 n _ _ 23673 14936 1054 665 (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) hlarge hb.1 hb.2
  exact hbad (large n k o e hlarge hr ho he hk hsum hf hg hl hu hcyc hcount hb.1 hb.2)

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R2
