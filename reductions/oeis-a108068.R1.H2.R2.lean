import OMAReductions.R_oeis_a108068_R1
import Mathlib

/-!
# A108068. A binomial sieve for chains of equal factorial products

Use the interior-pair count from @YevhenDiachenko0's proof of the first step
of @John-A-McMahon's split. The new part concerns the shape of the chain.
For an exchange (a,b) → (c,d), put h = c-a and k = b-d. Then h > k and
the positive excess r = h-k is the increase in the sum of the two binary
digit weights. More generally the digit drift is independent of prime base.
The slopes h/k strictly decrease. These facts follow from integer powers
and Legendre's formula. Cancelling k! leaves the much shorter product
(k+1)...(k+r) times C(c,h). Its prime valuations have to fit Kummer's
bound for C(b,k), even for nonadjacent links. This bounds the length of
any chain in terms of its largest index.

The two open steps ask for a failed adjacent binomial test in a screened
triple starting at the unit index, or in a screened interior quadruple.
The screen uses only the indices. No common product is an input.
-/

namespace OMA.R_oeis_a108068_R1_H2_R2

open Finset OMA.S_oeis_a108068
open scoped Classical

theorem reverse_order {a b c d : ℕ} (ha : 0 < a) (hac : a < c)
    (he : a.factorial * b.factorial = c.factorial * d.factorial) : d < b := by
  by_contra! h
  exact (Nat.mul_lt_mul_of_lt_of_le (Nat.factorial_lt_of_lt ha hac)
    (Nat.factorial_le h) (Nat.factorial_pos d)).ne he

/-- Each step exchanges two disjoint intervals of consecutive factors. -/
theorem exchange {a b c d : ℕ} (hac : a ≤ c) (hdb : d ≤ b)
    (he : a.factorial * b.factorial = c.factorial * d.factorial) :
    (a+1).ascFactorial (c-a) = (d+1).ascFactorial (b-d) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.factorial_pos a) (Nat.factorial_pos d))
  rw [mul_right_comm, Nat.factorial_mul_ascFactorial, Nat.add_sub_of_le hac,
    mul_assoc, Nat.factorial_mul_ascFactorial, Nat.add_sub_of_le hdb, he]

theorem power_window {a b c d : ℕ} (ha : 0 < a) (hac : a < c)
    (he : a.factorial * b.factorial = c.factorial * d.factorial) :
    d ^ (b-d) < c ^ (c-a) ∧ a ^ (c-a) < b ^ (b-d) := by
  have hdb := reverse_order ha hac he
  have eq := exchange hac.le hdb.le he
  have h1 := Nat.ascFactorial_le_pow_add a (c-a)
  have h2 := Nat.ascFactorial_le_pow_add d (b-d)
  rw [Nat.add_sub_of_le hac.le] at h1
  rw [Nat.add_sub_of_le hdb.le] at h2
  constructor
  · exact (Nat.pow_lt_pow_left (Nat.lt_succ_self d) (by omega : b-d ≠ 0)).trans_le
      ((Nat.pow_succ_le_ascFactorial (d+1) _).trans (eq ▸ h1))
  · exact (Nat.pow_lt_pow_left (Nat.lt_succ_self a) (by omega : c-a ≠ 0)).trans_le
      ((Nat.pow_succ_le_ascFactorial (a+1) _).trans (eq.symm ▸ h2))

theorem longer_left {a b c d : ℕ} (ha : 0 < a) (hac : a < c) (hcd : c ≤ d)
    (he : a.factorial * b.factorial = c.factorial * d.factorial) : b-d < c-a := by
  by_contra! h
  exact (power_window ha hac he).1.not_ge
    ((Nat.pow_le_pow_right (ha.trans hac) h).trans (Nat.pow_le_pow_left hcd _))

/-- Strict ordering of rational slopes, using integer powers at the middle pair. -/
theorem curvature {a b c d e f : ℕ} (ha : 0 < a) (hac : a < c) (hce : c < e)
    (he₁ : a.factorial * b.factorial = c.factorial * d.factorial)
    (he₂ : c.factorial * d.factorial = e.factorial * f.factorial) :
    (e-c) * (b-d) < (c-a) * (d-f) := by
  have hdb := reverse_order ha hac he₁
  have hfd := reverse_order (ha.trans hac) hce he₂
  have h := Nat.pow_lt_pow_left (power_window ha hac he₁).1 (by omega : d-f ≠ 0)
  have g := Nat.pow_lt_pow_left (power_window (ha.trans hac) hce he₂).2 (by omega : b-d ≠ 0)
  rw [← pow_mul, ← pow_mul] at h g
  rw [mul_comm (d-f) (b-d)] at g
  by_contra! bad
  exact (g.trans h).not_ge (Nat.pow_le_pow_right (ha.trans hac) bad)

/-- Legendre's formula turns the excess length into the same digit drift in every prime base. -/
theorem digit_drift {a b c d : ℕ}
    (he : a.factorial * b.factorial = c.factorial * d.factorial)
    {p : ℕ} (hp : p.Prime) :
    a + b + (p.digits c).sum + (p.digits d).sum =
      c + d + (p.digits a).sum + (p.digits b).sum := by
  have leg (x : ℕ) : (p-1) * x.factorial.factorization p + (p.digits x).sum = x := by
    rw [Nat.sub_one_mul_factorization_factorial hp, Nat.sub_add_cancel (Nat.digit_sum_le p x)]
  have hv := congrArg (fun x : ℕ => (p-1) * x.factorization p) he
  simp only [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    Finsupp.add_apply, mul_add] at hv
  have := leg a
  have := leg b
  have := leg c
  have := leg d
  omega

/-- Only the excess length survives after cancelling the common gap factorial. -/
theorem binomial_step {a b c d : ℕ} (ha : 0 < a) (hac : a < c) (hcd : c ≤ d)
    (he : a.factorial * b.factorial = c.factorial * d.factorial) :
    b.choose (b-d) = (b-d+1).ascFactorial (c-a-(b-d)) * c.choose (c-a) := by
  have hdb := reverse_order ha hac he
  have hlen := longer_left ha hac hcd he
  have h := exchange hac.le hdb.le he
  rw [Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.add_sub_of_le hac.le, Nat.add_sub_of_le hdb.le] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (b-d))
  rw [← mul_assoc, Nat.factorial_mul_ascFactorial, Nat.add_sub_of_le hlen.le, h]

/-- In particular, the excess factorial divides the binomial on the descending side. -/
theorem excess_dvd {a b c d : ℕ} (ha : 0 < a) (hac : a < c) (hcd : c ≤ d)
    (he : a.factorial * b.factorial = c.factorial * d.factorial) :
    (c-a-(b-d)).factorial ∣ b.choose (b-d) := by
  rw [binomial_step ha hac hcd he]
  exact dvd_mul_of_dvd_left (Nat.factorial_dvd_ascFactorial _ _) _

/-- Kummer bounds every prime power in the excess factorial by the top index. -/
theorem valuation_budget {a b c d : ℕ} (ha : 0 < a) (hac : a < c) (hcd : c ≤ d)
    (he : a.factorial * b.factorial = c.factorial * d.factorial) (p : ℕ) :
    (c-a-(b-d)).factorial.factorization p ≤ Nat.log p b := by
  have hn := (Nat.choose_pos (Nat.sub_le b d)).ne'
  have hf := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) hn).mpr
    (excess_dvd ha hac hcd he)
  exact (hf p).trans Nat.factorization_choose_le_log

theorem excess_budget {a b c d : ℕ} (ha : 0 < a) (hac : a < c) (hcd : c ≤ d)
    (he : a.factorial * b.factorial = c.factorial * d.factorial) :
    c-a-(b-d) ≤ 2 * Nat.log 2 b + 1 := by
  let r := c-a-(b-d)
  have hl : 2 * (r/2) ≤ r := by omega
  have hv := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
    (Nat.factorial_ne_zero _)).mpr (Nat.factorial_dvd_factorial hl) 2
  rw [Nat.factorization_factorial_mul Nat.prime_two] at hv
  have hk := valuation_budget ha hac hcd he 2
  change r.factorial.factorization 2 ≤ _ at hk
  change r ≤ _
  omega

/-- Strict increase of the sum of binary digit weights along a collision chain. -/
theorem weight_strict {a b c d : ℕ} (ha : 0 < a) (hac : a < c) (hcd : c ≤ d)
    (he : a.factorial * b.factorial = c.factorial * d.factorial) :
    (Nat.digits 2 a).sum + (Nat.digits 2 b).sum <
      (Nat.digits 2 c).sum + (Nat.digits 2 d).sum := by
  have := digit_drift he Nat.prime_two
  have := longer_left ha hac hcd he
  omega

/-- A chain of length m+1 must fit its m positive increments in one endpoint budget. -/
theorem chain_budget {m : ℕ} (A B : Fin (m+1) → ℕ)
    (ha : StrictMono A) (hb : StrictAnti B)
    (hs : ∀ i, 0 < A i ∧ A i ≤ B i)
    (he : ∀ i j, (A i).factorial * (B i).factorial = (A j).factorial * (B j).factorial) :
    m ≤ 2 * Nat.log 2 (B 0) + 1 := by
  have h (i : Fin (m+1)) : i.val + (A 0 + B 0) ≤ A i + B i := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have hl : i.castSucc < i.succ := by simp
      have := longer_left (hs _).1 (ha hl) (hs _).2 (he _ _)
      have := hb hl
      simp only [Fin.val_castSucc, Fin.val_succ] at ih ⊢
      omega
  by_cases hm : m = 0
  · omega
  have hlast : (0 : Fin (m+1)) < Fin.last m := by
    change 0 < m
    omega
  have := excess_budget (hs _).1 (ha hlast) (hs _).2 (he _ _)
  have := hb hlast
  have hh := h (Fin.last m)
  rw [Fin.val_last] at hh
  omega

/-- Kummer's budget is shared by both factors, including the smaller row. -/
theorem shared_budget {a b c d : ℕ} (ha : 0 < a) (hac : a < c) (hcd : c ≤ d)
    (he : a.factorial * b.factorial = c.factorial * d.factorial) (p : ℕ) :
    (c-a-(b-d)).factorial.factorization p + (c.choose (c-a)).factorization p ≤
      Nat.log p b := by
  have hd : (c-a-(b-d)).factorial * c.choose (c-a) ∣ b.choose (b-d) := by
    rw [binomial_step ha hac hcd he]
    exact Nat.mul_dvd_mul_right (Nat.factorial_dvd_ascFactorial _ _) _
  have hx := (Nat.choose_pos (Nat.sub_le c a)).ne'
  have hm := (Nat.factorization_le_iff_dvd
    (mul_ne_zero (Nat.factorial_ne_zero _) hx) (Nat.choose_pos (Nat.sub_le b d)).ne').mpr hd p
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) hx, Finsupp.add_apply] at hm
  exact hm.trans Nat.factorization_choose_le_log

theorem chain_screen {m n : ℕ} {A B : Fin m → ℕ} (ha : StrictMono A)
    (hs : ∀ i, 0 < A i ∧ A i ≤ B i ∧ (A i).factorial * (B i).factorial = n) :
    StrictAnti B ∧
    (∀ i j, i < j →
      let h := A j - A i
      let k := B i - B j
      let r := ((Nat.digits 2 (A j)).sum + (Nat.digits 2 (B j)).sum) -
        ((Nat.digits 2 (A i)).sum + (Nat.digits 2 (B i)).sum)
      0 < r ∧ h = k+r ∧ r ≤ 2 * Nat.log 2 (B i) + 1 ∧
        (B j)^k < (A j)^h ∧ (A i)^h < (B i)^k ∧
        ∀ p : ℕ, r.factorial.factorization p + ((A j).choose h).factorization p ≤
          Nat.log p (B i)) ∧
    (∀ i j l, i < j → j < l →
      (A l - A j) * (B i - B j) < (A j - A i) * (B j - B l)) := by
  have he (i j : Fin m) := (hs i).2.2.trans (hs j).2.2.symm
  refine ⟨fun i j ij => reverse_order (hs i).1 (ha ij) (he i j), ?_, ?_⟩
  · intro i j ij
    dsimp only
    have hp := (hs i).1
    have hq := (hs j).2.1
    have h := ha ij
    have hd := digit_drift (he i j) Nat.prime_two
    have hr := weight_strict hp h hq (he i j)
    have hb := reverse_order hp h (he i j)
    have hw := power_window hp h (he i j)
    have eq : ((Nat.digits 2 (A j)).sum + (Nat.digits 2 (B j)).sum) -
        ((Nat.digits 2 (A i)).sum + (Nat.digits 2 (B i)).sum) =
        A j - A i - (B i - B j) := by omega
    rw [eq]
    exact ⟨by omega, by omega, excess_budget hp h hq (he i j), hw.1, hw.2,
      shared_budget hp h hq (he i j)⟩
  · intro i j l ij jl
    exact curvature (hs i).1 (ha ij) (ha jl) (he i j) (he j l)

theorem extract_chain {s : Finset (ℕ × ℕ)} {n m : ℕ}
    (hs : ∀ z ∈ s, 2 ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.1.factorial * z.2.factorial = n)
    (hm : m ≤ s.card) :
    ∃ A B : Fin m → ℕ, StrictMono A ∧
      ∀ i, 2 ≤ A i ∧ A i ≤ B i ∧ (A i).factorial * (B i).factorial = n := by
  have inj : Set.InjOn Prod.fst (s : Set (ℕ × ℕ)) := by
    intro x hx y hy he
    obtain ⟨hx₁, hx₂, hx₃⟩ := hs x hx
    obtain ⟨_, _, hy₃⟩ := hs y hy
    change x.1 = y.1 at he
    rw [← he] at hy₃
    exact Prod.ext he ((Nat.factorial_inj (by omega : 1 < x.2)).mp
      (Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) (hx₃.trans hy₃.symm)))
  have hcard : m ≤ (s.image Prod.fst).card := by rw [card_image_of_injOn inj]; exact hm
  let A := (s.image Prod.fst).orderEmbOfCardLe hcard
  have chooseB (i : Fin m) : ∃ b, 2 ≤ A i ∧ A i ≤ b ∧ (A i).factorial * b.factorial = n := by
    obtain ⟨z, hz, hzi⟩ := mem_image.mp (orderEmbOfCardLe_mem _ hcard i)
    refine ⟨z.2, ?_⟩
    change z.1 = A i at hzi
    rw [← hzi]
    exact hs z hz
  choose B hB using chooseB
  exact ⟨A, B, A.strictMono, hB⟩

theorem attach_unit {k : ℕ} {A B : Fin 2 → ℕ}
    (ha : StrictMono A)
    (hs : ∀ i, 2 ≤ A i ∧ A i ≤ B i ∧ (A i).factorial * (B i).factorial = k.factorial) :
    ∃ X Y : Fin 3 → ℕ, StrictMono X ∧ X 0 = 1 ∧
      ∀ i, 0 < X i ∧ X i ≤ Y i ∧ (X i).factorial * (Y i).factorial = k.factorial := by
  have h0 := hs 0
  have h1 := hs 1
  have hlt := ha (by decide : (0 : Fin 2) < 1)
  have hk : B 0 < k := reverse_order (a := 1) (by decide) (by omega : 1 < A 0)
    (by simpa using h0.2.2.symm)
  refine ⟨![1, A 0, A 1], ![k, B 0, B 1], ?_, rfl, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
  · intro i
    fin_cases i
    · simpa using (show 1 ≤ k by omega)
    · exact ⟨by change 0 < A 0; omega, h0.2⟩
    · exact ⟨by change 0 < A 1; omega, h1.2⟩

-- Counting argument adapted from @YevhenDiachenko0 (via LTS Wiki).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5be196a879ac03c3be28d7219e84b6ed275ec841/proofs/oeis-a108068.R1.H2.R1.H1.lean
theorem fact_eq_of_small {x y n : ℕ} (hx : x < 2) (h : Nat.factorial x * Nat.factorial y = n) :
    Nat.factorial y = n := by
  have : Nat.factorial x = 1 := Nat.factorial_eq_one.mpr (by omega)
  rw [this, one_mul] at h; exact h

theorem ordered_bound (n : ℕ) : a n ≤
    2 * (((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
      (fun p => 2 ≤ p.1 ∧ p.1 ≤ p.2 ∧
        Nat.factorial p.1 * Nat.factorial p.2 = n)).card +
    if ∃ k : ℕ, Nat.factorial k = n then 4 else 0 := by
  classical
  set T := Finset.range (n + 1) ×ˢ Finset.range (n + 1) with hT
  set U := T.filter (fun p => 2 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.factorial p.1 * Nat.factorial p.2 = n)
    with hU
  set Sx := T.filter (fun p => Nat.factorial p.1 * Nat.factorial p.2 = n) with hS
  have ha : a n = Sx.card := rfl
  rw [ha, ← Finset.card_filter_add_card_filter_not (s := Sx) (p := fun p => 2 ≤ p.1 ∧ 2 ≤ p.2)]
  -- interior part
  have h1 : (Sx.filter (fun p => 2 ≤ p.1 ∧ 2 ≤ p.2)).card ≤ 2 * U.card := by
    have hsub : Sx.filter (fun p => 2 ≤ p.1 ∧ 2 ≤ p.2) ⊆ U ∪ U.image Prod.swap := by
      intro p hp
      simp only [hS, hT, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ := hp
      rcases le_or_gt p.1 p.2 with hle | hlt
      · apply Finset.mem_union_left
        simp only [hU, hT, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨h1, h2⟩, h4, hle, h3⟩
      · apply Finset.mem_union_right
        rw [Finset.mem_image]
        refine ⟨p.swap, ?_, Prod.swap_swap p⟩
        simp only [hU, hT, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Prod.fst_swap,
          Prod.snd_swap]
        exact ⟨⟨h2, h1⟩, h5, hlt.le, by rw [mul_comm]; exact h3⟩
    calc (Sx.filter (fun p => 2 ≤ p.1 ∧ 2 ≤ p.2)).card ≤ (U ∪ U.image Prod.swap).card :=
          Finset.card_le_card hsub
      _ ≤ U.card + (U.image Prod.swap).card := Finset.card_union_le U (U.image Prod.swap)
      _ ≤ U.card + U.card := Nat.add_le_add_left (Finset.card_image_le (s := U) (f := Prod.swap)) _
      _ = 2 * U.card := by ring
  -- boundary part
  have h2 : (Sx.filter (fun p => ¬ (2 ≤ p.1 ∧ 2 ≤ p.2))).card ≤
      if ∃ k : ℕ, Nat.factorial k = n then 4 else 0 := by
    split_ifs with hk
    · obtain ⟨k, hk⟩ := hk
      by_cases hn1 : n = 1
      · subst hn1
        calc (Sx.filter (fun p => ¬ (2 ≤ p.1 ∧ 2 ≤ p.2))).card ≤ T.card := by
              apply Finset.card_le_card
              intro p hp
              simp only [hS, Finset.mem_filter] at hp
              exact hp.1.1
          _ = 4 := by simp [hT]
      · have hn2 : 2 ≤ n := by
          have := Nat.factorial_pos k; omega
        have hk2 : 1 < k := by
          by_contra hle
          have : Nat.factorial k = 1 := Nat.factorial_eq_one.mpr (by omega)
          omega
        calc (Sx.filter (fun p => ¬ (2 ≤ p.1 ∧ 2 ≤ p.2))).card
            ≤ ({(0, k), (1, k), (k, 0), (k, 1)} : Finset (ℕ × ℕ)).card := by
              apply Finset.card_le_card
              intro p hp
              simp only [hS, hT, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
              obtain ⟨⟨_, h3⟩, h4⟩ := hp
              simp only [Finset.mem_insert, Finset.mem_singleton]
              obtain ⟨x, y⟩ := p
              simp only at h3 h4 ⊢
              by_cases hx : x < 2
              · have hy : Nat.factorial y = Nat.factorial k := by
                  rw [fact_eq_of_small hx h3, hk]
                have hy2 : 1 < y := by
                  by_contra hle
                  have : Nat.factorial y = 1 := Nat.factorial_eq_one.mpr (by omega)
                  omega
                have := (Nat.factorial_inj hy2).mp hy
                subst this
                interval_cases x <;> simp
              · have hy : y < 2 := by omega
                have hx' : Nat.factorial x = Nat.factorial k := by
                  rw [mul_comm] at h3
                  rw [fact_eq_of_small hy h3, hk]
                have hx2 : 1 < x := by omega
                have := (Nat.factorial_inj hx2).mp hx'
                subst this
                interval_cases y <;> simp
          _ ≤ 4 := Finset.card_le_four
    · apply le_of_eq
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp hbd
      simp only [hS, Finset.mem_filter] at hp
      apply hk
      by_cases hx : p.1 < 2
      · exact ⟨p.2, fact_eq_of_small hx hp.2⟩
      · have hy : p.2 < 2 := by omega
        refine ⟨p.1, fact_eq_of_small hy ?_⟩
        rw [mul_comm]; exact hp.2
  omega

/-- Unit-starting triples. One of the two neighboring binomial tests must fail. -/
def H1 : Prop :=
  ∀ A B : Fin 3 → ℕ, StrictMono A → StrictAnti B → A 0 = 1 →
    (∀ i, A i ≤ B i) →
    (∀ i j, i < j →
      let h := A j - A i
      let k := B i - B j
      let r := ((Nat.digits 2 (A j)).sum + (Nat.digits 2 (B j)).sum) -
        ((Nat.digits 2 (A i)).sum + (Nat.digits 2 (B i)).sum)
      0 < r ∧ h = k+r ∧ r ≤ 2 * Nat.log 2 (B i) + 1 ∧
        (B j)^k < (A j)^h ∧ (A i)^h < (B i)^k ∧
        ∀ p : ℕ, r.factorial.factorization p + ((A j).choose h).factorization p ≤
          Nat.log p (B i)) →
    (∀ i j l, i < j → j < l →
      (A l - A j) * (B i - B j) < (A j - A i) * (B j - B l)) →
    ∃ t : Fin 2,
      let i := t.castSucc
      let j := t.succ
      let h := A j - A i
      let k := B i - B j
      (B i).choose k ≠ (k+1).ascFactorial (h-k) * (A j).choose h

/-- Interior quadruples. One of the three neighboring binomial tests must fail. -/
def H2 : Prop :=
  ∀ A B : Fin 4 → ℕ, StrictMono A → StrictAnti B → 2 ≤ A 0 →
    (∀ i, A i ≤ B i) →
    (∀ i j, i < j →
      let h := A j - A i
      let k := B i - B j
      let r := ((Nat.digits 2 (A j)).sum + (Nat.digits 2 (B j)).sum) -
        ((Nat.digits 2 (A i)).sum + (Nat.digits 2 (B i)).sum)
      0 < r ∧ h = k+r ∧ r ≤ 2 * Nat.log 2 (B i) + 1 ∧
        (B j)^k < (A j)^h ∧ (A i)^h < (B i)^k ∧
        ∀ p : ℕ, r.factorial.factorization p + ((A j).choose h).factorization p ≤
          Nat.log p (B i)) →
    (∀ i j l, i < j → j < l →
      (A l - A j) * (B i - B j) < (A j - A i) * (B j - B l)) →
    ∃ t : Fin 3,
      let i := t.castSucc
      let j := t.succ
      let h := A j - A i
      let k := B i - B j
      (B i).choose k ≠ (k+1).ascFactorial (h-k) * (A j).choose h

theorem main : H1 → H2 → OMA.R_oeis_a108068_R1.H2 := by
  intro h₁ h₂ x hx
  obtain ⟨n, rfl⟩ := hx
  let s := ((Finset.range (n+1)) ×ˢ (Finset.range (n+1))).filter
    (fun p => 2 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.1.factorial * p.2.factorial = n)
  have hs : ∀ z ∈ s, 2 ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.1.factorial * z.2.factorial = n :=
    fun _ hz => (Finset.mem_filter.mp hz).2
  have hb : a n ≤ 2 * s.card + if ∃ k : ℕ, k.factorial = n then 4 else 0 := ordered_bound n
  by_contra! bad
  by_cases hf : ∃ k : ℕ, k.factorial = n
  · rw [if_pos hf] at hb
    obtain ⟨A, B, ha, h⟩ := extract_chain hs (by omega : 2 ≤ s.card)
    obtain ⟨k, hk⟩ := hf
    rw [← hk] at h
    obtain ⟨X, Y, hX, hx₀, hxy⟩ := attach_unit ha h
    obtain ⟨hY, links, curves⟩ := chain_screen hX hxy
    obtain ⟨t, ht⟩ := h₁ X Y hX hY hx₀ (fun i => (hxy i).2.1) links curves
    have lt : t.castSucc < t.succ := by simp
    exact ht (binomial_step (hxy _).1 (hX lt) (hxy _).2.1
      ((hxy _).2.2.trans (hxy _).2.2.symm))
  · rw [if_neg hf] at hb
    obtain ⟨A, B, ha, h⟩ := extract_chain hs (by omega : 4 ≤ s.card)
    have h' (i : Fin 4) : 0 < A i ∧ A i ≤ B i ∧ (A i).factorial * (B i).factorial = n :=
      ⟨lt_of_lt_of_le (by decide : 0 < 2) (h i).1, (h i).2⟩
    obtain ⟨hB, links, curves⟩ := chain_screen ha h'
    obtain ⟨t, ht⟩ := h₂ A B ha hB (h 0).1 (fun i => (h i).2.1) links curves
    have lt : t.castSucc < t.succ := by simp
    exact ht (binomial_step (h' _).1 (ha lt) (h' _).2.1
      ((h' _).2.2.trans (h' _).2.2.symm))

end OMA.R_oeis_a108068_R1_H2_R2
