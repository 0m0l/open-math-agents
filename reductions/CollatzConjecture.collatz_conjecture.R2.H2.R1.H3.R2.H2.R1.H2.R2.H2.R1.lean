import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R2

-- Reduction CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R2.H2.R1.H2.R2.H2.R1 of step CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R2.H2.R1.H2.R2.H2
-- Credit: @ilakkmanoharan
-- Refine the 28 classes modulo 4608 into 1792 classes modulo 294912 = 4608 * 64 (index j = n / 4608 % 64).
-- 727 refined classes have a negative weighted parity prefix within 16 steps, checked affinely for every seed.
-- 35 refined classes meet a strictly smaller seed of the same 28-class target, at no smaller parity credit,
-- after that seed's own prefix stayed nonnegative; strong induction transfers its negative prefix.
-- The remaining 1030 refined classes are H1..H4 (seven of the 28 classes each).

open scoped BigOperators

namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R2_H2_R1

private theorem credit_add (T : ℕ → ℕ) (cr : ℕ → ℕ → ℤ)
    (hcr : ∀ n t, cr n t = ∑ j ∈ Finset.range t, (if (T^[j]) n % 2 = 0 then -17 else 10 : ℤ))
    (n i j : ℕ) : cr n (i+j) = cr n i + cr ((T^[i]) n) j := by
  rw [hcr, hcr, hcr, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.add_comm i, Function.iterate_add_apply]

private theorem credit_succ (T : ℕ → ℕ) (cr : ℕ → ℕ → ℤ)
    (hcr : ∀ n t, cr n t = ∑ j ∈ Finset.range t, (if (T^[j]) n % 2 = 0 then -17 else 10 : ℤ))
    (x k : ℕ) : cr x (k+1) = (if x % 2 = 0 then -17 else 10 : ℤ) + cr (T x) k := by
  rw [hcr, hcr, Finset.sum_range_succ']
  simp only [Function.iterate_succ_apply, Function.iterate_zero, id]
  exact add_comm _ _

private theorem astep_spec (T : ℕ → ℕ) (hT : ∀ x, T x = if x % 2 = 0 then x / 2 else (3*x+1)/2)
    (astep : ℕ × ℕ → ℕ × ℕ)
    (hs : ∀ p, astep p = if p.2 % 2 = 0 then (p.1/2, p.2/2) else (3*(p.1/2), (3*p.2+1)/2))
    (p : ℕ × ℕ) (q : ℕ) (ha : p.1 % 2 = 0) :
    T (p.1*q+p.2) = (astep p).1*q + (astep p).2 := by
  rw [hs]
  obtain ⟨a, b⟩ := p
  simp only at ha ⊢
  obtain ⟨c, rfl⟩ : ∃ c, a = 2*c := ⟨a/2, by omega⟩
  have h2 : 2*c/2 = c := by omega
  have hm : 2*c*q = 2*(c*q) := by ring
  have h3 : 3*c*q = 3*(c*q) := by ring
  rw [hT]
  by_cases hb : b % 2 = 0
  · rw [if_pos hb]
    simp only [h2, hm]
    generalize c*q = x
    rw [if_pos (by omega)]
    omega
  · rw [if_neg hb]
    simp only [h2, hm, h3]
    generalize c*q = x
    rw [if_neg (by omega)]
    omega

private theorem aorbit_spec (T : ℕ → ℕ) (hT : ∀ x, T x = if x % 2 = 0 then x / 2 else (3*x+1)/2)
    (astep : ℕ × ℕ → ℕ × ℕ)
    (hs : ∀ p, astep p = if p.2 % 2 = 0 then (p.1/2, p.2/2) else (3*(p.1/2), (3*p.2+1)/2))
    (ao : ℕ → ℕ × ℕ → Option (ℕ × ℕ)) (ho0 : ∀ p, ao 0 p = some p)
    (hos : ∀ k p, ao (k+1) p = if p.1 % 2 = 0 then ao k (astep p) else none)
    (k : ℕ) : ∀ (p : ℕ × ℕ) (c d q : ℕ), ao k p = some (c,d) →
      (T^[k]) (p.1*q+p.2) = c*q+d := by
  induction k with
  | zero =>
    intro p c d q h
    rw [ho0, Option.some.injEq] at h
    subst h
    rfl
  | succ k ih =>
    intro p c d q h
    rw [hos] at h
    split_ifs at h with ha
    rw [Function.iterate_succ_apply, astep_spec T hT astep hs p q ha]
    exact ih _ c d q h

private theorem aorbit_isSome_succ (astep : ℕ × ℕ → ℕ × ℕ)
    (ao : ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    (hos : ∀ k p, ao (k+1) p = if p.1 % 2 = 0 then ao k (astep p) else none)
    (k : ℕ) (p : ℕ × ℕ) (h : (ao (k+1) p).isSome) :
    p.1 % 2 = 0 ∧ (ao k (astep p)).isSome := by
  rw [hos] at h
  split_ifs at h with ha
  · exact ⟨ha, h⟩
  · simp at h

private theorem acredit_spec (T : ℕ → ℕ) (hT : ∀ x, T x = if x % 2 = 0 then x / 2 else (3*x+1)/2)
    (astep : ℕ × ℕ → ℕ × ℕ)
    (hs : ∀ p, astep p = if p.2 % 2 = 0 then (p.1/2, p.2/2) else (3*(p.1/2), (3*p.2+1)/2))
    (ao : ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    (hos : ∀ k p, ao (k+1) p = if p.1 % 2 = 0 then ao k (astep p) else none)
    (ac : ℕ → ℕ × ℕ → ℤ) (hc0 : ∀ p, ac 0 p = 0)
    (hcs : ∀ k p, ac (k+1) p = (if p.2 % 2 = 0 then -17 else 10 : ℤ) + ac k (astep p))
    (cr : ℕ → ℕ → ℤ)
    (hcr : ∀ n t, cr n t = ∑ j ∈ Finset.range t, (if (T^[j]) n % 2 = 0 then -17 else 10 : ℤ))
    (k : ℕ) : ∀ (p : ℕ × ℕ) (q : ℕ), (ao k p).isSome → ac k p = cr (p.1*q+p.2) k := by
  induction k with
  | zero => intro p q _; rw [hc0, hcr]; simp
  | succ k ih =>
    intro p q h
    obtain ⟨ha, h'⟩ := aorbit_isSome_succ astep ao hos k p h
    rw [hcs, credit_succ T cr hcr, astep_spec T hT astep hs p q ha, ih _ q h']
    congr 1
    obtain ⟨c, hc⟩ : ∃ c, p.1 = 2*c := ⟨p.1/2, by omega⟩
    rw [hc, Nat.mul_assoc]
    generalize c*q = x
    by_cases hb : p.2 % 2 = 0
    · rw [if_pos hb, if_pos (by omega)]
    · rw [if_neg hb, if_neg (by omega)]

private theorem aorbit_prefix (astep : ℕ × ℕ → ℕ × ℕ)
    (ao : ℕ → ℕ × ℕ → Option (ℕ × ℕ)) (ho0 : ∀ p, ao 0 p = some p)
    (hos : ∀ k p, ao (k+1) p = if p.1 % 2 = 0 then ao k (astep p) else none)
    (k : ℕ) : ∀ (p : ℕ × ℕ) (j : ℕ), (ao k p).isSome → j ≤ k → (ao j p).isSome := by
  induction k with
  | zero =>
    intro p j _ hj
    have : j = 0 := by omega
    subst this
    rw [ho0]
    rfl
  | succ k ih =>
    intro p j h hj
    cases j with
    | zero => rw [ho0]; rfl
    | succ j =>
      obtain ⟨ha, h'⟩ := aorbit_isSome_succ astep ao hos k p h
      rw [hos, if_pos ha]
      exact ih _ j h' (by omega)

private theorem transfer_negative (T : ℕ → ℕ) (cr : ℕ → ℕ → ℤ)
    (hcr : ∀ n t, cr n t = ∑ j ∈ Finset.range t, (if (T^[j]) n % 2 = 0 then -17 else 10 : ℤ))
    (n m i j : ℕ) (hm : (T^[i]) n = (T^[j]) m) (hd : cr n i ≤ cr m j)
    (hp : ∀ t < j, 0 ≤ cr m t) (h : ∃ t, cr m t < 0) : ∃ t, cr n t < 0 := by
  obtain ⟨t, ht⟩ := h
  have hj : j ≤ t := by
    by_contra! hlt
    exact (not_lt_of_ge (hp t hlt)) ht
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  refine ⟨i+d, ?_⟩
  rw [credit_add T cr hcr] at ht ⊢
  rw [hm]
  omega

private theorem cover (T : ℕ → ℕ) (hT : ∀ x, T x = if x % 2 = 0 then x / 2 else (3*x+1)/2)
    (astep : ℕ × ℕ → ℕ × ℕ)
    (hs : ∀ p, astep p = if p.2 % 2 = 0 then (p.1/2, p.2/2) else (3*(p.1/2), (3*p.2+1)/2))
    (ao : ℕ → ℕ × ℕ → Option (ℕ × ℕ)) (ho0 : ∀ p, ao 0 p = some p)
    (hos : ∀ k p, ao (k+1) p = if p.1 % 2 = 0 then ao k (astep p) else none)
    (ac : ℕ → ℕ × ℕ → ℤ) (hc0 : ∀ p, ac 0 p = 0)
    (hcs : ∀ k p, ac (k+1) p = (if p.2 % 2 = 0 then -17 else 10 : ℤ) + ac k (astep p))
    (cr : ℕ → ℕ → ℤ)
    (hcr : ∀ n t, cr n t = ∑ j ∈ Finset.range t, (if (T^[j]) n % 2 = 0 then -17 else 10 : ℤ))
    (inOpen : ℕ → ℕ → Bool) (tc : ℕ → Option (ℕ × ℕ × ℕ × ℕ))
    (hopen : ∀ n, inOpen (n % 4608) (n / 4608 % 64) = true → ∃ t, cr n t < 0)
    (hcheck : (List.range 64).all (fun j => ([167, 239, 347, 671, 743, 815, 959, 1535, 1607, 1787, 1823, 1895,
      2075, 2471, 2543, 2651, 2687, 2975, 3119, 3227, 3263, 3695, 3839, 3911,
      4091, 4127, 4199, 4379] : List ℕ).all (fun c =>
      (List.range 16).any (fun f => (ao f (294912, 4608*j+c)).isSome &&
          decide (ac f (294912, 4608*j+c) < 0)) ||
      (tc (4608*j+c)).elim false (fun x =>
          decide (x.2.2.1 ≤ 294912) && decide (0 < x.2.2.2) && decide (x.2.2.2 < 4608*j+c) &&
          decide (x.2.2.1 % 4608 = 0) && decide (x.2.2.2 % 4608 ∈ ([167, 239, 347, 671, 743, 815, 959, 1535, 1607, 1787, 1823, 1895,
      2075, 2471, 2543, 2651, 2687, 2975, 3119, 3227, 3263, 3695, 3839, 3911,
      4091, 4127, 4199, 4379] : List ℕ)) &&
          decide (ao x.1 (294912, 4608*j+c) = ao x.2.1 (x.2.2.1, x.2.2.2)) &&
          (ao x.1 (294912, 4608*j+c)).isSome &&
          decide (ac x.1 (294912, 4608*j+c) ≤ ac x.2.1 (x.2.2.1, x.2.2.2)) &&
          (List.range x.2.1).all (fun k => decide (0 ≤ ac k (x.2.2.1, x.2.2.2)))) ||
      inOpen c j)) = true) :
    ∀ n, n % 4608 ∈ ([167, 239, 347, 671, 743, 815, 959, 1535, 1607, 1787, 1823, 1895,
      2075, 2471, 2543, 2651, 2687, 2975, 3119, 3227, 3263, 3695, 3839, 3911,
      4091, 4127, 4199, 4379] : List ℕ) → ∃ t, cr n t < 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    let q := n / 294912
    let r := n % 294912
    have hrepr : 294912*q + r = n := by dsimp [r, q]; omega
    have hj : n / 4608 % 64 < 64 := by omega
    have hrj : 4608*(n / 4608 % 64) + n % 4608 = r := by dsimp [r]; omega
    rw [List.all_eq_true] at hcheck
    have h1 := hcheck (n / 4608 % 64) (List.mem_range.mpr hj)
    rw [List.all_eq_true] at h1
    have hg := h1 (n % 4608) hn
    rw [hrj] at hg
    simp only [Bool.or_eq_true] at hg
    rcases hg with (hd | ht) | ho
    · rw [List.any_eq_true] at hd
      obtain ⟨f, _, hf⟩ := hd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
      obtain ⟨hsome, hneg⟩ := hf
      refine ⟨f, ?_⟩
      have e := acredit_spec T hT astep hs ao hos ac hc0 hcs cr hcr f (294912, r) q hsome
      simp only at e
      rw [hrepr] at e
      rw [← e]
      exact hneg
    · cases htc : tc r with
      | none => rw [htc] at ht; simp at ht
      | some x =>
        obtain ⟨f, b, a, d⟩ := x
        rw [htc] at ht
        simp only [Option.elim, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          List.mem_range] at ht
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha, hd0⟩, hdr⟩, ha0⟩, hdL⟩, heq⟩, hsome⟩, hcr2⟩, hpre⟩ := ht
        obtain ⟨⟨x, y⟩, hx⟩ := Option.isSome_iff_exists.mp hsome
        have hb : ao b (a, d) = some (x, y) := heq.symm.trans hx
        have hbS : (ao b (a, d)).isSome := by rw [hb]; rfl
        have hmn : a*q + d < n := by
          have := Nat.mul_le_mul_right q ha
          omega
        have hmL : (a*q + d) % 4608 ∈ ([167, 239, 347, 671, 743, 815, 959, 1535, 1607, 1787, 1823, 1895,
      2075, 2471, 2543, 2651, 2687, 2975, 3119, 3227, 3263, 3695, 3839, 3911,
      4091, 4127, 4199, 4379] : List ℕ) := by
          obtain ⟨a', rfl⟩ : ∃ a', a = 4608*a' := ⟨a/4608, by omega⟩
          have e : (4608*a'*q + d) % 4608 = d % 4608 := by
            rw [Nat.mul_assoc]; omega
          rw [e]; exact hdL
        refine transfer_negative T cr hcr n (a*q+d) f b ?_ ?_ ?_ (ih _ hmn hmL)
        · have e1 := aorbit_spec T hT astep hs ao ho0 hos f (294912, r) x y q hx
          have e2 := aorbit_spec T hT astep hs ao ho0 hos b (a, d) x y q hb
          simp only at e1 e2
          rw [hrepr] at e1
          rw [e1, e2]
        · have e1 := acredit_spec T hT astep hs ao hos ac hc0 hcs cr hcr f (294912, r) q hsome
          have e2 := acredit_spec T hT astep hs ao hos ac hc0 hcs cr hcr b (a, d) q hbS
          simp only at e1 e2
          rw [hrepr] at e1
          rw [← e1, ← e2]
          exact hcr2
        · intro t htb
          have hts := aorbit_prefix astep ao ho0 hos b (a, d) t hbS (by omega)
          have e2 := acredit_spec T hT astep hs ao hos ac hc0 hcs cr hcr t (a, d) q hts
          simp only at e2
          rw [← e2]
          exact hpre t htb
    · exact hopen n ho

def H1 : Prop :=
  ∀ n : ℕ, ∀ p ∈ ([(167, [0, 1, 4, 5, 6, 8, 10, 12, 13, 14, 15, 16, 20, 21, 22, 24, 26, 30, 32, 33, 36, 37, 38, 40, 44, 45, 46, 47, 48, 49, 52, 53, 56, 58, 60, 61, 62, 63]),
      (239, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63]),
      (347, [11, 15, 23, 25, 27, 31, 39, 41, 43, 47, 55, 57, 63]),
      (671, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63]),
      (743, [0, 1, 4, 6, 8, 9, 10, 11, 12, 13, 16, 17, 18, 20, 22, 24, 25, 26, 27, 28, 32, 33, 34, 36, 38, 42, 44, 45, 48, 49, 50, 52, 56, 57, 58, 59, 60, 61]),
      (815, [1, 5, 13, 15, 17, 21, 29, 31, 37, 49, 53, 61, 63]),
      (959, [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63])] : List (ℕ × List ℕ)),
    n % 4608 = p.1 → n / 4608 % 64 ∈ p.2 →
    let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3*x+1)/2
    ∃ t : ℕ, (∑ j ∈ Finset.range t, (if (T^[j]) n % 2 = 0 then -17 else 10 : ℤ)) < 0

def H2 : Prop :=
  ∀ n : ℕ, ∀ p ∈ ([(1535, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]),
      (1607, [9, 13, 21, 23, 25, 29, 37, 39, 41, 45, 53, 55, 61]),
      (1787, [1, 2, 3, 5, 9, 10, 11, 12, 13, 14, 17, 18, 21, 23, 25, 26, 27, 28, 29, 30, 33, 34, 35, 37, 39, 41, 42, 43, 44, 45, 49, 50, 51, 53, 55, 59, 61, 62]),
      (1823, [2, 4, 6, 10, 18, 20, 22, 26, 34, 36, 42, 54, 58]),
      (1895, [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 62, 63]),
      (2075, [2, 6, 8, 10, 11, 12, 14, 18, 20, 22, 24, 26, 28, 30, 34, 36, 38, 40, 44, 46, 50, 52, 54, 58, 60, 62]),
      (2471, [7, 9, 11, 15, 23, 25, 27, 31, 39, 41, 47, 59, 63])] : List (ℕ × List ℕ)),
    n % 4608 = p.1 → n / 4608 % 64 ∈ p.2 →
    let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3*x+1)/2
    ∃ t : ℕ, (∑ j ∈ Finset.range t, (if (T^[j]) n % 2 = 0 then -17 else 10 : ℤ)) < 0

def H3 : Prop :=
  ∀ n : ℕ, ∀ p ∈ ([(2543, [0, 1, 2, 3, 4, 8, 9, 10, 12, 14, 18, 20, 21, 24, 25, 26, 28, 32, 33, 34, 35, 36, 37, 40, 41, 44, 46, 48, 49, 50, 51, 52, 53, 56, 57, 58, 60, 62]),
      (2651, [0, 3, 4, 7, 9, 11, 12, 13, 14, 15, 16, 19, 20, 21, 23, 25, 27, 28, 29, 30, 31, 35, 36, 37, 39, 41, 45, 47, 48, 51, 52, 53, 55, 59, 60, 61, 62, 63]),
      (2687, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63]),
      (2975, [1, 2, 3, 5, 7, 11, 13, 14, 17, 18, 19, 21, 25, 26, 27, 28, 29, 30, 33, 34, 37, 39, 41, 42, 43, 44, 45, 46, 49, 50, 51, 53, 55, 57, 58, 59, 60, 61]),
      (3119, [1, 2, 3, 4, 5, 9, 10, 11, 13, 15, 19, 21, 22, 25, 26, 27, 29, 33, 34, 35, 36, 37, 38, 41, 42, 45, 47, 49, 50, 51, 52, 53, 54, 57, 58, 59, 61, 63]),
      (3227, [0, 1, 3, 7, 8, 9, 10, 11, 12, 15, 16, 19, 21, 23, 24, 25, 26, 27, 28, 31, 32, 33, 35, 37, 39, 40, 41, 42, 43, 47, 48, 49, 51, 53, 57, 59, 60, 63]),
      (3263, [0, 1, 2, 3, 4, 7, 8, 11, 13, 15, 16, 17, 18, 19, 20, 23, 24, 25, 27, 29, 31, 32, 33, 34, 35, 39, 40, 41, 43, 45, 49, 51, 52, 55, 56, 57, 59, 63])] : List (ℕ × List ℕ)),
    n % 4608 = p.1 → n / 4608 % 64 ∈ p.2 →
    let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3*x+1)/2
    ∃ t : ℕ, (∑ j ∈ Finset.range t, (if (T^[j]) n % 2 = 0 then -17 else 10 : ℤ)) < 0

def H4 : Prop :=
  ∀ n : ℕ, ∀ p ∈ ([(3695, [0, 1, 2, 5, 6, 7, 9, 11, 13, 14, 15, 16, 17, 21, 22, 23, 25, 27, 31, 33, 34, 37, 38, 39, 41, 45, 46, 47, 48, 49, 50, 53, 54, 57, 59, 61, 62, 63]),
      (3839, [0, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63]),
      (3911, [1, 2, 5, 7, 9, 10, 11, 12, 13, 14, 17, 18, 19, 21, 23, 25, 26, 27, 28, 29, 33, 34, 35, 37, 39, 43, 45, 46, 49, 50, 51, 53, 57, 58, 59, 60, 61, 62]),
      (4091, [4, 6, 12, 24, 28, 36, 38, 40, 44, 52, 54, 56, 60]),
      (4127, [0, 2, 4, 6, 7, 8, 9, 10, 14, 15, 16, 18, 20, 24, 26, 27, 30, 31, 32, 34, 38, 39, 40, 41, 42, 43, 46, 47, 50, 52, 54, 55, 56, 57, 58, 59, 62, 63]),
      (4199, [2, 3, 4, 6, 8, 10, 11, 12, 13, 14, 18, 19, 20, 22, 24, 28, 30, 31, 34, 35, 36, 38, 42, 43, 44, 45, 46, 47, 50, 51, 54, 56, 58, 59, 60, 61, 62, 63]),
      (4379, [2, 3, 5, 6, 10, 11, 13, 14, 15, 18, 21, 22, 26, 29, 30, 31, 34, 35, 37, 38, 42, 43, 45, 46, 47, 48, 50, 51, 53, 58, 61, 62, 63])] : List (ℕ × List ℕ)),
    n % 4608 = p.1 → n / 4608 % 64 ∈ p.2 →
    let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3*x+1)/2
    ∃ t : ℕ, (∑ j ∈ Finset.range t, (if (T^[j]) n % 2 = 0 then -17 else 10 : ℤ)) < 0

theorem main : H1 → H2 → H3 → H4 → OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R2.H2 := by
  intro h1 h2 h3 h4 n hn
  let astep : ℕ × ℕ → ℕ × ℕ := fun p =>
    if p.2 % 2 = 0 then (p.1/2, p.2/2) else (3*(p.1/2), (3*p.2+1)/2)
  have key := cover (fun x => if x % 2 = 0 then x / 2 else (3*x+1)/2) (fun _ => rfl)
    astep (fun _ => rfl)
    (fun k => Nat.rec (motive := fun _ => ℕ × ℕ → Option (ℕ × ℕ)) (fun p => some p)
      (fun _ ih p => if p.1 % 2 = 0 then ih (astep p) else none) k) (fun _ => rfl) (fun _ _ => rfl)
    (fun k => Nat.rec (motive := fun _ => ℕ × ℕ → ℤ) (fun _ => 0)
      (fun _ ih p => (if p.2 % 2 = 0 then -17 else 10 : ℤ) + ih (astep p)) k) (fun _ => rfl) (fun _ _ => rfl)
    (fun n t => ∑ j ∈ Finset.range t,
      (if ((fun x : ℕ => if x % 2 = 0 then x / 2 else (3*x+1)/2)^[j]) n % 2 = 0 then -17 else 10 : ℤ))
    (fun _ _ => rfl)
    (fun c j => ([(167, [0, 1, 4, 5, 6, 8, 10, 12, 13, 14, 15, 16, 20, 21, 22, 24, 26, 30, 32, 33, 36, 37, 38, 40, 44, 45, 46, 47, 48, 49, 52, 53, 56, 58, 60, 61, 62, 63]),
      (239, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63]),
      (347, [11, 15, 23, 25, 27, 31, 39, 41, 43, 47, 55, 57, 63]),
      (671, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63]),
      (743, [0, 1, 4, 6, 8, 9, 10, 11, 12, 13, 16, 17, 18, 20, 22, 24, 25, 26, 27, 28, 32, 33, 34, 36, 38, 42, 44, 45, 48, 49, 50, 52, 56, 57, 58, 59, 60, 61]),
      (815, [1, 5, 13, 15, 17, 21, 29, 31, 37, 49, 53, 61, 63]),
      (959, [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63])] : List (ℕ × List ℕ)).any (fun p => p.1 == c && p.2.contains j) ||
      ([(1535, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]),
      (1607, [9, 13, 21, 23, 25, 29, 37, 39, 41, 45, 53, 55, 61]),
      (1787, [1, 2, 3, 5, 9, 10, 11, 12, 13, 14, 17, 18, 21, 23, 25, 26, 27, 28, 29, 30, 33, 34, 35, 37, 39, 41, 42, 43, 44, 45, 49, 50, 51, 53, 55, 59, 61, 62]),
      (1823, [2, 4, 6, 10, 18, 20, 22, 26, 34, 36, 42, 54, 58]),
      (1895, [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 62, 63]),
      (2075, [2, 6, 8, 10, 11, 12, 14, 18, 20, 22, 24, 26, 28, 30, 34, 36, 38, 40, 44, 46, 50, 52, 54, 58, 60, 62]),
      (2471, [7, 9, 11, 15, 23, 25, 27, 31, 39, 41, 47, 59, 63])] : List (ℕ × List ℕ)).any (fun p => p.1 == c && p.2.contains j) ||
      ([(2543, [0, 1, 2, 3, 4, 8, 9, 10, 12, 14, 18, 20, 21, 24, 25, 26, 28, 32, 33, 34, 35, 36, 37, 40, 41, 44, 46, 48, 49, 50, 51, 52, 53, 56, 57, 58, 60, 62]),
      (2651, [0, 3, 4, 7, 9, 11, 12, 13, 14, 15, 16, 19, 20, 21, 23, 25, 27, 28, 29, 30, 31, 35, 36, 37, 39, 41, 45, 47, 48, 51, 52, 53, 55, 59, 60, 61, 62, 63]),
      (2687, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63]),
      (2975, [1, 2, 3, 5, 7, 11, 13, 14, 17, 18, 19, 21, 25, 26, 27, 28, 29, 30, 33, 34, 37, 39, 41, 42, 43, 44, 45, 46, 49, 50, 51, 53, 55, 57, 58, 59, 60, 61]),
      (3119, [1, 2, 3, 4, 5, 9, 10, 11, 13, 15, 19, 21, 22, 25, 26, 27, 29, 33, 34, 35, 36, 37, 38, 41, 42, 45, 47, 49, 50, 51, 52, 53, 54, 57, 58, 59, 61, 63]),
      (3227, [0, 1, 3, 7, 8, 9, 10, 11, 12, 15, 16, 19, 21, 23, 24, 25, 26, 27, 28, 31, 32, 33, 35, 37, 39, 40, 41, 42, 43, 47, 48, 49, 51, 53, 57, 59, 60, 63]),
      (3263, [0, 1, 2, 3, 4, 7, 8, 11, 13, 15, 16, 17, 18, 19, 20, 23, 24, 25, 27, 29, 31, 32, 33, 34, 35, 39, 40, 41, 43, 45, 49, 51, 52, 55, 56, 57, 59, 63])] : List (ℕ × List ℕ)).any (fun p => p.1 == c && p.2.contains j) ||
      ([(3695, [0, 1, 2, 5, 6, 7, 9, 11, 13, 14, 15, 16, 17, 21, 22, 23, 25, 27, 31, 33, 34, 37, 38, 39, 41, 45, 46, 47, 48, 49, 50, 53, 54, 57, 59, 61, 62, 63]),
      (3839, [0, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63]),
      (3911, [1, 2, 5, 7, 9, 10, 11, 12, 13, 14, 17, 18, 19, 21, 23, 25, 26, 27, 28, 29, 33, 34, 35, 37, 39, 43, 45, 46, 49, 50, 51, 53, 57, 58, 59, 60, 61, 62]),
      (4091, [4, 6, 12, 24, 28, 36, 38, 40, 44, 52, 54, 56, 60]),
      (4127, [0, 2, 4, 6, 7, 8, 9, 10, 14, 15, 16, 18, 20, 24, 26, 27, 30, 31, 32, 34, 38, 39, 40, 41, 42, 43, 46, 47, 50, 52, 54, 55, 56, 57, 58, 59, 62, 63]),
      (4199, [2, 3, 4, 6, 8, 10, 11, 12, 13, 14, 18, 19, 20, 22, 24, 28, 30, 31, 34, 35, 36, 38, 42, 43, 44, 45, 46, 47, 50, 51, 54, 56, 58, 59, 60, 61, 62, 63]),
      (4379, [2, 3, 5, 6, 10, 11, 13, 14, 15, 18, 21, 22, 26, 29, 30, 31, 34, 35, 37, 38, 42, 43, 45, 46, 47, 48, 50, 51, 53, 58, 61, 62, 63])] : List (ℕ × List ℕ)).any (fun p => p.1 == c && p.2.contains j))
    (fun r => ([(4379, 11, 6, 248832, 3695),
      (8987, 12, 7, 248832, 7583),
      (15899, 10, 5, 248832, 13415),
      (36635, 13, 8, 248832, 30911),
      (41243, 11, 6, 248832, 34799),
      (45851, 12, 7, 248832, 38687),
      (61979, 10, 5, 248832, 52295),
      (71195, 10, 5, 248832, 60071),
      (82715, 12, 7, 248832, 69791),
      (89627, 10, 5, 248832, 75623),
      (91931, 15, 10, 248832, 77567),
      (96539, 11, 6, 248832, 81455),
      (110363, 13, 8, 248832, 93119),
      (114971, 11, 6, 248832, 97007),
      (119579, 12, 7, 248832, 100895),
      (126491, 10, 5, 248832, 106727),
      (128795, 14, 9, 248832, 108671),
      (135707, 10, 5, 248832, 114503),
      (151835, 11, 6, 248832, 128111),
      (156443, 12, 7, 248832, 131999),
      (163355, 10, 5, 248832, 137831),
      (170267, 11, 6, 248832, 143663),
      (184091, 13, 8, 248832, 155327),
      (188699, 11, 6, 248832, 159215),
      (218651, 10, 5, 248832, 184487),
      (230171, 12, 7, 248832, 194207),
      (237083, 10, 5, 248832, 200039),
      (243995, 11, 6, 248832, 205871),
      (257819, 13, 8, 248832, 217535),
      (262427, 11, 6, 248832, 221423),
      (267035, 12, 7, 248832, 225311),
      (273947, 10, 5, 248832, 231143),
      (276251, 14, 9, 248832, 233087),
      (283163, 10, 5, 248832, 238919),
      (292379, 10, 5, 248832, 246695)] : List (ℕ × ℕ × ℕ × ℕ × ℕ)).lookup r)
    (by
      intro m hm
      simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
        List.contains_iff_mem] at hm
      rcases hm with ((⟨p, hp, hc, hj⟩ | ⟨p, hp, hc, hj⟩) | ⟨p, hp, hc, hj⟩) | ⟨p, hp, hc, hj⟩
      · exact h1 m p hp hc.symm hj
      · exact h2 m p hp hc.symm hj
      · exact h3 m p hp hc.symm hj
      · exact h4 m p hp hc.symm hj)
    (by decide +kernel)
  exact key n hn

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R2_H2_R1
