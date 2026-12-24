import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R2

-- Reduction Erdos677.erdos_677.R2.H2.R1.H2.R2.H2.R2 of step Erdos677.erdos_677.R2.H2.R1.H2.R2.H2
-- Credit: @Ethan-prog-netizen (AI-assisted formalization for Ethan Cheung Wang)
-- Reference: https://github.com/Ethan-prog-netizen/erdos-677-release1-exclusions-obstructions
-- Each H becomes its own step once this file is accepted. Proving all of them closes the parent step.

/-!
# Erdős 677 (`k ≥ 7`): exact length-seven reduction to 22 centered septic curves

This reduction isolates `k = 7` (`H1` and `H2`) and leaves `k ≥ 8` in `H3`.

Write `P₇(n) = (n+1)(n+2)⋯(n+7)` and `L₇(n) = lcm(n+1, …, n+7)`.
1. **Exact prime valuations of the defect `D₇(n) = P₇(n) / L₇(n)`:**
   * For `p ≥ 7`, any two elements of `{n+1, …, n+7}` differ by at most `6 < p`, so `v_p(D₇(n)) = 0`.
   * For `p = 2`, checking `n % 8` gives `v₂(D₇(n)) = 2` if `n % 4 = 0`, `3` if `n % 4 = 2`, `4` if `n % 2 = 1`.
   * For `p = 3`, at most one element is divisible by `9`, leaving `v₃(D₇(n)) = 2` if `n % 3 = 2` else `1`.
   * For `p = 5`, at most one element is divisible by `25`, leaving `v₅(D₇(n)) = 0` if `n % 5 ≤ 2` else `1`.
   Hence `D₇(n) = 12 · c₇(n)` where `c₇(n) ∈ {1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60}` has period `60`.
2. **Centered septic identity and unconditional ratio/slope obstructions:**
   With `M = m + 4` and `N = n + 4`, `P₇(m) = f₇(M)` where `f₇(t) = t(t² - 1)(t² - 4)(t² - 9)`.
   Equality `L₇(m) = L₇(n)` (`m ≥ n + 7`) forces `c₇(n) < c₇(m)` and `P₇(m) ≤ 60 · P₇(n)`, which rules
   out all `0 ≤ n ≤ 5` (since `P₇(n + 7) > 60 · P₇(n)` for `n ≤ 5`), giving `n ≥ 6` and `m ≥ 13`.
   For each reduced ratio `(A, B) = (c₇(m)/g, c₇(n)/g)`, the strict pair inequality
   `M²(N² - c) < (M² - c)N²` (`c ∈ {1, 4, 9}`) forces `B · M⁷ < A · N⁷`, and since `A / B ≤ 60`
   and `60 · 5⁷ < 9⁷`, this implies the universal slope ceiling `5(m + 4) < 9(n + 4)` (in particular
   ruling out `m ≥ 2n` for all `n ≥ 16`).
3. **22 reduced ratios:** split into the 11 unit-denominator septics (`B = 1`, `H1`) and the
   11 non-unit-denominator septics (`B > 1`, `H2`), with `k ≥ 8` in `H3`.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2

open Finset

/-- Length 7, the 11 unit-denominator centered septic curves `f₇(m+4) = A · f₇(n+4)` with proved
bounds `n ≥ 6`, `5(m+4) < 9(n+4)`, and `(m+4)⁷ < A · (n+4)⁷`. -/
def H1 : Prop :=
  ∀ m n : ℕ, 6 ≤ n → n + 7 ≤ m → 5 * (m + 4) < 9 * (n + 4) →
    let M : ℕ := m + 4
    let N : ℕ := n + 4
    let fm : ℤ := (M : ℤ) * ((M : ℤ) ^ 2 - 1) * ((M : ℤ) ^ 2 - 4) * ((M : ℤ) ^ 2 - 9)
    let fn : ℤ := (N : ℤ) * ((N : ℤ) ^ 2 - 1) * ((N : ℤ) ^ 2 - 4) * ((N : ℤ) ^ 2 - 9)
    (M ^ 7 < 2 * N ^ 7 → fm ≠ 2 * fn) ∧
    (M ^ 7 < 3 * N ^ 7 → fm ≠ 3 * fn) ∧
    (M ^ 7 < 4 * N ^ 7 → fm ≠ 4 * fn) ∧
    (M ^ 7 < 5 * N ^ 7 → fm ≠ 5 * fn) ∧
    (M ^ 7 < 6 * N ^ 7 → fm ≠ 6 * fn) ∧
    (M ^ 7 < 10 * N ^ 7 → fm ≠ 10 * fn) ∧
    (M ^ 7 < 12 * N ^ 7 → fm ≠ 12 * fn) ∧
    (M ^ 7 < 15 * N ^ 7 → fm ≠ 15 * fn) ∧
    (M ^ 7 < 20 * N ^ 7 → fm ≠ 20 * fn) ∧
    (M ^ 7 < 30 * N ^ 7 → fm ≠ 30 * fn) ∧
    (M ^ 7 < 60 * N ^ 7 → fm ≠ 60 * fn)

/-- Length 7, the 11 non-unit-denominator centered septic curves `B · f₇(m+4) = A · f₇(n+4)` with
proved bounds `n ≥ 6`, `5(m+4) < 9(n+4)`, and `B · (m+4)⁷ < A · (n+4)⁷`. -/
def H2 : Prop :=
  ∀ m n : ℕ, 6 ≤ n → n + 7 ≤ m → 5 * (m + 4) < 9 * (n + 4) →
    let M : ℕ := m + 4
    let N : ℕ := n + 4
    let fm : ℤ := (M : ℤ) * ((M : ℤ) ^ 2 - 1) * ((M : ℤ) ^ 2 - 4) * ((M : ℤ) ^ 2 - 9)
    let fn : ℤ := (N : ℤ) * ((N : ℤ) ^ 2 - 1) * ((N : ℤ) ^ 2 - 4) * ((N : ℤ) ^ 2 - 9)
    (2 * M ^ 7 < 3 * N ^ 7 → 2 * fm ≠ 3 * fn) ∧
    (3 * M ^ 7 < 4 * N ^ 7 → 3 * fm ≠ 4 * fn) ∧
    (2 * M ^ 7 < 5 * N ^ 7 → 2 * fm ≠ 5 * fn) ∧
    (3 * M ^ 7 < 5 * N ^ 7 → 3 * fm ≠ 5 * fn) ∧
    (4 * M ^ 7 < 5 * N ^ 7 → 4 * fm ≠ 5 * fn) ∧
    (5 * M ^ 7 < 6 * N ^ 7 → 5 * fm ≠ 6 * fn) ∧
    (3 * M ^ 7 < 10 * N ^ 7 → 3 * fm ≠ 10 * fn) ∧
    (5 * M ^ 7 < 12 * N ^ 7 → 5 * fm ≠ 12 * fn) ∧
    (2 * M ^ 7 < 15 * N ^ 7 → 2 * fm ≠ 15 * fn) ∧
    (4 * M ^ 7 < 15 * N ^ 7 → 4 * fm ≠ 15 * fn) ∧
    (3 * M ^ 7 < 20 * N ^ 7 → 3 * fm ≠ 20 * fn)

/-- Block lengths at least 8. -/
def H3 : Prop :=
  ∀ m n k : ℕ, 8 ≤ k → m ≥ n + k → Finset.lcmInterval m k ≠ Finset.lcmInterval n k

lemma gcd_lcm_eq_nat_lcm (a b : ℕ) : GCDMonoid.lcm a b = Nat.lcm a b :=
  Nat.dvd_antisymm
    (lcm_dvd (Nat.dvd_lcm_left a b) (Nat.dvd_lcm_right a b))
    (Nat.lcm_dvd (dvd_lcm_left a b) (dvd_lcm_right a b))

lemma nat_normalize_eq (x : ℕ) : normalize x = x := by
  rcases normalize_associated x with ⟨u, hu⟩
  rw [Nat.isUnit_iff.mp u.isUnit, mul_one] at hu
  exact hu

lemma lcmInterval7_eq_fold (n : ℕ) :
    Finset.lcmInterval n 7 =
      Nat.lcm (n + 1) (Nat.lcm (n + 2) (Nat.lcm (n + 3) (Nat.lcm (n + 4)
        (Nat.lcm (n + 5) (Nat.lcm (n + 6) (n + 7)))))) := by
  have hs : Finset.Ioc n (n + 7) =
      {n + 1, n + 2, n + 3, n + 4, n + 5, n + 6, n + 7} := by
    ext x; simp only [mem_Ioc, mem_insert, mem_singleton]; omega
  simp only [Finset.lcmInterval, hs, Finset.lcm_insert, Finset.lcm_singleton, id_eq,
    nat_normalize_eq, gcd_lcm_eq_nat_lcm]

lemma em_factorization_lcm_eq_max {a b p : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.lcm a b).factorization p = max (a.factorization p) (b.factorization p) := by
  rw [Nat.factorization_lcm ha hb, Finsupp.sup_apply]

lemma factorization_mul_apply {a b p : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).factorization p = a.factorization p + b.factorization p := by
  rw [Nat.factorization_mul ha hb, Finsupp.add_apply]

lemma factorization_eq_one_of_dvd_not_sq {a p : ℕ} (hp : p.Prime) (ha : a ≠ 0)
    (h1 : p ∣ a) (h2 : ¬ p ^ 2 ∣ a) : a.factorization p = 1 := by
  have hge : 1 ≤ a.factorization p := by rwa [← hp.pow_dvd_iff_le_factorization ha, pow_one]
  have hlt : ¬ 2 ≤ a.factorization p := by rwa [← hp.pow_dvd_iff_le_factorization ha]
  omega

lemma factorization_eq_two_of_sq_not_cube {a p : ℕ} (hp : p.Prime) (ha : a ≠ 0)
    (h1 : p ^ 2 ∣ a) (h2 : ¬ p ^ 3 ∣ a) : a.factorization p = 2 := by
  have hge : 2 ≤ a.factorization p := by rwa [← hp.pow_dvd_iff_le_factorization ha]
  have hlt : ¬ 3 ≤ a.factorization p := by rwa [← hp.pow_dvd_iff_le_factorization ha]
  omega

lemma sum_eq_max_add_cnt_sub1_of_le1 (l : List ℕ) (hle : ∀ x ∈ l, x ≤ 1)
    (hpos : ∃ x ∈ l, 1 ≤ x) :
    l.sum = l.foldr max 0 + ((l.map (fun x => if 1 ≤ x then 1 else 0)).sum - 1) := by
  induction l with
  | nil => rcases hpos with ⟨_, h, _⟩; cases h
  | cons a t ih =>
    simp only [List.sum_cons, List.foldr_cons, List.map_cons]
    have ha : a ≤ 1 := hle a (by simp)
    have ht : ∀ x ∈ t, x ≤ 1 := fun x hx => hle x (by simp [hx])
    by_cases hta : ∃ x ∈ t, 1 ≤ x
    · have hih := ih ht hta
      have hm1 : 1 ≤ t.foldr max 0 := by
        rcases hta with ⟨x, hx, h1⟩
        have hmem : ∀ l' : List ℕ, ∀ y ∈ l', y ≤ l'.foldr max 0 := by
          intro l'; induction l' with
          | nil => intro y hy; cases hy
          | cons b s ihs =>
            intro y hy; simp only [List.mem_cons] at hy
            rcases hy with rfl | hys
            · exact le_max_left _ _
            · exact le_trans (ihs y hys) (le_max_right _ _)
        exact le_trans h1 (hmem t x hx)
      have hc1 : 1 ≤ (t.map (fun x => if 1 ≤ x then 1 else 0)).sum := by
        rcases hta with ⟨x, hx, h1⟩
        have hle_s : (if 1 ≤ x then 1 else 0) ≤ (t.map (fun x => if 1 ≤ x then 1 else 0)).sum :=
          List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hx)
        simp only [h1, ↓reduceIte] at hle_s; exact hle_s
      by_cases ha1 : 1 ≤ a <;> simp only [ha1, ↓reduceIte] <;> omega
    · push Not at hta
      have htz : ∀ x ∈ t, x = 0 := fun x hx => by have := hta x hx; omega
      have hsum : t.sum = 0 := List.sum_eq_zero htz
      have hmap : (t.map (fun x => if 1 ≤ x then 1 else 0)).sum = 0 :=
        List.sum_eq_zero (fun y hy => by rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; simp [htz x hx])
      have hmax : t.foldr max 0 = 0 := by
        have hzero : ∀ l' : List ℕ, (∀ x ∈ l', x = 0) → l'.foldr max 0 = 0 := by
          intro l' hl'; induction l' with
          | nil => rfl
          | cons b s ihs => simp [hl' b (by simp), ihs (fun x hx => hl' x (by simp [hx]))]
        exact hzero t htz
      have ha1 : 1 ≤ a := by
        rcases hpos with ⟨x, hx, h1⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hxt
        · exact h1
        · exact absurd h1 (by have := hta x hxt; omega)
      simp only [hsum, hmap, hmax, ha1, ↓reduceIte]; omega

lemma sum_eq_max_add_cnt_sub1_unique_ge2 (l : List ℕ)
    (huniq : ∀ i j : Fin l.length, 2 ≤ l.get i → 2 ≤ l.get j → i = j)
    (hpos : ∃ x ∈ l, 1 ≤ x) :
    l.sum = l.foldr max 0 + ((l.map (fun x => if 1 ≤ x then 1 else 0)).sum - 1) := by
  by_cases h2 : ∃ i : Fin l.length, 2 ≤ l.get i
  · rcases h2 with ⟨i0, hi0⟩
    have hsplit : ∀ (m : List ℕ) (k : Fin m.length),
        2 ≤ m.get k → (∀ j : Fin m.length, j ≠ k → m.get j ≤ 1) →
        m.sum = m.foldr max 0 + ((m.map (fun x => if 1 ≤ x then 1 else 0)).sum - 1) := by
      intro m
      induction m with
      | nil => intro k; exact k.elim0
      | cons a t ih =>
        intro k hk hrest
        simp only [List.sum_cons, List.foldr_cons, List.map_cons]
        cases k using Fin.cases with
        | zero =>
          have hk' : 2 ≤ a := by
            simpa only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero] using hk
          have ht1 : ∀ x ∈ t, x ≤ 1 := fun x hx => by
            rcases List.get_of_mem hx with ⟨j, rfl⟩
            exact hrest j.succ (Fin.succ_ne_zero j)
          have hbound : ∀ l' : List ℕ, (∀ x ∈ l', x ≤ 1) → l'.foldr max 0 ≤ 1 := by
            intro l' hl'; induction l' with
            | nil => simp
            | cons b s ihs =>
              simp only [List.foldr_cons]
              exact max_le (hl' b (by simp)) (ihs (fun x hx => hl' x (by simp [hx])))
          have hsum_eq : t.sum = (t.map (fun x => if 1 ≤ x then 1 else 0)).sum := by
            clear ih hk hk' hrest hbound
            induction t with
            | nil => rfl
            | cons b s ihs =>
              have hb : b ≤ 1 := ht1 b (by simp)
              have hs := ihs (fun x hx => ht1 x (by simp [hx]))
              simp only [List.sum_cons, List.map_cons, hs]
              by_cases hb1 : 1 ≤ b <;> simp only [hb1, ↓reduceIte] <;> omega
          have hmle := hbound t ht1
          have ha1 : 1 ≤ a := by omega
          have hma : t.foldr max 0 ≤ a := by omega
          simp only [if_pos ha1, hsum_eq, max_eq_left hma]; omega
        | succ k' =>
          have hk' : 2 ≤ t.get k' := by
            simpa only [List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ] using hk
          have ha1 : a ≤ 1 := hrest 0 (Fin.succ_ne_zero k').symm
          have hrest' : ∀ j : Fin t.length, j ≠ k' → t.get j ≤ 1 := fun j hne =>
            hrest j.succ (fun h => hne (Fin.succ_inj.mp h))
          have hih := ih k' hk' hrest'
          have hmax_ge : 2 ≤ t.foldr max 0 := by
            have hmem : ∀ l' : List ℕ, ∀ y ∈ l', y ≤ l'.foldr max 0 := by
              intro l'; induction l' with
              | nil => intro y hy; cases hy
              | cons b s ihs =>
                intro y hy; simp only [List.mem_cons] at hy
                rcases hy with rfl | hys
                · exact le_max_left _ _
                · exact le_trans (ihs y hys) (le_max_right _ _)
            exact le_trans hk' (hmem t (t.get k') (List.get_mem t k'))
          have hcnt_ge : 1 ≤ (t.map (fun x => if 1 ≤ x then 1 else 0)).sum := by
            have hle_s : (if 1 ≤ t.get k' then 1 else 0) ≤ (t.map (fun x => if 1 ≤ x then 1 else 0)).sum :=
              List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (List.get_mem t k'))
            rw [if_pos (by omega : 1 ≤ t.get k')] at hle_s; exact hle_s
          rw [max_eq_right (by omega : a ≤ t.foldr max 0)]
          by_cases ha : 1 ≤ a <;> simp only [ha, ↓reduceIte] <;> omega
    exact hsplit l i0 hi0 (fun j hne => by by_contra hgt; push Not at hgt; exact hne (huniq j i0 hgt hi0))
  · push Not at h2
    exact sum_eq_max_add_cnt_sub1_of_le1 l (fun x hx => by
      rcases List.get_of_mem hx with ⟨i, rfl⟩; have := h2 i; omega) hpos

lemma sum_max_eq7_of_at_most_one_ge2
    (v1 v2 v3 v4 v5 v6 v7 : ℕ)
    (huniq : ∀ i j : Fin 7,
      2 ≤ (![v1, v2, v3, v4, v5, v6, v7] i) →
      2 ≤ (![v1, v2, v3, v4, v5, v6, v7] j) → i = j)
    (hpos : 1 ≤ v1 ∨ 1 ≤ v2 ∨ 1 ≤ v3 ∨ 1 ≤ v4 ∨ 1 ≤ v5 ∨ 1 ≤ v6 ∨ 1 ≤ v7) :
    v1 + v2 + v3 + v4 + v5 + v6 + v7 =
      max v1 (max v2 (max v3 (max v4 (max v5 (max v6 v7))))) +
      ((if 1 ≤ v1 then 1 else 0) + (if 1 ≤ v2 then 1 else 0) + (if 1 ≤ v3 then 1 else 0) +
       (if 1 ≤ v4 then 1 else 0) + (if 1 ≤ v5 then 1 else 0) + (if 1 ≤ v6 then 1 else 0) +
       (if 1 ≤ v7 then 1 else 0) - 1) := by
  have hl := sum_eq_max_add_cnt_sub1_unique_ge2 [v1, v2, v3, v4, v5, v6, v7]
    (fun i j hi hj => by
      have hi' : 2 ≤ (![v1, v2, v3, v4, v5, v6, v7] (⟨i.val, i.isLt⟩ : Fin 7)) := by
        fin_cases i <;> simpa using hi
      have hj' : 2 ≤ (![v1, v2, v3, v4, v5, v6, v7] (⟨j.val, j.isLt⟩ : Fin 7)) := by
        fin_cases j <;> simpa using hj
      exact Fin.ext (congrArg Fin.val (huniq ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩ hi' hj')))
    (by
      rcases hpos with h | h | h | h | h | h | h
      · exact ⟨v1, by simp, h⟩
      · exact ⟨v2, by simp, h⟩
      · exact ⟨v3, by simp, h⟩
      · exact ⟨v4, by simp, h⟩
      · exact ⟨v5, by simp, h⟩
      · exact ⟨v6, by simp, h⟩
      · exact ⟨v7, by simp, h⟩)
  simpa only [List.sum_cons, List.sum_nil, add_zero, List.foldr_cons, List.foldr_nil,
    Nat.max_zero, List.map_cons, List.map_nil, add_assoc] using hl

lemma uniq_pow_dvd_block7 (n q : ℕ) (hq : 7 ≤ q) (i j : Fin 7)
    (hi : q ∣ n + (i.val + 1)) (hj : q ∣ n + (j.val + 1)) : i = j := by
  by_contra hne
  have : i.val ≠ j.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne this with hlt | hgt
  · have hsub : q ∣ (n + (j.val + 1)) - (n + (i.val + 1)) := Nat.dvd_sub hj hi
    have := Nat.le_of_dvd (by omega) hsub; omega
  · have hsub : q ∣ (n + (i.val + 1)) - (n + (j.val + 1)) := Nat.dvd_sub hi hj
    have := Nat.le_of_dvd (by omega) hsub; omega

lemma block7_defect_eq (n : ℕ) :
    Finset.lcmInterval n 7 *
      (12 * ((if n % 4 = 0 then 1 else if n % 4 = 2 then 2 else 4) *
             (if n % 3 = 2 then 3 else 1) *
             (if n % 5 ≤ 2 then 1 else 5))) =
      (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) * (n + 7) := by
  have hLpos : Finset.lcmInterval n 7 ≠ 0 := by rw [lcmInterval7_eq_fold]; positivity
  have hcpos : (12 * ((if n % 4 = 0 then 1 else if n % 4 = 2 then 2 else 4) *
      (if n % 3 = 2 then 3 else 1) * (if n % 5 ≤ 2 then 1 else 5))) ≠ 0 := by
    split_ifs <;> decide
  have hPpos : (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) * (n + 7) ≠ 0 := by
    positivity
  apply Nat.eq_of_factorization_eq (mul_ne_zero hLpos hcpos) hPpos
  intro p
  by_cases hp : p.Prime
  · rw [factorization_mul_apply hLpos hcpos]
    have hsum : ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) * (n + 7)).factorization p =
        (n + 1).factorization p + (n + 2).factorization p + (n + 3).factorization p +
        (n + 4).factorization p + (n + 5).factorization p + (n + 6).factorization p +
        (n + 7).factorization p := by
      repeat rw [factorization_mul_apply (by positivity) (by positivity)]
    have hsup : (Finset.lcmInterval n 7).factorization p =
        max ((n + 1).factorization p) (max ((n + 2).factorization p) (max ((n + 3).factorization p)
          (max ((n + 4).factorization p) (max ((n + 5).factorization p)
            (max ((n + 6).factorization p) ((n + 7).factorization p)))))) := by
      rw [lcmInterval7_eq_fold]
      repeat rw [em_factorization_lcm_eq_max (by positivity) (by positivity)]
    rw [hsum, hsup]
    have hfac_def :
        (12 * ((if n % 4 = 0 then 1 else if n % 4 = 2 then 2 else 4) *
               (if n % 3 = 2 then 3 else 1) * (if n % 5 ≤ 2 then 1 else 5))).factorization p =
          (12 : ℕ).factorization p +
          (if n % 4 = 0 then 1 else if n % 4 = 2 then 2 else 4).factorization p +
          (if n % 3 = 2 then 3 else 1).factorization p +
          (if n % 5 ≤ 2 then 1 else 5).factorization p := by
      have h1 : (if n % 4 = 0 then 1 else if n % 4 = 2 then 2 else 4) ≠ 0 := by split_ifs <;> decide
      have h2 : (if n % 3 = 2 then 3 else 1) ≠ 0 := by split_ifs <;> decide
      have h3 : (if n % 5 ≤ 2 then 1 else 5) ≠ 0 := by split_ifs <;> decide
      rw [factorization_mul_apply (by decide) (by positivity)]
      rw [factorization_mul_apply (by positivity) h3]
      rw [factorization_mul_apply h1 h2]
      omega
    rw [hfac_def]
    by_cases hp2 : p = 2
    · subst hp2
      have h12 : (12 : ℕ).factorization 2 = 2 :=
        factorization_eq_two_of_sq_not_cube Nat.prime_two (by decide) (by decide) (by decide)
      have h2f : (if n % 4 = 0 then 1 else if n % 4 = 2 then 2 else 4).factorization 2 =
          if n % 4 = 0 then 0 else if n % 4 = 2 then 1 else 2 := by
        split_ifs
        · exact Nat.factorization_eq_zero_of_not_dvd (by decide)
        · exact factorization_eq_one_of_dvd_not_sq Nat.prime_two (by decide) (by decide) (by decide)
        · exact factorization_eq_two_of_sq_not_cube Nat.prime_two (by decide) (by decide) (by decide)
      have h3z : (if n % 3 = 2 then 3 else 1).factorization 2 = 0 := by
        split_ifs <;> exact Nat.factorization_eq_zero_of_not_dvd (by decide)
      have h5z : (if n % 5 ≤ 2 then 1 else 5).factorization 2 = 0 := by
        split_ifs <;> exact Nat.factorization_eq_zero_of_not_dvd (by decide)
      rw [h12, h2f, h3z, h5z]
      have v0 : ∀ i : ℕ, 0 < i → (n + i) % 2 = 1 → (n + i).factorization 2 = 0 := fun i _ h =>
        Nat.factorization_eq_zero_of_not_dvd (by omega)
      have v1 : ∀ i : ℕ, 0 < i → (n + i) % 4 = 2 → (n + i).factorization 2 = 1 := fun i hi h =>
        factorization_eq_one_of_dvd_not_sq Nat.prime_two (by omega) (by omega) (by omega)
      have v2 : ∀ i : ℕ, 0 < i → (n + i) % 8 = 4 → (n + i).factorization 2 = 2 := fun i hi h =>
        factorization_eq_two_of_sq_not_cube Nat.prime_two (by omega) (by omega) (by omega)
      have v3 : ∀ i : ℕ, 0 < i → (n + i) % 8 = 0 → 3 ≤ (n + i).factorization 2 := fun i hi h =>
        (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by omega)
      have hmod : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨
                  n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
      rcases hmod with h | h | h | h | h | h | h | h
      · rw [if_pos (by omega : n % 4 = 0), v0 1 (by decide) (by omega), v1 2 (by decide) (by omega),
            v0 3 (by decide) (by omega), v2 4 (by decide) (by omega), v0 5 (by decide) (by omega),
            v1 6 (by decide) (by omega), v0 7 (by decide) (by omega)]; norm_num
      · rw [if_neg (by omega : ¬ n % 4 = 0), if_neg (by omega : ¬ n % 4 = 2),
            v1 1 (by decide) (by omega), v0 2 (by decide) (by omega), v2 3 (by decide) (by omega),
            v0 4 (by decide) (by omega), v1 5 (by decide) (by omega), v0 6 (by decide) (by omega)]
        have := v3 7 (by decide) (by omega); omega
      · rw [if_neg (by omega : ¬ n % 4 = 0), if_pos (by omega : n % 4 = 2),
            v0 1 (by decide) (by omega), v2 2 (by decide) (by omega), v0 3 (by decide) (by omega),
            v1 4 (by decide) (by omega), v0 5 (by decide) (by omega), v0 7 (by decide) (by omega)]
        have := v3 6 (by decide) (by omega); omega
      · rw [if_neg (by omega : ¬ n % 4 = 0), if_neg (by omega : ¬ n % 4 = 2),
            v2 1 (by decide) (by omega), v0 2 (by decide) (by omega), v1 3 (by decide) (by omega),
            v0 4 (by decide) (by omega), v0 6 (by decide) (by omega), v1 7 (by decide) (by omega)]
        have := v3 5 (by decide) (by omega); omega
      · rw [if_pos (by omega : n % 4 = 0),
            v0 1 (by decide) (by omega), v1 2 (by decide) (by omega), v0 3 (by decide) (by omega),
            v0 5 (by decide) (by omega), v1 6 (by decide) (by omega), v0 7 (by decide) (by omega)]
        have := v3 4 (by decide) (by omega); omega
      · rw [if_neg (by omega : ¬ n % 4 = 0), if_neg (by omega : ¬ n % 4 = 2),
            v1 1 (by decide) (by omega), v0 2 (by decide) (by omega), v0 4 (by decide) (by omega),
            v1 5 (by decide) (by omega), v0 6 (by decide) (by omega), v2 7 (by decide) (by omega)]
        have := v3 3 (by decide) (by omega); omega
      · rw [if_neg (by omega : ¬ n % 4 = 0), if_pos (by omega : n % 4 = 2),
            v0 1 (by decide) (by omega), v0 3 (by decide) (by omega), v1 4 (by decide) (by omega),
            v0 5 (by decide) (by omega), v2 6 (by decide) (by omega), v0 7 (by decide) (by omega)]
        have := v3 2 (by decide) (by omega); omega
      · rw [if_neg (by omega : ¬ n % 4 = 0), if_neg (by omega : ¬ n % 4 = 2),
            v0 2 (by decide) (by omega), v1 3 (by decide) (by omega), v0 4 (by decide) (by omega),
            v2 5 (by decide) (by omega), v0 6 (by decide) (by omega), v1 7 (by decide) (by omega)]
        have := v3 1 (by decide) (by omega); omega
    · by_cases hp3 : p = 3
      · subst hp3
        have h12 : (12 : ℕ).factorization 3 = 1 :=
          factorization_eq_one_of_dvd_not_sq Nat.prime_three (by decide) (by decide) (by decide)
        have h2z : (if n % 4 = 0 then 1 else if n % 4 = 2 then 2 else 4).factorization 3 = 0 := by
          split_ifs <;> exact Nat.factorization_eq_zero_of_not_dvd (by decide)
        have h3f : (if n % 3 = 2 then 3 else 1).factorization 3 = if n % 3 = 2 then 1 else 0 := by
          split_ifs
          · exact factorization_eq_one_of_dvd_not_sq Nat.prime_three (by decide) (by decide) (by decide)
          · exact Nat.factorization_eq_zero_of_not_dvd (by decide)
        have h5z : (if n % 5 ≤ 2 then 1 else 5).factorization 3 = 0 := by
          split_ifs <;> exact Nat.factorization_eq_zero_of_not_dvd (by decide)
        rw [h12, h2z, h3f, h5z]
        have huniq : ∀ i j : Fin 7,
            2 ≤ (![(n+1).factorization 3, (n+2).factorization 3, (n+3).factorization 3,
                   (n+4).factorization 3, (n+5).factorization 3, (n+6).factorization 3,
                   (n+7).factorization 3] i) →
            2 ≤ (![(n+1).factorization 3, (n+2).factorization 3, (n+3).factorization 3,
                   (n+4).factorization 3, (n+5).factorization 3, (n+6).factorization 3,
                   (n+7).factorization 3] j) → i = j := by
          intro i j hi hj
          have hd : ∀ t : Fin 7,
              2 ≤ (![(n+1).factorization 3, (n+2).factorization 3, (n+3).factorization 3,
                     (n+4).factorization 3, (n+5).factorization 3, (n+6).factorization 3,
                     (n+7).factorization 3] t) → 9 ∣ n + (t.val + 1) := by
            intro t ht
            fin_cases t <;> dsimp at ht ⊢ <;>
              exact (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mpr ht
          exact uniq_pow_dvd_block7 n 9 (by omega) i j (hd i hi) (hd j hj)
        have hiff : ∀ k : ℕ, 0 < k → ((1 ≤ (n + k).factorization 3) ↔ (3 ∣ n + k)) := fun k hk => by
          simpa only [pow_one] using (Nat.prime_three.pow_dvd_iff_le_factorization (n := n + k) (k := 1) (by omega)).symm
        have hpos : 1 ≤ (n+1).factorization 3 ∨ 1 ≤ (n+2).factorization 3 ∨
            1 ≤ (n+3).factorization 3 ∨ 1 ≤ (n+4).factorization 3 ∨
            1 ≤ (n+5).factorization 3 ∨ 1 ≤ (n+6).factorization 3 ∨
            1 ≤ (n+7).factorization 3 := by
          simp only [hiff 1 (by decide), hiff 2 (by decide), hiff 3 (by decide), hiff 4 (by decide),
            hiff 5 (by decide), hiff 6 (by decide), hiff 7 (by decide)]; omega
        rw [sum_max_eq7_of_at_most_one_ge2 _ _ _ _ _ _ _ huniq hpos]
        simp only [hiff 1 (by decide), hiff 2 (by decide), hiff 3 (by decide), hiff 4 (by decide),
          hiff 5 (by decide), hiff 6 (by decide), hiff 7 (by decide)]
        have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
        rcases hmod with h | h | h
        · rw [if_neg (by omega : ¬ n % 3 = 2),
              if_neg (by omega : ¬ 3 ∣ n + 1), if_neg (by omega : ¬ 3 ∣ n + 2),
              if_pos (by omega : 3 ∣ n + 3), if_neg (by omega : ¬ 3 ∣ n + 4),
              if_neg (by omega : ¬ 3 ∣ n + 5), if_pos (by omega : 3 ∣ n + 6),
              if_neg (by omega : ¬ 3 ∣ n + 7)]
        · rw [if_neg (by omega : ¬ n % 3 = 2),
              if_neg (by omega : ¬ 3 ∣ n + 1), if_pos (by omega : 3 ∣ n + 2),
              if_neg (by omega : ¬ 3 ∣ n + 3), if_neg (by omega : ¬ 3 ∣ n + 4),
              if_pos (by omega : 3 ∣ n + 5), if_neg (by omega : ¬ 3 ∣ n + 6),
              if_neg (by omega : ¬ 3 ∣ n + 7)]
        · rw [if_pos (by omega : n % 3 = 2),
              if_pos (by omega : 3 ∣ n + 1), if_neg (by omega : ¬ 3 ∣ n + 2),
              if_neg (by omega : ¬ 3 ∣ n + 3), if_pos (by omega : 3 ∣ n + 4),
              if_neg (by omega : ¬ 3 ∣ n + 5), if_neg (by omega : ¬ 3 ∣ n + 6),
              if_pos (by omega : 3 ∣ n + 7)]
      · by_cases hp5 : p = 5
        · subst hp5
          have h12 : (12 : ℕ).factorization 5 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
          have h2z : (if n % 4 = 0 then 1 else if n % 4 = 2 then 2 else 4).factorization 5 = 0 := by
            split_ifs <;> exact Nat.factorization_eq_zero_of_not_dvd (by decide)
          have h3z : (if n % 3 = 2 then 3 else 1).factorization 5 = 0 := by
            split_ifs <;> exact Nat.factorization_eq_zero_of_not_dvd (by decide)
          have h5f : (if n % 5 ≤ 2 then 1 else 5).factorization 5 = if n % 5 ≤ 2 then 0 else 1 := by
            split_ifs
            · exact Nat.factorization_eq_zero_of_not_dvd (by decide)
            · exact factorization_eq_one_of_dvd_not_sq Nat.prime_five (by decide) (by decide) (by decide)
          rw [h12, h2z, h3z, h5f]
          have huniq : ∀ i j : Fin 7,
              2 ≤ (![(n+1).factorization 5, (n+2).factorization 5, (n+3).factorization 5,
                     (n+4).factorization 5, (n+5).factorization 5, (n+6).factorization 5,
                     (n+7).factorization 5] i) →
              2 ≤ (![(n+1).factorization 5, (n+2).factorization 5, (n+3).factorization 5,
                     (n+4).factorization 5, (n+5).factorization 5, (n+6).factorization 5,
                     (n+7).factorization 5] j) → i = j := by
            intro i j hi hj
            have hd : ∀ t : Fin 7,
                2 ≤ (![(n+1).factorization 5, (n+2).factorization 5, (n+3).factorization 5,
                       (n+4).factorization 5, (n+5).factorization 5, (n+6).factorization 5,
                       (n+7).factorization 5] t) → 25 ∣ n + (t.val + 1) := by
              intro t ht
              fin_cases t <;> dsimp at ht ⊢ <;>
                exact (Nat.prime_five.pow_dvd_iff_le_factorization (by omega)).mpr ht
            exact uniq_pow_dvd_block7 n 25 (by omega) i j (hd i hi) (hd j hj)
          have hiff : ∀ k : ℕ, 0 < k → ((1 ≤ (n + k).factorization 5) ↔ (5 ∣ n + k)) := fun k hk => by
            simpa only [pow_one] using (Nat.prime_five.pow_dvd_iff_le_factorization (n := n + k) (k := 1) (by omega)).symm
          have hpos : 1 ≤ (n+1).factorization 5 ∨ 1 ≤ (n+2).factorization 5 ∨
              1 ≤ (n+3).factorization 5 ∨ 1 ≤ (n+4).factorization 5 ∨
              1 ≤ (n+5).factorization 5 ∨ 1 ≤ (n+6).factorization 5 ∨
              1 ≤ (n+7).factorization 5 := by
            simp only [hiff 1 (by decide), hiff 2 (by decide), hiff 3 (by decide), hiff 4 (by decide),
              hiff 5 (by decide), hiff 6 (by decide), hiff 7 (by decide)]; omega
          rw [sum_max_eq7_of_at_most_one_ge2 _ _ _ _ _ _ _ huniq hpos]
          simp only [hiff 1 (by decide), hiff 2 (by decide), hiff 3 (by decide), hiff 4 (by decide),
            hiff 5 (by decide), hiff 6 (by decide), hiff 7 (by decide)]
          have hmod : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
          rcases hmod with h | h | h | h | h
          · rw [if_pos (by omega : n % 5 ≤ 2),
                if_neg (by omega : ¬ 5 ∣ n + 1), if_neg (by omega : ¬ 5 ∣ n + 2),
                if_neg (by omega : ¬ 5 ∣ n + 3), if_neg (by omega : ¬ 5 ∣ n + 4),
                if_pos (by omega : 5 ∣ n + 5), if_neg (by omega : ¬ 5 ∣ n + 6),
                if_neg (by omega : ¬ 5 ∣ n + 7)]
          · rw [if_pos (by omega : n % 5 ≤ 2),
                if_neg (by omega : ¬ 5 ∣ n + 1), if_neg (by omega : ¬ 5 ∣ n + 2),
                if_neg (by omega : ¬ 5 ∣ n + 3), if_pos (by omega : 5 ∣ n + 4),
                if_neg (by omega : ¬ 5 ∣ n + 5), if_neg (by omega : ¬ 5 ∣ n + 6),
                if_neg (by omega : ¬ 5 ∣ n + 7)]
          · rw [if_pos (by omega : n % 5 ≤ 2),
                if_neg (by omega : ¬ 5 ∣ n + 1), if_neg (by omega : ¬ 5 ∣ n + 2),
                if_pos (by omega : 5 ∣ n + 3), if_neg (by omega : ¬ 5 ∣ n + 4),
                if_neg (by omega : ¬ 5 ∣ n + 5), if_neg (by omega : ¬ 5 ∣ n + 6),
                if_neg (by omega : ¬ 5 ∣ n + 7)]
          · rw [if_neg (by omega : ¬ n % 5 ≤ 2),
                if_neg (by omega : ¬ 5 ∣ n + 1), if_pos (by omega : 5 ∣ n + 2),
                if_neg (by omega : ¬ 5 ∣ n + 3), if_neg (by omega : ¬ 5 ∣ n + 4),
                if_neg (by omega : ¬ 5 ∣ n + 5), if_neg (by omega : ¬ 5 ∣ n + 6),
                if_pos (by omega : 5 ∣ n + 7)]
          · rw [if_neg (by omega : ¬ n % 5 ≤ 2),
                if_pos (by omega : 5 ∣ n + 1), if_neg (by omega : ¬ 5 ∣ n + 2),
                if_neg (by omega : ¬ 5 ∣ n + 3), if_neg (by omega : ¬ 5 ∣ n + 4),
                if_neg (by omega : ¬ 5 ∣ n + 5), if_pos (by omega : 5 ∣ n + 6),
                if_neg (by omega : ¬ 5 ∣ n + 7)]
        · have hp7 : 7 ≤ p := by
            have h2 := hp.two_le
            by_contra hlt
            interval_cases p
            · contradiction
            · contradiction
            · exact absurd hp (by decide)
            · contradiction
            · exact absurd hp (by decide)
          have h12 : (12 : ℕ).factorization p = 0 := by
            apply Nat.factorization_eq_zero_of_not_dvd; intro h
            rcases hp.dvd_mul.mp (show p ∣ 2 ^ 2 * 3 from h) with h2 | h3
            · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h2); omega
            · have := Nat.le_of_dvd (by decide) h3; omega
          have h2z : (if n % 4 = 0 then 1 else if n % 4 = 2 then 2 else 4).factorization p = 0 := by
            split_ifs <;> exact Nat.factorization_eq_zero_of_not_dvd (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
          have h3z : (if n % 3 = 2 then 3 else 1).factorization p = 0 := by
            split_ifs <;> exact Nat.factorization_eq_zero_of_not_dvd (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
          have h5z : (if n % 5 ≤ 2 then 1 else 5).factorization p = 0 := by
            split_ifs <;> exact Nat.factorization_eq_zero_of_not_dvd (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
          rw [h12, h2z, h3z, h5z]
          have hzero_other : ∀ i j : Fin 7, i ≠ j →
              (n + (i.val + 1)).factorization p ≠ 0 →
              (n + (j.val + 1)).factorization p = 0 := by
            intro i j hne hi; by_contra hj
            have hdi : p ∣ n + (i.val + 1) := by by_contra hn; exact hi (Nat.factorization_eq_zero_of_not_dvd hn)
            have hdj : p ∣ n + (j.val + 1) := by by_contra hn; exact hj (Nat.factorization_eq_zero_of_not_dvd hn)
            exact hne (uniq_pow_dvd_block7 n p hp7 i j hdi hdj)
          by_cases h1 : (n+1).factorization p ≠ 0
          · have z2 : (n+2).factorization p = 0 := hzero_other 0 1 (by decide) h1
            have z3 : (n+3).factorization p = 0 := hzero_other 0 2 (by decide) h1
            have z4 : (n+4).factorization p = 0 := hzero_other 0 3 (by decide) h1
            have z5 : (n+5).factorization p = 0 := hzero_other 0 4 (by decide) h1
            have z6 : (n+6).factorization p = 0 := hzero_other 0 5 (by decide) h1
            have z7 : (n+7).factorization p = 0 := hzero_other 0 6 (by decide) h1
            rw [z2, z3, z4, z5, z6, z7]; simp only [Nat.max_zero, add_zero]
          · push Not at h1; rw [h1]
            by_cases h2 : (n+2).factorization p ≠ 0
            · have z3 : (n+3).factorization p = 0 := hzero_other 1 2 (by decide) h2
              have z4 : (n+4).factorization p = 0 := hzero_other 1 3 (by decide) h2
              have z5 : (n+5).factorization p = 0 := hzero_other 1 4 (by decide) h2
              have z6 : (n+6).factorization p = 0 := hzero_other 1 5 (by decide) h2
              have z7 : (n+7).factorization p = 0 := hzero_other 1 6 (by decide) h2
              rw [z3, z4, z5, z6, z7]; simp only [Nat.max_zero, Nat.zero_max, zero_add, add_zero]
            · push Not at h2; rw [h2]
              by_cases h3 : (n+3).factorization p ≠ 0
              · have z4 : (n+4).factorization p = 0 := hzero_other 2 3 (by decide) h3
                have z5 : (n+5).factorization p = 0 := hzero_other 2 4 (by decide) h3
                have z6 : (n+6).factorization p = 0 := hzero_other 2 5 (by decide) h3
                have z7 : (n+7).factorization p = 0 := hzero_other 2 6 (by decide) h3
                rw [z4, z5, z6, z7]; simp only [Nat.max_zero, Nat.zero_max, zero_add, add_zero]
              · push Not at h3; rw [h3]
                by_cases h4 : (n+4).factorization p ≠ 0
                · have z5 : (n+5).factorization p = 0 := hzero_other 3 4 (by decide) h4
                  have z6 : (n+6).factorization p = 0 := hzero_other 3 5 (by decide) h4
                  have z7 : (n+7).factorization p = 0 := hzero_other 3 6 (by decide) h4
                  rw [z5, z6, z7]; simp only [Nat.max_zero, Nat.zero_max, zero_add, add_zero]
                · push Not at h4; rw [h4]
                  by_cases h5 : (n+5).factorization p ≠ 0
                  · have z6 : (n+6).factorization p = 0 := hzero_other 4 5 (by decide) h5
                    have z7 : (n+7).factorization p = 0 := hzero_other 4 6 (by decide) h5
                    rw [z6, z7]; simp only [Nat.max_zero, Nat.zero_max, zero_add, add_zero]
                  · push Not at h5; rw [h5]
                    by_cases h6 : (n+6).factorization p ≠ 0
                    · have z7 : (n+7).factorization p = 0 := hzero_other 5 6 (by decide) h6
                      rw [z7]; simp only [Nat.max_zero, Nat.zero_max, zero_add, add_zero]
                    · push Not at h6; rw [h6]
                      simp only [Nat.zero_max, zero_add, add_zero]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma block7_eq_septic (n : ℕ) :
    let N : ℤ := (n : ℤ) + 4
    (((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) * (n + 7) : ℕ) : ℤ) =
      N * (N ^ 2 - 1) * (N ^ 2 - 4) * (N ^ 2 - 9) := by
  dsimp only; push_cast; ring

lemma centered_pair_ineq (M N c : ℕ) (hMN : N < M) (hN : c < N * N) (hc : 0 < c) :
    M * M * (N * N - c) < (M * M - c) * (N * N) := by
  have hsq : N * N < M * M := Nat.mul_lt_mul_of_lt_of_lt hMN hMN
  have h1 : c * (N * N) < c * (M * M) := Nat.mul_lt_mul_of_pos_left hsq hc
  have hL : M * M * (N * N - c) + M * M * c = M * M * (N * N) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  have hR : (M * M - c) * (N * N) + c * (N * N) = M * M * (N * N) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have hcomm : M * M * c = c * (M * M) := Nat.mul_comm _ _
  omega

lemma block7_pow_gt (m n : ℕ) (hmn : n < m) :
    (m + 4) ^ 7 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) * (n + 7)) <
      (n + 4) ^ 7 * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) * (m + 7)) := by
  set M := m + 4
  set N := n + 4
  have hMN : N < M := by omega
  have hNsq : 9 < N * N := by dsimp [N]; nlinarith
  have hi1 := centered_pair_ineq M N 1 hMN (by omega) (by decide)
  have hi4 := centered_pair_ineq M N 4 hMN (by omega) (by decide)
  have hi9 := centered_pair_ineq M N 9 hMN hNsq (by decide)
  have hPm : (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) * (m + 7) =
      M * (M * M - 1) * (M * M - 4) * (M * M - 9) := by
    have h1 : M * M - 1 = (m + 3) * (m + 5) := by zify [show 1 ≤ M * M by dsimp [M]; nlinarith]; dsimp [M]; ring
    have h4 : M * M - 4 = (m + 2) * (m + 6) := by zify [show 4 ≤ M * M by dsimp [M]; nlinarith]; dsimp [M]; ring
    have h9 : M * M - 9 = (m + 1) * (m + 7) := by zify [show 9 ≤ M * M by dsimp [M]; nlinarith]; dsimp [M]; ring
    rw [h1, h4, h9]; ring
  have hPn : (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) * (n + 7) =
      N * (N * N - 1) * (N * N - 4) * (N * N - 9) := by
    have h1 : N * N - 1 = (n + 3) * (n + 5) := by zify [show 1 ≤ N * N by dsimp [N]; nlinarith]; dsimp [N]; ring
    have h4 : N * N - 4 = (n + 2) * (n + 6) := by zify [show 4 ≤ N * N by dsimp [N]; nlinarith]; dsimp [N]; ring
    have h9 : N * N - 9 = (n + 1) * (n + 7) := by zify [show 9 ≤ N * N by dsimp [N]; nlinarith]; dsimp [N]; ring
    rw [h1, h4, h9]; ring
  rw [hPm, hPn]
  have h12 : (M * M * (N * N - 1)) * (M * M * (N * N - 4)) <
      ((M * M - 1) * (N * N)) * ((M * M - 4) * (N * N)) :=
    Nat.mul_lt_mul_of_lt_of_lt hi1 hi4
  have h123 : ((M * M * (N * N - 1)) * (M * M * (N * N - 4))) * (M * M * (N * N - 9)) <
      (((M * M - 1) * (N * N)) * ((M * M - 4) * (N * N))) * ((M * M - 9) * (N * N)) :=
    Nat.mul_lt_mul_of_lt_of_lt h12 hi9
  have hfull := Nat.mul_lt_mul_of_pos_left h123 (show 0 < M * N by positivity)
  have hL : M ^ 7 * (N * (N * N - 1) * (N * N - 4) * (N * N - 9)) =
      M * N * (((M * M * (N * N - 1)) * (M * M * (N * N - 4))) * (M * M * (N * N - 9))) := by ring
  have hR : N ^ 7 * (M * (M * M - 1) * (M * M - 4) * (M * M - 9)) =
      M * N * ((((M * M - 1) * (N * N)) * ((M * M - 4) * (N * N))) * ((M * M - 9) * (N * N))) := by ring
  rw [hL, hR]; exact hfull

lemma p7_ratio_small (n : ℕ) (hn : n ≤ 5) :
    60 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) * (n + 7)) <
      (n + 8) * (n + 9) * (n + 10) * (n + 11) * (n + 12) * (n + 13) * (n + 14) := by
  interval_cases n <;> decide

lemma c7_mem_div60 (n : ℕ) :
    ((if n % 4 = 0 then 1 else if n % 4 = 2 then 2 else 4) *
     (if n % 3 = 2 then 3 else 1) * (if n % 5 ≤ 2 then 1 else 5)) ∈
      ({1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60} : Finset ℕ) := by
  split_ifs <;> decide

lemma ratio7_classification (a b : ℕ)
    (ha : a ∈ ({1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60} : Finset ℕ))
    (hb : b ∈ ({1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60} : Finset ℕ))
    (hlt : b < a) :
    let g := Nat.gcd a b
    (a / g, b / g) ∈
      ({(2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (10, 1), (12, 1), (15, 1), (20, 1), (30, 1), (60, 1),
        (3, 2), (4, 3), (5, 2), (5, 3), (5, 4), (6, 5), (10, 3), (12, 5), (15, 2), (15, 4), (20, 3)} :
        Finset (ℕ × ℕ)) := by
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | omega | decide

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2.H2 := by
  intro h1 h2 h3 m n k hk hmn heq
  by_cases hk7 : k = 7
  · subst hk7
    have hm_def := block7_defect_eq m
    have hn_def := block7_defect_eq n
    set cm : ℕ := (if m % 4 = 0 then 1 else if m % 4 = 2 then 2 else 4) *
      (if m % 3 = 2 then 3 else 1) * (if m % 5 ≤ 2 then 1 else 5)
    set cn : ℕ := (if n % 4 = 0 then 1 else if n % 4 = 2 then 2 else 4) *
      (if n % 3 = 2 then 3 else 1) * (if n % 5 ≤ 2 then 1 else 5)
    set Pm : ℕ := (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) * (m + 7)
    set Pn : ℕ := (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) * (n + 7)
    have hP_lt : Pn < Pm := by
      have hlt : n < m := by omega
      dsimp [Pn, Pm]; gcongr
    have hPn_pos : 0 < Pn := by positivity
    have hcm_gt : cn < cm := by
      by_contra hle; push Not at hle
      have : Pm ≤ Pn := by
        calc Pm = Finset.lcmInterval m 7 * (12 * cm) := hm_def.symm
          _ = Finset.lcmInterval n 7 * (12 * cm) := by rw [heq]
          _ ≤ Finset.lcmInterval n 7 * (12 * cn) := by gcongr
          _ = Pn := hn_def
      omega
    have hcm_le60 : cm ≤ 60 := by
      have := c7_mem_div60 m; simp only [mem_insert, mem_singleton] at this; omega
    have hcn_ge1 : 1 ≤ cn := by
      have := c7_mem_div60 n; simp only [mem_insert, mem_singleton] at this; omega
    have hPm_le60 : Pm ≤ 60 * Pn := by
      calc Pm = Finset.lcmInterval m 7 * (12 * cm) := hm_def.symm
        _ = Finset.lcmInterval n 7 * (12 * cm) := by rw [heq]
        _ ≤ Finset.lcmInterval n 7 * (12 * (60 * cn)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by nlinarith))
        _ = 60 * (Finset.lcmInterval n 7 * (12 * cn)) := by ring
        _ = 60 * Pn := by rw [hn_def]
    have hn6 : 6 ≤ n := by
      by_contra hlt
      have hs := p7_ratio_small n (by omega)
      have hmono : (n + 8) * (n + 9) * (n + 10) * (n + 11) * (n + 12) * (n + 13) * (n + 14) ≤ Pm := by
        have h1 : n + 8 ≤ m + 1 := by omega
        have h2 : n + 9 ≤ m + 2 := by omega
        have h3 : n + 10 ≤ m + 3 := by omega
        have h4 : n + 11 ≤ m + 4 := by omega
        have h5 : n + 12 ≤ m + 5 := by omega
        have h6 : n + 13 ≤ m + 6 := by omega
        have h7 : n + 14 ≤ m + 7 := by omega
        dsimp [Pm]; gcongr
      omega
    have hpow_gt := block7_pow_gt m n (by omega)
    have hslope : 5 * (m + 4) < 9 * (n + 4) := by
      by_contra hge; push Not at hge
      have hpow : (9 * (n + 4)) ^ 7 ≤ (5 * (m + 4)) ^ 7 := Nat.pow_le_pow_left hge 7
      rw [Nat.mul_pow, Nat.mul_pow] at hpow
      have h60 : 60 * 5 ^ 7 < 9 ^ 7 := by decide
      have hN7_pos : 0 < (n + 4) ^ 7 := by positivity
      have s1 : 60 * 5 ^ 7 * (n + 4) ^ 7 * Pn < 9 ^ 7 * (n + 4) ^ 7 * Pn :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h60 hN7_pos) hPn_pos
      have s2 : 9 ^ 7 * (n + 4) ^ 7 * Pn ≤ 5 ^ 7 * (m + 4) ^ 7 * Pn :=
        Nat.mul_le_mul_right _ hpow
      have s3 : 5 ^ 7 * (m + 4) ^ 7 * Pn < 5 ^ 7 * (n + 4) ^ 7 * Pm := by
        have := Nat.mul_lt_mul_of_pos_left hpow_gt (show 0 < 5 ^ 7 by decide)
        simpa only [Nat.mul_assoc, Pn, Pm] using this
      have s4 : 5 ^ 7 * (n + 4) ^ 7 * Pm ≤ 5 ^ 7 * (n + 4) ^ 7 * (60 * Pn) :=
        Nat.mul_le_mul_left _ hPm_le60
      have s5 : 5 ^ 7 * (n + 4) ^ 7 * (60 * Pn) = 60 * 5 ^ 7 * (n + 4) ^ 7 * Pn := by ring
      omega
    have hcross : cn * Pm = cm * Pn := by
      calc cn * Pm = cn * (Finset.lcmInterval m 7 * (12 * cm)) := by rw [hm_def]
        _ = cn * (Finset.lcmInterval n 7 * (12 * cm)) := by rw [heq]
        _ = cm * (Finset.lcmInterval n 7 * (12 * cn)) := by ring
        _ = cm * Pn := by rw [hn_def]
    set g : ℕ := Nat.gcd cm cn
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right cm (by omega)
    have hred : (cn / g) * Pm = (cm / g) * Pn := by
      apply Nat.eq_of_mul_eq_mul_left hg_pos
      calc g * ((cn / g) * Pm) = (g * (cn / g)) * Pm := by ring
        _ = cn * Pm := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right cm cn)]
        _ = cm * Pn := hcross
        _ = (g * (cm / g)) * Pn := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left cm cn)]
        _ = g * ((cm / g) * Pn) := by ring
    have hratio_pow : (cn / g) * (m + 4) ^ 7 < (cm / g) * (n + 4) ^ 7 := by
      have h1' : (cn / g) * (m + 4) ^ 7 * Pn < (cn / g) * (n + 4) ^ 7 * Pm := by
        have hpos_B : 0 < cn / g := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right cm cn)) hg_pos
        have := Nat.mul_lt_mul_of_pos_left hpow_gt hpos_B
        simpa only [Nat.mul_assoc, Pn, Pm] using this
      have h2' : (cn / g) * (n + 4) ^ 7 * Pm = (cm / g) * (n + 4) ^ 7 * Pn := by
        calc (cn / g) * (n + 4) ^ 7 * Pm = (n + 4) ^ 7 * ((cn / g) * Pm) := by ring
          _ = (n + 4) ^ 7 * ((cm / g) * Pn) := by rw [hred]
          _ = (cm / g) * (n + 4) ^ 7 * Pn := by ring
      rw [h2'] at h1'
      exact Nat.lt_of_mul_lt_mul_right h1'
    have hred_int : ((cn / g : ℕ) : ℤ) * (Pm : ℤ) = ((cm / g : ℕ) : ℤ) * (Pn : ℤ) := by
      exact_mod_cast hred
    rw [block7_eq_septic m, block7_eq_septic n] at hred_int
    have hmem := ratio7_classification cm cn (c7_mem_div60 m) (c7_mem_div60 n) hcm_gt
    have hh1 := h1 m n hn6 hmn hslope
    have hh2 := h2 m n hn6 hmn hslope
    dsimp only at hmem hh1 hh2
    obtain ⟨u2, u3, u4, u5, u6, u10, u12, u15, u20, u30, u60⟩ := hh1
    obtain ⟨v3_2, v4_3, v5_2, v5_3, v5_4, v6_5, v10_3, v12_5, v15_2, v15_4, v20_3⟩ := hh2
    simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with
      ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ |
      ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ |
      ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ |
      ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
    all_goals rw [hA, hB] at hred_int hratio_pow; push_cast at hred_int
    · exact u2 (by simpa only [one_mul] using hratio_pow) (by push_cast; simpa only [one_mul] using hred_int)
    · exact u3 (by simpa only [one_mul] using hratio_pow) (by push_cast; simpa only [one_mul] using hred_int)
    · exact u4 (by simpa only [one_mul] using hratio_pow) (by push_cast; simpa only [one_mul] using hred_int)
    · exact u5 (by simpa only [one_mul] using hratio_pow) (by push_cast; simpa only [one_mul] using hred_int)
    · exact u6 (by simpa only [one_mul] using hratio_pow) (by push_cast; simpa only [one_mul] using hred_int)
    · exact u10 (by simpa only [one_mul] using hratio_pow) (by push_cast; simpa only [one_mul] using hred_int)
    · exact u12 (by simpa only [one_mul] using hratio_pow) (by push_cast; simpa only [one_mul] using hred_int)
    · exact u15 (by simpa only [one_mul] using hratio_pow) (by push_cast; simpa only [one_mul] using hred_int)
    · exact u20 (by simpa only [one_mul] using hratio_pow) (by push_cast; simpa only [one_mul] using hred_int)
    · exact u30 (by simpa only [one_mul] using hratio_pow) (by push_cast; simpa only [one_mul] using hred_int)
    · exact u60 (by simpa only [one_mul] using hratio_pow) (by push_cast; simpa only [one_mul] using hred_int)
    · exact v3_2 hratio_pow (by push_cast; exact hred_int)
    · exact v4_3 hratio_pow (by push_cast; exact hred_int)
    · exact v5_2 hratio_pow (by push_cast; exact hred_int)
    · exact v5_3 hratio_pow (by push_cast; exact hred_int)
    · exact v5_4 hratio_pow (by push_cast; exact hred_int)
    · exact v6_5 hratio_pow (by push_cast; exact hred_int)
    · exact v10_3 hratio_pow (by push_cast; exact hred_int)
    · exact v12_5 hratio_pow (by push_cast; exact hred_int)
    · exact v15_2 hratio_pow (by push_cast; exact hred_int)
    · exact v15_4 hratio_pow (by push_cast; exact hred_int)
    · exact v20_3 hratio_pow (by push_cast; exact hred_int)
  · exact h3 m n k (by omega) hmn heq

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2
