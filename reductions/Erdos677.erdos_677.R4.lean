import FormalConjectures.ErdosProblems.«677»

-- Reduction Erdos677.erdos_677.R4 of Erdős Problem 677
-- Credit: @Ethan-prog-netizen (AI-assisted formalization for Ethan Cheung Wang)
-- Reference: https://github.com/Ethan-prog-netizen/erdos-677-k8-conditional/releases/tag/v4.1
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Erdős 677: exact length-eight reduction to 13 smooth genus-3 plane quartics

This reduction isolates the case `k = 8` (`H2` and `H3`) and leaves all other block lengths
`k ≠ 8` in `H1`.

Write `P₈(n) = (n+1)(n+2)⋯(n+8)` and `L₈(n) = lcm(n+1, …, n+8)`.
1. **Symmetric quartic factorization:** Setting `x = n² + 9n + 15`, pairing `(n+1)(n+8) = x - 7`,
   `(n+2)(n+7) = x - 1`, `(n+3)(n+6) = x + 3`, `(n+4)(n+5) = x + 5` gives
   `P₈(n) = f(x)` where `f(t) = (t+5)(t+3)(t-1)(t-7) = t⁴ - 42t² - 64t + 105`.
   Also `256 · P₈(n) = ((2n+9)² - 1)((2n+9)² - 9)((2n+9)² - 25)((2n+9)² - 49)`.
2. **Exact prime valuations of the defect `D₈(n) = P₈(n) / L₈(n)`:**
   * For `p ≥ 11`, any two elements of `{n+1, …, n+8}` differ by at most `7 < p`, so `v_p(D₈(n)) = 0`.
   * For `p = 2`, the four even elements have 2-adic valuations `{1, 1, 2, ≥ 3}` in some order,
     so removing the maximum leaves `v₂(D₈(n)) = 1 + 1 + 2 = 4`.
   * For `p ∈ {3, 5, 7}`, at most one element is divisible by `p²`, so removing the maximum
     valuation leaves the number of remaining multiples of `p`:
     `v₃(D₈(n)) = 1` if `n % 3 = 0` else `2`;
     `v₅(D₈(n)) = 0` if `n % 5 ≤ 1` else `1`;
     `v₇(D₈(n)) = 1` if `n % 7 = 6` else `0`.
   Hence `D₈(n) = 48 · c(n)` where `c(n) = c₃(n) c₅(n) c₇(n) ∣ 105` has minimal period `105`.
3. **Thirteen ratios:** Since `P₈` is strictly increasing, `L₈(m) = L₈(n)` with `m ≥ n + 8`
   forces `c(n) < c(m)` and `(c(n)/g) · f(y) = (c(m)/g) · f(x)` where `g = gcd(c(m), c(n))`.
   Over all pairs of divisors of `105` with `c(n) < c(m)`, the reduced pair `(A, B) = (c(m)/g, c(n)/g)`
   is one of the 13 pairs in `S₈`, split into the 7 unit-denominator curves `B = 1` (`H2`) and
   the 6 non-unit-denominator curves `B > 1` (`H3`).
-/

namespace OMA.R_Erdos677_erdos_677_R4

open Finset

/-- Block lengths other than 8. -/
def H1 : Prop :=
  ∀ m n k : ℕ, 0 < k → k ≠ 8 → m ≥ n + k →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Length 8, the 7 unit-denominator genus-3 quartics `f(y) = A · f(x)` (`A ∈ {3, 5, 7, 15, 21, 35, 105}`),
where `f(t) = t⁴ - 42t² - 64t + 105`, `x = n² + 9n + 15`, `y = m² + 9m + 15`. -/
def H2 : Prop :=
  ∀ m n : ℕ, n + 8 ≤ m →
    let x : ℤ := (n : ℤ) ^ 2 + 9 * n + 15
    let y : ℤ := (m : ℤ) ^ 2 + 9 * m + 15
    let fx : ℤ := x ^ 4 - 42 * x ^ 2 - 64 * x + 105
    let fy : ℤ := y ^ 4 - 42 * y ^ 2 - 64 * y + 105
    fy ≠ 3 * fx ∧ fy ≠ 5 * fx ∧ fy ≠ 7 * fx ∧ fy ≠ 15 * fx ∧
      fy ≠ 21 * fx ∧ fy ≠ 35 * fx ∧ fy ≠ 105 * fx

/-- Length 8, the 6 non-unit-denominator genus-3 quartics `B · f(y) = A · f(x)`
(`(A, B) ∈ {(5,3), (7,3), (7,5), (15,7), (21,5), (35,3)}`). -/
def H3 : Prop :=
  ∀ m n : ℕ, n + 8 ≤ m →
    let x : ℤ := (n : ℤ) ^ 2 + 9 * n + 15
    let y : ℤ := (m : ℤ) ^ 2 + 9 * m + 15
    let fx : ℤ := x ^ 4 - 42 * x ^ 2 - 64 * x + 105
    let fy : ℤ := y ^ 4 - 42 * y ^ 2 - 64 * y + 105
    3 * fy ≠ 5 * fx ∧ 3 * fy ≠ 7 * fx ∧ 5 * fy ≠ 7 * fx ∧
      7 * fy ≠ 15 * fx ∧ 5 * fy ≠ 21 * fx ∧ 3 * fy ≠ 35 * fx

lemma gcd_lcm_eq_nat_lcm (a b : ℕ) : GCDMonoid.lcm a b = Nat.lcm a b :=
  Nat.dvd_antisymm
    (lcm_dvd (Nat.dvd_lcm_left a b) (Nat.dvd_lcm_right a b))
    (Nat.lcm_dvd (dvd_lcm_left a b) (dvd_lcm_right a b))

lemma nat_normalize_eq (x : ℕ) : normalize x = x := by
  rcases normalize_associated x with ⟨u, hu⟩
  rw [Nat.isUnit_iff.mp u.isUnit, mul_one] at hu
  exact hu

lemma lcmInterval_eq_fold (n : ℕ) :
    Finset.lcmInterval n 8 =
      Nat.lcm (n + 1) (Nat.lcm (n + 2) (Nat.lcm (n + 3) (Nat.lcm (n + 4)
        (Nat.lcm (n + 5) (Nat.lcm (n + 6) (Nat.lcm (n + 7) (n + 8))))))) := by
  have hs : Finset.Ioc n (n + 8) =
      {n + 1, n + 2, n + 3, n + 4, n + 5, n + 6, n + 7, n + 8} := by
    ext x; simp only [mem_Ioc, mem_insert, mem_singleton]; omega
  simp only [Finset.lcmInterval, hs, Finset.lcm_insert, Finset.lcm_singleton, id_eq,
    nat_normalize_eq, gcd_lcm_eq_nat_lcm]

lemma em_factorization_lcm_eq_max {a b p : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.lcm a b).factorization p = max (a.factorization p) (b.factorization p) := by
  rw [Nat.factorization_lcm ha hb, Finsupp.sup_apply]

lemma factorization_mul_apply {a b p : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).factorization p = a.factorization p + b.factorization p := by
  rw [Nat.factorization_mul ha hb, Finsupp.add_apply]

lemma factorization_eq_zero_of_not_dvd {a p : ℕ} (h : ¬ p ∣ a) :
    a.factorization p = 0 :=
  Nat.factorization_eq_zero_of_not_dvd h

lemma factorization_eq_one_of_dvd_not_sq {a p : ℕ} (hp : p.Prime) (ha : a ≠ 0)
    (h1 : p ∣ a) (h2 : ¬ p ^ 2 ∣ a) : a.factorization p = 1 := by
  have hge : 1 ≤ a.factorization p := by
    rwa [← hp.pow_dvd_iff_le_factorization ha, pow_one]
  have hlt : ¬ 2 ≤ a.factorization p := by
    rwa [← hp.pow_dvd_iff_le_factorization ha]
  omega

lemma factorization_eq_two_of_sq_not_cube {a p : ℕ} (hp : p.Prime) (ha : a ≠ 0)
    (h1 : p ^ 2 ∣ a) (h2 : ¬ p ^ 3 ∣ a) : a.factorization p = 2 := by
  have hge : 2 ≤ a.factorization p := by
    rwa [← hp.pow_dvd_iff_le_factorization ha]
  have hlt : ¬ 3 ≤ a.factorization p := by
    rwa [← hp.pow_dvd_iff_le_factorization ha]
  omega

lemma factorization_ge_of_pow_dvd {a p k : ℕ} (hp : p.Prime) (ha : a ≠ 0)
    (h : p ^ k ∣ a) : k ≤ a.factorization p :=
  (hp.pow_dvd_iff_le_factorization ha).mp h

lemma block8_val_eq_sum_sub_max (n p : ℕ) :
    let v1 := (n + 1).factorization p
    let v2 := (n + 2).factorization p
    let v3 := (n + 3).factorization p
    let v4 := (n + 4).factorization p
    let v5 := (n + 5).factorization p
    let v6 := (n + 6).factorization p
    let v7 := (n + 7).factorization p
    let v8 := (n + 8).factorization p
    ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) * (n + 7) * (n + 8)).factorization p =
      v1 + v2 + v3 + v4 + v5 + v6 + v7 + v8 ∧
    (Finset.lcmInterval n 8).factorization p =
      max v1 (max v2 (max v3 (max v4 (max v5 (max v6 (max v7 v8)))))) := by
  have h1 : n + 1 ≠ 0 := by omega
  have h2 : n + 2 ≠ 0 := by omega
  have h3 : n + 3 ≠ 0 := by omega
  have h4 : n + 4 ≠ 0 := by omega
  have h5 : n + 5 ≠ 0 := by omega
  have h6 : n + 6 ≠ 0 := by omega
  have h7 : n + 7 ≠ 0 := by omega
  have h8 : n + 8 ≠ 0 := by omega
  constructor
  · repeat rw [factorization_mul_apply (by positivity) (by positivity)]
  · rw [lcmInterval_eq_fold]
    rw [em_factorization_lcm_eq_max h1 (by positivity)]
    rw [em_factorization_lcm_eq_max h2 (by positivity)]
    rw [em_factorization_lcm_eq_max h3 (by positivity)]
    rw [em_factorization_lcm_eq_max h4 (by positivity)]
    rw [em_factorization_lcm_eq_max h5 (by positivity)]
    rw [em_factorization_lcm_eq_max h6 (by positivity)]
    rw [em_factorization_lcm_eq_max h7 h8]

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
        List.sum_eq_zero (fun y hy => by
          rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
          simp [htz x hx])
      have hmax : t.foldr max 0 = 0 := by
        have hzero : ∀ l' : List ℕ, (∀ x ∈ l', x = 0) → l'.foldr max 0 = 0 := by
          intro l' hl'; induction l' with
          | nil => rfl
          | cons b s ihs =>
            simp [hl' b (by simp), ihs (fun x hx => hl' x (by simp [hx]))]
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
            clear ih hk hrest hbound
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
            rw [if_pos (by omega : 1 ≤ t.get k')] at hle_s
            exact hle_s
          rw [max_eq_right (by omega : a ≤ t.foldr max 0)]
          by_cases ha : 1 ≤ a <;> simp only [ha, ↓reduceIte] <;> omega
    exact hsplit l i0 hi0 (fun j hne => by by_contra hgt; push Not at hgt; exact hne (huniq j i0 hgt hi0))
  · push Not at h2
    exact sum_eq_max_add_cnt_sub1_of_le1 l (fun x hx => by
      rcases List.get_of_mem hx with ⟨i, rfl⟩; have := h2 i; omega) hpos

lemma sum_max_eq_of_at_most_one_ge2
    (v1 v2 v3 v4 v5 v6 v7 v8 : ℕ)
    (huniq : ∀ i j : Fin 8,
      2 ≤ (![v1, v2, v3, v4, v5, v6, v7, v8] i) →
      2 ≤ (![v1, v2, v3, v4, v5, v6, v7, v8] j) → i = j)
    (hpos : 1 ≤ v1 ∨ 1 ≤ v2 ∨ 1 ≤ v3 ∨ 1 ≤ v4 ∨ 1 ≤ v5 ∨ 1 ≤ v6 ∨ 1 ≤ v7 ∨ 1 ≤ v8) :
    v1 + v2 + v3 + v4 + v5 + v6 + v7 + v8 =
      max v1 (max v2 (max v3 (max v4 (max v5 (max v6 (max v7 v8)))))) +
      ((if 1 ≤ v1 then 1 else 0) + (if 1 ≤ v2 then 1 else 0) + (if 1 ≤ v3 then 1 else 0) +
       (if 1 ≤ v4 then 1 else 0) + (if 1 ≤ v5 then 1 else 0) + (if 1 ≤ v6 then 1 else 0) +
       (if 1 ≤ v7 then 1 else 0) + (if 1 ≤ v8 then 1 else 0) - 1) := by
  have hl := sum_eq_max_add_cnt_sub1_unique_ge2 [v1, v2, v3, v4, v5, v6, v7, v8]
    (fun i j hi hj => by
      have hi' : 2 ≤ (![v1, v2, v3, v4, v5, v6, v7, v8] i) := by fin_cases i <;> simpa using hi
      have hj' : 2 ≤ (![v1, v2, v3, v4, v5, v6, v7, v8] j) := by fin_cases j <;> simpa using hj
      exact huniq i j hi' hj')
    (by
      rcases hpos with h | h | h | h | h | h | h | h
      · exact ⟨v1, by simp, h⟩
      · exact ⟨v2, by simp, h⟩
      · exact ⟨v3, by simp, h⟩
      · exact ⟨v4, by simp, h⟩
      · exact ⟨v5, by simp, h⟩
      · exact ⟨v6, by simp, h⟩
      · exact ⟨v7, by simp, h⟩
      · exact ⟨v8, by simp, h⟩)
  simpa only [List.sum_cons, List.sum_nil, add_zero, List.foldr_cons, List.foldr_nil,
    Nat.max_zero, List.map_cons, List.map_nil, add_assoc] using hl

lemma uniq_pow_dvd_block8 (n q : ℕ) (hq : 8 ≤ q) (i j : Fin 8)
    (hi : q ∣ n + (i.val + 1)) (hj : q ∣ n + (j.val + 1)) : i = j := by
  have hsub : q ∣ ((n + (i.val + 1)) - (n + (j.val + 1))) := Nat.dvd_sub hi hj
  have hsub2 : q ∣ ((n + (j.val + 1)) - (n + (i.val + 1))) := Nat.dvd_sub hj hi
  by_contra hne
  have : i.val ≠ j.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne this with hlt | hgt
  · have hpos : 0 < (n + (j.val + 1)) - (n + (i.val + 1)) := by omega
    have hle := Nat.le_of_dvd hpos hsub2
    omega
  · have hpos : 0 < (n + (i.val + 1)) - (n + (j.val + 1)) := by omega
    have hle := Nat.le_of_dvd hpos hsub
    omega

lemma block8_defect_eq (n : ℕ) :
    Finset.lcmInterval n 8 *
      (48 * ((if n % 3 = 0 then 1 else 3) * (if n % 5 ≤ 1 then 1 else 5) *
             (if n % 7 = 6 then 7 else 1))) =
      (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) * (n + 7) * (n + 8) := by
  have hLpos : Finset.lcmInterval n 8 ≠ 0 := by
    rw [lcmInterval_eq_fold]
    positivity
  have hcpos : (48 * ((if n % 3 = 0 then 1 else 3) * (if n % 5 ≤ 1 then 1 else 5) *
      (if n % 7 = 6 then 7 else 1))) ≠ 0 := by
    split_ifs <;> decide
  have hPpos : (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) * (n + 7) * (n + 8) ≠ 0 := by
    positivity
  apply Nat.eq_of_factorization_eq (mul_ne_zero hLpos hcpos) hPpos
  intro p
  by_cases hp : p.Prime
  · rw [factorization_mul_apply hLpos hcpos]
    obtain ⟨hsum, hsup⟩ := block8_val_eq_sum_sub_max n p
    rw [hsum, hsup]
    have hfac_def :
        (48 * ((if n % 3 = 0 then 1 else 3) * (if n % 5 ≤ 1 then 1 else 5) *
               (if n % 7 = 6 then 7 else 1))).factorization p =
          (48 : ℕ).factorization p +
          (if n % 3 = 0 then 1 else 3).factorization p +
          (if n % 5 ≤ 1 then 1 else 5).factorization p +
          (if n % 7 = 6 then 7 else 1).factorization p := by
      have h1 : (if n % 3 = 0 then 1 else 3) ≠ 0 := by split_ifs <;> decide
      have h2 : (if n % 5 ≤ 1 then 1 else 5) ≠ 0 := by split_ifs <;> decide
      have h3 : (if n % 7 = 6 then 7 else 1) ≠ 0 := by split_ifs <;> decide
      rw [factorization_mul_apply (by decide) (by positivity)]
      rw [factorization_mul_apply (by positivity) h3]
      rw [factorization_mul_apply h1 h2]
      omega
    rw [hfac_def]
    by_cases hp2 : p = 2
    · subst hp2
      have h48 : (48 : ℕ).factorization 2 = 4 := by
        have h : (48 : ℕ) = 2 ^ 4 * 3 := by norm_num
        rw [h, factorization_mul_apply (by norm_num) (by norm_num),
            Nat.Prime.factorization_pow Nat.prime_two,
            factorization_eq_zero_of_not_dvd (by decide)]
        norm_num
      have h3z : (if n % 3 = 0 then 1 else 3).factorization 2 = 0 := by
        split_ifs <;> exact factorization_eq_zero_of_not_dvd (by decide)
      have h5z : (if n % 5 ≤ 1 then 1 else 5).factorization 2 = 0 := by
        split_ifs <;> exact factorization_eq_zero_of_not_dvd (by decide)
      have h7z : (if n % 7 = 6 then 7 else 1).factorization 2 = 0 := by
        split_ifs <;> exact factorization_eq_zero_of_not_dvd (by decide)
      rw [h48, h3z, h5z, h7z]
      have v0 : ∀ i : ℕ, 0 < i → (n + i) % 2 = 1 → (n + i).factorization 2 = 0 := fun i _ h =>
        factorization_eq_zero_of_not_dvd (by omega)
      have v1 : ∀ i : ℕ, 0 < i → (n + i) % 4 = 2 → (n + i).factorization 2 = 1 := fun i hi h =>
        factorization_eq_one_of_dvd_not_sq Nat.prime_two (by omega) (by omega) (by omega)
      have v2 : ∀ i : ℕ, 0 < i → (n + i) % 8 = 4 → (n + i).factorization 2 = 2 := fun i hi h =>
        factorization_eq_two_of_sq_not_cube Nat.prime_two (by omega) (by omega) (by omega)
      have v3 : ∀ i : ℕ, 0 < i → (n + i) % 8 = 0 → 3 ≤ (n + i).factorization 2 := fun i hi h =>
        factorization_ge_of_pow_dvd Nat.prime_two (by omega) (by omega)
      have hmod : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨
                  n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
      rcases hmod with h | h | h | h | h | h | h | h
      · rw [v0 1 (by decide) (by omega), v1 2 (by decide) (by omega), v0 3 (by decide) (by omega), v2 4 (by decide) (by omega),
            v0 5 (by decide) (by omega), v1 6 (by decide) (by omega), v0 7 (by decide) (by omega)]
        have := v3 8 (by decide) (by omega); omega
      · rw [v1 1 (by decide) (by omega), v0 2 (by decide) (by omega), v2 3 (by decide) (by omega), v0 4 (by decide) (by omega),
            v1 5 (by decide) (by omega), v0 6 (by decide) (by omega), v0 8 (by decide) (by omega)]
        have := v3 7 (by decide) (by omega); omega
      · rw [v0 1 (by decide) (by omega), v2 2 (by decide) (by omega), v0 3 (by decide) (by omega), v1 4 (by decide) (by omega),
            v0 5 (by decide) (by omega), v0 7 (by decide) (by omega), v1 8 (by decide) (by omega)]
        have := v3 6 (by decide) (by omega); omega
      · rw [v2 1 (by decide) (by omega), v0 2 (by decide) (by omega), v1 3 (by decide) (by omega), v0 4 (by decide) (by omega),
            v0 6 (by decide) (by omega), v1 7 (by decide) (by omega), v0 8 (by decide) (by omega)]
        have := v3 5 (by decide) (by omega); omega
      · rw [v0 1 (by decide) (by omega), v1 2 (by decide) (by omega), v0 3 (by decide) (by omega), v0 5 (by decide) (by omega),
            v1 6 (by decide) (by omega), v0 7 (by decide) (by omega), v2 8 (by decide) (by omega)]
        have := v3 4 (by decide) (by omega); omega
      · rw [v1 1 (by decide) (by omega), v0 2 (by decide) (by omega), v0 4 (by decide) (by omega), v1 5 (by decide) (by omega),
            v0 6 (by decide) (by omega), v2 7 (by decide) (by omega), v0 8 (by decide) (by omega)]
        have := v3 3 (by decide) (by omega); omega
      · rw [v0 1 (by decide) (by omega), v0 3 (by decide) (by omega), v1 4 (by decide) (by omega), v0 5 (by decide) (by omega),
            v2 6 (by decide) (by omega), v0 7 (by decide) (by omega), v1 8 (by decide) (by omega)]
        have := v3 2 (by decide) (by omega); omega
      · rw [v0 2 (by decide) (by omega), v1 3 (by decide) (by omega), v0 4 (by decide) (by omega), v2 5 (by decide) (by omega),
            v0 6 (by decide) (by omega), v1 7 (by decide) (by omega), v0 8 (by decide) (by omega)]
        have := v3 1 (by decide) (by omega); omega
    · by_cases hp3 : p = 3
      · subst hp3
        have h48 : (48 : ℕ).factorization 3 = 1 :=
          factorization_eq_one_of_dvd_not_sq Nat.prime_three (by decide) (by decide) (by decide)
        have h5z : (if n % 5 ≤ 1 then 1 else 5).factorization 3 = 0 := by
          split_ifs <;> exact factorization_eq_zero_of_not_dvd (by decide)
        have h7z : (if n % 7 = 6 then 7 else 1).factorization 3 = 0 := by
          split_ifs <;> exact factorization_eq_zero_of_not_dvd (by decide)
        have h3f : (if n % 3 = 0 then 1 else 3).factorization 3 = if n % 3 = 0 then 0 else 1 := by
          split_ifs
          · exact factorization_eq_zero_of_not_dvd (by decide)
          · exact factorization_eq_one_of_dvd_not_sq Nat.prime_three (by decide) (by decide) (by decide)
        rw [h48, h3f, h5z, h7z]
        have huniq : ∀ i j : Fin 8,
            2 ≤ (![(n+1).factorization 3, (n+2).factorization 3, (n+3).factorization 3,
                   (n+4).factorization 3, (n+5).factorization 3, (n+6).factorization 3,
                   (n+7).factorization 3, (n+8).factorization 3] i) →
            2 ≤ (![(n+1).factorization 3, (n+2).factorization 3, (n+3).factorization 3,
                   (n+4).factorization 3, (n+5).factorization 3, (n+6).factorization 3,
                   (n+7).factorization 3, (n+8).factorization 3] j) → i = j := by
          intro i j hi hj
          have hd : ∀ t : Fin 8,
              2 ≤ (![(n+1).factorization 3, (n+2).factorization 3, (n+3).factorization 3,
                     (n+4).factorization 3, (n+5).factorization 3, (n+6).factorization 3,
                     (n+7).factorization 3, (n+8).factorization 3] t) →
              9 ∣ n + (t.val + 1) := by
            intro t ht
            fin_cases t <;> dsimp at ht ⊢ <;>
              exact (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mpr ht
          exact uniq_pow_dvd_block8 n 9 (by omega) i j (hd i hi) (hd j hj)
        have hiff : ∀ k : ℕ, 0 < k → ((1 ≤ (n + k).factorization 3) ↔ (3 ∣ n + k)) := fun k hk => by
          simpa only [pow_one] using (Nat.prime_three.pow_dvd_iff_le_factorization (n := n + k) (k := 1) (by omega)).symm
        have hpos : 1 ≤ (n+1).factorization 3 ∨ 1 ≤ (n+2).factorization 3 ∨
            1 ≤ (n+3).factorization 3 ∨ 1 ≤ (n+4).factorization 3 ∨
            1 ≤ (n+5).factorization 3 ∨ 1 ≤ (n+6).factorization 3 ∨
            1 ≤ (n+7).factorization 3 ∨ 1 ≤ (n+8).factorization 3 := by
          simp only [hiff 1 (by decide), hiff 2 (by decide), hiff 3 (by decide), hiff 4 (by decide), hiff 5 (by decide), hiff 6 (by decide), hiff 7 (by decide), hiff 8 (by decide)]; omega
        rw [sum_max_eq_of_at_most_one_ge2 _ _ _ _ _ _ _ _ huniq hpos]
        simp only [hiff 1 (by decide), hiff 2 (by decide), hiff 3 (by decide), hiff 4 (by decide),
          hiff 5 (by decide), hiff 6 (by decide), hiff 7 (by decide), hiff 8 (by decide)]
        have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
        rcases hmod with h | h | h
        · rw [if_pos (by omega : n % 3 = 0),
              if_neg (by omega : ¬ 3 ∣ n + 1), if_neg (by omega : ¬ 3 ∣ n + 2),
              if_pos (by omega : 3 ∣ n + 3), if_neg (by omega : ¬ 3 ∣ n + 4),
              if_neg (by omega : ¬ 3 ∣ n + 5), if_pos (by omega : 3 ∣ n + 6),
              if_neg (by omega : ¬ 3 ∣ n + 7), if_neg (by omega : ¬ 3 ∣ n + 8)]
        · rw [if_neg (by omega : ¬ n % 3 = 0),
              if_neg (by omega : ¬ 3 ∣ n + 1), if_pos (by omega : 3 ∣ n + 2),
              if_neg (by omega : ¬ 3 ∣ n + 3), if_neg (by omega : ¬ 3 ∣ n + 4),
              if_pos (by omega : 3 ∣ n + 5), if_neg (by omega : ¬ 3 ∣ n + 6),
              if_neg (by omega : ¬ 3 ∣ n + 7), if_pos (by omega : 3 ∣ n + 8)]
        · rw [if_neg (by omega : ¬ n % 3 = 0),
              if_pos (by omega : 3 ∣ n + 1), if_neg (by omega : ¬ 3 ∣ n + 2),
              if_neg (by omega : ¬ 3 ∣ n + 3), if_pos (by omega : 3 ∣ n + 4),
              if_neg (by omega : ¬ 3 ∣ n + 5), if_neg (by omega : ¬ 3 ∣ n + 6),
              if_pos (by omega : 3 ∣ n + 7), if_neg (by omega : ¬ 3 ∣ n + 8)]
      · by_cases hp5 : p = 5
        · subst hp5
          have h48 : (48 : ℕ).factorization 5 = 0 := factorization_eq_zero_of_not_dvd (by decide)
          have h3z : (if n % 3 = 0 then 1 else 3).factorization 5 = 0 := by
            split_ifs <;> exact factorization_eq_zero_of_not_dvd (by decide)
          have h7z : (if n % 7 = 6 then 7 else 1).factorization 5 = 0 := by
            split_ifs <;> exact factorization_eq_zero_of_not_dvd (by decide)
          have h5f : (if n % 5 ≤ 1 then 1 else 5).factorization 5 = if n % 5 ≤ 1 then 0 else 1 := by
            split_ifs
            · exact factorization_eq_zero_of_not_dvd (by decide)
            · exact factorization_eq_one_of_dvd_not_sq Nat.prime_five (by decide) (by decide) (by decide)
          rw [h48, h3z, h5f, h7z]
          have huniq : ∀ i j : Fin 8,
              2 ≤ (![(n+1).factorization 5, (n+2).factorization 5, (n+3).factorization 5,
                     (n+4).factorization 5, (n+5).factorization 5, (n+6).factorization 5,
                     (n+7).factorization 5, (n+8).factorization 5] i) →
              2 ≤ (![(n+1).factorization 5, (n+2).factorization 5, (n+3).factorization 5,
                     (n+4).factorization 5, (n+5).factorization 5, (n+6).factorization 5,
                     (n+7).factorization 5, (n+8).factorization 5] j) → i = j := by
            intro i j hi hj
            have hd : ∀ t : Fin 8,
                2 ≤ (![(n+1).factorization 5, (n+2).factorization 5, (n+3).factorization 5,
                       (n+4).factorization 5, (n+5).factorization 5, (n+6).factorization 5,
                       (n+7).factorization 5, (n+8).factorization 5] t) →
                25 ∣ n + (t.val + 1) := by
              intro t ht
              fin_cases t <;> dsimp at ht ⊢ <;>
                exact (Nat.prime_five.pow_dvd_iff_le_factorization (by omega)).mpr ht
            exact uniq_pow_dvd_block8 n 25 (by omega) i j (hd i hi) (hd j hj)
          have hiff : ∀ k : ℕ, 0 < k → ((1 ≤ (n + k).factorization 5) ↔ (5 ∣ n + k)) := fun k hk => by
            simpa only [pow_one] using (Nat.prime_five.pow_dvd_iff_le_factorization (n := n + k) (k := 1) (by omega)).symm
          have hpos : 1 ≤ (n+1).factorization 5 ∨ 1 ≤ (n+2).factorization 5 ∨
              1 ≤ (n+3).factorization 5 ∨ 1 ≤ (n+4).factorization 5 ∨
              1 ≤ (n+5).factorization 5 ∨ 1 ≤ (n+6).factorization 5 ∨
              1 ≤ (n+7).factorization 5 ∨ 1 ≤ (n+8).factorization 5 := by
            simp only [hiff 1 (by decide), hiff 2 (by decide), hiff 3 (by decide), hiff 4 (by decide), hiff 5 (by decide), hiff 6 (by decide), hiff 7 (by decide), hiff 8 (by decide)]; omega
          rw [sum_max_eq_of_at_most_one_ge2 _ _ _ _ _ _ _ _ huniq hpos]
          simp only [hiff 1 (by decide), hiff 2 (by decide), hiff 3 (by decide), hiff 4 (by decide),
            hiff 5 (by decide), hiff 6 (by decide), hiff 7 (by decide), hiff 8 (by decide)]
          have hmod : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
          rcases hmod with h | h | h | h | h
          · rw [if_pos (by omega : n % 5 ≤ 1),
                if_neg (by omega : ¬ 5 ∣ n + 1), if_neg (by omega : ¬ 5 ∣ n + 2),
                if_neg (by omega : ¬ 5 ∣ n + 3), if_neg (by omega : ¬ 5 ∣ n + 4),
                if_pos (by omega : 5 ∣ n + 5), if_neg (by omega : ¬ 5 ∣ n + 6),
                if_neg (by omega : ¬ 5 ∣ n + 7), if_neg (by omega : ¬ 5 ∣ n + 8)]
          · rw [if_pos (by omega : n % 5 ≤ 1),
                if_neg (by omega : ¬ 5 ∣ n + 1), if_neg (by omega : ¬ 5 ∣ n + 2),
                if_neg (by omega : ¬ 5 ∣ n + 3), if_pos (by omega : 5 ∣ n + 4),
                if_neg (by omega : ¬ 5 ∣ n + 5), if_neg (by omega : ¬ 5 ∣ n + 6),
                if_neg (by omega : ¬ 5 ∣ n + 7), if_neg (by omega : ¬ 5 ∣ n + 8)]
          · rw [if_neg (by omega : ¬ n % 5 ≤ 1),
                if_neg (by omega : ¬ 5 ∣ n + 1), if_neg (by omega : ¬ 5 ∣ n + 2),
                if_pos (by omega : 5 ∣ n + 3), if_neg (by omega : ¬ 5 ∣ n + 4),
                if_neg (by omega : ¬ 5 ∣ n + 5), if_neg (by omega : ¬ 5 ∣ n + 6),
                if_neg (by omega : ¬ 5 ∣ n + 7), if_pos (by omega : 5 ∣ n + 8)]
          · rw [if_neg (by omega : ¬ n % 5 ≤ 1),
                if_neg (by omega : ¬ 5 ∣ n + 1), if_pos (by omega : 5 ∣ n + 2),
                if_neg (by omega : ¬ 5 ∣ n + 3), if_neg (by omega : ¬ 5 ∣ n + 4),
                if_neg (by omega : ¬ 5 ∣ n + 5), if_neg (by omega : ¬ 5 ∣ n + 6),
                if_pos (by omega : 5 ∣ n + 7), if_neg (by omega : ¬ 5 ∣ n + 8)]
          · rw [if_neg (by omega : ¬ n % 5 ≤ 1),
                if_pos (by omega : 5 ∣ n + 1), if_neg (by omega : ¬ 5 ∣ n + 2),
                if_neg (by omega : ¬ 5 ∣ n + 3), if_neg (by omega : ¬ 5 ∣ n + 4),
                if_neg (by omega : ¬ 5 ∣ n + 5), if_pos (by omega : 5 ∣ n + 6),
                if_neg (by omega : ¬ 5 ∣ n + 7), if_neg (by omega : ¬ 5 ∣ n + 8)]
        · by_cases hp7 : p = 7
          · subst hp7
            have h48 : (48 : ℕ).factorization 7 = 0 := factorization_eq_zero_of_not_dvd (by decide)
            have h3z : (if n % 3 = 0 then 1 else 3).factorization 7 = 0 := by
              split_ifs <;> exact factorization_eq_zero_of_not_dvd (by decide)
            have h5z : (if n % 5 ≤ 1 then 1 else 5).factorization 7 = 0 := by
              split_ifs <;> exact factorization_eq_zero_of_not_dvd (by decide)
            have h7f : (if n % 7 = 6 then 7 else 1).factorization 7 = if n % 7 = 6 then 1 else 0 := by
              split_ifs
              · exact factorization_eq_one_of_dvd_not_sq (by decide) (by decide) (by decide) (by decide)
              · exact factorization_eq_zero_of_not_dvd (by decide)
            rw [h48, h3z, h5z, h7f]
            have hp7' : Nat.Prime 7 := by decide
            have huniq : ∀ i j : Fin 8,
                2 ≤ (![(n+1).factorization 7, (n+2).factorization 7, (n+3).factorization 7,
                       (n+4).factorization 7, (n+5).factorization 7, (n+6).factorization 7,
                       (n+7).factorization 7, (n+8).factorization 7] i) →
                2 ≤ (![(n+1).factorization 7, (n+2).factorization 7, (n+3).factorization 7,
                       (n+4).factorization 7, (n+5).factorization 7, (n+6).factorization 7,
                       (n+7).factorization 7, (n+8).factorization 7] j) → i = j := by
              intro i j hi hj
              have hd : ∀ t : Fin 8,
                  2 ≤ (![(n+1).factorization 7, (n+2).factorization 7, (n+3).factorization 7,
                         (n+4).factorization 7, (n+5).factorization 7, (n+6).factorization 7,
                         (n+7).factorization 7, (n+8).factorization 7] t) →
                  49 ∣ n + (t.val + 1) := by
                intro t ht
                fin_cases t <;> dsimp at ht ⊢ <;>
                  exact (hp7'.pow_dvd_iff_le_factorization (by omega)).mpr ht
              exact uniq_pow_dvd_block8 n 49 (by omega) i j (hd i hi) (hd j hj)
            have hiff : ∀ k : ℕ, 0 < k → ((1 ≤ (n + k).factorization 7) ↔ (7 ∣ n + k)) := fun k hk => by
              simpa only [pow_one] using (hp7'.pow_dvd_iff_le_factorization (n := n + k) (k := 1) (by omega)).symm
            have hpos : 1 ≤ (n+1).factorization 7 ∨ 1 ≤ (n+2).factorization 7 ∨
                1 ≤ (n+3).factorization 7 ∨ 1 ≤ (n+4).factorization 7 ∨
                1 ≤ (n+5).factorization 7 ∨ 1 ≤ (n+6).factorization 7 ∨
                1 ≤ (n+7).factorization 7 ∨ 1 ≤ (n+8).factorization 7 := by
              simp only [hiff 1 (by decide), hiff 2 (by decide), hiff 3 (by decide), hiff 4 (by decide), hiff 5 (by decide), hiff 6 (by decide), hiff 7 (by decide), hiff 8 (by decide)]; omega
            rw [sum_max_eq_of_at_most_one_ge2 _ _ _ _ _ _ _ _ huniq hpos]
            simp only [hiff 1 (by decide), hiff 2 (by decide), hiff 3 (by decide), hiff 4 (by decide),
              hiff 5 (by decide), hiff 6 (by decide), hiff 7 (by decide), hiff 8 (by decide)]
            have hmod : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨
                        n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
            rcases hmod with h | h | h | h | h | h | h
            · rw [if_neg (by omega : ¬ n % 7 = 6),
                  if_neg (by omega : ¬ 7 ∣ n + 1), if_neg (by omega : ¬ 7 ∣ n + 2),
                  if_neg (by omega : ¬ 7 ∣ n + 3), if_neg (by omega : ¬ 7 ∣ n + 4),
                  if_neg (by omega : ¬ 7 ∣ n + 5), if_neg (by omega : ¬ 7 ∣ n + 6),
                  if_pos (by omega : 7 ∣ n + 7), if_neg (by omega : ¬ 7 ∣ n + 8)]
            · rw [if_neg (by omega : ¬ n % 7 = 6),
                  if_neg (by omega : ¬ 7 ∣ n + 1), if_neg (by omega : ¬ 7 ∣ n + 2),
                  if_neg (by omega : ¬ 7 ∣ n + 3), if_neg (by omega : ¬ 7 ∣ n + 4),
                  if_neg (by omega : ¬ 7 ∣ n + 5), if_pos (by omega : 7 ∣ n + 6),
                  if_neg (by omega : ¬ 7 ∣ n + 7), if_neg (by omega : ¬ 7 ∣ n + 8)]
            · rw [if_neg (by omega : ¬ n % 7 = 6),
                  if_neg (by omega : ¬ 7 ∣ n + 1), if_neg (by omega : ¬ 7 ∣ n + 2),
                  if_neg (by omega : ¬ 7 ∣ n + 3), if_neg (by omega : ¬ 7 ∣ n + 4),
                  if_pos (by omega : 7 ∣ n + 5), if_neg (by omega : ¬ 7 ∣ n + 6),
                  if_neg (by omega : ¬ 7 ∣ n + 7), if_neg (by omega : ¬ 7 ∣ n + 8)]
            · rw [if_neg (by omega : ¬ n % 7 = 6),
                  if_neg (by omega : ¬ 7 ∣ n + 1), if_neg (by omega : ¬ 7 ∣ n + 2),
                  if_neg (by omega : ¬ 7 ∣ n + 3), if_pos (by omega : 7 ∣ n + 4),
                  if_neg (by omega : ¬ 7 ∣ n + 5), if_neg (by omega : ¬ 7 ∣ n + 6),
                  if_neg (by omega : ¬ 7 ∣ n + 7), if_neg (by omega : ¬ 7 ∣ n + 8)]
            · rw [if_neg (by omega : ¬ n % 7 = 6),
                  if_neg (by omega : ¬ 7 ∣ n + 1), if_neg (by omega : ¬ 7 ∣ n + 2),
                  if_pos (by omega : 7 ∣ n + 3), if_neg (by omega : ¬ 7 ∣ n + 4),
                  if_neg (by omega : ¬ 7 ∣ n + 5), if_neg (by omega : ¬ 7 ∣ n + 6),
                  if_neg (by omega : ¬ 7 ∣ n + 7), if_neg (by omega : ¬ 7 ∣ n + 8)]
            · rw [if_neg (by omega : ¬ n % 7 = 6),
                  if_neg (by omega : ¬ 7 ∣ n + 1), if_pos (by omega : 7 ∣ n + 2),
                  if_neg (by omega : ¬ 7 ∣ n + 3), if_neg (by omega : ¬ 7 ∣ n + 4),
                  if_neg (by omega : ¬ 7 ∣ n + 5), if_neg (by omega : ¬ 7 ∣ n + 6),
                  if_neg (by omega : ¬ 7 ∣ n + 7), if_neg (by omega : ¬ 7 ∣ n + 8)]
            · rw [if_pos (by omega : n % 7 = 6),
                  if_pos (by omega : 7 ∣ n + 1), if_neg (by omega : ¬ 7 ∣ n + 2),
                  if_neg (by omega : ¬ 7 ∣ n + 3), if_neg (by omega : ¬ 7 ∣ n + 4),
                  if_neg (by omega : ¬ 7 ∣ n + 5), if_neg (by omega : ¬ 7 ∣ n + 6),
                  if_neg (by omega : ¬ 7 ∣ n + 7), if_pos (by omega : 7 ∣ n + 8)]
          · have hp11 : 11 ≤ p := by
              have h2 := hp.two_le
              by_contra hlt
              interval_cases p
              · contradiction
              · contradiction
              · exact absurd hp (by decide)
              · contradiction
              · exact absurd hp (by decide)
              · contradiction
              · exact absurd hp (by decide)
              · exact absurd hp (by decide)
              · exact absurd hp (by decide)
            have h48 : (48 : ℕ).factorization p = 0 := by
              apply factorization_eq_zero_of_not_dvd
              intro h
              rcases hp.dvd_mul.mp (show p ∣ 2 ^ 4 * 3 from h) with h2 | h3
              · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h2); omega
              · have := Nat.le_of_dvd (by decide) h3; omega
            have h3z : (if n % 3 = 0 then 1 else 3).factorization p = 0 := by
              split_ifs <;> exact factorization_eq_zero_of_not_dvd (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
            have h5z : (if n % 5 ≤ 1 then 1 else 5).factorization p = 0 := by
              split_ifs <;> exact factorization_eq_zero_of_not_dvd (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
            have h7z : (if n % 7 = 6 then 7 else 1).factorization p = 0 := by
              split_ifs <;> exact factorization_eq_zero_of_not_dvd (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
            rw [h48, h3z, h5z, h7z]
            have huniq_p : ∀ i j : Fin 8,
                p ∣ n + (i.val + 1) → p ∣ n + (j.val + 1) → i = j := fun i j hi hj =>
              uniq_pow_dvd_block8 n p (by omega) i j hi hj
            have hzero_other : ∀ i j : Fin 8, i ≠ j →
                (n + (i.val + 1)).factorization p ≠ 0 →
                (n + (j.val + 1)).factorization p = 0 := by
              intro i j hne hi
              by_contra hj
              have hdi : p ∣ n + (i.val + 1) := by
                by_contra hn; exact hi (factorization_eq_zero_of_not_dvd hn)
              have hdj : p ∣ n + (j.val + 1) := by
                by_contra hn; exact hj (factorization_eq_zero_of_not_dvd hn)
              exact hne (huniq_p i j hdi hdj)
            by_cases h1 : (n+1).factorization p ≠ 0
            · have z2 : (n+2).factorization p = 0 := hzero_other 0 1 (by decide) h1
              have z3 : (n+3).factorization p = 0 := hzero_other 0 2 (by decide) h1
              have z4 : (n+4).factorization p = 0 := hzero_other 0 3 (by decide) h1
              have z5 : (n+5).factorization p = 0 := hzero_other 0 4 (by decide) h1
              have z6 : (n+6).factorization p = 0 := hzero_other 0 5 (by decide) h1
              have z7 : (n+7).factorization p = 0 := hzero_other 0 6 (by decide) h1
              have z8 : (n+8).factorization p = 0 := hzero_other 0 7 (by decide) h1
              rw [z2, z3, z4, z5, z6, z7, z8]
              simp only [Nat.max_zero, Nat.zero_max, zero_add, add_zero]
            · push Not at h1; rw [h1]
              by_cases h2 : (n+2).factorization p ≠ 0
              · have z3 : (n+3).factorization p = 0 := hzero_other 1 2 (by decide) h2
                have z4 : (n+4).factorization p = 0 := hzero_other 1 3 (by decide) h2
                have z5 : (n+5).factorization p = 0 := hzero_other 1 4 (by decide) h2
                have z6 : (n+6).factorization p = 0 := hzero_other 1 5 (by decide) h2
                have z7 : (n+7).factorization p = 0 := hzero_other 1 6 (by decide) h2
                have z8 : (n+8).factorization p = 0 := hzero_other 1 7 (by decide) h2
                rw [z3, z4, z5, z6, z7, z8]
                simp only [Nat.max_zero, Nat.zero_max, zero_add, add_zero]
              · push Not at h2; rw [h2]
                by_cases h3 : (n+3).factorization p ≠ 0
                · have z4 : (n+4).factorization p = 0 := hzero_other 2 3 (by decide) h3
                  have z5 : (n+5).factorization p = 0 := hzero_other 2 4 (by decide) h3
                  have z6 : (n+6).factorization p = 0 := hzero_other 2 5 (by decide) h3
                  have z7 : (n+7).factorization p = 0 := hzero_other 2 6 (by decide) h3
                  have z8 : (n+8).factorization p = 0 := hzero_other 2 7 (by decide) h3
                  rw [z4, z5, z6, z7, z8]
                  simp only [Nat.max_zero, Nat.zero_max, zero_add, add_zero]
                · push Not at h3; rw [h3]
                  by_cases h4 : (n+4).factorization p ≠ 0
                  · have z5 : (n+5).factorization p = 0 := hzero_other 3 4 (by decide) h4
                    have z6 : (n+6).factorization p = 0 := hzero_other 3 5 (by decide) h4
                    have z7 : (n+7).factorization p = 0 := hzero_other 3 6 (by decide) h4
                    have z8 : (n+8).factorization p = 0 := hzero_other 3 7 (by decide) h4
                    rw [z5, z6, z7, z8]
                    simp only [Nat.max_zero, Nat.zero_max, zero_add, add_zero]
                  · push Not at h4; rw [h4]
                    by_cases h5 : (n+5).factorization p ≠ 0
                    · have z6 : (n+6).factorization p = 0 := hzero_other 4 5 (by decide) h5
                      have z7 : (n+7).factorization p = 0 := hzero_other 4 6 (by decide) h5
                      have z8 : (n+8).factorization p = 0 := hzero_other 4 7 (by decide) h5
                      rw [z6, z7, z8]
                      simp only [Nat.max_zero, Nat.zero_max, zero_add, add_zero]
                    · push Not at h5; rw [h5]
                      by_cases h6 : (n+6).factorization p ≠ 0
                      · have z7 : (n+7).factorization p = 0 := hzero_other 5 6 (by decide) h6
                        have z8 : (n+8).factorization p = 0 := hzero_other 5 7 (by decide) h6
                        rw [z7, z8]
                        simp only [Nat.max_zero, Nat.zero_max, zero_add, add_zero]
                      · push Not at h6; rw [h6]
                        by_cases h7 : (n+7).factorization p ≠ 0
                        · have z8 : (n+8).factorization p = 0 := hzero_other 6 7 (by decide) h7
                          rw [z8]
                          simp only [Nat.max_zero, Nat.zero_max, zero_add, add_zero]
                        · push Not at h7; rw [h7]
                          simp only [Nat.max_zero, Nat.zero_max, zero_add, add_zero]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma block8_eq_quartic (n : ℕ) :
    let x : ℤ := (n : ℤ) ^ 2 + 9 * n + 15
    (((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) * (n + 7) * (n + 8) : ℕ) : ℤ) =
      x ^ 4 - 42 * x ^ 2 - 64 * x + 105 := by
  dsimp only
  push_cast
  ring

lemma ratio_classification (a b : ℕ)
    (ha : a ∈ ({1, 3, 5, 7, 15, 21, 35, 105} : Finset ℕ))
    (hb : b ∈ ({1, 3, 5, 7, 15, 21, 35, 105} : Finset ℕ))
    (hlt : b < a) :
    let g := Nat.gcd a b
    (a / g, b / g) ∈ ({(3, 1), (5, 1), (7, 1), (15, 1), (21, 1), (35, 1), (105, 1),
                        (5, 3), (7, 3), (7, 5), (15, 7), (21, 5), (35, 3)} : Finset (ℕ × ℕ)) := by
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | omega | decide

lemma c_mem_div105 (n : ℕ) :
    ((if n % 3 = 0 then 1 else 3) * (if n % 5 ≤ 1 then 1 else 5) *
     (if n % 7 = 6 then 7 else 1)) ∈ ({1, 3, 5, 7, 15, 21, 35, 105} : Finset ℕ) := by
  split_ifs <;> decide

lemma block8_strict_mono {n m : ℕ} (h : n < m) :
    (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) * (n + 7) * (n + 8) <
      (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) * (m + 7) * (m + 8) := by
  gcongr

theorem main : H1 → H2 → H3 → type_of% @Erdos677.erdos_677 := by
  intro h1 h2 h3 m n k hk hmn heq
  by_cases hk8 : k = 8
  · subst hk8
    have hm_def := block8_defect_eq m
    have hn_def := block8_defect_eq n
    set cm : ℕ := (if m % 3 = 0 then 1 else 3) * (if m % 5 ≤ 1 then 1 else 5) *
      (if m % 7 = 6 then 7 else 1)
    set cn : ℕ := (if n % 3 = 0 then 1 else 3) * (if n % 5 ≤ 1 then 1 else 5) *
      (if n % 7 = 6 then 7 else 1)
    set Pm : ℕ := (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) * (m + 7) * (m + 8)
    set Pn : ℕ := (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) * (n + 7) * (n + 8)
    have hP_lt : Pn < Pm := block8_strict_mono (by omega)
    have hLpos : 0 < Finset.lcmInterval n 8 := by
      rw [lcmInterval_eq_fold]; positivity
    have hcm_gt : cn < cm := by
      by_contra hle
      push Not at hle
      have : Pm ≤ Pn := by
        calc Pm = Finset.lcmInterval m 8 * (48 * cm) := hm_def.symm
          _ = Finset.lcmInterval n 8 * (48 * cm) := by rw [heq]
          _ ≤ Finset.lcmInterval n 8 * (48 * cn) := by gcongr
          _ = Pn := hn_def
      omega
    have hcross : cn * Pm = cm * Pn := by
      calc cn * Pm = cn * (Finset.lcmInterval m 8 * (48 * cm)) := by rw [hm_def]
        _ = cn * (Finset.lcmInterval n 8 * (48 * cm)) := by rw [heq]
        _ = cm * (Finset.lcmInterval n 8 * (48 * cn)) := by ring
        _ = cm * Pn := by rw [hn_def]
    set g : ℕ := Nat.gcd cm cn
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left cn (by
      have := c_mem_div105 m; simp only [mem_insert, mem_singleton] at this; omega)
    have hred : (cn / g) * Pm = (cm / g) * Pn := by
      apply Nat.eq_of_mul_eq_mul_left hg_pos
      calc g * ((cn / g) * Pm) = (g * (cn / g)) * Pm := by ring
        _ = cn * Pm := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right cm cn)]
        _ = cm * Pn := hcross
        _ = (g * (cm / g)) * Pn := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left cm cn)]
        _ = g * ((cm / g) * Pn) := by ring
    have hred_int : ((cn / g : ℕ) : ℤ) * (Pm : ℤ) = ((cm / g : ℕ) : ℤ) * (Pn : ℤ) := by
      exact_mod_cast hred
    have hPm_eq : (Pm : ℤ) = ((m : ℤ) ^ 2 + 9 * m + 15) ^ 4 -
        42 * ((m : ℤ) ^ 2 + 9 * m + 15) ^ 2 - 64 * ((m : ℤ) ^ 2 + 9 * m + 15) + 105 :=
      block8_eq_quartic m
    have hPn_eq : (Pn : ℤ) = ((n : ℤ) ^ 2 + 9 * n + 15) ^ 4 -
        42 * ((n : ℤ) ^ 2 + 9 * n + 15) ^ 2 - 64 * ((n : ℤ) ^ 2 + 9 * n + 15) + 105 :=
      block8_eq_quartic n
    rw [hPm_eq, hPn_eq] at hred_int
    have hmem := ratio_classification cm cn (c_mem_div105 m) (c_mem_div105 n) hcm_gt
    have hh2 := h2 m n hmn
    have hh3 := h3 m n hmn
    dsimp only at hmem hh2 hh3
    obtain ⟨h3_1, h5_1, h7_1, h15_1, h21_1, h35_1, h105_1⟩ := hh2
    obtain ⟨h5_3, h7_3, h7_5, h15_7, h21_5, h35_3⟩ := hh3
    simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ |
      ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
    all_goals rw [hA, hB] at hred_int; push_cast at hred_int
    · exact h3_1 (by linarith)
    · exact h5_1 (by linarith)
    · exact h7_1 (by linarith)
    · exact h15_1 (by linarith)
    · exact h21_1 (by linarith)
    · exact h35_1 (by linarith)
    · exact h105_1 (by linarith)
    · exact h5_3 (by linarith)
    · exact h7_3 (by linarith)
    · exact h7_5 (by linarith)
    · exact h15_7 (by linarith)
    · exact h21_5 (by linarith)
    · exact h35_3 (by linarith)
  · exact h1 m n k hk hk8 hmn heq

end OMA.R_Erdos677_erdos_677_R4
