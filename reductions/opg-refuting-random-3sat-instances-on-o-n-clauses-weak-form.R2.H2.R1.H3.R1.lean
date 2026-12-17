import OMAReductions.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R1

-- Reduction opg-refuting-random-3sat-instances-on-o-n-clauses-weak-form.R2.H2.R1.H3.R1 of step H3
-- (density 6: for infinitely many n a strict majority of the instances with 6n clauses has an
-- assignment leaving at most n/6 clauses unsatisfied).
-- Credit: @MK-Henry
-- Method: Z counts the assignments with the balanced clause profile nu = (3/80, 21/40, 27/80, 1/10)
-- (fractions of clauses with 0, 1, 2, 3 true literals), which leaves 0.225 n clauses open.
-- H1 is the second moment E Z^2 <= (6n+1)^7 (E Z)^2. On paper: a Chernoff bound for the pair
-- profile with overlap-dependent duals, checked with interval arithmetic for every overlap,
-- and a Taylor bound near overlap 1/2.
-- H2 is the planted statement: two parallel rounds of the rule "flip v when more clauses with v
-- are open than are carried by v alone" bring the profile formulas under 997n/6000 open clauses
-- in at least 1 % of the cases. On paper: the local limit is a Poisson tree, on which the expected
-- number of open clauses after the two rounds is 0.163356 n, below 997n/6000; Markov gives 1.7 %.
-- main: the sign flip x -> x xor a(v) carries assignment a to the all-true one and commutes with
-- the rule, so the repaired assignments are 1 % of all profile pairs; Cauchy-Schwarz with H1
-- gives a fraction 1/(10^4 (6n+1)^7) of instances with an assignment within 997n/6000 open clauses;
-- the optimum changes by at most 1 per clause, so the exponential concentration bound (induction
-- over the clauses with Hoeffding's lemma) lifts this to a strict majority within n/6, for
-- n = 40q >= 10^82.

namespace OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R1_H3_R1

open Finset
open OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form

/-- Second moment of the number of assignments with the clause profile
`(9, 126, 81, 24) * n / 40` (clauses with 0, 1, 2, 3 true literals) at density 6:
`E Z^2 ≤ (6n+1)^7 (E Z)^2`, written as a counting statement over formulas,
pairs (formula, assignment) and triples (formula, assignment, assignment). -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n →
    Fintype.card (Fin (6*n) → Fin 3 → Fin n × Bool) *
      #(univ.filter (fun x : (Fin (6*n) → Fin 3 → Fin n × Bool) × (Fin n → Bool) × (Fin n → Bool) =>
        (∀ t : Fin 4,
          40 * #(univ.filter (fun j : Fin (6*n) =>
            #(univ.filter (fun k : Fin 3 => x.2.1 (x.1 j k).1 = (x.1 j k).2)) = (t:ℕ))) =
              (![9, 126, 81, 24] : Fin 4 → ℕ) t * n) ∧
        (∀ t : Fin 4,
          40 * #(univ.filter (fun j : Fin (6*n) =>
            #(univ.filter (fun k : Fin 3 => x.2.2 (x.1 j k).1 = (x.1 j k).2)) = (t:ℕ))) =
              (![9, 126, 81, 24] : Fin 4 → ℕ) t * n)))
    ≤ (6*n+1) ^ 7 *
      #(univ.filter (fun x : (Fin (6*n) → Fin 3 → Fin n × Bool) × (Fin n → Bool) =>
        ∀ t : Fin 4,
          40 * #(univ.filter (fun j : Fin (6*n) =>
            #(univ.filter (fun k : Fin 3 => x.2 (x.1 j k).1 = (x.1 j k).2)) = (t:ℕ))) =
              (![9, 126, 81, 24] : Fin 4 → ℕ) t * n)) ^ 2

/-- Planted repair: among the formulas in which the all-true assignment has that profile,
at most 99 % keep more than `997 n / 6000` unsatisfied clauses after two parallel rounds of
the rule: flip `v` when more clauses containing `v` are unsatisfied than are satisfied by `v`
alone (counted over positions). -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
    100 * #(univ.filter (fun I : Fin (6*n) → Fin 3 → Fin n × Bool =>
      (∀ t : Fin 4,
        40 * #(univ.filter (fun j : Fin (6*n) =>
          #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = (t:ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * n) ∧
      (fun r : (Fin n → Bool) → Fin n → Bool =>
        997 * n < 6000 * #(univ.filter (fun j : Fin (6*n) =>
          ∀ k : Fin 3, r (r (fun _ => true)) (I j k).1 ≠ (I j k).2)))
      (fun b v => if
          #(univ.filter (fun p : Fin (6*n) × Fin 3 => (I p.1 p.2).1 = v ∧ b (I p.1 p.2).1 = (I p.1 p.2).2 ∧
            ∀ k : Fin 3, k ≠ p.2 → b (I p.1 k).1 ≠ (I p.1 k).2)) <
          #(univ.filter (fun p : Fin (6*n) × Fin 3 => (I p.1 p.2).1 = v ∧
            ∀ k : Fin 3, b (I p.1 k).1 ≠ (I p.1 k).2))
        then !b v else b v)))
    ≤ 99 * #(univ.filter (fun I : Fin (6*n) → Fin 3 → Fin n × Bool =>
      ∀ t : Fin 4,
        40 * #(univ.filter (fun j : Fin (6*n) =>
          #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = (t:ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * n))

/-! ## Exponential concentration (bounded differences), as counting statements -/

section Concentration


-- McDiarmid-type exponential concentration for functions with bounded differences
-- on a product of finite sets, stated as counting statements.

-- Hoeffding chord bound: for y in [-1, 1], exp (l y) lies below the chord of exp
-- between -l and l.
lemma hoeffding_pt (l y : ℝ) (hy : |y| ≤ 1) :
    Real.exp (l * y) ≤ (1 - y) / 2 * Real.exp (-l) + (1 + y) / 2 * Real.exp l := by
  obtain ⟨h1, h2⟩ := abs_le.mp hy
  have key := convexOn_exp.2 (Set.mem_univ (-l)) (Set.mem_univ l)
    (show (0:ℝ) ≤ (1 - y) / 2 by linarith) (show (0:ℝ) ≤ (1 + y) / 2 by linarith)
    (by ring)
  simp only [smul_eq_mul] at key
  have e : (1 - y) / 2 * -l + (1 + y) / 2 * l = l * y := by ring
  rw [e] at key
  exact key

variable {C : Type*} [Fintype C] [Nonempty C]

-- Averaged Hoeffding lemma: centered values in [-1, 1].
lemma hoeffding_sum (d : C → ℝ) (hd : ∀ c, |d c| ≤ 1) (h0 : ∑ c, d c = 0) (l : ℝ) :
    ∑ c, Real.exp (l * d c) ≤ (Fintype.card C : ℝ) * Real.exp (l ^ 2 / 2) := by
  have e : ∀ c, (1 - d c) / 2 * Real.exp (-l) + (1 + d c) / 2 * Real.exp l
      = Real.cosh l + d c * ((Real.exp l - Real.exp (-l)) / 2) := by
    intro c; rw [Real.cosh_eq]; ring
  calc ∑ c, Real.exp (l * d c)
      ≤ ∑ c, ((1 - d c) / 2 * Real.exp (-l) + (1 + d c) / 2 * Real.exp l) :=
        Finset.sum_le_sum (fun c _ => hoeffding_pt l (d c) (hd c))
    _ = ∑ c, (Real.cosh l + d c * ((Real.exp l - Real.exp (-l)) / 2)) :=
        Finset.sum_congr rfl (fun c _ => e c)
    _ = (Fintype.card C : ℝ) * Real.cosh l := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, h0, zero_mul, add_zero,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (Fintype.card C : ℝ) * Real.exp (l ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq l) (by positivity)

theorem exp_bound : ∀ (m : ℕ) (f : (Fin m → C) → ℝ),
    (∀ x i c, |f (Function.update x i c) - f x| ≤ 1) → ∀ l : ℝ,
    ∑ x, Real.exp (l * f x) ≤ (Fintype.card C : ℝ) ^ m *
      Real.exp (l * ((∑ x, f x) / (Fintype.card C : ℝ) ^ m) + l ^ 2 * m / 2)
  | 0, f, _, l => by
    have hu : ∀ F : (Fin 0 → C) → ℝ, ∑ x, F x = F Fin.elim0 := by
      intro F
      rw [Fintype.sum_eq_single Fin.elim0]
      intro x hx
      exact absurd (funext (fun i => Fin.elim0 i)) hx
    rw [hu, hu]
    simp
  | m + 1, f, hf, l => by
    obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (Fintype.card C : ℝ) := ⟨_, rfl⟩
    rw [← hN]
    have hNpos : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
    have hNm : 0 < N ^ m := pow_pos hNpos m
    have hsum : ∀ F : (Fin (m+1) → C) → ℝ,
        ∑ x, F x = ∑ c : C, ∑ y : Fin m → C, F (Fin.cons c y) := by
      intro F
      rw [← (Fin.consEquiv (fun _ : Fin (m+1) => C)).sum_comp, Fintype.sum_prod_type]
      rfl
    let g : C → (Fin m → C) → ℝ := fun c y => f (Fin.cons c y)
    have hg : ∀ c, ∀ y i c', |g c (Function.update y i c') - g c y| ≤ 1 := by
      intro c y i c'
      simp only [g, Fin.cons_update]
      exact hf _ _ _
    let A : C → ℝ := fun c => (∑ y, g c y) / N ^ m
    have IH : ∀ c, ∑ y, Real.exp (l * g c y) ≤ N ^ m * Real.exp (l * A c + l ^ 2 * m / 2) := by
      intro c
      have h := exp_bound m (g c) (hg c) l
      rw [← hN] at h
      exact h
    have hA : ∀ c c', |A c - A c'| ≤ 1 := by
      intro c c'
      have e : A c - A c' = (∑ y, (g c y - g c' y)) / N ^ m := by
        simp only [A, Finset.sum_sub_distrib, sub_div]
      rw [e, abs_div, abs_of_pos hNm, div_le_one hNm]
      calc |∑ y, (g c y - g c' y)| ≤ ∑ y, |g c y - g c' y| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _y : Fin m → C, (1:ℝ) := by
          apply Finset.sum_le_sum
          intro y _
          have h := hf (Fin.cons c y) 0 c'
          rw [Fin.update_cons_zero] at h
          rw [abs_sub_comm]
          exact h
        _ = N ^ m := by simp [hN, Fintype.card_fun]
    have hfA : ∑ x, f x = N ^ m * ∑ c, A c := by
      rw [hsum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      show ∑ y, g c y = N ^ m * ((∑ y, g c y) / N ^ m)
      rw [mul_div_cancel₀ _ hNm.ne']
    obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = (∑ x, f x) / N ^ (m+1) := ⟨_, rfl⟩
    rw [← hμ]
    have hμA : μ = (∑ c, A c) / N := by
      rw [hμ, hfA, pow_succ, mul_div_mul_left _ _ hNm.ne']
    have hAμ : ∀ c, |A c - μ| ≤ 1 := by
      intro c
      have e : A c - μ = (∑ c', (A c - A c')) / N := by
        rw [hμA, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← hN, sub_div, mul_div_cancel_left₀ _ hNpos.ne']
      rw [e, abs_div, abs_of_pos hNpos, div_le_one hNpos]
      calc |∑ c', (A c - A c')| ≤ ∑ c', |A c - A c'| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _c' : C, (1:ℝ) := Finset.sum_le_sum (fun c' _ => hA c c')
        _ = N := by simp [hN]
    have hd0 : ∑ c, (A c - μ) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN, hμA,
        mul_div_cancel₀ _ hNpos.ne', sub_self]
    have hH : ∑ c, Real.exp (l * (A c - μ)) ≤ N * Real.exp (l ^ 2 / 2) := by
      have h := hoeffding_sum (fun c => A c - μ) hAμ hd0 l
      rw [← hN] at h
      exact h
    have hE0 : 0 ≤ N ^ m * Real.exp (l * μ + l ^ 2 * m / 2) := by positivity
    rw [hsum]
    calc ∑ c, ∑ y, Real.exp (l * f (Fin.cons c y))
        ≤ ∑ c, N ^ m * Real.exp (l * A c + l ^ 2 * m / 2) :=
          Finset.sum_le_sum (fun c _ => IH c)
      _ = N ^ m * Real.exp (l * μ + l ^ 2 * m / 2) * ∑ c, Real.exp (l * (A c - μ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro c _
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
      _ ≤ N ^ m * Real.exp (l * μ + l ^ 2 * m / 2) * (N * Real.exp (l ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hH hE0
      _ = N ^ (m+1) * Real.exp (l * μ + l ^ 2 * ((m+1:ℕ):ℝ) / 2) := by
          have e : l * μ + l ^ 2 * ((m+1:ℕ):ℝ) / 2 = (l * μ + l ^ 2 * m / 2) + l ^ 2 / 2 := by
            push_cast; ring
          rw [e, Real.exp_add (l * μ + l ^ 2 * m / 2) (l ^ 2 / 2)]
          ring

theorem upper_tail (m : ℕ) (hm : 0 < m) (f : (Fin m → C) → ℝ)
    (hf : ∀ x i c, |f (Function.update x i c) - f x| ≤ 1) (s : ℝ) (hs : 0 ≤ s) :
    (#(univ.filter (fun x => (∑ y, f y) / (Fintype.card C : ℝ) ^ m + s ≤ f x)) : ℝ) ≤
      (Fintype.card C : ℝ) ^ m * Real.exp (-(s ^ 2 / (2 * m))) := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = s / m := ⟨_, rfl⟩
  have hl0 : 0 ≤ l := by rw [hl]; exact div_nonneg hs hmR.le
  have hE := exp_bound m f hf l
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = (∑ y, f y) / (Fintype.card C : ℝ) ^ m := ⟨_, rfl⟩
  rw [← hμ]
  rw [← hμ] at hE
  have hcount : (#(univ.filter (fun x => μ + s ≤ f x)) : ℝ) * Real.exp (l * (μ + s)) ≤
      ∑ x, Real.exp (l * f x) := by
    calc (#(univ.filter (fun x => μ + s ≤ f x)) : ℝ) * Real.exp (l * (μ + s))
        = ∑ x ∈ univ.filter (fun x => μ + s ≤ f x), Real.exp (l * (μ + s)) := by simp
      _ ≤ ∑ x ∈ univ.filter (fun x => μ + s ≤ f x), Real.exp (l * f x) := by
          apply Finset.sum_le_sum
          intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx' hl0)
      _ ≤ ∑ x, Real.exp (l * f x) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro x _ _
          positivity
  have hkey : l * μ + l ^ 2 * m / 2 = l * (μ + s) + -(s ^ 2 / (2 * m)) := by
    have hm0 : (m:ℝ) ≠ 0 := hmR.ne'
    rw [hl]
    field_simp <;> ring
  have h2 : (#(univ.filter (fun x => μ + s ≤ f x)) : ℝ) * Real.exp (l * (μ + s)) ≤
      ((Fintype.card C : ℝ) ^ m * Real.exp (-(s ^ 2 / (2 * m)))) * Real.exp (l * (μ + s)) := by
    calc (#(univ.filter (fun x => μ + s ≤ f x)) : ℝ) * Real.exp (l * (μ + s))
        ≤ ∑ x, Real.exp (l * f x) := hcount
      _ ≤ (Fintype.card C : ℝ) ^ m * Real.exp (l * μ + l ^ 2 * m / 2) := hE
      _ = ((Fintype.card C : ℝ) ^ m * Real.exp (-(s ^ 2 / (2 * m)))) *
            Real.exp (l * (μ + s)) := by
          rw [hkey, Real.exp_add]
          ring
  exact le_of_mul_le_mul_right h2 (Real.exp_pos _)

theorem lower_tail (m : ℕ) (hm : 0 < m) (f : (Fin m → C) → ℝ)
    (hf : ∀ x i c, |f (Function.update x i c) - f x| ≤ 1) (s : ℝ) (hs : 0 ≤ s) :
    (#(univ.filter (fun x => f x ≤ (∑ y, f y) / (Fintype.card C : ℝ) ^ m - s)) : ℝ) ≤
      (Fintype.card C : ℝ) ^ m * Real.exp (-(s ^ 2 / (2 * m))) := by
  have hf' : ∀ x i c, |-f (Function.update x i c) - -f x| ≤ 1 := by
    intro x i c
    have h := hf x i c
    rw [abs_sub_comm] at h
    rw [neg_sub_neg]
    exact h
  have h := upper_tail m hm (fun x => -f x) hf' s hs
  have e : univ.filter (fun x => f x ≤ (∑ y, f y) / (Fintype.card C : ℝ) ^ m - s)
      = univ.filter (fun x => (∑ y, -f y) / (Fintype.card C : ℝ) ^ m + s ≤ -f x) := by
    apply Finset.filter_congr
    intro x _
    rw [Finset.sum_neg_distrib, neg_div]
    constructor
    · intro hh
      linarith
    · intro hh
      linarith
  rw [e]
  exact h


end Concentration

/-! ## Counting over pairs and triples -/

section Counting

lemma card_pairs {α β : Type*} [Fintype α] [Fintype β] (P : α → β → Prop)
    [∀ x y, Decidable (P x y)] :
    #(univ.filter (fun x : α × β => P x.1 x.2)) = ∑ x, #(univ.filter (fun y => P x y)) := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.card_filter]

lemma card_triples {α β : Type*} [Fintype α] [Fintype β] (P : α → β → Prop)
    [∀ x y, Decidable (P x y)] :
    #(univ.filter (fun x : α × β × β => P x.1 x.2.1 ∧ P x.1 x.2.2)) =
      ∑ x, #(univ.filter (fun y => P x y)) ^ 2 := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.sum_prod_type, sq, Finset.card_filter, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  by_cases h1 : P x y <;> by_cases h2 : P x z <;> simp [h1, h2]

lemma sum_card_comm {α β : Type*} [Fintype α] [Fintype β] (P : α → β → Prop)
    [∀ x y, Decidable (P x y)] :
    ∑ x, #(univ.filter (fun y => P x y)) = ∑ y, #(univ.filter (fun x => P x y)) := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

lemma cauchy_count {ι : Type*} [Fintype ι] (Z Z' : ι → ℕ) (h : ∀ i, Z' i ≤ Z i) :
    ((∑ i, Z' i : ℕ) : ℝ) ^ 2 ≤
      (#(univ.filter (fun i => 0 < Z' i)) : ℝ) * ((∑ i, Z i ^ 2 : ℕ) : ℝ) := by
  set B := univ.filter (fun i => 0 < Z' i) with hB
  have h1 : ∑ i ∈ B, (Z' i : ℝ) = ∑ i, (Z' i : ℝ) := by
    apply Finset.sum_filter_of_ne
    intro i _ hi
    have : Z' i ≠ 0 := by
      intro h0
      apply hi
      rw [h0]
      simp
    omega
  push_cast
  rw [← h1]
  calc (∑ i ∈ B, (Z' i : ℝ)) ^ 2 ≤ (#B : ℝ) * ∑ i ∈ B, (Z' i : ℝ) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ (#B : ℝ) * ∑ i, (Z i : ℝ) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        calc ∑ i ∈ B, (Z' i : ℝ) ^ 2 ≤ ∑ i ∈ B, (Z i : ℝ) ^ 2 := by
              apply Finset.sum_le_sum
              intro i _
              have : (Z' i : ℝ) ≤ Z i := by exact_mod_cast h i
              exact pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ => sq_nonneg _)

end Counting

/-! ## Symmetry: the sign flip that turns an assignment into the all-true one -/

section Symmetry

variable {n : ℕ}

lemma bool_key (x y s : Bool) : (y = (x == s)) ↔ ((x == y) = s) := by
  cases x <;> cases y <;> cases s <;> decide

lemma bool_key_ne (x y s : Bool) : (y ≠ (x == s)) ↔ ((x == y) ≠ s) := by
  cases x <;> cases y <;> cases s <;> decide

lemma sym_count (a : Fin n → Bool)
    (σ : (Fin (6*n) → Fin 3 → Fin n × Bool) → (Fin (6*n) → Fin 3 → Fin n × Bool))
    (hσ : ∀ I j k, σ I j k = ((I j k).1, a (I j k).1 == (I j k).2))
    (Q Q' : (Fin (6*n) → Fin 3 → Fin n × Bool) → Prop) [DecidablePred Q] [DecidablePred Q']
    (hQ : ∀ I, Q (σ I) ↔ Q' I) :
    #(univ.filter Q') = #(univ.filter Q) := by
  have hinv : ∀ I, σ (σ I) = I := by
    intro I
    funext j k
    rw [hσ, hσ]
    apply Prod.ext
    · rfl
    · show (a (I j k).1 == (a (I j k).1 == (I j k).2)) = (I j k).2
      cases a (I j k).1 <;> cases (I j k).2 <;> rfl
  apply Finset.card_bij' (fun I _ => σ I) (fun I _ => σ I)
  · intro I hI
    simp only [mem_filter, mem_univ, true_and] at hI ⊢
    exact (hQ I).mpr hI
  · intro I hI
    simp only [mem_filter, mem_univ, true_and] at hI ⊢
    apply (hQ (σ I)).mp
    rw [hinv]
    exact hI
  · intro I _
    exact hinv I
  · intro I _
    exact hinv I

lemma prof_sym (a : Fin n → Bool)
    (σ : (Fin (6*n) → Fin 3 → Fin n × Bool) → (Fin (6*n) → Fin 3 → Fin n × Bool))
    (hσ : ∀ I j k, σ I j k = ((I j k).1, a (I j k).1 == (I j k).2))
    (I : Fin (6*n) → Fin 3 → Fin n × Bool) :
    (∀ t : Fin 4, 40 * #(univ.filter (fun j : Fin (6*n) =>
        #(univ.filter (fun k : Fin 3 => true = (σ I j k).2)) = (t:ℕ))) =
          (![9, 126, 81, 24] : Fin 4 → ℕ) t * n) ↔
    (∀ t : Fin 4, 40 * #(univ.filter (fun j : Fin (6*n) =>
        #(univ.filter (fun k : Fin 3 => a (I j k).1 = (I j k).2)) = (t:ℕ))) =
          (![9, 126, 81, 24] : Fin 4 → ℕ) t * n) := by
  have e : ∀ j, univ.filter (fun k : Fin 3 => true = (σ I j k).2) =
      univ.filter (fun k : Fin 3 => a (I j k).1 = (I j k).2) := by
    intro j
    apply Finset.filter_congr
    intro k _
    rw [hσ]
    show true = (a (I j k).1 == (I j k).2) ↔ a (I j k).1 = (I j k).2
    cases a (I j k).1 <;> cases (I j k).2 <;> decide
  simp only [e]

lemma R_sym (a : Fin n → Bool)
    (σ : (Fin (6*n) → Fin 3 → Fin n × Bool) → (Fin (6*n) → Fin 3 → Fin n × Bool))
    (hσ : ∀ I j k, σ I j k = ((I j k).1, a (I j k).1 == (I j k).2))
    (R : (Fin (6*n) → Fin 3 → Fin n × Bool) → (Fin n → Bool) → Fin n → Bool)
    (hR : ∀ I b v, R I b v = if
          #(univ.filter (fun p : Fin (6*n) × Fin 3 => (I p.1 p.2).1 = v ∧
            b (I p.1 p.2).1 = (I p.1 p.2).2 ∧
            ∀ k : Fin 3, k ≠ p.2 → b (I p.1 k).1 ≠ (I p.1 k).2)) <
          #(univ.filter (fun p : Fin (6*n) × Fin 3 => (I p.1 p.2).1 = v ∧
            ∀ k : Fin 3, b (I p.1 k).1 ≠ (I p.1 k).2))
        then !b v else b v)
    (I : Fin (6*n) → Fin 3 → Fin n × Bool) (b : Fin n → Bool) :
    (fun v => a v == R (σ I) b v) = R I (fun v => a v == b v) := by
  funext v
  simp only [hR, hσ, bool_key, bool_key_ne]
  split_ifs <;> cases a v <;> cases b v <;> rfl

lemma R2_sym (a : Fin n → Bool)
    (σ : (Fin (6*n) → Fin 3 → Fin n × Bool) → (Fin (6*n) → Fin 3 → Fin n × Bool))
    (hσ : ∀ I j k, σ I j k = ((I j k).1, a (I j k).1 == (I j k).2))
    (R : (Fin (6*n) → Fin 3 → Fin n × Bool) → (Fin n → Bool) → Fin n → Bool)
    (hR : ∀ I b v, R I b v = if
          #(univ.filter (fun p : Fin (6*n) × Fin 3 => (I p.1 p.2).1 = v ∧
            b (I p.1 p.2).1 = (I p.1 p.2).2 ∧
            ∀ k : Fin 3, k ≠ p.2 → b (I p.1 k).1 ≠ (I p.1 k).2)) <
          #(univ.filter (fun p : Fin (6*n) × Fin 3 => (I p.1 p.2).1 = v ∧
            ∀ k : Fin 3, b (I p.1 k).1 ≠ (I p.1 k).2))
        then !b v else b v)
    (I : Fin (6*n) → Fin 3 → Fin n × Bool) :
    (fun v => a v == R (σ I) (R (σ I) (fun _ => true)) v) = R I (R I a) := by
  rw [R_sym a σ hσ R hR I, R_sym a σ hσ R hR I]
  congr 2
  funext v
  cases a v <;> rfl

lemma bad_sym (a : Fin n → Bool)
    (σ : (Fin (6*n) → Fin 3 → Fin n × Bool) → (Fin (6*n) → Fin 3 → Fin n × Bool))
    (hσ : ∀ I j k, σ I j k = ((I j k).1, a (I j k).1 == (I j k).2))
    (R : (Fin (6*n) → Fin 3 → Fin n × Bool) → (Fin n → Bool) → Fin n → Bool)
    (hR : ∀ I b v, R I b v = if
          #(univ.filter (fun p : Fin (6*n) × Fin 3 => (I p.1 p.2).1 = v ∧
            b (I p.1 p.2).1 = (I p.1 p.2).2 ∧
            ∀ k : Fin 3, k ≠ p.2 → b (I p.1 k).1 ≠ (I p.1 k).2)) <
          #(univ.filter (fun p : Fin (6*n) × Fin 3 => (I p.1 p.2).1 = v ∧
            ∀ k : Fin 3, b (I p.1 k).1 ≠ (I p.1 k).2))
        then !b v else b v)
    (I : Fin (6*n) → Fin 3 → Fin n × Bool) :
    #(univ.filter (fun j : Fin (6*n) =>
        ∀ k : Fin 3, R (σ I) (R (σ I) (fun _ => true)) (σ I j k).1 ≠ (σ I j k).2)) =
      #(univ.filter (fun j : Fin (6*n) => ∀ k : Fin 3, R I (R I a) (I j k).1 ≠ (I j k).2)) := by
  have h2 := R2_sym a σ hσ R hR I
  congr 1
  apply Finset.filter_congr
  intro j _
  apply forall_congr'
  intro k
  rw [hσ, ← h2]
  exact bool_key_ne _ _ _

end Symmetry

/-! ## A formula with the prescribed profile -/

section Exists

lemma card_lt3 (c : ℕ) (hc : c ≤ 3) :
    #(univ.filter (fun k : Fin 3 => true = decide (k.val < c))) = c := by
  interval_cases c <;> decide

lemma card_fin_filter (N : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    #(univ.filter (fun j : Fin N => p j.val)) = #((Finset.range N).filter p) := by
  refine Finset.card_bij' (fun j _ => j.val)
    (fun x hx => (⟨x, (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)⟩ : Fin N)) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' : p j.val := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt, hj'⟩
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  · intro j _
    rfl
  · intro x _
    rfl

lemma count_type (q c lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi ≤ 240 * q)
    (hc : ∀ x, x < 240 * q → ((if x < 9*q then 0 else if x < 135*q then 1
      else if x < 216*q then 2 else 3) = c ↔ lo ≤ x ∧ x < hi)) :
    #((Finset.range (6*(40*q))).filter (fun x => (if x < 9*q then 0 else if x < 135*q then 1
      else if x < 216*q then 2 else 3) = c)) = hi - lo := by
  have e : (Finset.range (6*(40*q))).filter (fun x => (if x < 9*q then 0 else if x < 135*q then 1
      else if x < 216*q then 2 else 3) = c) = Finset.Ico lo hi := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      exact (hc x (by omega)).mp h2
    · intro h
      exact ⟨by omega, (hc x (by omega)).mpr h⟩
  rw [e, Nat.card_Ico]

lemma exists_prof (q : ℕ) (hq : 0 < q) :
    ∃ I : Fin (6*(40*q)) → Fin 3 → Fin (40*q) × Bool,
      ∀ t : Fin 4, 40 * #(univ.filter (fun j : Fin (6*(40*q)) =>
        #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = (t:ℕ))) =
          (![9, 126, 81, 24] : Fin 4 → ℕ) t * (40*q) := by
  have hq0 : 0 < 40 * q := by omega
  refine ⟨fun j k => (⟨0, hq0⟩, decide (k.val <
      (if j.val < 9*q then 0 else if j.val < 135*q then 1 else if j.val < 216*q then 2 else 3))), ?_⟩
  intro t
  have hty : ∀ j : Fin (6*(40*q)),
      #(univ.filter (fun k : Fin 3 => true = decide (k.val <
        (if j.val < 9*q then 0 else if j.val < 135*q then 1 else if j.val < 216*q then 2 else 3)))) =
      (if j.val < 9*q then 0 else if j.val < 135*q then 1 else if j.val < 216*q then 2 else 3) := by
    intro j
    apply card_lt3
    split_ifs <;> omega
  simp only [hty]
  rw [card_fin_filter (6*(40*q)) (fun x => (if x < 9*q then 0 else if x < 135*q then 1
    else if x < 216*q then 2 else 3) = (t:ℕ))]
  rcases t with ⟨t, ht⟩
  interval_cases t
  · rw [count_type q 0 0 (9*q) (by omega) (by omega)]
    · show 40 * (9 * q - 0) = 9 * (40 * q)
      omega
    · intro x hx
      by_cases h1 : x < 9*q <;> by_cases h2 : x < 135*q <;> by_cases h3 : x < 216*q <;>
        simp [h1, h2, h3] <;> omega
  · rw [count_type q 1 (9*q) (135*q) (by omega) (by omega)]
    · show 40 * (135 * q - 9 * q) = 126 * (40 * q)
      omega
    · intro x hx
      by_cases h1 : x < 9*q <;> by_cases h2 : x < 135*q <;> by_cases h3 : x < 216*q <;>
        simp [h1, h2, h3] <;> omega
  · rw [count_type q 2 (135*q) (216*q) (by omega) (by omega)]
    · show 40 * (216 * q - 135 * q) = 81 * (40 * q)
      omega
    · intro x hx
      by_cases h1 : x < 9*q <;> by_cases h2 : x < 135*q <;> by_cases h3 : x < 216*q <;>
        simp [h1, h2, h3] <;> omega
  · rw [count_type q 3 (216*q) (240*q) (by omega) (by omega)]
    · show 40 * (240 * q - 216 * q) = 24 * (40 * q)
      omega
    · intro x hx
      by_cases h1 : x < 9*q <;> by_cases h2 : x < 135*q <;> by_cases h3 : x < 216*q <;>
        simp [h1, h2, h3] <;> omega

end Exists

/-! ## The optimum -/

section Optimum

variable {n m : ℕ}

theorem sup_attained (I : Fin m → Fin 3 → Fin n × Bool) :
    ∃ a, numSat I a = univ.sup (fun a : Fin n → Bool => numSat I a) := by
  obtain ⟨a, _, h⟩ := Finset.exists_mem_eq_sup (univ : Finset (Fin n → Bool)) univ_nonempty
    (fun a => numSat I a)
  exact ⟨a, h.symm⟩

theorem le_sup' (I : Fin m → Fin 3 → Fin n × Bool) (a : Fin n → Bool) :
    numSat I a ≤ univ.sup (fun a : Fin n → Bool => numSat I a) :=
  Finset.le_sup (f := fun a : Fin n → Bool => numSat I a) (mem_univ a)

theorem numSat_update_le (I : Fin m → Fin 3 → Fin n × Bool) (j : Fin m) (c : Fin 3 → Fin n × Bool)
    (a : Fin n → Bool) : numSat (Function.update I j c) a ≤ numSat I a + 1 := by
  unfold numSat
  calc #(univ.filter (fun j' : Fin m => ∃ k : Fin 3, a ((Function.update I j c) j' k).1 =
          ((Function.update I j c) j' k).2))
      ≤ #(insert j (univ.filter (fun j' : Fin m => ∃ k : Fin 3, a (I j' k).1 = (I j' k).2))) := by
        apply Finset.card_le_card
        intro j' hj'
        by_cases h : j' = j
        · simp [h]
        · simp only [mem_filter, mem_univ, true_and, Function.update_of_ne h] at hj'
          simp [h, hj']
    _ ≤ _ := Finset.card_insert_le _ _

theorem sup_bd (I : Fin m → Fin 3 → Fin n × Bool) (j : Fin m) (c : Fin 3 → Fin n × Bool) :
    |((univ.sup (fun a : Fin n → Bool => numSat (Function.update I j c) a) : ℕ) : ℝ) -
      ((univ.sup (fun a : Fin n → Bool => numSat I a) : ℕ) : ℝ)| ≤ 1 := by
  have h1 : univ.sup (fun a : Fin n → Bool => numSat (Function.update I j c) a) ≤
      univ.sup (fun a : Fin n → Bool => numSat I a) + 1 := by
    obtain ⟨a, ha⟩ := sup_attained (Function.update I j c)
    rw [← ha]
    exact (numSat_update_le I j c a).trans (Nat.add_le_add_right (le_sup' I a) 1)
  have h2 : univ.sup (fun a : Fin n → Bool => numSat I a) ≤
      univ.sup (fun a : Fin n → Bool => numSat (Function.update I j c) a) + 1 := by
    obtain ⟨a, ha⟩ := sup_attained I
    rw [← ha]
    have e : I = Function.update (Function.update I j c) j (I j) := by simp
    calc numSat I a = numSat (Function.update (Function.update I j c) j (I j)) a := by
          conv_lhs => rw [e]
      _ ≤ numSat (Function.update I j c) a + 1 := numSat_update_le _ j (I j) a
      _ ≤ _ := Nat.add_le_add_right (le_sup' _ a) 1
  rw [abs_le]
  constructor
  · have : ((univ.sup (fun a : Fin n → Bool => numSat I a) : ℕ) : ℝ) ≤
        ((univ.sup (fun a : Fin n → Bool => numSat (Function.update I j c) a) : ℕ) : ℝ) + 1 := by
      exact_mod_cast h2
    linarith
  · have : ((univ.sup (fun a : Fin n → Bool => numSat (Function.update I j c) a) : ℕ) : ℝ) ≤
        ((univ.sup (fun a : Fin n → Bool => numSat I a) : ℕ) : ℝ) + 1 := by
      exact_mod_cast h1
    linarith

theorem numSat_add_unsat (I : Fin m → Fin 3 → Fin n × Bool) (a : Fin n → Bool) :
    numSat I a + #(univ.filter (fun j : Fin m => ∀ k : Fin 3, a (I j k).1 ≠ (I j k).2)) = m := by
  have e : univ.filter (fun j : Fin m => ∀ k : Fin 3, a (I j k).1 ≠ (I j k).2) =
      univ.filter (fun j : Fin m => ¬ ∃ k : Fin 3, a (I j k).1 = (I j k).2) := by
    ext j
    simp
  rw [e]
  unfold numSat
  have h := @Finset.card_filter_add_card_filter_not _ univ
    (fun j : Fin m => ∃ k : Fin 3, a (I j k).1 = (I j k).2) _ _
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h

end Optimum

/-! ## Concentration of the optimum and the count -/

set_option maxHeartbeats 3200000 in
theorem assemble (n m : ℕ) (hm : m = 6 * n) (hn : 10 ^ 82 ≤ n)
    (B : Finset (Fin m → Fin 3 → Fin n × Bool))
    (hB : ∀ I ∈ B, ∃ b : Fin n → Bool,
      6000 * #(univ.filter (fun j : Fin m => ∀ k : Fin 3, b (I j k).1 ≠ (I j k).2)) ≤ 997 * n)
    (hcard : (Fintype.card (Fin m → Fin 3 → Fin n × Bool) : ℝ) ≤
      10 ^ 4 * ((6 * n + 1 : ℕ) : ℝ) ^ 7 * (#B : ℝ)) :
    (Fintype.card (Fin m → Fin 3 → Fin n × Bool) : ℚ) <
      2 * ((univ.filter (fun I : Fin m → Fin 3 → Fin n × Bool =>
        ∃ a : Fin n → Bool, (1-1/((6:ℕ):ℚ)^2)*((m:ℕ):ℚ) ≤ (numSat I a:ℚ))).card : ℚ) := by
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hnR : (10:ℝ) ^ 82 ≤ n := by exact_mod_cast hn
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn0
  haveI : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hm0 : 0 < m := by omega
  have hmR : (m:ℝ) = 6 * n := by rw [hm]; push_cast; ring
  set N : ℝ := (Fintype.card (Fin 3 → Fin n × Bool) : ℝ) with hN
  have hOm : (Fintype.card (Fin m → Fin 3 → Fin n × Bool) : ℝ) = N ^ m := by
    rw [hN, Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  set Om : ℝ := (Fintype.card (Fin m → Fin 3 → Fin n × Bool) : ℝ) with hOmdef
  have hOmpos : 0 < Om := by
    rw [hOmdef]
    exact_mod_cast Fintype.card_pos
  set K : ℝ := ((6 * n + 1 : ℕ) : ℝ) ^ 7 with hK
  have hK1 : 1 ≤ K := by
    rw [hK]
    apply one_le_pow₀
    have : (1:ℝ) ≤ ((6 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 6 * n + 1)
    exact this
  set f : (Fin m → Fin 3 → Fin n × Bool) → ℝ :=
    fun I => ((univ.sup (fun a : Fin n → Bool => numSat I a) : ℕ) : ℝ) with hf
  have hfb : ∀ x i c, |f (Function.update x i c) - f x| ≤ 1 := fun x i c => sup_bd x i c
  set s : ℝ := (n:ℝ) / 4000 with hs
  have hs0 : 0 ≤ s := by positivity
  have hup := upper_tail (C := Fin 3 → Fin n × Bool) m hm0 f hfb s hs0
  have hlo := lower_tail (C := Fin 3 → Fin n × Bool) m hm0 f hfb s hs0
  rw [← hN] at hup hlo
  rw [← hOm] at hup hlo
  set E : ℝ := Real.exp (-(s ^ 2 / (2 * m))) with hE
  set μ : ℝ := (∑ y, f y) / Om with hμ
  have hE0 : 0 < E := Real.exp_pos _
  have hEsmall : 10 ^ 4 * K * E < 1 := by
    have hx : s ^ 2 / (2 * m) = (n:ℝ) / 192000000 := by
      rw [hs, hmR]
      field_simp
      ring
    rw [hE, hx, Real.exp_neg]
    have hq := Real.pow_div_factorial_le_exp (x := (n:ℝ) / 192000000) (by positivity) 8
    have hK7 : K ≤ (7 * (n:ℝ)) ^ 7 := by
      rw [hK]
      apply pow_le_pow_left₀ (by positivity)
      have h1n : (1:ℝ) ≤ n := le_trans (by norm_num) hnR
      push_cast
      linarith
    have hbig : 10 ^ 4 * (7 * (n:ℝ)) ^ 7 < ((n:ℝ) / 192000000) ^ 8 / ((Nat.factorial 8 : ℕ) : ℝ) := by
      rw [show ((Nat.factorial 8 : ℕ) : ℝ) = 40320 by norm_num [Nat.factorial]]
      have h7 : 0 < (n:ℝ) ^ 7 := by positivity
      have e1 : 10 ^ 4 * (7 * (n:ℝ)) ^ 7 = (10 ^ 4 * 7 ^ 7) * (n:ℝ) ^ 7 := by ring
      have e2 : ((n:ℝ) / 192000000) ^ 8 / 40320 =
          (n:ℝ) * (n:ℝ) ^ 7 / (192000000 ^ 8 * 40320) := by ring
      rw [e1, e2, lt_div_iff₀ (by positivity)]
      have hc : (10 ^ 4 * 7 ^ 7 : ℝ) * (192000000 ^ 8 * 40320) < 10 ^ 82 := by norm_num
      have h3 : (10 ^ 4 * 7 ^ 7 : ℝ) * (192000000 ^ 8 * 40320) * (n:ℝ) ^ 7 < (n:ℝ) * (n:ℝ) ^ 7 := by
        apply mul_lt_mul_of_pos_right _ h7
        linarith
      linarith
    have hex : 0 < Real.exp ((n:ℝ) / 192000000) := Real.exp_pos _
    rw [← div_eq_mul_inv, div_lt_one hex]
    calc 10 ^ 4 * K ≤ 10 ^ 4 * (7 * (n:ℝ)) ^ 7 := by linarith
      _ < _ := hbig
      _ ≤ _ := hq
  have hE2 : Om * E < Om / 2 := by
    have h1 : E ≤ K * E := le_mul_of_one_le_left hE0.le hK1
    have hE' : E < 1 / 2 := by linarith
    have := mul_lt_mul_of_pos_left hE' hOmpos
    linarith
  set T : ℝ := 997 * (n:ℝ) / 6000 with hT
  -- the mean of the optimum is large
  have hmean : (m:ℝ) - T < μ + s := by
    by_contra hcon
    push_neg at hcon
    have hsub : B ⊆ univ.filter (fun x => μ + s ≤ f x) := by
      intro I hI
      obtain ⟨b, hb⟩ := hB I hI
      have hsum := numSat_add_unsat I b
      have hle := le_sup' I b
      have hbR : 6000 * (#(univ.filter (fun j : Fin m => ∀ k : Fin 3, b (I j k).1 ≠ (I j k).2)) : ℝ)
          ≤ 997 * (n:ℝ) := by exact_mod_cast hb
      have h1 : (m:ℝ) - T ≤ f I := by
        have e1 : ((numSat I b : ℕ) : ℝ) +
            (#(univ.filter (fun j : Fin m => ∀ k : Fin 3, b (I j k).1 ≠ (I j k).2)) : ℝ) = m := by
          exact_mod_cast hsum
        have e2 : ((numSat I b : ℕ) : ℝ) ≤ f I := by
          show ((numSat I b : ℕ) : ℝ) ≤ ((univ.sup (fun a : Fin n → Bool => numSat I a) : ℕ) : ℝ)
          exact_mod_cast hle
        rw [hT]
        linarith
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      linarith
    have hcB : (#B : ℝ) ≤ Om * E := le_trans (by exact_mod_cast Finset.card_le_card hsub) hup
    have h5 : Om ≤ 10 ^ 4 * K * (Om * E) := by
      calc Om ≤ 10 ^ 4 * K * (#B : ℝ) := hcard
        _ ≤ 10 ^ 4 * K * (Om * E) := by
          apply mul_le_mul_of_nonneg_left hcB
          positivity
    have h6 : Om * (10 ^ 4 * K * E) < Om * 1 := mul_lt_mul_of_pos_left hEsmall hOmpos
    nlinarith
  -- most instances are near the mean
  have hcompl : (#(univ.filter (fun x => f x ≤ μ - s)) : ℝ) +
      (#(univ.filter (fun x => ¬ f x ≤ μ - s)) : ℝ) = Om := by
    have h := @Finset.card_filter_add_card_filter_not _ (univ : Finset (Fin m → Fin 3 → Fin n × Bool))
      (fun x => f x ≤ μ - s) _ _
    rw [Finset.card_univ] at h
    rw [hOmdef]
    exact_mod_cast h
  have hsubg : univ.filter (fun x => ¬ f x ≤ μ - s) ⊆
      univ.filter (fun I : Fin m → Fin 3 → Fin n × Bool =>
        ∃ a : Fin n → Bool, (1-1/((6:ℕ):ℚ)^2)*((m:ℕ):ℚ) ≤ (numSat I a:ℚ)) := by
    intro I hI
    have hI' : μ - s < f I := by
      have h0 : ¬ f I ≤ μ - s := (Finset.mem_filter.mp hI).2
      linarith
    obtain ⟨a, ha⟩ := sup_attained I
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨a, ?_⟩
    have hG : (35:ℝ) * n < 6 * ((numSat I a : ℕ) : ℝ) := by
      rw [ha]
      have : f I = ((univ.sup (fun a : Fin n → Bool => numSat I a) : ℕ) : ℝ) := rfl
      rw [hmR, hT, hs] at hmean
      linarith
    have hGn : 35 * n < 6 * numSat I a := by exact_mod_cast hG
    have hGq : (35:ℚ) * n < 6 * (numSat I a : ℚ) := by exact_mod_cast hGn
    have hmQ : ((m:ℕ):ℚ) = 6 * n := by rw [hm]; push_cast; ring
    rw [hmQ]
    push_cast
    norm_num
    linarith
  have hfin : Om < 2 * (#(univ.filter (fun I : Fin m → Fin 3 → Fin n × Bool =>
        ∃ a : Fin n → Bool, (1-1/((6:ℕ):ℚ)^2)*((m:ℕ):ℚ) ≤ (numSat I a:ℚ))) : ℝ) := by
    have h1 : (#(univ.filter (fun x => ¬ f x ≤ μ - s)) : ℝ) ≤
        (#(univ.filter (fun I : Fin m → Fin 3 → Fin n × Bool =>
          ∃ a : Fin n → Bool, (1-1/((6:ℕ):ℚ)^2)*((m:ℕ):ℚ) ≤ (numSat I a:ℚ))) : ℝ) := by
      exact_mod_cast Finset.card_le_card hsubg
    linarith
  rw [hOmdef] at hfin
  have hnat : Fintype.card (Fin m → Fin 3 → Fin n × Bool) <
      2 * #(univ.filter (fun I : Fin m → Fin 3 → Fin n × Bool =>
        ∃ a : Fin n → Bool, (1-1/((6:ℕ):ℚ)^2)*((m:ℕ):ℚ) ≤ (numSat I a:ℚ))) := by
    exact_mod_cast hfin
  exact_mod_cast hnat

/-! ## The second moment and the planted repair give the count -/

set_option maxHeartbeats 1600000 in
theorem core_gen {F A : Type*} [Fintype F] [Fintype A] (P G : F → A → Prop)
    [∀ I a, Decidable (P I a)] [∀ I a, Decidable (G I a)] (one : A)
    (hGP : ∀ I a, G I a → P I a)
    (hsP : ∀ a, #(univ.filter (fun I => P I a)) = #(univ.filter (fun I => P I one)))
    (hsG : ∀ a, #(univ.filter (fun I => G I a)) = #(univ.filter (fun I => G I one)))
    (hpos : 0 < #(univ.filter (fun I => P I one)))
    (hX : #(univ.filter (fun I => P I one)) ≤ 100 * #(univ.filter (fun I => G I one)))
    (K : ℕ)
    (h1 : Fintype.card F * #(univ.filter (fun x : F × A × A => P x.1 x.2.1 ∧ P x.1 x.2.2)) ≤
      K * #(univ.filter (fun x : F × A => P x.1 x.2)) ^ 2)
    (B : Finset F) (hB : ∀ I a, G I a → I ∈ B) :
    (Fintype.card F : ℝ) ≤ 10 ^ 4 * (K : ℝ) * (#B : ℝ) := by
  have hA : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨one⟩
  have hpairs : ∑ I, #(univ.filter (fun a => P I a)) =
      Fintype.card A * #(univ.filter (fun I => P I one)) := by
    rw [sum_card_comm (fun I a => P I a)]
    simp only [hsP, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hgood : ∑ I, #(univ.filter (fun a => G I a)) =
      Fintype.card A * #(univ.filter (fun I => G I one)) := by
    rw [sum_card_comm (fun I a => G I a)]
    simp only [hsG, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hH1 : Fintype.card F * ∑ I, #(univ.filter (fun a => P I a)) ^ 2 ≤
      K * (Fintype.card A * #(univ.filter (fun I => P I one))) ^ 2 := by
    rw [← card_triples (fun I a => P I a), ← hpairs, ← card_pairs (fun I a => P I a)]
    exact h1
  have hCS : ((∑ I, #(univ.filter (fun a => G I a)) : ℕ) : ℝ) ^ 2 ≤
      (#(univ.filter (fun I => 0 < #(univ.filter (fun a => G I a)))) : ℝ) *
        ((∑ I, #(univ.filter (fun a => P I a)) ^ 2 : ℕ) : ℝ) :=
    cauchy_count (fun I => #(univ.filter (fun a => P I a))) (fun I => #(univ.filter (fun a => G I a)))
      (fun I => Finset.card_le_card (fun a ha => by
        simp only [mem_filter, mem_univ, true_and] at ha ⊢
        exact hGP I a ha))
  have hsubB : univ.filter (fun I => 0 < #(univ.filter (fun a => G I a))) ⊆ B := by
    intro I hI
    simp only [mem_filter, mem_univ, true_and] at hI
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hI
    simp only [mem_filter, mem_univ, true_and] at ha
    exact hB I a ha
  have hcardB : (#(univ.filter (fun I => 0 < #(univ.filter (fun a => G I a)))) : ℝ) ≤ #B := by
    exact_mod_cast Finset.card_le_card hsubB
  set S : ℕ := ∑ I, #(univ.filter (fun a => P I a)) ^ 2 with hSdef
  set X1 : ℕ := #(univ.filter (fun I => P I one)) with hX1
  set X2 : ℕ := #(univ.filter (fun I => G I one)) with hX2
  set cA : ℕ := Fintype.card A with hcA
  have hS : (0:ℝ) < (S : ℝ) := by
    have : 0 < S := by
      have hle : ∑ I, #(univ.filter (fun a => P I a)) ≤ S := by
        apply Finset.sum_le_sum
        intro I _
        exact Nat.le_self_pow (by norm_num) _
      have : 0 < ∑ I, #(univ.filter (fun a => P I a)) := by
        rw [hpairs]
        positivity
      omega
    exact_mod_cast this
  rw [hgood] at hCS
  have hR1 : (Fintype.card F : ℝ) * (S : ℝ) ≤ (K : ℝ) * ((cA : ℝ) * X1) ^ 2 := by
    exact_mod_cast hH1
  have hR2 : ((cA : ℝ) * X2) ^ 2 ≤ (#B : ℝ) * (S : ℝ) := by
    have e : (((cA * X2 : ℕ)) : ℝ) = (cA : ℝ) * X2 := by push_cast; ring
    rw [← e]
    calc _ ≤ _ := hCS
      _ ≤ _ := mul_le_mul_of_nonneg_right hcardB (Nat.cast_nonneg _)
  have hR3 : ((cA : ℝ) * X1) ^ 2 ≤ 10 ^ 4 * ((cA : ℝ) * X2) ^ 2 := by
    have hx : (X1 : ℝ) ≤ 100 * X2 := by exact_mod_cast hX
    have h0 : (0:ℝ) ≤ (cA : ℝ) * X1 := by positivity
    have h3 : (cA : ℝ) * X1 ≤ 100 * ((cA : ℝ) * X2) := by
      have := mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ) ≤ cA)
      linarith
    calc ((cA : ℝ) * X1) ^ 2 ≤ (100 * ((cA : ℝ) * X2)) ^ 2 := pow_le_pow_left₀ h0 h3 2
      _ = _ := by ring
  have hK0 : (0:ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
  have hfin : (Fintype.card F : ℝ) * (S : ℝ) ≤ (10 ^ 4 * (K : ℝ) * (#B : ℝ)) * (S : ℝ) := by
    calc _ ≤ (K : ℝ) * ((cA : ℝ) * X1) ^ 2 := hR1
      _ ≤ (K : ℝ) * (10 ^ 4 * ((cA : ℝ) * X2) ^ 2) := mul_le_mul_of_nonneg_left hR3 hK0
      _ ≤ (K : ℝ) * (10 ^ 4 * ((#B : ℝ) * (S : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ hK0
          linarith
      _ = _ := by ring
  exact le_of_mul_le_mul_right hfin hS

lemma planted_split (q : ℕ)
    (R : (Fin (6*(40*q)) → Fin 3 → Fin (40*q) × Bool) → (Fin (40*q) → Bool) → Fin (40*q) → Bool)
    (h2 : 100 * #(univ.filter (fun I : Fin (6*(40*q)) → Fin 3 → Fin (40*q) × Bool =>
      (∀ t : Fin 4,
        40 * #(univ.filter (fun j : Fin (6*(40*q)) =>
          #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = (t:ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * (40*q)) ∧
      997 * (40*q) < 6000 * #(univ.filter (fun j : Fin (6*(40*q)) =>
          ∀ k : Fin 3, R I (R I (fun _ => true)) (I j k).1 ≠ (I j k).2))))
    ≤ 99 * #(univ.filter (fun I : Fin (6*(40*q)) → Fin 3 → Fin (40*q) × Bool =>
      ∀ t : Fin 4,
        40 * #(univ.filter (fun j : Fin (6*(40*q)) =>
          #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = (t:ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * (40*q)))) :
    #(univ.filter (fun I : Fin (6*(40*q)) → Fin 3 → Fin (40*q) × Bool =>
      ∀ t : Fin 4,
        40 * #(univ.filter (fun j : Fin (6*(40*q)) =>
          #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = (t:ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * (40*q))) ≤
    100 * #(univ.filter (fun I : Fin (6*(40*q)) → Fin 3 → Fin (40*q) × Bool =>
      (∀ t : Fin 4,
        40 * #(univ.filter (fun j : Fin (6*(40*q)) =>
          #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = (t:ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * (40*q)) ∧
      6000 * #(univ.filter (fun j : Fin (6*(40*q)) =>
          ∀ k : Fin 3, R I (R I (fun _ => true)) (I j k).1 ≠ (I j k).2)) ≤ 997 * (40*q))) := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := univ.filter (fun I : Fin (6*(40*q)) → Fin 3 → Fin (40*q) × Bool =>
      ∀ t : Fin 4,
        40 * #(univ.filter (fun j : Fin (6*(40*q)) =>
          #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = (t:ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * (40*q)))
    (fun I : Fin (6*(40*q)) → Fin 3 → Fin (40*q) × Bool => 6000 * #(univ.filter (fun j : Fin (6*(40*q)) =>
          ∀ k : Fin 3, R I (R I (fun _ => true)) (I j k).1 ≠ (I j k).2)) ≤ 997 * (40*q))
  have eg : (univ.filter (fun I : Fin (6*(40*q)) → Fin 3 → Fin (40*q) × Bool =>
      ∀ t : Fin 4,
        40 * #(univ.filter (fun j : Fin (6*(40*q)) =>
          #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = (t:ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * (40*q))).filter
      (fun I : Fin (6*(40*q)) → Fin 3 → Fin (40*q) × Bool => 6000 * #(univ.filter (fun j : Fin (6*(40*q)) =>
          ∀ k : Fin 3, R I (R I (fun _ => true)) (I j k).1 ≠ (I j k).2)) ≤ 997 * (40*q)) =
      univ.filter (fun I : Fin (6*(40*q)) → Fin 3 → Fin (40*q) × Bool =>
      (∀ t : Fin 4,
        40 * #(univ.filter (fun j : Fin (6*(40*q)) =>
          #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = (t:ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * (40*q)) ∧
      6000 * #(univ.filter (fun j : Fin (6*(40*q)) =>
          ∀ k : Fin 3, R I (R I (fun _ => true)) (I j k).1 ≠ (I j k).2)) ≤ 997 * (40*q)) := by
    ext I
    simp only [mem_filter, mem_univ, true_and]
  have eb : (univ.filter (fun I : Fin (6*(40*q)) → Fin 3 → Fin (40*q) × Bool =>
      ∀ t : Fin 4,
        40 * #(univ.filter (fun j : Fin (6*(40*q)) =>
          #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = (t:ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * (40*q))).filter
      (fun I : Fin (6*(40*q)) → Fin 3 → Fin (40*q) × Bool => ¬ 6000 * #(univ.filter (fun j : Fin (6*(40*q)) =>
          ∀ k : Fin 3, R I (R I (fun _ => true)) (I j k).1 ≠ (I j k).2)) ≤ 997 * (40*q)) =
      univ.filter (fun I : Fin (6*(40*q)) → Fin 3 → Fin (40*q) × Bool =>
      (∀ t : Fin 4,
        40 * #(univ.filter (fun j : Fin (6*(40*q)) =>
          #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = (t:ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * (40*q)) ∧
      997 * (40*q) < 6000 * #(univ.filter (fun j : Fin (6*(40*q)) =>
          ∀ k : Fin 3, R I (R I (fun _ => true)) (I j k).1 ≠ (I j k).2))) := by
    ext I
    simp only [mem_filter, mem_univ, true_and, not_le]
  rw [eg, eb] at hsplit
  omega

set_option maxHeartbeats 1600000 in
theorem core_spec (q : ℕ) (hq : 0 < q)
    (R : (Fin (6*(40*q)) → Fin 3 → Fin (40*q) × Bool) → (Fin (40*q) → Bool) → Fin (40*q) → Bool)
    (hR : ∀ I b v, R I b v = if
          #(univ.filter (fun p : Fin (6*(40*q)) × Fin 3 => (I p.1 p.2).1 = v ∧
            b (I p.1 p.2).1 = (I p.1 p.2).2 ∧
            ∀ k : Fin 3, k ≠ p.2 → b (I p.1 k).1 ≠ (I p.1 k).2)) <
          #(univ.filter (fun p : Fin (6*(40*q)) × Fin 3 => (I p.1 p.2).1 = v ∧
            ∀ k : Fin 3, b (I p.1 k).1 ≠ (I p.1 k).2))
        then !b v else b v)
    (h1 : Fintype.card (Fin (6*(40*q)) → Fin 3 → Fin (40*q) × Bool) *
      #(univ.filter (fun x : (Fin (6*(40*q)) → Fin 3 → Fin (40*q) × Bool) × (Fin (40*q) → Bool) ×
          (Fin (40*q) → Bool) =>
        (∀ t : Fin 4,
          40 * #(univ.filter (fun j : Fin (6*(40*q)) =>
            #(univ.filter (fun k : Fin 3 => x.2.1 (x.1 j k).1 = (x.1 j k).2)) = (t:ℕ))) =
              (![9, 126, 81, 24] : Fin 4 → ℕ) t * (40*q)) ∧
        (∀ t : Fin 4,
          40 * #(univ.filter (fun j : Fin (6*(40*q)) =>
            #(univ.filter (fun k : Fin 3 => x.2.2 (x.1 j k).1 = (x.1 j k).2)) = (t:ℕ))) =
              (![9, 126, 81, 24] : Fin 4 → ℕ) t * (40*q))))
      ≤ (6*(40*q)+1) ^ 7 *
        #(univ.filter (fun x : (Fin (6*(40*q)) → Fin 3 → Fin (40*q) × Bool) × (Fin (40*q) → Bool) =>
          ∀ t : Fin 4,
            40 * #(univ.filter (fun j : Fin (6*(40*q)) =>
              #(univ.filter (fun k : Fin 3 => x.2 (x.1 j k).1 = (x.1 j k).2)) = (t:ℕ))) =
                (![9, 126, 81, 24] : Fin 4 → ℕ) t * (40*q))) ^ 2)
    (h2 : 100 * #(univ.filter (fun I : Fin (6*(40*q)) → Fin 3 → Fin (40*q) × Bool =>
      (∀ t : Fin 4,
        40 * #(univ.filter (fun j : Fin (6*(40*q)) =>
          #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = (t:ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * (40*q)) ∧
      997 * (40*q) < 6000 * #(univ.filter (fun j : Fin (6*(40*q)) =>
          ∀ k : Fin 3, R I (R I (fun _ => true)) (I j k).1 ≠ (I j k).2))))
    ≤ 99 * #(univ.filter (fun I : Fin (6*(40*q)) → Fin 3 → Fin (40*q) × Bool =>
      ∀ t : Fin 4,
        40 * #(univ.filter (fun j : Fin (6*(40*q)) =>
          #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = (t:ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * (40*q)))) :
    (Fintype.card (Fin (6*(40*q)) → Fin 3 → Fin (40*q) × Bool) : ℝ) ≤
      10 ^ 4 * ((6 * (40*q) + 1 : ℕ) : ℝ) ^ 7 *
        (#(univ.filter (fun I : Fin (6*(40*q)) → Fin 3 → Fin (40*q) × Bool => ∃ b : Fin (40*q) → Bool,
          6000 * #(univ.filter (fun j : Fin (6*(40*q)) => ∀ k : Fin 3, b (I j k).1 ≠ (I j k).2)) ≤
            997 * (40*q))) : ℝ) := by
  have hc := core_gen
    (fun (I : Fin (6*(40*q)) → Fin 3 → Fin (40*q) × Bool) (b : Fin (40*q) → Bool) =>
      ∀ t : Fin 4, 40 * #(univ.filter (fun j : Fin (6*(40*q)) =>
        #(univ.filter (fun k : Fin 3 => b (I j k).1 = (I j k).2)) = (t:ℕ))) =
          (![9, 126, 81, 24] : Fin 4 → ℕ) t * (40*q))
    (fun (I : Fin (6*(40*q)) → Fin 3 → Fin (40*q) × Bool) (b : Fin (40*q) → Bool) =>
      (∀ t : Fin 4, 40 * #(univ.filter (fun j : Fin (6*(40*q)) =>
        #(univ.filter (fun k : Fin 3 => b (I j k).1 = (I j k).2)) = (t:ℕ))) =
          (![9, 126, 81, 24] : Fin 4 → ℕ) t * (40*q)) ∧
      6000 * #(univ.filter (fun j : Fin (6*(40*q)) =>
          ∀ k : Fin 3, R I (R I b) (I j k).1 ≠ (I j k).2)) ≤ 997 * (40*q))
    (fun _ => true)
    (fun _ _ h => h.1)
    (fun a => sym_count a (fun I j k => ((I j k).1, a (I j k).1 == (I j k).2)) (fun _ _ _ => rfl) _ _
      (prof_sym a (fun I j k => ((I j k).1, a (I j k).1 == (I j k).2)) (fun _ _ _ => rfl)))
    (fun a => sym_count a (fun I j k => ((I j k).1, a (I j k).1 == (I j k).2)) (fun _ _ _ => rfl) _ _
      (fun I => and_congr
        (prof_sym a (fun I j k => ((I j k).1, a (I j k).1 == (I j k).2)) (fun _ _ _ => rfl) I)
        (by rw [bad_sym a (fun I j k => ((I j k).1, a (I j k).1 == (I j k).2)) (fun _ _ _ => rfl) R hR I])))
    (by
      obtain ⟨I0, hI0⟩ := exists_prof q hq
      exact Finset.card_pos.mpr ⟨I0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI0⟩⟩)
    (planted_split q R h2)
    ((6*(40*q)+1) ^ 7)
    h1
    (univ.filter (fun I : Fin (6*(40*q)) → Fin 3 → Fin (40*q) × Bool => ∃ b : Fin (40*q) → Bool,
      6000 * #(univ.filter (fun j : Fin (6*(40*q)) => ∀ k : Fin 3, b (I j k).1 ≠ (I j k).2)) ≤
        997 * (40*q)))
    (fun I a h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, R I (R I a), h.2⟩)
  push_cast at hc ⊢
  exact hc

theorem main : H1 → H2 →
    OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R1.H3 := by
  intro h1 h2 d hd
  subst hd
  rw [Filter.frequently_atTop]
  intro N0
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp h2
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = 10 ^ 82 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = N0 + N1 + C + 1 := ⟨_, rfl⟩
  have hq0 : 0 < q := by omega
  have hn : 10 ^ 82 ≤ 40 * q := by rw [← hC]; omega
  refine ⟨40 * q, by omega, ?_⟩
  have h2n := hN1 (40 * q) (by omega)
  have h1n := h1 (40 * q) (by omega)
  apply assemble (40 * q) (6 * (40 * q)) rfl hn _ (fun I hI => (Finset.mem_filter.mp hI).2)
  exact core_spec q hq0 _ (fun _ _ _ => rfl) h1n h2n

end OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R1_H3_R1
