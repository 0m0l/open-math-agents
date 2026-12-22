import OMAReductions.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R1_H2_R1
import Mathlib

/-!
# Density monotonicity: the region `ε * Δ > 1 / 6` of the near-threshold step

The step `R1.H2.R1.H1` asks for the impossibility of a polynomial-time weak refuter for
`0 < ε ≤ 1 / 8` and `7 / 8 < Δ ≤ 6`. Here the part of this region with `ε * Δ > 1 / 6` is
derived, with no complexity assumption, from a counting statement at the single integer
density `6`, and only the region `ε * Δ ≤ 1 / 6` is left as a hypothesis.

Monotonicity argument (`no_refuter_of_majority`, proved for every integer density `d`):
the first `m = ⌊Δ n⌋` clauses of a uniformly random instance with `d n` clauses form a
uniformly random instance with `m` clauses (each prefix occurs equally often), and dropping
clauses never increases the number of violated clauses. If some assignment violates at most
`d n / d² = n / d` of the `d n` clauses, it violates at most `n / d ≤ ε m` clauses of the
prefix once `ε Δ d > 1` and `n` is large. Hence, whenever for infinitely many `n` a strict
majority of the `d n`-clause instances has an assignment within the budget `n / d`, a strict
majority of the `m`-clause instances is `(1 - ε)`-satisfiable. A sound refuter must reject
all of those, so it cannot accept half of the instances, polynomial-time or not.

* `H1` is the counting statement at density `6` (a strict majority of the `6 n`-clause
  instances, for infinitely many `n`, has an assignment leaving at most `n / 6` clauses
  unsatisfied). It is stated verbatim as the step `R2.H2.R1.H3` of the `R2` tree.
* `H2` is the remaining region `ε * Δ ≤ 1 / 6`.

The prefix lemmas `unsatisfied_prefix` and `prefix_count` are those of the merged reduction
`R2`, repeated here because that module is not an ancestor.
-/

namespace OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R1_H2_R1_H1_R1

open Finset
open OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form

/-- Dropping clauses never increases the number of violated clauses. -/
theorem unsatisfied_prefix {n m M : ℕ} (le : m ≤ M)
    (I : Fin M → Fin 3 → Fin n × Bool) (a : Fin n → Bool) :
    m - numSat (fun j : Fin m => I (Fin.castLE le j)) a ≤ M - numSat I a := by
  classical
  let sat (j : Fin M) := ∃ k : Fin 3, a (I j k).1 = (I j k).2
  have h₁ := @Finset.card_filter_add_card_filter_not _ (univ : Finset (Fin m))
    (fun j => sat (Fin.castLE le j)) _ _
  have h₂ := @Finset.card_filter_add_card_filter_not _ (univ : Finset (Fin M)) sat _ _
  have inc : (univ.filter (fun j : Fin m => ¬ sat (Fin.castLE le j))).card ≤
      (univ.filter (fun j : Fin M => ¬ sat j)).card := by
    apply card_le_card_of_injOn (Fin.castLE le)
    · intro j hj
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
    · exact (Fin.castLE_injective le).injOn
  simp only [card_univ, Fintype.card_fin] at h₁ h₂
  change m - (univ.filter (fun j : Fin m => sat (Fin.castLE le j))).card ≤
    M - (univ.filter sat).card
  omega

/-- Each initial sequence occurs the same number of times as a prefix. -/
theorem prefix_count {C : Type} [Fintype C] (m M : ℕ) (le : m ≤ M)
    (P : (Fin m → C) → Bool) :
    (univ.filter (fun I : Fin M → C => P (fun j => I (Fin.castLE le j)) = true)).card =
    (univ.filter (fun J : Fin m → C => P J = true)).card * Fintype.card (Fin (M-m) → C) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  let e := (finSumFinEquiv.symm.arrowCongr (Equiv.refl C)).trans
    (Equiv.sumArrowEquivProdArrow (Fin m) (Fin k) C)
  have restrict (I : Fin (m+k) → C) : (e I).1 = (fun j => I (Fin.castLE le j)) := by
    funext j
    change I (finSumFinEquiv (Sum.inl j)) = _
    rw [finSumFinEquiv_apply_left]; rfl
  have h := e.sum_comp (fun p : (Fin m → C) × (Fin k → C) =>
    (if P p.1 = true then 1 else 0 : ℕ))
  simp only [restrict] at h
  rw [Fintype.sum_prod_type] at h
  change (∑ x : Fin (m+k) → C, if P (fun j => x (Fin.castLE le j)) then 1 else 0) =
    (∑ x : Fin m → C, ∑ _y : Fin k → C, (if P x then 1 else 0 : ℕ)) at h
  simp only [Finset.sum_const, card_univ, nsmul_eq_mul] at h
  rw [← Finset.mul_sum] at h
  rw [card_filter, card_filter]
  simp only [Nat.add_sub_cancel_left]
  simpa only [Nat.cast_id, mul_comm] using h

/-- For `Δ ≤ d` the `⌊Δ n⌋`-clause instances are prefixes of the `d n`-clause instances. -/
theorem floor_le_mul {Δ : ℚ} {d : ℕ} (hd : Δ ≤ d) (n : ℕ) : ⌊Δ * n⌋.toNat ≤ d * n := by
  rw [Int.floor_toNat]
  apply Nat.floor_le_of_le
  push_cast
  exact mul_le_mul_of_nonneg_right hd (by positivity)

/-- Once `n (ε Δ d - 1) ≥ ε d`, the budget `n / d` fits into `ε ⌊Δ n⌋`. -/
theorem budget {ε Δ : ℚ} {d n : ℕ} (hd : 0 < (d:ℚ)) (hε : 0 < ε)
    (hn : ε * d ≤ (n:ℚ) * (ε * Δ * d - 1)) :
    (n:ℚ) / d ≤ ε * (⌊Δ * n⌋.toNat : ℚ) := by
  rw [Int.floor_toNat, div_le_iff₀ hd]
  have fl := Nat.lt_floor_add_one (Δ * (n:ℚ))
  have := mul_lt_mul_of_pos_left fl (mul_pos hε hd)
  nlinarith

/-- Density monotonicity. If for infinitely many `n` a strict majority of the `d n`-clause
instances has an assignment violating at most `n / d` clauses, then for every `Δ ≤ d` and
`ε` with `ε Δ d > 1` there is no sound weak refuter at density `Δ` and error `ε` accepting
half of the instances, polynomial-time or not. -/
theorem no_refuter_of_majority (d : ℕ) (ε Δ : ℚ) (hε : 0 < ε) (hd : 0 < d) (hΔd : Δ ≤ d)
    (hgap : 1 < ε * Δ * d)
    (h : ∃ᶠ n : ℕ in Filter.atTop,
      (Fintype.card (Fin (d*n) → Fin 3 → Fin n × Bool) : ℚ) <
        2 * ((Finset.univ.filter (fun I : Fin (d*n) → Fin 3 → Fin n × Bool =>
          ∃ a : Fin n → Bool, (1-1/(d:ℚ)^2)*(d*n:ℕ) ≤ (numSat I a:ℚ))).card : ℚ)) :
    ¬ ∃ f : List Bool → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
        (fun b : Bool => [b]) f) ∧
      (∀ (n : ℕ) (I : Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool),
        (∃ a : Fin n → Bool, (1 - ε) * (⌊Δ * n⌋.toNat : ℚ) ≤ numSat I a) →
          f (encInst I) = false) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        (1 / 2 : ℚ) * (Fintype.card (Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool) : ℚ) ≤
          ((Finset.univ.filter (fun I : Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool =>
            f (encInst I) = true)).card : ℚ)) := by
  classical
  rintro ⟨f, -, sound, prob⟩
  have dq : (0:ℚ) < d := by exact_mod_cast hd
  obtain ⟨N, hN⟩ := exists_nat_gt (ε * d / (ε * Δ * d - 1))
  obtain ⟨n, hmaj, hacc, hnN⟩ :=
    (h.and_eventually (prob.and (Filter.eventually_ge_atTop N))).exists
  have hn : ε * d ≤ (n:ℚ) * (ε * Δ * d - 1) := by
    have h' : ε * d / (ε * Δ * d - 1) < n := hN.trans_le (by exact_mod_cast hnN)
    rw [div_lt_iff₀ (by linarith)] at h'
    linarith
  have npos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      have : (0:ℚ) < ε * d := mul_pos hε dq
      simp at hn
      linarith
    · exact h0
  have le : ⌊Δ * n⌋.toNat ≤ d * n := floor_le_mul hΔd n
  have bud : (n:ℚ) / d ≤ ε * (⌊Δ * n⌋.toNat : ℚ) := budget dq hε hn
  let P : (Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool) → Bool := fun J =>
    decide (∃ a : Fin n → Bool, (1 - ε) * (⌊Δ * n⌋.toNat : ℚ) ≤ numSat J a)
  -- the prefix of an instance within budget `n / d` is `(1 - ε)`-satisfiable
  have sub : univ.filter (fun I : Fin (d*n) → Fin 3 → Fin n × Bool =>
        ∃ a : Fin n → Bool, (1-1/(d:ℚ)^2)*(d*n:ℕ) ≤ (numSat I a:ℚ)) ⊆
      univ.filter (fun I : Fin (d*n) → Fin 3 → Fin n × Bool =>
        P (fun j => I (Fin.castLE le j)) = true) := by
    intro I hI
    obtain ⟨a, ha⟩ := (mem_filter.mp hI).2
    refine mem_filter.mpr ⟨mem_univ _, decide_eq_true ⟨a, ?_⟩⟩
    have hp := unsatisfied_prefix le I a
    have s1 : numSat (fun j : Fin (⌊Δ * n⌋.toNat) => I (Fin.castLE le j)) a ≤
        ⌊Δ * n⌋.toNat := (card_filter_le _ _).trans_eq (by simp)
    have s2 : numSat I a ≤ d * n := (card_filter_le _ _).trans_eq (by simp)
    have full : ((⌊Δ * n⌋.toNat : ℕ) : ℚ) -
          numSat (fun j : Fin (⌊Δ * n⌋.toNat) => I (Fin.castLE le j)) a ≤
        ((d*n:ℕ):ℚ) - numSat I a := by
      have hq := (Nat.cast_le (α := ℚ)).mpr hp
      rwa [Nat.cast_sub s1, Nat.cast_sub s2] at hq
    have e : (1-1/(d:ℚ)^2)*((d*n:ℕ):ℚ) = ((d*n:ℕ):ℚ) - (n:ℚ)/d := by
      push_cast
      field_simp
    linarith
  have count := prefix_count (⌊Δ * n⌋.toNat) (d*n) le P
  have hcard : Fintype.card (Fin (d*n) → Fin 3 → Fin n × Bool) =
      Fintype.card (Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool) *
        Fintype.card (Fin (d*n - ⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool) := by
    simp only [Fintype.card_fun, Fintype.card_fin, ← pow_add, Nat.add_sub_of_le le]
  have hne : Nonempty (Fin n × Bool) := ⟨⟨⟨0, npos⟩, false⟩⟩
  have hpos : (0:ℚ) <
      Fintype.card (Fin (d*n - ⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool) := by
    exact_mod_cast Fintype.card_pos
  -- accepted instances and `(1 - ε)`-satisfiable instances are disjoint
  have disj : Disjoint
      (univ.filter (fun J : Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool =>
        f (encInst J) = true))
      (univ.filter (fun J : Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool => P J = true)) := by
    rw [Finset.disjoint_left]
    intro J hA hG
    have h1 := (mem_filter.mp hA).2
    rw [sound n J (of_decide_eq_true (mem_filter.mp hG).2)] at h1
    exact Bool.false_ne_true h1
  have hle := Finset.card_le_univ
    ((univ.filter (fun J : Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool =>
        f (encInst J) = true)) ∪
      (univ.filter (fun J : Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool => P J = true)))
  rw [Finset.card_union_of_disjoint disj] at hle
  have hleq : ((univ.filter (fun J : Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool =>
        f (encInst J) = true)).card : ℚ) +
      ((univ.filter (fun J : Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool =>
        P J = true)).card : ℚ) ≤
      (Fintype.card (Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool) : ℚ) := by
    exact_mod_cast hle
  have hsub : ((univ.filter (fun I : Fin (d*n) → Fin 3 → Fin n × Bool =>
        ∃ a : Fin n → Bool, (1-1/(d:ℚ)^2)*(d*n:ℕ) ≤ (numSat I a:ℚ))).card : ℚ) ≤
      ((univ.filter (fun J : Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool =>
        P J = true)).card : ℚ) *
        (Fintype.card (Fin (d*n - ⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool) : ℚ) := by
    rw [← Nat.cast_mul, ← count]
    exact_mod_cast card_le_card sub
  rw [hcard, Nat.cast_mul] at hmaj
  have key : (Fintype.card (Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool) : ℚ) <
      2 * ((univ.filter (fun J : Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool =>
        P J = true)).card : ℚ) := by
    by_contra hcon
    push Not at hcon
    have := mul_le_mul_of_nonneg_right hcon hpos.le
    nlinarith
  linarith

/-- Counting at density `6`: for infinitely many `n`, a strict majority of the instances with
`6 n` clauses has an assignment leaving at most `n / 6` clauses unsatisfied (verbatim the
statement of the step `R2.H2.R1.H3`). -/
def H1 : Prop :=
  ∀ d : ℕ, d = 6 →
    ∃ᶠ n : ℕ in Filter.atTop,
      (Fintype.card (Fin (d*n) → Fin 3 → Fin n × Bool) : ℚ) <
        2 * ((Finset.univ.filter (fun I : Fin (d*n) → Fin 3 → Fin n × Bool =>
          ∃ a : Fin n → Bool, (1-1/(d:ℚ)^2)*(d*n:ℕ) ≤ (numSat I a:ℚ))).card : ℚ)

/-- The remaining region of the step: `0 < ε ≤ 1 / 8`, `7 / 8 < Δ ≤ 6` and `ε * Δ ≤ 1 / 6`. -/
def H2 : Prop :=
  ∀ ε Δ : ℚ, 0 < ε → ε ≤ 1 / 8 → 7 / 8 < Δ → Δ ≤ 6 → ε * Δ ≤ 1 / 6 →
    ¬ ∃ f : List Bool → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
        (fun b : Bool => [b]) f) ∧
      (∀ (n : ℕ) (I : Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool),
        (∃ a : Fin n → Bool, (1 - ε) * (⌊Δ * n⌋.toNat : ℚ) ≤ numSat I a) →
          f (encInst I) = false) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        (1 / 2 : ℚ) * (Fintype.card (Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool) : ℚ) ≤
          ((Finset.univ.filter (fun I : Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool =>
            f (encInst I) = true)).card : ℚ))

theorem main : H1 → H2 →
    OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R1_H2_R1.H1 := by
  intro count rest ε Δ hε hε8 hΔ hΔ6
  by_cases hεΔ : ε * Δ ≤ 1 / 6
  · exact rest ε Δ hε hε8 hΔ hΔ6 hεΔ
  · push Not at hεΔ
    exact no_refuter_of_majority 6 ε Δ hε (by norm_num) (by exact_mod_cast hΔ6)
      (by push_cast; linarith) (count 6 rfl)

end OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R1_H2_R1_H1_R1
