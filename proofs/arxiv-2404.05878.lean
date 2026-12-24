import OMAStatements.S_arxiv_2404_05878
import Mathlib

open OMA.S_arxiv_2404_05878

/-- General obstruction: on a symmetric connected graph with a vertex of degree ≥ 3,
    the only 1-complement data is `(0, 0)`. -/
private lemma complement_trivial_of_trivalent {m : ℕ}
    (adj : Fin m → Fin m → Prop) [DecidableRel adj]
    (hsymm : ∀ u v, adj u v → adj v u)
    (hreach : ∀ u v : Fin m, Relation.ReflTransGen adj u v)
    (htri : ∃ c : Fin m, 3 ≤ (Finset.univ.filter (fun w => adj c w)).card)
    (b s : Fin m → ℤ) (h : isComplementData adj b s) : b = 0 ∧ s = 0 := by
  obtain ⟨hb, hs, hbal⟩ := h
  have hmv_le : ∀ v : Fin m, matVecInt adj b v ≤ 0 := fun v => by
    have := hbal v; have := hs v; omega
  have hb0 : b = 0 := by
    ext v
    change b v = 0
    by_contra hne
    have hv1 : b v = 1 := by have := hb v; omega
    have hall : ∀ w : Fin m, b w = 1 := by
      intro w
      induction hreach v w with
      | refl => exact hv1
      | @tail a c _ hac hba =>
        have hbc := hb c
        by_contra hnc
        have hc0 : b c = 0 := by omega
        have hmem : a ∈ Finset.univ.filter (fun z => adj c z) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ a, hsymm a c hac⟩
        have hsum_ge : 1 ≤ ∑ z ∈ Finset.univ.filter (fun z => adj c z), b z := by
          calc (1 : ℤ) = b a := hba.symm
            _ ≤ ∑ z ∈ Finset.univ.filter (fun z => adj c z), b z :=
              Finset.single_le_sum (fun z _ => (hb z).1) hmem
        have hmv := hmv_le c
        unfold matVecInt at hmv
        omega
    obtain ⟨c, hc⟩ := htri
    have hmv := hmv_le c
    unfold matVecInt at hmv
    simp_rw [hall] at hmv
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hmv
    omega
  refine ⟨hb0, ?_⟩
  ext v
  have h1 := hbal v
  rw [hb0] at h1
  simp [matVecInt] at h1
  exact h1

/-- Reachability along a spine `0 - 1 - ... - top` plus a leaf `leaf` attached to `branch`. -/
private lemma reach_spine_branch {m : ℕ} (adj : Fin m → Fin m → Prop)
    (top branch leaf : ℕ) (htop : top + 1 = leaf) (hleaf : leaf + 1 = m)
    (hbr : branch ≤ top)
    (hstep : ∀ i : ℕ, (hi : i + 1 ≤ top) → adj ⟨i, by omega⟩ ⟨i + 1, by omega⟩)
    (hbr_adj : adj ⟨branch, by omega⟩ ⟨leaf, by omega⟩)
    (hsymm : ∀ u v, adj u v → adj v u) :
    ∀ u v : Fin m, Relation.ReflTransGen adj u v := by
  have hfrom0 : ∀ i : ℕ, (hi : i ≤ top) → Relation.ReflTransGen adj ⟨0, by omega⟩ ⟨i, by omega⟩ := by
    intro i
    induction i with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ i ih =>
      intro hi
      exact (ih (by omega)).tail (hstep i hi)
  have hall0 : ∀ u : Fin m, Relation.ReflTransGen adj ⟨0, by omega⟩ u := by
    intro u
    by_cases h : u.val ≤ top
    · exact hfrom0 u.val h
    · have hval : u.val = leaf := by omega
      have hu : u = ⟨leaf, by omega⟩ := Fin.ext hval
      rw [hu]
      exact (hfrom0 branch hbr).tail hbr_adj
  have hrev : ∀ a b : Fin m, Relation.ReflTransGen adj a b → Relation.ReflTransGen adj b a := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hac ih => exact ih.head (hsymm _ _ hac)
  intro u v
  exact (hrev _ _ (hall0 u)).trans (hall0 v)

/-- Clean sum-of-squares expansion of `-intForm (adjD n) x`. -/
private lemma neg_intForm_D {n : ℕ} (hn : 4 ≤ n) (x : Fin n → ℝ) :
    -intForm (adjD n) x =
      x ⟨0, by omega⟩ ^ 2 +
      (∑ i ∈ Finset.range (n - 3),
        (x ⟨i % n, Nat.mod_lt _ (by omega)⟩ - x ⟨(i + 1) % n, Nat.mod_lt _ (by omega)⟩) ^ 2) +
      (x ⟨n - 3, by omega⟩ - x ⟨n - 2, by omega⟩ - x ⟨n - 1, by omega⟩) ^ 2 +
      (x ⟨n - 2, by omega⟩ - x ⟨n - 1, by omega⟩) ^ 2 := by
  let xm : ℕ → ℝ := fun i => x ⟨i % n, Nat.mod_lt _ (by omega)⟩
  have hxm : ∀ v : Fin n, xm v.val = x v := fun v => by
    dsimp [xm]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt v.isLt)
  have hxm_lt : ∀ (i : ℕ) (hi : i < n), xm i = x ⟨i, hi⟩ := fun i hi => by
    dsimp [xm]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt hi)
  have hpair : ∀ v w : Fin n,
      (if adjD n v w then x v * x w else 0) =
      (if v.val + 1 = w.val ∧ w.val ≤ n - 2 then x v * x w else 0) +
      (if w.val + 1 = v.val ∧ v.val ≤ n - 2 then x v * x w else 0) +
      (if v.val = n - 3 ∧ w.val = n - 1 then x v * x w else 0) +
      (if w.val = n - 3 ∧ v.val = n - 1 then x v * x w else 0) := by
    intro v w
    by_cases h1 : v.val + 1 = w.val ∧ w.val ≤ n - 2
    · have h2 : ¬ (w.val + 1 = v.val ∧ v.val ≤ n - 2) := by omega
      have h3 : ¬ (v.val = n - 3 ∧ w.val = n - 1) := by omega
      have h4 : ¬ (w.val = n - 3 ∧ v.val = n - 1) := by omega
      rw [if_pos (show adjD n v w from Or.inl h1), if_pos h1, if_neg h2, if_neg h3, if_neg h4]; ring
    · by_cases h2 : w.val + 1 = v.val ∧ v.val ≤ n - 2
      · have h3 : ¬ (v.val = n - 3 ∧ w.val = n - 1) := by omega
        have h4 : ¬ (w.val = n - 3 ∧ v.val = n - 1) := by omega
        rw [if_pos (show adjD n v w from Or.inr (Or.inl h2)), if_neg h1, if_pos h2, if_neg h3, if_neg h4]; ring
      · by_cases h3 : v.val = n - 3 ∧ w.val = n - 1
        · have h4 : ¬ (w.val = n - 3 ∧ v.val = n - 1) := by omega
          rw [if_pos (show adjD n v w from Or.inr (Or.inr (Or.inl h3))), if_neg h1, if_neg h2, if_pos h3, if_neg h4]; ring
        · by_cases h4 : w.val = n - 3 ∧ v.val = n - 1
          · rw [if_pos (show adjD n v w from Or.inr (Or.inr (Or.inr h4))), if_neg h1, if_neg h2, if_neg h3, if_pos h4]; ring
          · rw [if_neg (show ¬ adjD n v w by unfold adjD; tauto), if_neg h1, if_neg h2, if_neg h3, if_neg h4]; ring
  have hsum_adj : ∑ v : Fin n, ∑ w ∈ Finset.univ.filter (fun w => adjD n v w), x v * x w =
      2 * (∑ i ∈ Finset.range (n - 2), xm i * xm (i + 1)) +
      2 * (xm (n - 3) * xm (n - 1)) := by
    have h1 : ∑ v : Fin n, ∑ w ∈ Finset.univ.filter (fun w => adjD n v w), x v * x w =
        ∑ v : Fin n, ∑ w : Fin n, (if adjD n v w then x v * x w else 0) :=
      Finset.sum_congr rfl fun v _ => Finset.sum_filter _ _
    rw [h1]
    simp_rw [hpair, Finset.sum_add_distrib]
    have hswap1 : ∑ v : Fin n, ∑ w : Fin n,
        (if w.val + 1 = v.val ∧ v.val ≤ n - 2 then x v * x w else 0) =
        ∑ v : Fin n, ∑ w : Fin n,
        (if v.val + 1 = w.val ∧ w.val ≤ n - 2 then x v * x w else 0) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => by
        by_cases hc : w.val + 1 = v.val ∧ v.val ≤ n - 2 <;> simp [hc, mul_comm]
    have hswap2 : ∑ v : Fin n, ∑ w : Fin n,
        (if w.val = n - 3 ∧ v.val = n - 1 then x v * x w else 0) =
        ∑ v : Fin n, ∑ w : Fin n,
        (if v.val = n - 3 ∧ w.val = n - 1 then x v * x w else 0) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => by
        by_cases hc : w.val = n - 3 ∧ v.val = n - 1 <;> simp [hc, mul_comm]
    rw [hswap1, hswap2]
    have ht1 : ∑ v : Fin n, ∑ w : Fin n,
        (if v.val + 1 = w.val ∧ w.val ≤ n - 2 then x v * x w else 0) =
        ∑ i ∈ Finset.range (n - 2), xm i * xm (i + 1) := by
      have hinner : ∀ v : Fin n,
          ∑ w : Fin n, (if v.val + 1 = w.val ∧ w.val ≤ n - 2 then x v * x w else 0) =
          if v.val < n - 2 then xm v.val * xm (v.val + 1) else 0 := by
        intro v
        by_cases hv : v.val < n - 2
        · have hv' : v.val + 1 < n := by omega
          have heq : ∀ w : Fin n,
              (v.val + 1 = w.val ∧ w.val ≤ n - 2) ↔ w = ⟨v.val + 1, hv'⟩ := fun w => by
            constructor
            · rintro ⟨h, _⟩; exact Fin.ext h.symm
            · intro h; subst h; exact ⟨rfl, by dsimp; omega⟩
          simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hv, hxm, hxm_lt _ hv']
        · have hfalse : ∀ w : Fin n, ¬ (v.val + 1 = w.val ∧ w.val ≤ n - 2) := by omega
          simp [hv, hfalse]
      simp_rw [hinner]
      have hto_r : ∑ v : Fin n, (if v.val < n - 2 then xm v.val * xm (v.val + 1) else 0) =
          ∑ i ∈ Finset.range n, (if i < n - 2 then xm i * xm (i + 1) else 0) :=
        Fin.sum_univ_eq_sum_range (fun i => if i < n - 2 then xm i * xm (i + 1) else 0) n
      rw [hto_r, ← Finset.sum_filter]
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have ht2 : ∑ v : Fin n, ∑ w : Fin n,
        (if v.val = n - 3 ∧ w.val = n - 1 then x v * x w else 0) =
        xm (n - 3) * xm (n - 1) := by
      have h1' : ∀ v w : Fin n,
          (v.val = n - 3 ∧ w.val = n - 1) ↔ (v = ⟨n - 3, by omega⟩ ∧ w = ⟨n - 1, by omega⟩) :=
        fun v w => by simp [Fin.ext_iff]
      simp_rw [h1']
      have : ∀ v : Fin n, ∑ w : Fin n, (if v = ⟨n - 3, by omega⟩ ∧ w = ⟨n - 1, by omega⟩ then x v * x w else 0) =
          if v = ⟨n - 3, by omega⟩ then x v * x ⟨n - 1, by omega⟩ else 0 := by
        intro v; by_cases hv : v = ⟨n - 3, by omega⟩ <;> simp [hv]
      simp_rw [this]
      simp [hxm_lt (n - 3) (by omega), hxm_lt (n - 1) (by omega)]
    rw [ht1, ht2]; ring
  have hlhs : -intForm (adjD n) x =
      2 * (∑ v : Fin n, x v ^ 2) -
      2 * (∑ i ∈ Finset.range (n - 2), xm i * xm (i + 1)) -
      2 * (xm (n - 3) * xm (n - 1)) := by
    unfold intForm
    rw [← Finset.sum_neg_distrib]
    have heq : ∀ v : Fin n,
        -(x v * (-2 * x v + ∑ w ∈ Finset.univ.filter (fun w => adjD n v w), x w)) =
        2 * x v ^ 2 - ∑ w ∈ Finset.univ.filter (fun w => adjD n v w), x v * x w := by
      intro v; rw [mul_add, Finset.mul_sum]; ring
    rw [Finset.sum_congr rfl fun v _ => heq v, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_adj]
    ring
  have hsum_all : ∑ v : Fin n, x v ^ 2 =
      (∑ i ∈ Finset.range (n - 2), xm i ^ 2) + xm (n - 2) ^ 2 + xm (n - 1) ^ 2 := by
    have h1 : ∑ v : Fin n, x v ^ 2 = ∑ i ∈ Finset.range n, xm i ^ 2 := by
      simpa [hxm] using Fin.sum_univ_eq_sum_range (fun i => xm i ^ 2) n
    conv_lhs =>
      rw [h1]
      arg 1
      rw [show n = (n - 2) + 1 + 1 by omega]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, show (n - 2) + 1 = n - 1 by omega]
  have hrange_edge : ∑ i ∈ Finset.range (n - 2), xm i * xm (i + 1) =
      (∑ i ∈ Finset.range (n - 3), xm i * xm (i + 1)) + xm (n - 3) * xm (n - 2) := by
    rw [show n - 2 = (n - 3) + 1 by omega, Finset.sum_range_succ,
      show n - 3 + 1 = n - 2 by omega]
  have hsq_sum : ∑ i ∈ Finset.range (n - 3), (xm i - xm (i + 1)) ^ 2 =
      (∑ i ∈ Finset.range (n - 3), xm i ^ 2) +
      (∑ i ∈ Finset.range (n - 3), xm (i + 1) ^ 2) -
      2 * (∑ i ∈ Finset.range (n - 3), xm i * xm (i + 1)) := by
    have hsub : ∀ i ∈ Finset.range (n - 3),
        (xm i - xm (i + 1)) ^ 2 = xm i ^ 2 + xm (i + 1) ^ 2 - 2 * (xm i * xm (i + 1)) :=
      fun _ _ => by ring
    rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hshift1 : (∑ i ∈ Finset.range (n - 3), xm i ^ 2) + xm (n - 3) ^ 2 =
      ∑ i ∈ Finset.range (n - 2), xm i ^ 2 := by
    rw [show n - 2 = (n - 3) + 1 by omega, Finset.sum_range_succ]
  have hshift2 : xm 0 ^ 2 + (∑ i ∈ Finset.range (n - 3), xm (i + 1) ^ 2) =
      ∑ i ∈ Finset.range (n - 2), xm i ^ 2 := by
    rw [show n - 2 = (n - 3) + 1 by omega, Finset.sum_range_succ']
    ring
  have h0e : x ⟨0, by omega⟩ = xm 0 := (hxm_lt 0 (by omega)).symm
  have h3e : x ⟨n - 3, by omega⟩ = xm (n - 3) := (hxm_lt (n - 3) (by omega)).symm
  have h2e : x ⟨n - 2, by omega⟩ = xm (n - 2) := (hxm_lt (n - 2) (by omega)).symm
  have h1e : x ⟨n - 1, by omega⟩ = xm (n - 1) := (hxm_lt (n - 1) (by omega)).symm
  rw [hlhs, hsum_all, hrange_edge, h0e, h3e, h2e, h1e, hsq_sum]
  linarith only [hshift1, hshift2,
    show (xm (n - 3) - xm (n - 2) - xm (n - 1)) ^ 2 + (xm (n - 2) - xm (n - 1)) ^ 2 =
      xm (n - 3) ^ 2 + 2 * xm (n - 2) ^ 2 + 2 * xm (n - 1) ^ 2 -
      2 * (xm (n - 3) * xm (n - 2)) - 2 * (xm (n - 3) * xm (n - 1)) by ring]

/-- Explicit expansion of `-intForm (adjE 8) x` as a positive-definite sum of squares. -/
private lemma neg_intForm_E8 (x : Fin 8 → ℝ) :
    -intForm (adjE 8) x =
      (1 / 2) * (2 * x 0 - x 1) ^ 2 +
      (3 / 2) * (x 1 - (2 / 3) * x 2) ^ 2 +
      2 * (x 7 - (1 / 2) * x 2) ^ 2 +
      2 * (x 6 - (1 / 2) * x 5) ^ 2 +
      (3 / 2) * (x 5 - (2 / 3) * x 4) ^ 2 +
      (4 / 3) * (x 4 - (3 / 4) * x 3) ^ 2 +
      (5 / 4) * (x 3 - (4 / 5) * x 2) ^ 2 +
      (1 / 30) * x 2 ^ 2 := by
  unfold intForm
  rw [Fin.sum_univ_eight]
  have h0 : Finset.univ.filter (fun w : Fin 8 => adjE 8 0 w) = {1} := by decide
  have h1 : Finset.univ.filter (fun w : Fin 8 => adjE 8 1 w) = {0, 2} := by decide
  have h2 : Finset.univ.filter (fun w : Fin 8 => adjE 8 2 w) = {1, 3, 7} := by decide
  have h3 : Finset.univ.filter (fun w : Fin 8 => adjE 8 3 w) = {2, 4} := by decide
  have h4 : Finset.univ.filter (fun w : Fin 8 => adjE 8 4 w) = {3, 5} := by decide
  have h5 : Finset.univ.filter (fun w : Fin 8 => adjE 8 5 w) = {4, 6} := by decide
  have h6 : Finset.univ.filter (fun w : Fin 8 => adjE 8 6 w) = {5} := by decide
  have h7 : Finset.univ.filter (fun w : Fin 8 => adjE 8 7 w) = {2} := by decide
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, Finset.sum_singleton, Finset.sum_insert,
    Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true]
  ring

private lemma neg_intForm_E7 (x : Fin 7 → ℝ) :
    -intForm (adjE 7) x =
      (1 / 2) * (2 * x 0 - x 1) ^ 2 +
      (3 / 2) * (x 1 - (2 / 3) * x 2) ^ 2 +
      2 * (x 6 - (1 / 2) * x 2) ^ 2 +
      2 * (x 5 - (1 / 2) * x 4) ^ 2 +
      (3 / 2) * (x 4 - (2 / 3) * x 3) ^ 2 +
      (4 / 3) * (x 3 - (3 / 4) * x 2) ^ 2 +
      (1 / 12) * x 2 ^ 2 := by
  unfold intForm
  rw [Fin.sum_univ_seven]
  have h0 : Finset.univ.filter (fun w : Fin 7 => adjE 7 0 w) = {1} := by decide
  have h1 : Finset.univ.filter (fun w : Fin 7 => adjE 7 1 w) = {0, 2} := by decide
  have h2 : Finset.univ.filter (fun w : Fin 7 => adjE 7 2 w) = {1, 3, 6} := by decide
  have h3 : Finset.univ.filter (fun w : Fin 7 => adjE 7 3 w) = {2, 4} := by decide
  have h4 : Finset.univ.filter (fun w : Fin 7 => adjE 7 4 w) = {3, 5} := by decide
  have h5 : Finset.univ.filter (fun w : Fin 7 => adjE 7 5 w) = {4} := by decide
  have h6 : Finset.univ.filter (fun w : Fin 7 => adjE 7 6 w) = {2} := by decide
  simp only [h0, h1, h2, h3, h4, h5, h6, Finset.sum_singleton, Finset.sum_insert,
    Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true]
  ring

private lemma neg_intForm_E6 (x : Fin 6 → ℝ) :
    -intForm (adjE 6) x =
      (1 / 2) * (2 * x 0 - x 1) ^ 2 +
      (3 / 2) * (x 1 - (2 / 3) * x 2) ^ 2 +
      2 * (x 5 - (1 / 2) * x 2) ^ 2 +
      2 * (x 4 - (1 / 2) * x 3) ^ 2 +
      (3 / 2) * (x 3 - (2 / 3) * x 2) ^ 2 +
      (1 / 6) * x 2 ^ 2 := by
  unfold intForm
  rw [Fin.sum_univ_six]
  have h0 : Finset.univ.filter (fun w : Fin 6 => adjE 6 0 w) = {1} := by decide
  have h1 : Finset.univ.filter (fun w : Fin 6 => adjE 6 1 w) = {0, 2} := by decide
  have h2 : Finset.univ.filter (fun w : Fin 6 => adjE 6 2 w) = {1, 3, 5} := by decide
  have h3 : Finset.univ.filter (fun w : Fin 6 => adjE 6 3 w) = {2, 4} := by decide
  have h4 : Finset.univ.filter (fun w : Fin 6 => adjE 6 4 w) = {3} := by decide
  have h5 : Finset.univ.filter (fun w : Fin 6 => adjE 6 5 w) = {2} := by decide
  simp only [h0, h1, h2, h3, h4, h5, Finset.sum_singleton, Finset.sum_insert,
    Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true]
  ring

/-- Helper: if a sum of nonnegative terms is 0, every term is 0. -/
private lemma eq_zero_of_sum_sq_eq_zero_pair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 0) :
    a = 0 ∧ b = 0 := ⟨by linarith, by linarith⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_05878.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- D_n (n ≥ 4)
    intro n hn
    constructor
    · intro x hx
      have heq := neg_intForm_D hn x
      have hs : 0 ≤ ∑ i ∈ Finset.range (n - 3),
          (x ⟨i % n, Nat.mod_lt _ (by omega)⟩ - x ⟨(i + 1) % n, Nat.mod_lt _ (by omega)⟩) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hs0 := sq_nonneg (x ⟨0, by omega⟩)
      have hsf1 := sq_nonneg (x ⟨n - 3, by omega⟩ - x ⟨n - 2, by omega⟩ - x ⟨n - 1, by omega⟩)
      have hsf2 := sq_nonneg (x ⟨n - 2, by omega⟩ - x ⟨n - 1, by omega⟩)
      refine lt_of_le_of_ne (by linarith only [heq, hs, hs0, hsf1, hsf2]) fun h0 => hx ?_
      have hz : -intForm (adjD n) x = 0 := by linarith only [h0]
      rw [heq] at hz
      have hx0 : x ⟨0, by omega⟩ = 0 := sq_eq_zero_iff.mp (by linarith only [hz, hs, hs0, hsf1, hsf2])
      have hsum0 : ∑ i ∈ Finset.range (n - 3),
          (x ⟨i % n, Nat.mod_lt _ (by omega)⟩ - x ⟨(i + 1) % n, Nat.mod_lt _ (by omega)⟩) ^ 2 = 0 := by
        linarith only [hz, hs, hs0, hsf1, hsf2]
      have hdiff0 : ∀ i : ℕ, (hi : i < n - 3) → x ⟨i, by omega⟩ = x ⟨i + 1, by omega⟩ := by
        intro i hi
        have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum0 i
          (Finset.mem_range.mpr hi)
        have hsub := sub_eq_zero.mp (sq_eq_zero_iff.mp ht)
        have e1 : (⟨i % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨i, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        have e2 : (⟨(i + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨i + 1, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        rwa [e1, e2] at hsub
      have hspine : ∀ i : ℕ, (hi : i ≤ n - 3) → x ⟨i, by omega⟩ = 0 := by
        intro i
        induction i with
        | zero => intro _; exact hx0
        | succ i ih =>
          intro hi
          rw [← hdiff0 i (by omega)]
          exact ih (by omega)
      have hfork1 : x ⟨n - 3, by omega⟩ - x ⟨n - 2, by omega⟩ - x ⟨n - 1, by omega⟩ = 0 :=
        sq_eq_zero_iff.mp (by linarith only [hz, hs, hs0, hsf1, hsf2])
      have hfork2 : x ⟨n - 2, by omega⟩ - x ⟨n - 1, by omega⟩ = 0 :=
        sq_eq_zero_iff.mp (by linarith only [hz, hs, hs0, hsf1, hsf2])
      have hn3 := hspine (n - 3) le_rfl
      ext v
      change x v = 0
      by_cases h : v.val ≤ n - 3
      · exact hspine v.val h
      · have hcase : v.val = n - 2 ∨ v.val = n - 1 := by omega
        rcases hcase with h2 | h1
        · rw [show v = ⟨n - 2, by omega⟩ from Fin.ext h2]; linarith only [hfork1, hfork2, hn3]
        · rw [show v = ⟨n - 1, by omega⟩ from Fin.ext h1]; linarith only [hfork1, hfork2, hn3]
    · intro b s h
      have hsymm : ∀ u v : Fin n, adjD n u v → adjD n v u := by
        intro u v huv; unfold adjD at huv ⊢; tauto
      have hreach := reach_spine_branch (adjD n) (n - 2) (n - 3) (n - 1)
        (by omega) (by omega) (by omega)
        (fun i hi => Or.inl ⟨rfl, hi⟩)
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        hsymm
      have htri : ∃ c : Fin n, 3 ≤ (Finset.univ.filter (fun w => adjD n c w)).card := by
        refine ⟨⟨n - 3, by omega⟩, ?_⟩
        let a1 : Fin n := ⟨n - 4, by omega⟩
        let a2 : Fin n := ⟨n - 2, by omega⟩
        let a3 : Fin n := ⟨n - 1, by omega⟩
        let S : Finset (Fin n) := {a1, a2, a3}
        have hsub : S ⊆ Finset.univ.filter (fun w => adjD n ⟨n - 3, by omega⟩ w) := by
          intro w hw
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hw with rfl | rfl | rfl
          · exact Or.inr (Or.inl ⟨by dsimp [a1]; omega, by dsimp; omega⟩)
          · exact Or.inl ⟨by dsimp [a2]; omega, by dsimp [a2]; omega⟩
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        have h12 : a1 ≠ a2 := fun e => by have := congrArg Fin.val e; dsimp [a1, a2] at this; omega
        have h13 : a1 ≠ a3 := fun e => by have := congrArg Fin.val e; dsimp [a1, a3] at this; omega
        have h23 : a2 ≠ a3 := fun e => by have := congrArg Fin.val e; dsimp [a2, a3] at this; omega
        have hcard : S.card = 3 := by simp [S, h12, h13, h23]
        exact le_trans hcard.symm.le (Finset.card_le_card hsub)
      exact complement_trivial_of_trivalent (adjD n) hsymm hreach htri b s h
  · -- E_6, E_7, E_8
    rintro k (rfl | rfl | rfl)
    · constructor
      · intro x hx
        have heq := neg_intForm_E6 x
        have s0 := sq_nonneg (2 * x 0 - x 1)
        have s1 := sq_nonneg (x 1 - (2 / 3) * x 2)
        have s5 := sq_nonneg (x 5 - (1 / 2) * x 2)
        have s4 := sq_nonneg (x 4 - (1 / 2) * x 3)
        have s3 := sq_nonneg (x 3 - (2 / 3) * x 2)
        have s2 := sq_nonneg (x 2)
        refine lt_of_le_of_ne (by linarith only [heq, s0, s1, s5, s4, s3, s2]) fun h0 => hx ?_
        have hz : -intForm (adjE 6) x = 0 := by linarith only [h0]
        rw [heq] at hz
        have h2 : x 2 = 0 := sq_eq_zero_iff.mp (by linarith only [hz, s0, s1, s5, s4, s3, s2])
        have h1 : x 1 = 0 := by
          have := sq_eq_zero_iff.mp (by linarith only [hz, s0, s1, s5, s4, s3, s2] : (x 1 - (2 / 3) * x 2) ^ 2 = 0)
          linarith only [this, h2]
        have h0' : x 0 = 0 := by
          have := sq_eq_zero_iff.mp (by linarith only [hz, s0, s1, s5, s4, s3, s2] : (2 * x 0 - x 1) ^ 2 = 0)
          linarith only [this, h1]
        have h5 : x 5 = 0 := by
          have := sq_eq_zero_iff.mp (by linarith only [hz, s0, s1, s5, s4, s3, s2] : (x 5 - (1 / 2) * x 2) ^ 2 = 0)
          linarith only [this, h2]
        have h3 : x 3 = 0 := by
          have := sq_eq_zero_iff.mp (by linarith only [hz, s0, s1, s5, s4, s3, s2] : (x 3 - (2 / 3) * x 2) ^ 2 = 0)
          linarith only [this, h2]
        have h4 : x 4 = 0 := by
          have := sq_eq_zero_iff.mp (by linarith only [hz, s0, s1, s5, s4, s3, s2] : (x 4 - (1 / 2) * x 3) ^ 2 = 0)
          linarith only [this, h3]
        ext i; fin_cases i <;> assumption
      · intro b s h
        have hsymm : ∀ u v : Fin 6, adjE 6 u v → adjE 6 v u := by intro u v huv; unfold adjE at huv ⊢; tauto
        have hreach := reach_spine_branch (adjE 6) 4 2 5 rfl rfl (by norm_num)
          (fun i hi => Or.inl ⟨rfl, hi⟩) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hsymm
        exact complement_trivial_of_trivalent (adjE 6) hsymm hreach ⟨2, by decide⟩ b s h
    · constructor
      · intro x hx
        have heq := neg_intForm_E7 x
        have s0 := sq_nonneg (2 * x 0 - x 1)
        have s1 := sq_nonneg (x 1 - (2 / 3) * x 2)
        have s6 := sq_nonneg (x 6 - (1 / 2) * x 2)
        have s5 := sq_nonneg (x 5 - (1 / 2) * x 4)
        have s4 := sq_nonneg (x 4 - (2 / 3) * x 3)
        have s3 := sq_nonneg (x 3 - (3 / 4) * x 2)
        have s2 := sq_nonneg (x 2)
        refine lt_of_le_of_ne (by linarith only [heq, s0, s1, s6, s5, s4, s3, s2]) fun h0 => hx ?_
        have hz : -intForm (adjE 7) x = 0 := by linarith only [h0]
        rw [heq] at hz
        have h2 : x 2 = 0 := sq_eq_zero_iff.mp (by linarith only [hz, s0, s1, s6, s5, s4, s3, s2])
        have h1 : x 1 = 0 := by
          have := sq_eq_zero_iff.mp (by linarith only [hz, s0, s1, s6, s5, s4, s3, s2] : (x 1 - (2 / 3) * x 2) ^ 2 = 0)
          linarith only [this, h2]
        have h0' : x 0 = 0 := by
          have := sq_eq_zero_iff.mp (by linarith only [hz, s0, s1, s6, s5, s4, s3, s2] : (2 * x 0 - x 1) ^ 2 = 0)
          linarith only [this, h1]
        have h6 : x 6 = 0 := by
          have := sq_eq_zero_iff.mp (by linarith only [hz, s0, s1, s6, s5, s4, s3, s2] : (x 6 - (1 / 2) * x 2) ^ 2 = 0)
          linarith only [this, h2]
        have h3 : x 3 = 0 := by
          have := sq_eq_zero_iff.mp (by linarith only [hz, s0, s1, s6, s5, s4, s3, s2] : (x 3 - (3 / 4) * x 2) ^ 2 = 0)
          linarith only [this, h2]
        have h4 : x 4 = 0 := by
          have := sq_eq_zero_iff.mp (by linarith only [hz, s0, s1, s6, s5, s4, s3, s2] : (x 4 - (2 / 3) * x 3) ^ 2 = 0)
          linarith only [this, h3]
        have h5 : x 5 = 0 := by
          have := sq_eq_zero_iff.mp (by linarith only [hz, s0, s1, s6, s5, s4, s3, s2] : (x 5 - (1 / 2) * x 4) ^ 2 = 0)
          linarith only [this, h4]
        ext i; fin_cases i <;> assumption
      · intro b s h
        have hsymm : ∀ u v : Fin 7, adjE 7 u v → adjE 7 v u := by intro u v huv; unfold adjE at huv ⊢; tauto
        have hreach := reach_spine_branch (adjE 7) 5 2 6 rfl rfl (by norm_num)
          (fun i hi => Or.inl ⟨rfl, hi⟩) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hsymm
        exact complement_trivial_of_trivalent (adjE 7) hsymm hreach ⟨2, by decide⟩ b s h
    · constructor
      · intro x hx
        have heq := neg_intForm_E8 x
        have s0 := sq_nonneg (2 * x 0 - x 1)
        have s1 := sq_nonneg (x 1 - (2 / 3) * x 2)
        have s7 := sq_nonneg (x 7 - (1 / 2) * x 2)
        have s6 := sq_nonneg (x 6 - (1 / 2) * x 5)
        have s5 := sq_nonneg (x 5 - (2 / 3) * x 4)
        have s4 := sq_nonneg (x 4 - (3 / 4) * x 3)
        have s3 := sq_nonneg (x 3 - (4 / 5) * x 2)
        have s2 := sq_nonneg (x 2)
        refine lt_of_le_of_ne (by linarith only [heq, s0, s1, s7, s6, s5, s4, s3, s2]) fun h0 => hx ?_
        have hz : -intForm (adjE 8) x = 0 := by linarith only [h0]
        rw [heq] at hz
        have h2 : x 2 = 0 := sq_eq_zero_iff.mp (by linarith only [hz, s0, s1, s7, s6, s5, s4, s3, s2])
        have h1 : x 1 = 0 := by
          have := sq_eq_zero_iff.mp (by linarith only [hz, s0, s1, s7, s6, s5, s4, s3, s2] : (x 1 - (2 / 3) * x 2) ^ 2 = 0)
          linarith only [this, h2]
        have h0' : x 0 = 0 := by
          have := sq_eq_zero_iff.mp (by linarith only [hz, s0, s1, s7, s6, s5, s4, s3, s2] : (2 * x 0 - x 1) ^ 2 = 0)
          linarith only [this, h1]
        have h7 : x 7 = 0 := by
          have := sq_eq_zero_iff.mp (by linarith only [hz, s0, s1, s7, s6, s5, s4, s3, s2] : (x 7 - (1 / 2) * x 2) ^ 2 = 0)
          linarith only [this, h2]
        have h3 : x 3 = 0 := by
          have := sq_eq_zero_iff.mp (by linarith only [hz, s0, s1, s7, s6, s5, s4, s3, s2] : (x 3 - (4 / 5) * x 2) ^ 2 = 0)
          linarith only [this, h2]
        have h4 : x 4 = 0 := by
          have := sq_eq_zero_iff.mp (by linarith only [hz, s0, s1, s7, s6, s5, s4, s3, s2] : (x 4 - (3 / 4) * x 3) ^ 2 = 0)
          linarith only [this, h3]
        have h5 : x 5 = 0 := by
          have := sq_eq_zero_iff.mp (by linarith only [hz, s0, s1, s7, s6, s5, s4, s3, s2] : (x 5 - (2 / 3) * x 4) ^ 2 = 0)
          linarith only [this, h4]
        have h6 : x 6 = 0 := by
          have := sq_eq_zero_iff.mp (by linarith only [hz, s0, s1, s7, s6, s5, s4, s3, s2] : (x 6 - (1 / 2) * x 5) ^ 2 = 0)
          linarith only [this, h5]
        ext i; fin_cases i <;> assumption
      · intro b s h
        have hsymm : ∀ u v : Fin 8, adjE 8 u v → adjE 8 v u := by intro u v huv; unfold adjE at huv ⊢; tauto
        have hreach := reach_spine_branch (adjE 8) 6 2 7 rfl rfl (by norm_num)
          (fun i hi => Or.inl ⟨rfl, hi⟩) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hsymm
        exact complement_trivial_of_trivalent (adjE 8) hsymm hreach ⟨2, by decide⟩ b s h
  · -- Sharpness: A_n (n ≥ 1) admits the nontrivial 1-complement b ≡ 1
    intro n hn
    let s : Fin n → ℤ := fun v =>
      (if v.val = 0 then 1 else 0) + (if v.val = n - 1 then 1 else 0)
    refine ⟨s, fun _ => ⟨by norm_num, le_rfl⟩, fun v => by dsimp [s]; split_ifs <;> omega, fun v => ?_⟩
    unfold matVecInt
    let p1 : Finset (Fin n) := if h : 1 ≤ v.val then {⟨v.val - 1, by omega⟩} else ∅
    let p2 : Finset (Fin n) := if h : v.val + 1 < n then {⟨v.val + 1, by omega⟩} else ∅
    have hset : Finset.univ.filter (fun w : Fin n => adjA n v w) = p1 ∪ p2 := by
      ext w
      rw [Finset.mem_filter, Finset.mem_union]
      simp only [Finset.mem_univ, true_and, p1, p2, adjA]
      constructor
      · rintro (h | h)
        · right; rw [dif_pos (by omega), Finset.mem_singleton]; exact Fin.ext h.symm
        · left; rw [dif_pos (by omega), Finset.mem_singleton]; exact Fin.ext (by dsimp; omega)
      · rintro (h | h)
        · split_ifs at h with hv1
          · rw [Finset.mem_singleton] at h; right; subst h; dsimp; omega
          · simp at h
        · split_ifs at h with hv2
          · rw [Finset.mem_singleton] at h; left; subst h; rfl
          · simp at h
    have hdisj : Disjoint p1 p2 := by
      rw [Finset.disjoint_left]; intro w h1 h2
      dsimp [p1, p2] at h1 h2
      split_ifs at h1 h2
      · rw [Finset.mem_singleton] at h1 h2
        have := congrArg Fin.val (h1.symm.trans h2); dsimp at this; omega
      · simp at h2
      · simp at h1
      · simp at h1
    have hc1 : p1.card = if v.val = 0 then 0 else 1 := by
      dsimp [p1]; split_ifs <;> simp_all <;> omega
    have hc2 : p2.card = if v.val = n - 1 then 0 else 1 := by
      dsimp [p2]; split_ifs <;> simp_all <;> omega
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hset, Finset.card_union_of_disjoint hdisj,
      hc1, hc2]
    dsimp [s]
    split_ifs <;> omega
