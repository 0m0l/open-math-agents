import OMAReductions.R_mo_264127_R3
import Mathlib

/-!
# Resolvent and Laplace moments for a finite contact process

We generalize the contact-word reachability predicate `hit` to subsets `U : Finset V`,
establish the exact one-step combinatorial recurrence on word counts, sum the resolvent
series `S k U`, identify it with a backward-defined rational table `L k U`, and match
the moments of `f x = x * prob R i j (-log x)` on `[0, 1]` by termwise monotone integration
and an explicit telescoping antiderivative.
-/

namespace OMA.MO264127R3H1

open OMA.S_mo_264127 MeasureTheory Set Filter
open scoped BigOperators Topology

/-! ### Part 1: Set-valued hit predicate and combinatorial recurrence -/

private def hitSet {V : Type} [DecidableEq V] (R : V → V → Prop) (U : Finset V) (y : V) :
    (k : ℕ) → (Fin k → V × V) → Prop
  | 0, _ => y ∈ U
  | k + 1, w =>
      ((w 0).1 ∈ U ∧ R (w 0).1 (w 0).2 ∧ hitSet R (insert (w 0).2 U) y k (Fin.tail w)) ∨
      (¬ ((w 0).1 ∈ U ∧ R (w 0).1 (w 0).2) ∧ hitSet R U y k (Fin.tail w))

private lemma hitSet_iff {V : Type} [DecidableEq V] (R : V → V → Prop)
    (U : Finset V) (y : V) (k : ℕ) (w : Fin k → V × V) :
    hitSet R U y k w ↔ ∃ x ∈ U, hit R x y k w := by
  induction k generalizing U with
  | zero =>
      constructor
      · intro hy
        exact ⟨y, hy, rfl⟩
      · rintro ⟨x, hx, hxy⟩
        exact hxy ▸ hx
  | succ k ih =>
      simp only [hitSet, hit]
      by_cases h0 : (w 0).1 ∈ U ∧ R (w 0).1 (w 0).2
      · constructor
        · intro h
          rcases h with ⟨_, _, hhit⟩ | ⟨hnot, _⟩
          · obtain ⟨x, hx, hrx⟩ := (ih (insert (w 0).2 U) (Fin.tail w)).mp hhit
            rcases Finset.mem_insert.mp hx with rfl | hxU
            · exact ⟨(w 0).1, h0.1, Or.inr ⟨rfl, h0.2, hrx⟩⟩
            · exact ⟨x, hxU, Or.inl hrx⟩
          · exact (hnot h0).elim
        · rintro ⟨x, hxU, hhit⟩
          refine Or.inl ⟨h0.1, h0.2, (ih (insert (w 0).2 U) (Fin.tail w)).mpr ?_⟩
          rcases hhit with htail | ⟨_, _, hnext⟩
          · exact ⟨x, Finset.mem_insert_of_mem hxU, htail⟩
          · exact ⟨(w 0).2, Finset.mem_insert_self _ _, hnext⟩
      · constructor
        · intro h
          rcases h with ⟨h1, h2, _⟩ | ⟨_, hhit⟩
          · exact (h0 ⟨h1, h2⟩).elim
          · obtain ⟨x, hxU, hrx⟩ := (ih U (Fin.tail w)).mp hhit
            exact ⟨x, hxU, Or.inl hrx⟩
        · rintro ⟨x, hxU, hhit⟩
          refine Or.inr ⟨h0, (ih U (Fin.tail w)).mpr ?_⟩
          rcases hhit with htail | ⟨rfl, hr, _⟩
          · exact ⟨x, hxU, htail⟩
          · exact (h0 ⟨hxU, hr⟩).elim

private lemma hitSet_singleton {V : Type} [DecidableEq V] (R : V → V → Prop)
    (i j : V) (k : ℕ) (w : Fin k → V × V) :
    hitSet R {i} j k w ↔ hit R i j k w := by
  rw [hitSet_iff]
  simp

private lemma hitSet_of_mem {V : Type} [DecidableEq V] (R : V → V → Prop)
    {U : Finset V} {y : V} (hy : y ∈ U) (k : ℕ) (w : Fin k → V × V) :
    hitSet R U y k w := by
  induction k generalizing U with
  | zero => exact hy
  | succ k ih =>
      simp only [hitSet]
      by_cases h0 : (w 0).1 ∈ U ∧ R (w 0).1 (w 0).2
      · exact Or.inl ⟨h0.1, h0.2, ih (Finset.mem_insert_of_mem hy) (Fin.tail w)⟩
      · exact Or.inr ⟨h0, ih hy (Fin.tail w)⟩

private noncomputable def successesSet {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (U : Finset V) (y : V) (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun w => hitSet R U y k w).card

private lemma successesSet_singleton {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (i j : V) (k : ℕ) :
    successesSet R {i} j k = successes R i j k := by
  classical
  unfold successesSet successes
  congr 1
  ext w
  simp [hitSet_singleton]

private lemma successesSet_le {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (U : Finset V) (y : V) (k : ℕ) :
    successesSet R U y k ≤ ((Fintype.card V) ^ 2) ^ k := by
  classical
  unfold successesSet
  simpa [Fintype.card_fun, Fintype.card_prod, pow_two] using
    (Finset.card_filter_le (s := Finset.univ) (p := fun w : Fin k → V × V => hitSet R U y k w))

private lemma successes_le_card_sq_pow {V : Type} [Fintype V]
    (R : V → V → Prop) (i j : V) (k : ℕ) :
    successes R i j k ≤ ((Fintype.card V) ^ 2) ^ k := by
  classical
  unfold successes
  simpa [Fintype.card_fun, Fintype.card_prod, pow_two] using
    (Finset.card_filter_le (s := Finset.univ) (p := fun w : Fin k → V × V => hit R i j k w))

private lemma successesSet_of_mem {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) {U : Finset V} {y : V} (hy : y ∈ U) (k : ℕ) :
    successesSet R U y k = ((Fintype.card V) ^ 2) ^ k := by
  classical
  unfold successesSet
  have hfilt : (Finset.univ.filter fun w : Fin k → V × V => hitSet R U y k w) = Finset.univ := by
    ext w
    simp [hitSet_of_mem R hy]
  rw [hfilt]
  simp [Fintype.card_fun, Fintype.card_prod, pow_two]

private lemma successesSet_zero_of_notMem {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) {U : Finset V} {y : V} (hy : y ∉ U) :
    successesSet R U y 0 = 0 := by
  classical
  unfold successesSet
  have hfilt : (Finset.univ.filter fun w : Fin 0 → V × V => hitSet R U y 0 w) = ∅ := by
    ext w
    simp [hitSet, hy]
  rw [hfilt]
  rfl

private def consProdEquiv {α : Type} (k : ℕ) :
    α × (Fin k → α) ≃ (Fin (k + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun w := (w 0, Fin.tail w)
  left_inv p := by
    rcases p with ⟨a, f⟩
    simp [Fin.cons_zero, Fin.tail_cons]
  right_inv w := Fin.cons_self_tail w

noncomputable def rateNat {V : Type} (R : V → V → Prop) (U : Finset V) (v : V) : ℕ := by
  classical
  exact (U.filter fun u => R u v).card

private noncomputable def outRateNat {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (U : Finset V) : ℕ :=
  ∑ v ∈ Finset.univ \ U, rateNat R U v

private lemma successesSet_succ {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (U : Finset V) (y : V) (k : ℕ) :
    successesSet R U y (k + 1) + outRateNat R U * successesSet R U y k =
      (Fintype.card V) ^ 2 * successesSet R U y k +
      ∑ v ∈ Finset.univ \ U, rateNat R U v * successesSet R (insert v U) y k := by
  classical
  have hstep (e : V × V) (w' : Fin k → V × V) :
      hitSet R U y (k + 1) (Fin.cons e w') ↔
        if e.1 ∈ U ∧ e.2 ∉ U ∧ R e.1 e.2 then hitSet R (insert e.2 U) y k w'
        else hitSet R U y k w' := by
    simp only [hitSet, Fin.cons_zero, Fin.tail_cons]
    by_cases h1 : e.1 ∈ U ∧ R e.1 e.2
    · by_cases h2 : e.2 ∈ U
      · rw [if_neg (fun h => h.2.1 h2), Finset.insert_eq_of_mem h2]
        exact ⟨fun h => h.elim (fun ha => ha.2.2) (fun hb => (hb.1 h1).elim),
          fun h => Or.inl ⟨h1.1, h1.2, h⟩⟩
      · rw [if_pos ⟨h1.1, h2, h1.2⟩]
        exact ⟨fun h => h.elim (fun ha => ha.2.2) (fun hb => (hb.1 h1).elim),
          fun h => Or.inl ⟨h1.1, h1.2, h⟩⟩
    · have h1' : ¬ (e.1 ∈ U ∧ e.2 ∉ U ∧ R e.1 e.2) := fun h => h1 ⟨h.1, h.2.2⟩
      rw [if_neg h1']
      exact ⟨fun h => h.elim (fun ha => (h1 ⟨ha.1, ha.2.1⟩).elim) (fun hb => hb.2),
        fun h => Or.inr ⟨h1, h⟩⟩
  have h1 : successesSet R U y (k + 1) =
      ∑ e : V × V,
        if e.1 ∈ U ∧ e.2 ∉ U ∧ R e.1 e.2 then successesSet R (insert e.2 U) y k
        else successesSet R U y k := by
    unfold successesSet
    rw [Finset.card_filter]
    rw [← Equiv.sum_comp (consProdEquiv (α := V × V) k)]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro e _
    simp only [consProdEquiv, Equiv.coe_fn_mk]
    split_ifs with he
    · rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro w' _
      simp [hstep e w', he]
    · rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro w' _
      simp [hstep e w', he]
  have hcross (g : V → ℕ) :
      (∑ v ∈ Finset.univ \ U, rateNat R U v * g v) =
        ∑ e : V × V, if e.1 ∈ U ∧ e.2 ∉ U ∧ R e.1 e.2 then g e.2 else 0 := by
    rw [Fintype.sum_prod_type_right]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V) (fun v => v ∈ Finset.univ \ U)]
    have hzero : (∑ v ∈ Finset.univ.filter (fun v => v ∉ Finset.univ \ U),
        ∑ u : V, if u ∈ U ∧ v ∉ U ∧ R u v then g v else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      have hvU : v ∈ U := by
        have hnot := (Finset.mem_filter.mp hv).2
        simpa using hnot
      apply Finset.sum_eq_zero
      intro u _
      simp [hvU]
    rw [hzero, add_zero]
    have hfilt : (Finset.univ : Finset V).filter (fun v => v ∈ Finset.univ \ U) = Finset.univ \ U := by
      ext v
      simp
    rw [hfilt]
    apply Finset.sum_congr rfl
    intro v hv
    have hvU : v ∉ U := (Finset.mem_sdiff.mp hv).2
    unfold rateNat
    rw [Finset.card_filter, Finset.sum_mul]
    rw [← Finset.sum_subset (Finset.subset_univ U)]
    · apply Finset.sum_congr rfl
      intro u hu
      simp [hu, hvU]
    · intro u _ hu
      simp [hu]
  have h2 : outRateNat R U * successesSet R U y k =
      ∑ e : V × V, if e.1 ∈ U ∧ e.2 ∉ U ∧ R e.1 e.2 then successesSet R U y k else 0 := by
    unfold outRateNat
    rw [Finset.sum_mul]
    exact hcross (fun _ => successesSet R U y k)
  have h3 : (Fintype.card V) ^ 2 * successesSet R U y k =
      ∑ _e : V × V, successesSet R U y k := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, pow_two]
  have h4 := hcross (fun v => successesSet R (insert v U) y k)
  rw [h1, h2, h3, h4, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> omega

/-! ### Part 2: Resolvent series `S` and rational table `L` -/

private noncomputable def resolventS {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (y : V) (k : ℕ) (U : Finset V) : ℝ :=
  ∑' n : ℕ, (successesSet R U y n : ℝ) / ((k : ℝ) + 2 + (Fintype.card V : ℝ) ^ 2) ^ (n + 1)

private lemma summable_resolventS {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (y : V) (k : ℕ) (U : Finset V) :
    Summable (fun n : ℕ =>
      (successesSet R U y n : ℝ) / ((k : ℝ) + 2 + (Fintype.card V : ℝ) ^ 2) ^ (n + 1)) := by
  let D : ℝ := (k : ℝ) + 2 + (Fintype.card V : ℝ) ^ 2
  have hD : 0 < D := by positivity
  let q : ℝ := (Fintype.card V : ℝ) ^ 2 / D
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one hD).mpr (by dsimp only [D]; linarith [Nat.cast_nonneg (α := ℝ) k])
  have hgeom : Summable (fun n : ℕ => (1 / D) * q ^ n) :=
    (hasSum_geometric_of_lt_one hq0 hq1).summable.mul_left (1 / D)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hgeom
  have hle : (successesSet R U y n : ℝ) ≤ ((Fintype.card V : ℝ) ^ 2) ^ n := by
    exact_mod_cast successesSet_le R U y n
  calc
    (successesSet R U y n : ℝ) / D ^ (n + 1)
        ≤ ((Fintype.card V : ℝ) ^ 2) ^ n / D ^ (n + 1) :=
          div_le_div_of_nonneg_right hle (by positivity)
    _ = (1 / D) * q ^ n := by
          dsimp only [q]
          rw [pow_succ, div_pow]
          ring

private lemma resolventS_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (y : V) (k : ℕ) (U : Finset V) :
    0 ≤ resolventS R y k U :=
  tsum_nonneg (fun _ => by positivity)

private lemma resolventS_of_mem {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) {U : Finset V} {y : V} (hy : y ∈ U) (k : ℕ) :
    resolventS R y k U = 1 / ((k : ℝ) + 2) := by
  let D : ℝ := (k : ℝ) + 2 + (Fintype.card V : ℝ) ^ 2
  have hD : 0 < D := by positivity
  have hk2 : 0 < (k : ℝ) + 2 := by positivity
  let q : ℝ := (Fintype.card V : ℝ) ^ 2 / D
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one hD).mpr (by dsimp only [D]; linarith [Nat.cast_nonneg (α := ℝ) k])
  have hterm (n : ℕ) :
      (successesSet R U y n : ℝ) / D ^ (n + 1) = (1 / D) * q ^ n := by
    rw [successesSet_of_mem R hy n]
    dsimp only [q]
    push_cast
    rw [pow_succ, div_pow]
    ring
  unfold resolventS
  change (∑' n : ℕ, (successesSet R U y n : ℝ) / D ^ (n + 1)) = _
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
  have hsub : 1 - q = ((k : ℝ) + 2) / D := by
    dsimp only [q, D]
    field_simp [hD.ne']
    ring
  rw [hsub]
  field_simp [hD.ne', hk2.ne']

private lemma resolventS_rec_of_notMem {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) {U : Finset V} {y : V} (hy : y ∉ U) (k : ℕ) :
    (((k : ℝ) + 2) + (outRateNat R U : ℝ)) * resolventS R y k U =
      ∑ v ∈ Finset.univ \ U, (rateNat R U v : ℝ) * resolventS R y k (insert v U) := by
  let D : ℝ := (k : ℝ) + 2 + (Fintype.card V : ℝ) ^ 2
  have hD : 0 < D := by positivity
  have hS := summable_resolventS R y k U
  have hshift : Summable (fun n : ℕ => (successesSet R U y (n + 1) : ℝ) / D ^ (n + 1)) := by
    have h1 : Summable (fun n : ℕ => (successesSet R U y (n + 1) : ℝ) / D ^ (n + 2)) :=
      (summable_nat_add_iff 1).mpr hS
    refine (h1.mul_left D).congr fun n => ?_
    rw [pow_succ, ← mul_div_assoc, mul_comm D, mul_div_mul_right _ _ hD.ne']
  have hDS : D * resolventS R y k U =
      ∑' n : ℕ, (successesSet R U y (n + 1) : ℝ) / D ^ (n + 1) := by
    unfold resolventS
    change D * (∑' n : ℕ, (successesSet R U y n : ℝ) / D ^ (n + 1)) = _
    rw [hS.tsum_eq_zero_add, successesSet_zero_of_notMem R hy]
    simp only [Nat.cast_zero, zero_div, zero_add]
    rw [← tsum_mul_left]
    congr 1
    ext n
    rw [pow_succ, ← mul_div_assoc, mul_comm D, mul_div_mul_right _ _ hD.ne']
  have hlhs : D * resolventS R y k U + (outRateNat R U : ℝ) * resolventS R y k U =
      ∑' n : ℕ, ((successesSet R U y (n + 1) : ℝ) +
        (outRateNat R U : ℝ) * (successesSet R U y n : ℝ)) / D ^ (n + 1) := by
    rw [hDS]
    have h2 : (outRateNat R U : ℝ) * resolventS R y k U =
        ∑' n : ℕ, (outRateNat R U : ℝ) * ((successesSet R U y n : ℝ) / D ^ (n + 1)) := by
      unfold resolventS
      rw [← tsum_mul_left]
    rw [h2, ← hshift.tsum_add (hS.mul_left (outRateNat R U : ℝ))]
    congr 1
    ext n
    ring
  have hsum_v (v : V) :
      Summable (fun n : ℕ =>
        (rateNat R U v : ℝ) * ((successesSet R (insert v U) y n : ℝ) / D ^ (n + 1))) :=
    (summable_resolventS R y k (insert v U)).mul_left (rateNat R U v : ℝ)
  have hrhs : (Fintype.card V : ℝ) ^ 2 * resolventS R y k U +
      (∑ v ∈ Finset.univ \ U, (rateNat R U v : ℝ) * resolventS R y k (insert v U)) =
      ∑' n : ℕ, ((Fintype.card V : ℝ) ^ 2 * (successesSet R U y n : ℝ) +
        ∑ v ∈ Finset.univ \ U, (rateNat R U v : ℝ) * (successesSet R (insert v U) y n : ℝ)) /
          D ^ (n + 1) := by
    have hA : (Fintype.card V : ℝ) ^ 2 * resolventS R y k U =
        ∑' n : ℕ, (Fintype.card V : ℝ) ^ 2 * ((successesSet R U y n : ℝ) / D ^ (n + 1)) := by
      unfold resolventS
      rw [← tsum_mul_left]
    have hB : (∑ v ∈ Finset.univ \ U, (rateNat R U v : ℝ) * resolventS R y k (insert v U)) =
        ∑' n : ℕ, ∑ v ∈ Finset.univ \ U,
          (rateNat R U v : ℝ) * ((successesSet R (insert v U) y n : ℝ) / D ^ (n + 1)) := by
      rw [Summable.tsum_finsetSum (fun v _ => hsum_v v)]
      apply Finset.sum_congr rfl
      intro v _
      unfold resolventS
      rw [← tsum_mul_left]
    rw [hA, hB, ← (hS.mul_left ((Fintype.card V : ℝ) ^ 2)).tsum_add (summable_sum fun v _ => hsum_v v)]
    congr 1
    ext n
    rw [add_div, Finset.sum_div]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro v _
      ring
  have hEqTerm (n : ℕ) :
      ((successesSet R U y (n + 1) : ℝ) + (outRateNat R U : ℝ) * (successesSet R U y n : ℝ)) /
        D ^ (n + 1) =
      ((Fintype.card V : ℝ) ^ 2 * (successesSet R U y n : ℝ) +
        ∑ v ∈ Finset.univ \ U, (rateNat R U v : ℝ) * (successesSet R (insert v U) y n : ℝ)) /
        D ^ (n + 1) := by
    congr 1
    exact_mod_cast successesSet_succ R U y n
  have hmain : D * resolventS R y k U + (outRateNat R U : ℝ) * resolventS R y k U =
      (Fintype.card V : ℝ) ^ 2 * resolventS R y k U +
      ∑ v ∈ Finset.univ \ U, (rateNat R U v : ℝ) * resolventS R y k (insert v U) := by
    rw [hlhs, hrhs]
    congr 1
    ext n
    exact hEqTerm n
  dsimp only [D] at hmain
  linarith

private noncomputable def Laux {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (y : V) (k : ℕ) : ℕ → Finset V → ℚ
  | 0, U => if y ∈ U then 1 / ((k : ℚ) + 2) else 0
  | m + 1, U =>
      if y ∈ U then 1 / ((k : ℚ) + 2) else
        (∑ v ∈ Finset.univ \ U, (rateNat R U v : ℚ) * Laux R y k m (insert v U)) /
          (((k : ℚ) + 2) + (outRateNat R U : ℚ))

private lemma Laux_cast_eq_resolventS {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (y : V) (k : ℕ) (m : ℕ) :
    ∀ U : Finset V, Fintype.card V - U.card ≤ m →
      (Laux R y k m U : ℝ) = resolventS R y k U := by
  induction m with
  | zero =>
      intro U hU
      have hcard : U.card = Fintype.card V := le_antisymm (Finset.card_le_univ U) (by omega)
      have huniv : U = Finset.univ := Finset.eq_univ_of_card U hcard
      have hy : y ∈ U := huniv ▸ Finset.mem_univ y
      simp only [Laux, if_pos hy]
      rw [resolventS_of_mem R hy]
      push_cast
      rfl
  | succ m ih =>
      intro U hU
      by_cases hy : y ∈ U
      · simp only [Laux, if_pos hy]
        rw [resolventS_of_mem R hy]
        push_cast
        rfl
      · simp only [Laux, if_neg hy]
        have hdenom : 0 < ((k : ℝ) + 2) + (outRateNat R U : ℝ) := by positivity
        have hrec := resolventS_rec_of_notMem R hy k
        have hih : ∀ v ∈ Finset.univ \ U,
            (Laux R y k m (insert v U) : ℝ) = resolventS R y k (insert v U) := by
          intro v hv
          have hvU : v ∉ U := (Finset.mem_sdiff.mp hv).2
          apply ih (insert v U)
          rw [Finset.card_insert_of_notMem hvU]
          have hlt : U.card < Fintype.card V := by
            have hle := Finset.card_le_univ (insert v U)
            rw [Finset.card_insert_of_notMem hvU] at hle
            omega
          omega
        push_cast
        rw [div_eq_iff hdenom.ne', mul_comm]
        rw [Finset.sum_congr rfl fun v hv => by rw [hih v hv]]
        exact hrec.symm

noncomputable def ratTable {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (y : V) (k : ℕ) (U : Finset V) : ℚ :=
  Laux R y k (Fintype.card V - U.card) U

lemma ratTable_cast {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (y : V) (k : ℕ) (U : Finset V) :
    (ratTable R y k U : ℝ) = resolventS R y k U :=
  Laux_cast_eq_resolventS R y k (Fintype.card V - U.card) U le_rfl

lemma ratTable_spec {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (y : V) (k : ℕ) (U : Finset V) :
    if y ∈ U then ratTable R y k U = 1 / ((k : ℚ) + 2) else
      (((k : ℚ) + 2) + ∑ v ∈ Finset.univ \ U, (rateNat R U v : ℚ)) * ratTable R y k U =
        ∑ v ∈ Finset.univ \ U, (rateNat R U v : ℚ) * ratTable R y k (insert v U) := by
  by_cases hy : y ∈ U
  · rw [if_pos hy]
    apply Rat.cast_injective (α := ℝ)
    rw [ratTable_cast, resolventS_of_mem R hy]
    push_cast
    rfl
  · rw [if_neg hy]
    apply Rat.cast_injective (α := ℝ)
    push_cast
    simp only [ratTable_cast]
    have hout : (∑ v ∈ Finset.univ \ U, (rateNat R U v : ℝ)) = (outRateNat R U : ℝ) := by
      unfold outRateNat
      push_cast
      rfl
    rw [hout]
    exact resolventS_rec_of_notMem R hy k

/-! ### Part 3: The function `fProb` and continuity on `[0, 1]` -/

noncomputable def fProb {V : Type} [Fintype V]
    (R : V → V → Prop) (i j : V) (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else x * prob R i j (-Real.log x)

private lemma hasSum_exp (y : ℝ) :
    HasSum (fun n : ℕ => y ^ n / (n.factorial : ℝ)) (Real.exp y) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp y

private lemma summable_prob_terms {V : Type} [Fintype V]
    (R : V → V → Prop) (i j : V) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun n : ℕ => (successes R i j n : ℝ) * t ^ n / (n.factorial : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    (Real.summable_pow_div_factorial ((Fintype.card V : ℝ) ^ 2 * t))
  rw [mul_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast successes_le_card_sq_pow R i j n

private lemma prob_nonneg {V : Type} [Fintype V]
    (R : V → V → Prop) (i j : V) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ prob R i j t := by
  unfold prob
  apply mul_nonneg (Real.exp_pos _).le
  exact tsum_nonneg (fun _ => by positivity)

private lemma prob_le_one {V : Type} [Fintype V]
    (R : V → V → Prop) (i j : V) {t : ℝ} (ht : 0 ≤ t) :
    prob R i j t ≤ 1 := by
  unfold prob
  have hle : (∑' n : ℕ, (successes R i j n : ℝ) * t ^ n / (n.factorial : ℝ)) ≤
      Real.exp ((Fintype.card V : ℝ) ^ 2 * t) := by
    rw [← (hasSum_exp ((Fintype.card V : ℝ) ^ 2 * t)).tsum_eq]
    apply (summable_prob_terms R i j ht).tsum_le_tsum _
      (Real.summable_pow_div_factorial ((Fintype.card V : ℝ) ^ 2 * t))
    intro n
    rw [mul_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast successes_le_card_sq_pow R i j n
  calc
    Real.exp (-((Fintype.card V : ℝ) ^ 2) * t) *
        (∑' n : ℕ, (successes R i j n : ℝ) * t ^ n / (n.factorial : ℝ))
        ≤ Real.exp (-((Fintype.card V : ℝ) ^ 2) * t) *
            Real.exp ((Fintype.card V : ℝ) ^ 2 * t) :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = 1 := by
          rw [← Real.exp_add]
          have h0 : -((Fintype.card V : ℝ) ^ 2) * t + (Fintype.card V : ℝ) ^ 2 * t = 0 := by ring
          rw [h0, Real.exp_zero]

lemma fProb_exp {V : Type} [Fintype V]
    (R : V → V → Prop) (i j : V) (t : ℝ) :
    fProb R i j (Real.exp (-t)) = Real.exp (-t) * prob R i j t := by
  unfold fProb
  rw [if_neg (not_le_of_gt (Real.exp_pos (-t))), Real.log_exp, neg_neg]

private lemma fProb_nonneg {V : Type} [Fintype V]
    (R : V → V → Prop) (i j : V) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ fProb R i j x := by
  unfold fProb
  split_ifs with h0
  · exact le_rfl
  · have hpos : 0 < x := lt_of_not_ge h0
    have hlog : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hpos.le hx.2)
    exact mul_nonneg hpos.le (prob_nonneg R i j hlog)

private lemma fProb_le_self {V : Type} [Fintype V]
    (R : V → V → Prop) (i j : V) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    fProb R i j x ≤ x := by
  unfold fProb
  split_ifs with h0
  · exact hx.1
  · have hpos : 0 < x := lt_of_not_ge h0
    have hlog : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hpos.le hx.2)
    calc
      x * prob R i j (-Real.log x) ≤ x * 1 := mul_le_mul_of_nonneg_left (prob_le_one R i j hlog) hpos.le
      _ = x := mul_one x

private lemma continuousOn_prob_Icc {V : Type} [Fintype V]
    (R : V → V → Prop) (i j : V) {B : ℝ} (hB : 0 ≤ B) :
    ContinuousOn (prob R i j) (Icc 0 B) := by
  unfold prob
  apply ContinuousOn.mul
  · fun_prop
  · refine continuousOn_tsum
      (u := fun n : ℕ => ((Fintype.card V : ℝ) ^ 2 * B) ^ n / (n.factorial : ℝ))
      (fun n => by fun_prop) (Real.summable_pow_div_factorial ((Fintype.card V : ℝ) ^ 2 * B)) ?_
    intro n t ht
    have ht0 : 0 ≤ t := ht.1
    have hnn : 0 ≤ (successes R i j n : ℝ) * t ^ n / (n.factorial : ℝ) := by positivity
    rw [Real.norm_of_nonneg hnn, mul_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul _ (pow_le_pow_left₀ ht.1 ht.2 n) (by positivity) (by positivity)
    exact_mod_cast successes_le_card_sq_pow R i j n

lemma continuousOn_fProb {V : Type} [Fintype V]
    (R : V → V → Prop) (i j : V) :
    ContinuousOn (fProb R i j) (Icc (0 : ℝ) 1) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hxpos
  · change Tendsto (fProb R i j) (𝓝[Icc (0 : ℝ) 1] 0) (𝓝 (fProb R i j 0))
    have hf0 : fProb R i j 0 = 0 := by simp [fProb]
    rw [hf0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_id.mono_left nhdsWithin_le_nhds) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact fProb_nonneg R i j hy
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact fProb_le_self R i j hy
  · let B : ℝ := -Real.log (x / 2)
    have hx2_pos : 0 < x / 2 := by linarith
    have hx2_le : x / 2 ≤ 1 := by linarith [hx.2]
    have hB : 0 ≤ B := neg_nonneg.mpr (Real.log_nonpos hx2_pos.le hx2_le)
    have hlog_cont : ContinuousOn (fun y : ℝ => -Real.log y) (Icc (x / 2) 1) :=
      (Real.continuousOn_log.mono (fun y hy => (by linarith [hy.1] : y ≠ 0))).neg
    have hmaps : Set.MapsTo (fun y : ℝ => -Real.log y) (Icc (x / 2) 1) (Icc 0 B) := by
      intro y hy
      have hy_pos : 0 < y := by linarith [hy.1]
      exact ⟨neg_nonneg.mpr (Real.log_nonpos hy_pos.le hy.2),
        neg_le_neg (Real.log_le_log hx2_pos hy.1)⟩
    have hprod_cont : ContinuousOn (fun y : ℝ => y * prob R i j (-Real.log y)) (Icc (x / 2) 1) :=
      continuousOn_id.mul ((continuousOn_prob_Icc R i j hB).comp hlog_cont hmaps)
    have hcongr : ContinuousOn (fProb R i j) (Icc (x / 2) 1) := by
      refine hprod_cont.congr ?_
      intro y hy
      unfold fProb
      rw [if_neg (not_le_of_gt (by linarith [hy.1] : 0 < y))]
    have hx_mem : x ∈ Icc (x / 2) 1 := ⟨by linarith, hx.2⟩
    have hnhds : Icc (x / 2) 1 ∈ 𝓝[Icc (0 : ℝ) 1] x :=
      Filter.mem_of_superset
        (inter_mem_nhdsWithin (Icc (0 : ℝ) 1) (isOpen_Ioi.mem_nhds (by linarith : x / 2 < x)))
        (fun y hy => ⟨hy.2.le, hy.1.2⟩)
    exact (hcongr x hx_mem).mono_left (nhdsWithin_le_iff.mpr hnhds)

/-! ### Part 4: Elementary log-power lintegral and moment identification -/

private noncomputable def logAntideriv (a n : ℕ) (x : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (n + 1),
    x ^ (a + 1) * (-Real.log x) ^ r / ((r.factorial : ℝ) * ((a : ℝ) + 1) ^ (n + 1 - r))

private lemma logAntideriv_one (a n : ℕ) :
    logAntideriv a n 1 = 1 / ((a : ℝ) + 1) ^ (n + 1) := by
  unfold logAntideriv
  rw [Finset.sum_range_succ']
  have hzero : (∑ r ∈ Finset.range n,
      (1 : ℝ) ^ (a + 1) * (-Real.log 1) ^ (r + 1) /
        (((r + 1).factorial : ℝ) * ((a : ℝ) + 1) ^ (n + 1 - (r + 1)))) = 0 := by
    apply Finset.sum_eq_zero
    intro r _
    simp [Real.log_one]
  rw [hzero, zero_add]
  simp [Real.log_one]

private lemma hasDerivAt_logAntideriv (a n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (logAntideriv a n) (x ^ a * (-Real.log x) ^ n / (n.factorial : ℝ)) x := by
  let T (r : ℕ) : ℝ :=
    x ^ a * (-Real.log x) ^ r / ((r.factorial : ℝ) * ((a : ℝ) + 1) ^ (n - r))
  have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
  have hterm : ∀ r ∈ Finset.range (n + 1),
      HasDerivAt
        (fun y : ℝ => y ^ (a + 1) * (-Real.log y) ^ r /
          ((r.factorial : ℝ) * ((a : ℝ) + 1) ^ (n + 1 - r)))
        (if r = 0 then T 0 else T r - T (r - 1)) x := by
    intro r hr
    have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    cases r with
    | zero =>
        rw [if_pos rfl]
        simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.sub_zero]
        have hd := (hasDerivAt_pow (a + 1) x).div_const (((a : ℝ) + 1) ^ (n + 1))
        refine hd.congr_deriv ?_
        dsimp only [T]
        simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.sub_zero,
          Nat.add_sub_cancel, Nat.cast_add, pow_succ]
        rw [mul_comm ((a : ℝ) + 1) (x ^ a), mul_div_mul_right _ _ ha1]
    | succ m =>
        simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
        have h1 : HasDerivAt (fun y : ℝ => y ^ (a + 1)) (((a + 1 : ℕ) : ℝ) * x ^ a) x := by
          simpa only [Nat.add_sub_cancel] using hasDerivAt_pow (a + 1) x
        have h2 : HasDerivAt (fun y : ℝ => (-Real.log y) ^ (m + 1))
            (((m + 1 : ℕ) : ℝ) * (-Real.log x) ^ m * (-x⁻¹)) x := by
          have hlog : HasDerivAt (fun y : ℝ => -Real.log y) (-x⁻¹) x :=
            (Real.hasDerivAt_log hx.ne').neg
          simpa using hlog.fun_pow (m + 1)
        have hd := (h1.mul h2).div_const
          ((((m + 1).factorial : ℝ) * ((a : ℝ) + 1) ^ (n + 1 - (m + 1))))
        refine hd.congr_deriv ?_
        dsimp only [T]
        have hfac : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
        have hsub1 : n + 1 - (m + 1) = n - m := by omega
        have hpow_split : ((a : ℝ) + 1) ^ (n - m) =
            ((a : ℝ) + 1) ^ (n - (m + 1)) * ((a : ℝ) + 1) := by
          rw [show n - m = (n - (m + 1)) + 1 by omega, pow_succ]
        have hxpow : x ^ (a + 1) = x ^ a * x := pow_succ x a
        have hmfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        have hpow_ne : ((a : ℝ) + 1) ^ (n - (m + 1)) ≠ 0 := by positivity
        rw [hsub1, hfac, hpow_split, hxpow]
        push_cast
        field_simp [ha1, hmfac, hm1, hpow_ne, hx.ne']
        ring
  have hsum := HasDerivAt.fun_sum (u := Finset.range (n + 1)) hterm
  refine hsum.congr_deriv ?_
  rw [Finset.sum_range_succ']
  simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
  rw [ite_true, Finset.sum_range_sub T n, sub_add_cancel]
  dsimp only [T]
  simp only [Nat.sub_self, pow_zero, mul_one]

private lemma tendsto_logAntideriv_exp (a n : ℕ) :
    Tendsto (fun m : ℕ => logAntideriv a n (Real.exp (-((m : ℝ) + 1)))) atTop (𝓝 0) := by
  have htop : Tendsto (fun m : ℕ => ((a : ℝ) + 1) * ((m : ℝ) + 1)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨Nat.ceil b, fun m hm => ?_⟩
    have hm' : b ≤ (m : ℝ) := (Nat.le_ceil b).trans (Nat.cast_le.mpr hm)
    nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) m]
  have hterm : ∀ r ∈ Finset.range (n + 1),
      Tendsto (fun m : ℕ =>
        (Real.exp (-((m : ℝ) + 1))) ^ (a + 1) * (-Real.log (Real.exp (-((m : ℝ) + 1)))) ^ r /
          ((r.factorial : ℝ) * ((a : ℝ) + 1) ^ (n + 1 - r))) atTop (𝓝 0) := by
    intro r _
    have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero r).comp htop
    have hc := (h0.div_const (((a : ℝ) + 1) ^ r * ((r.factorial : ℝ) * ((a : ℝ) + 1) ^ (n + 1 - r))))
    rw [zero_div] at hc
    refine hc.congr fun m => ?_
    dsimp only [Function.comp_apply]
    rw [Real.log_exp, neg_neg, ← Real.exp_nat_mul]
    have hexp : ((a + 1 : ℕ) : ℝ) * -((m : ℝ) + 1) = -(((a : ℝ) + 1) * ((m : ℝ) + 1)) := by
      push_cast
      ring
    rw [hexp, mul_pow]
    have ha1r : ((a : ℝ) + 1) ^ r ≠ 0 := by positivity
    have hfac : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hden : ((a : ℝ) + 1) ^ (n + 1 - r) ≠ 0 := by positivity
    field_simp [ha1r, hfac, hden]
  have hsum := tendsto_finset_sum (Finset.range (n + 1)) hterm
  simpa [logAntideriv] using hsum

private lemma lintegral_pow_mul_neg_log_pow (a n : ℕ) :
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ a * (-Real.log x) ^ n / (n.factorial : ℝ)) =
      ENNReal.ofReal (1 / ((a : ℝ) + 1) ^ (n + 1)) := by
  let g (x : ℝ) : ℝ := x ^ a * (-Real.log x) ^ n / (n.factorial : ℝ)
  let e (m : ℕ) : ℝ := Real.exp (-((m : ℝ) + 1))
  have he_pos (m : ℕ) : 0 < e m := Real.exp_pos _
  have he_lt_one (m : ℕ) : e m < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have he_anti : Antitone e := fun m₁ m₂ h =>
    Real.exp_le_exp.mpr (by have : (m₁ : ℝ) ≤ m₂ := Nat.cast_le.mpr h; linarith)
  have hsub_step {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : Ioc (e m₁) 1 ⊆ Ioc (e m₂) 1 :=
    fun x hx => ⟨lt_of_le_of_lt (he_anti h) hx.1, hx.2⟩
  have hsub_all (m : ℕ) : Ioc (e m) 1 ⊆ Ioc (0 : ℝ) 1 :=
    fun x hx => ⟨lt_trans (he_pos m) hx.1, hx.2⟩
  have hmem_exists {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) : ∃ m : ℕ, x ∈ Ioc (e m) 1 := by
    refine ⟨Nat.ceil (-Real.log x), ?_, hx.2⟩
    have hceil : -Real.log x ≤ (Nat.ceil (-Real.log x) : ℝ) := Nat.le_ceil _
    have hlt : -((Nat.ceil (-Real.log x) : ℝ) + 1) < Real.log x := by linarith
    calc
      e (Nat.ceil (-Real.log x)) = Real.exp (-((Nat.ceil (-Real.log x) : ℝ) + 1)) := rfl
      _ < Real.exp (Real.log x) := Real.exp_lt_exp.mpr hlt
      _ = x := Real.exp_log hx.1
  have hg_meas : Measurable (fun x : ℝ => ENNReal.ofReal (g x)) := by
    dsimp only [g]
    exact ENNReal.measurable_ofReal.comp
      ((((continuous_pow a).measurable).mul ((continuous_pow n).measurable.comp Real.measurable_log.neg)).div_const _)
  let h (m : ℕ) : ℝ → ENNReal := (Ioc (e m) 1).indicator (fun x => ENNReal.ofReal (g x))
  have hh_meas (m : ℕ) : Measurable (h m) := hg_meas.indicator measurableSet_Ioc
  have hh_mono : Monotone h := fun m₁ m₂ hm =>
    Set.indicator_le_indicator_of_subset (hsub_step hm) (fun _ => zero_le)
  have hh_iSup (x : ℝ) : (⨆ m : ℕ, h m x) =
      (Ioc (0 : ℝ) 1).indicator (fun y => ENNReal.ofReal (g y)) x := by
    by_cases hx : x ∈ Ioc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      apply le_antisymm
      · refine iSup_le fun m => ?_
        by_cases hxm : x ∈ Ioc (e m) 1
        · simp [h, hxm]
        · simp [h, hxm]
      · obtain ⟨m₀, hm₀⟩ := hmem_exists hx
        exact le_iSup_of_le m₀ (by simp [h, hm₀])
    · rw [Set.indicator_of_notMem hx]
      apply le_antisymm
      · refine iSup_le fun m => ?_
        have hxm : x ∉ Ioc (e m) 1 := fun hm => hx (hsub_all m hm)
        simp [h, hxm]
      · exact zero_le
  have hstep_val (m : ℕ) :
      ∫⁻ x in Ioc (e m) 1, ENNReal.ofReal (g x) =
        ENNReal.ofReal (logAntideriv a n 1 - logAntideriv a n (e m)) := by
    have hg_cont : ContinuousOn g (Icc (e m) 1) := by
      dsimp only [g]
      have hlog_c : ContinuousOn (fun y : ℝ => -Real.log y) (Icc (e m) 1) :=
        (Real.continuousOn_log.mono (fun y hy => (lt_of_lt_of_le (he_pos m) hy.1).ne')).neg
      exact ((continuousOn_id.pow a).mul (hlog_c.pow n)).div_const _
    have hg_int_Ioc : IntegrableOn g (Ioc (e m) 1) volume :=
      (hg_cont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hg_nn : ∀ᵐ x ∂volume.restrict (Ioc (e m) 1), 0 ≤ g x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx_pos : 0 < x := lt_trans (he_pos m) hx.1
      have hlog : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx_pos.le hx.2)
      dsimp only [g]
      positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int_Ioc hg_nn]
    congr 1
    rw [← intervalIntegral.integral_of_le (he_lt_one m).le]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_
      (hg_cont.intervalIntegrable_of_Icc (he_lt_one m).le)
    intro x hx
    rw [uIcc_of_le (he_lt_one m).le] at hx
    exact hasDerivAt_logAntideriv a n (lt_of_lt_of_le (he_pos m) hx.1)
  have hmct : (∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (g x)) =
      ⨆ m : ℕ, ∫⁻ x in Ioc (e m) 1, ENNReal.ofReal (g x) := by
    rw [← lintegral_indicator measurableSet_Ioc]
    simp_rw [← hh_iSup]
    rw [lintegral_iSup hh_meas hh_mono]
    congr 1
    ext m
    exact lintegral_indicator measurableSet_Ioc _
  have hmono_int : Monotone (fun m : ℕ => ∫⁻ x in Ioc (e m) 1, ENNReal.ofReal (g x)) :=
    fun m₁ m₂ hm => lintegral_mono_set (hsub_step hm)
  have ht1 : Tendsto (fun m : ℕ => ∫⁻ x in Ioc (e m) 1, ENNReal.ofReal (g x)) atTop
      (𝓝 (⨆ m : ℕ, ∫⁻ x in Ioc (e m) 1, ENNReal.ofReal (g x))) :=
    tendsto_atTop_iSup hmono_int
  have ht2 : Tendsto (fun m : ℕ => ∫⁻ x in Ioc (e m) 1, ENNReal.ofReal (g x)) atTop
      (𝓝 (ENNReal.ofReal (1 / ((a : ℝ) + 1) ^ (n + 1)))) := by
    simp_rw [hstep_val]
    have hsub_t : Tendsto (fun m : ℕ => logAntideriv a n 1 - logAntideriv a n (e m)) atTop
        (𝓝 (1 / ((a : ℝ) + 1) ^ (n + 1) - 0)) := by
      rw [← logAntideriv_one a n]
      exact tendsto_const_nhds.sub (tendsto_logAntideriv_exp a n)
    rw [sub_zero] at hsub_t
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub_t
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, hmct]
  exact tendsto_nhds_unique ht1 ht2

lemma moment_integral_eq_resolventS {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (i j : V) (k : ℕ) :
    ∫ x in Icc (0 : ℝ) 1, x ^ k * fProb R i j x = resolventS R j k {i} := by
  let M : ℕ := (Fintype.card V) ^ 2
  let a : ℕ := k + 1 + M
  have hf_cont : ContinuousOn (fun x : ℝ => x ^ k * fProb R i j x) (Icc (0 : ℝ) 1) :=
    (continuousOn_id.pow k).mul (continuousOn_fProb R i j)
  have hf_int : IntegrableOn (fun x : ℝ => x ^ k * fProb R i j x) (Icc (0 : ℝ) 1) volume :=
    hf_cont.integrableOn_compact isCompact_Icc
  have hf_nn : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), 0 ≤ x ^ k * fProb R i j x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact mul_nonneg (pow_nonneg hx.1 k) (fProb_nonneg R i j hx)
  have hI_nn : 0 ≤ ∫ x in Icc (0 : ℝ) 1, x ^ k * fProb R i j x :=
    setIntegral_nonneg measurableSet_Icc fun x hx =>
      mul_nonneg (pow_nonneg hx.1 k) (fProb_nonneg R i j hx)
  have hS_nn : 0 ≤ resolventS R j k {i} := resolventS_nonneg R j k {i}
  refine (ENNReal.ofReal_eq_ofReal_iff hI_nn hS_nn).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal hf_int hf_nn]
  rw [setLIntegral_congr Ioo_ae_eq_Icc.symm]
  let term (n : ℕ) (x : ℝ) : ℝ :=
    (successes R i j n : ℝ) * (x ^ a * (-Real.log x) ^ n / (n.factorial : ℝ))
  have hpointwise : ∀ x ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (x ^ k * fProb R i j x) = ∑' n : ℕ, ENNReal.ofReal (term n x) := by
    intro x hx
    have hx_pos : 0 < x := hx.1
    have hlog_nn : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx_pos.le hx.2.le)
    have hexp_eq : Real.exp (-((Fintype.card V : ℝ) ^ 2) * (-Real.log x)) = x ^ M := by
      have harg : -((Fintype.card V : ℝ) ^ 2) * (-Real.log x) = (M : ℝ) * Real.log x := by
        dsimp only [M]
        push_cast
        ring
      rw [harg, Real.exp_nat_mul, Real.exp_log hx_pos]
    have hval : x ^ k * fProb R i j x = ∑' n : ℕ, term n x := by
      unfold fProb prob
      rw [if_neg (not_le_of_gt hx_pos), hexp_eq, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
      congr 1
      ext n
      dsimp only [term, a]
      rw [pow_add, pow_add, pow_one]
      ring
    have hsum_x : Summable (fun n : ℕ => term n x) := by
      refine ((summable_prob_terms R i j hlog_nn).mul_left (x ^ a)).congr fun n => ?_
      dsimp only [term]
      ring
    rw [hval, ENNReal.ofReal_tsum_of_nonneg (fun n => by dsimp only [term]; positivity) hsum_x]
  rw [setLIntegral_congr_fun measurableSet_Ioo hpointwise]
  have hmeas_term (n : ℕ) : AEMeasurable (fun x : ℝ => ENNReal.ofReal (term n x))
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hm : Measurable (fun x : ℝ => ENNReal.ofReal (term n x)) := by
      dsimp only [term]
      exact ENNReal.measurable_ofReal.comp
        (measurable_const.mul
          ((((continuous_pow a).measurable).mul
            ((continuous_pow n).measurable.comp Real.measurable_log.neg)).div_const _))
    exact hm.aemeasurable
  rw [lintegral_tsum hmeas_term]
  have hterm_int (n : ℕ) :
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (term n x) =
        ENNReal.ofReal
          ((successesSet R {i} j n : ℝ) / ((k : ℝ) + 2 + (Fintype.card V : ℝ) ^ 2) ^ (n + 1)) := by
    have hsplit : (fun x : ℝ => ENNReal.ofReal (term n x)) =
        fun x : ℝ =>
          ENNReal.ofReal (successes R i j n : ℝ) *
            ENNReal.ofReal (x ^ a * (-Real.log x) ^ n / (n.factorial : ℝ)) := by
      ext x
      dsimp only [term]
      exact ENNReal.ofReal_mul (Nat.cast_nonneg _)
    rw [hsplit, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_pow_mul_neg_log_pow a n]
    rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _), successesSet_singleton]
    congr 1
    have ha_eq : (a : ℝ) + 1 = (k : ℝ) + 2 + (Fintype.card V : ℝ) ^ 2 := by
      dsimp only [a, M]
      push_cast
      ring
    rw [ha_eq]
    ring
  simp_rw [hterm_int]
  unfold resolventS
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (summable_resolventS R j k {i})]

end OMA.MO264127R3H1

theorem OMA.solution : OMA.R_mo_264127_R3.H1 := by
  classical
  intro A _ R i j rate table
  refine ⟨OMA.MO264127R3H1.ratTable R j, OMA.MO264127R3H1.fProb R i j, ?_, ?_, ?_, ?_⟩
  · intro k U
    have hspec := OMA.MO264127R3H1.ratTable_spec R j k U
    by_cases hj : j ∈ U
    · simp only [hj, ite_true] at hspec ⊢
      exact hspec
    · simp only [hj, ite_false] at hspec ⊢
      have hrate (v : A) : rate R U v = (OMA.MO264127R3H1.rateNat R U v : ℚ) := by
        dsimp only [rate]
        unfold OMA.MO264127R3H1.rateNat
        congr 2
      simp only [hrate]
      convert hspec
  · exact OMA.MO264127R3H1.continuousOn_fProb R i j
  · intro t _
    exact OMA.MO264127R3H1.fProb_exp R i j t
  · intro k
    rw [OMA.MO264127R3H1.ratTable_cast]
    exact OMA.MO264127R3H1.moment_integral_eq_resolventS R i j k
