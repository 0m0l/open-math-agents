import OMAStatements.S_mo_225412

namespace OMA.P_mo_225412

open Cardinal Set Filter Topology
open scoped Classical

/-!
# Proof of MathOverflow 225412: Every union of ℵ₁ lines in ℝ² is meagre if non(ℳ) > ℵ₁

Outline:
1. Transfer `∀ S : Set ℝ, #S = ℵ₁ → IsMeagre S` to Cantor space `ℕ → Bool` via binary expansion.
2. Prove the block-cover characterization of meagre sets in `ℕ → Bool`.
3. Prove Bartoszyński–Miller (`non(ℳ) = 𝔟(≠*)`): every family `F ⊆ ℕ → ℕ` of size `≤ ℵ₁` has an
   eventually different function `g : ℕ → ℕ`.
4. Prove the Infinite Parabola 2-Avoidance Lemma: inside any nonempty open square in `ℝ × ℝ`,
   there is a sequence of nonempty open balls such that no line intersects 3 of them.
5. Enumerate all rational open squares with infinite repetitions, encode each line by two functions
   in `ℕ → ℕ`, apply Bartoszyński–Miller to obtain `g`, and form dense open sets `U m` avoiding
   every line eventually.
-/

/-! ## Section 1: Transferring `non(ℳ) > ℵ₁` from `ℝ` to Cantor space `ℕ → Bool` -/

private lemma isNowhereDense_singleton_real (x : ℝ) : IsNowhereDense ({x} : Set ℝ) := by
  rw [IsClosed.isNowhereDense_iff isClosed_singleton]
  ext y
  simp only [mem_interior_iff_mem_nhds, mem_empty_iff_false, iff_false]
  intro hy
  rw [Metric.mem_nhds_iff] at hy
  rcases hy with ⟨r, hr, hsub⟩
  have hmem : y + r / 2 ∈ Metric.ball y r := by
    rw [Metric.mem_ball, Real.dist_eq]
    simp only [add_sub_cancel_left]
    rw [abs_of_pos (half_pos hr)]
    linarith
  have h1 : y + r / 2 = x := hsub hmem
  have h2 : y = x := hsub (Metric.mem_ball_self hr)
  linarith

private lemma isMeagre_of_countable_real {S : Set ℝ} (hS : S.Countable) : IsMeagre S := by
  have hEq : S = ⋃ x ∈ S, ({x} : Set ℝ) := by ext y; simp
  rw [hEq]
  exact isMeagre_biUnion hS (fun x _ => (isNowhereDense_singleton_real x).isMeagre)

private lemma meagre_real_le
    (hM : ∀ S : Set ℝ, #S = ℵ₁ → IsMeagre S)
    {S : Set ℝ} (hS : #S ≤ ℵ₁) : IsMeagre S := by
  rcases lt_or_eq_of_le hS with hlt | heq
  · exact isMeagre_of_countable_real
      (Cardinal.le_aleph0_iff_set_countable.mp (Cardinal.lt_aleph_one_iff.mp hlt))
  · exact hM S heq

/-- Basic cylinder set in Cantor space `ℕ → Bool`. -/
private def cyl (u : List Bool) : Set (ℕ → Bool) :=
  {x | ∀ (i : ℕ) (h : i < u.length), x i = u[i]}

private lemma isOpen_cyl (u : List Bool) : IsOpen (cyl u) := by
  have hEq : cyl u = ⋂ i : Fin u.length, (fun x : ℕ → Bool => x i.1) ⁻¹' {u[i.1]} := by
    ext x
    simp only [cyl, mem_iInter, mem_preimage, mem_singleton_iff, mem_ofPred_eq]
    exact ⟨fun h i => h i.1 i.2, fun h i hi => h ⟨i, hi⟩⟩
  rw [hEq]
  refine isOpen_iInter_of_finite (fun i => ?_)
  exact (isOpen_discrete _).preimage (continuous_apply i.1)

private lemma cyl_nonempty (u : List Bool) : (cyl u).Nonempty := by
  refine ⟨fun n => if h : n < u.length then u[n] else false, ?_⟩
  intro i hi
  simp [hi]

private lemma cyl_append_subset (u w : List Bool) : cyl (u ++ w) ⊆ cyl u := by
  intro x hx i hi
  have hi' : i < (u ++ w).length := by simp; omega
  have h := hx i hi'
  rwa [List.getElem_append_left hi] at h

private lemma exists_cyl_subset_of_isOpen {U : Set (ℕ → Bool)} (hU : IsOpen U) {x : ℕ → Bool}
    (hx : x ∈ U) : ∃ m : ℕ, cyl (List.ofFn (fun i : Fin m => x i.1)) ⊆ U := by
  have hnhds : U ∈ 𝓝 x := hU.mem_nhds hx
  rw [nhds_pi, Filter.mem_pi'] at hnhds
  rcases hnhds with ⟨I, t, ht, hsub⟩
  let m : ℕ := I.sup id + 1
  refine ⟨m, ?_⟩
  intro y hy
  apply hsub
  intro i hi
  have him : i < m := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have hyi : y i = x i := by
    have h := hy i (by rw [List.length_ofFn]; exact him)
    rw [List.getElem_ofFn] at h
    exact h
  rw [hyi]
  exact mem_of_mem_nhds (ht i)

private lemma exists_cyl_ext_subset_of_isOpen {U : Set (ℕ → Bool)} (hU : IsOpen U)
    (u : List Bool) {x : ℕ → Bool} (hx_cyl : x ∈ cyl u) (hxU : x ∈ U) :
    ∃ w : List Bool, cyl (u ++ w) ⊆ U := by
  rcases exists_cyl_subset_of_isOpen hU hxU with ⟨m, hm⟩
  let M : ℕ := max u.length m
  let w : List Bool := List.ofFn (fun i : Fin (M - u.length) => x (u.length + i.1))
  refine ⟨w, ?_⟩
  intro y hy
  apply hm
  intro i hi
  rw [List.length_ofFn] at hi
  have hiM : i < M := lt_of_lt_of_le hi (le_max_right _ _)
  have hlen : (u ++ w).length = M := by simp [w]; omega
  have hyi := hy i (by omega)
  rw [List.getElem_ofFn]
  by_cases hlt : i < u.length
  · have hx_eq := hx_cyl i hlt
    rw [List.getElem_append_left hlt] at hyi
    rw [hyi, ← hx_eq]
  · have hge : u.length ≤ i := Nat.le_of_not_lt hlt
    rw [List.getElem_append_right hge] at hyi
    simp only [w, List.getElem_ofFn] at hyi
    have hadd : u.length + (i - u.length) = i := by omega
    rw [hadd] at hyi
    exact hyi

private lemma isNowhereDense_singleton_cantor (x : ℕ → Bool) :
    IsNowhereDense ({x} : Set (ℕ → Bool)) := by
  rw [IsClosed.isNowhereDense_iff isClosed_singleton]
  ext y
  simp only [mem_interior_iff_mem_nhds, mem_empty_iff_false, iff_false]
  intro hy
  have hopen : IsOpen (interior ({x} : Set (ℕ → Bool))) := isOpen_interior
  have hy' : y ∈ interior ({x} : Set (ℕ → Bool)) := mem_interior_iff_mem_nhds.mpr hy
  rcases exists_cyl_subset_of_isOpen hopen hy' with ⟨m, hm⟩
  let z : ℕ → Bool := fun n => if n < m then y n else !(x n)
  have hz_cyl : z ∈ cyl (List.ofFn (fun i : Fin m => y i.1)) := by
    intro i hi
    rw [List.length_ofFn] at hi
    simp [z, hi]
  have hzx : z = x := Set.mem_singleton_iff.mp (interior_subset (hm hz_cyl))
  have hcontra := congrFun hzx m
  simp [z] at hcontra

private lemma isMeagre_of_countable_cantor {S : Set (ℕ → Bool)} (hS : S.Countable) : IsMeagre S := by
  have hEq : S = ⋃ x ∈ S, ({x} : Set (ℕ → Bool)) := by ext y; simp
  rw [hEq]
  exact isMeagre_biUnion hS (fun x _ => (isNowhereDense_singleton_cantor x).isMeagre)

/-- Non-eventually-constant binary sequences. -/
private def NonEvConst : Set (ℕ → Bool) :=
  {x | (∀ N : ℕ, ∃ n ≥ N, x n = true) ∧ (∀ N : ℕ, ∃ n ≥ N, x n = false)}

private lemma countable_evConst (N : ℕ) (b : Bool) :
    ({x : ℕ → Bool | ∀ n ≥ N, x n = b}).Countable := by
  have hinj : Function.Injective
      (fun (x : {x : ℕ → Bool | ∀ n ≥ N, x n = b}) (i : Fin N) => x.1 i.1) := by
    intro x y hxy
    apply Subtype.ext
    funext n
    by_cases hn : n < N
    · exact congrFun hxy ⟨n, hn⟩
    · rw [x.2 n (Nat.le_of_not_lt hn), y.2 n (Nat.le_of_not_lt hn)]
  have hcnt : Countable {x : ℕ → Bool | ∀ n ≥ N, x n = b} :=
    Function.Injective.countable hinj
  exact Set.countable_coe_iff.mp hcnt

private lemma countable_nonEvConst_compl : (NonEvConstᶜ : Set (ℕ → Bool)).Countable := by
  have hsub : NonEvConstᶜ ⊆
      (⋃ N : ℕ, {x : ℕ → Bool | ∀ n ≥ N, x n = false}) ∪
      (⋃ N : ℕ, {x : ℕ → Bool | ∀ n ≥ N, x n = true}) := by
    intro x hx
    simp only [mem_compl_iff, NonEvConst, mem_ofPred_eq, not_and_or] at hx
    rcases hx with h | h
    · left
      push Not at h
      rcases h with ⟨N, hN⟩
      exact mem_iUnion.mpr ⟨N, fun n hn => Bool.eq_false_iff.mpr (hN n hn)⟩
    · right
      push Not at h
      rcases h with ⟨N, hN⟩
      exact mem_iUnion.mpr ⟨N, fun n hn => by
        cases hxn : x n
        · exfalso; exact hN n hn hxn
        · rfl⟩
  refine Set.Countable.mono hsub (Set.Countable.union ?_ ?_)
  · exact Set.countable_iUnion (fun N => countable_evConst N false)
  · exact Set.countable_iUnion (fun N => countable_evConst N true)

/-- Binary expansion of `x : ℕ → Bool` in `[0, 1]`. -/
private noncomputable def binVal (x : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, if x n then ((1 : ℝ) / 2) ^ (n + 1) else 0

private noncomputable def prefSum (u : List Bool) : ℝ :=
  ∑ i : Fin u.length, if u[i.1] then ((1 : ℝ) / 2) ^ (i.1 + 1) else 0

private lemma summable_half_pow_shift (m : ℕ) :
    Summable (fun k : ℕ => ((1 : ℝ) / 2) ^ (m + k + 1)) := by
  have h1 : Summable (fun k : ℕ => ((1 : ℝ) / 2) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h2 := h1.mul_left (((1 : ℝ) / 2) ^ (m + 1))
  refine h2.congr (fun k => ?_)
  rw [← pow_add]
  congr 1
  omega

private lemma tsum_half_pow_shift (m : ℕ) :
    (∑' k : ℕ, ((1 : ℝ) / 2) ^ (m + k + 1)) = ((1 : ℝ) / 2) ^ m := by
  have hEq : (fun k : ℕ => ((1 : ℝ) / 2) ^ (m + k + 1)) =
      fun k : ℕ => ((1 : ℝ) / 2) ^ (m + 1) * ((1 : ℝ) / 2) ^ k := by
    funext k
    rw [← pow_add]
    congr 1
    omega
  rw [hEq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), pow_succ]
  ring

private lemma summable_binTerm (x : ℕ → Bool) :
    Summable (fun n : ℕ => if x n then ((1 : ℝ) / 2) ^ (n + 1) else 0) := by
  refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
    (fun n => by split_ifs <;> [exact le_rfl; positivity]) ?_
  simpa using summable_half_pow_shift 0

private lemma binVal_mem_Ioo {u : List Bool} {x : ℕ → Bool}
    (hx_cyl : x ∈ cyl u) (hxE : x ∈ NonEvConst) :
    binVal x ∈ Set.Ioo (prefSum u) (prefSum u + ((1 : ℝ) / 2) ^ u.length) := by
  let f : ℕ → ℝ := fun n => if x n then ((1 : ℝ) / 2) ^ (n + 1) else 0
  have hf_sum : Summable f := summable_binTerm x
  have hsplit : (∑ i ∈ Finset.range u.length, f i) + (∑' k : ℕ, f (k + u.length)) = ∑' n, f n :=
    hf_sum.sum_add_tsum_nat_add u.length
  have hpref : (∑ i ∈ Finset.range u.length, f i) = prefSum u := by
    rw [prefSum, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hlt : i < u.length := Finset.mem_range.mp hi
    simp only [dif_pos hlt, f]
    rw [hx_cyl i hlt]
  have hbin : binVal x = prefSum u + ∑' k : ℕ, f (k + u.length) := by
    rw [binVal, ← hsplit, hpref]
  have htail_sum : Summable (fun k : ℕ => f (k + u.length)) :=
    (summable_nat_add_iff u.length).mpr hf_sum
  have htail_pos : 0 < ∑' k : ℕ, f (k + u.length) := by
    rcases hxE.1 u.length with ⟨n, hn, htrue⟩
    have hterm_pos : 0 < f ((n - u.length) + u.length) := by
      have hadd : n - u.length + u.length = n := by omega
      rw [hadd]
      simp [f, htrue]
    exact lt_of_lt_of_le hterm_pos
      (htail_sum.le_tsum (n - u.length) (fun k _ => by simp only [f]; split_ifs <;> positivity))
  have htail_lt : (∑' k : ℕ, f (k + u.length)) < ((1 : ℝ) / 2) ^ u.length := by
    rw [← tsum_half_pow_shift u.length]
    have hdom_sum : Summable (fun k : ℕ => ((1 : ℝ) / 2) ^ (u.length + k + 1)) :=
      summable_half_pow_shift u.length
    rcases hxE.2 u.length with ⟨n, hn, hfalse⟩
    have hstrict : f ((n - u.length) + u.length) <
        ((1 : ℝ) / 2) ^ (u.length + (n - u.length) + 1) := by
      have hadd : n - u.length + u.length = n := by omega
      rw [hadd]
      simp [f, hfalse]
    have hle : ∀ k : ℕ, f (k + u.length) ≤ ((1 : ℝ) / 2) ^ (u.length + k + 1) := by
      intro k
      simp only [f]
      split_ifs
      · apply le_of_eq; congr 1; omega
      · positivity
    exact htail_sum.tsum_lt_tsum (i := n - u.length) hle hstrict hdom_sum
  constructor <;> linarith

private lemma prefSum_append (u w : List Bool) :
    prefSum (u ++ w) = prefSum u +
      ∑ j : Fin w.length, if w[j.1] then ((1 : ℝ) / 2) ^ (u.length + j.1 + 1) else 0 := by
  simp only [prefSum, Finset.sum_fin_eq_sum_range, List.length_append]
  rw [Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    have hlt : i < u.length := Finset.mem_range.mp hi
    have hlt' : i < u.length + w.length := by omega
    simp only [dif_pos hlt, dif_pos hlt', List.getElem_append_left hlt]
  · refine Finset.sum_congr rfl (fun j hj => ?_)
    have hlt : j < w.length := Finset.mem_range.mp hj
    have hlt' : u.length + j < u.length + w.length := by omega
    have hge : u.length ≤ u.length + j := Nat.le_add_right _ _
    simp only [dif_pos hlt, dif_pos hlt', List.getElem_append_right hge, Nat.add_sub_cancel_left]

private lemma exists_bits_prefSum (u : List Bool) (k : ℕ) :
    ∀ q : ℕ, q < 2 ^ k →
      ∃ w : List Bool, w.length = k ∧
        prefSum (u ++ w) = prefSum u + (q : ℝ) * ((1 : ℝ) / 2) ^ (u.length + k) := by
  induction k with
  | zero =>
    intro q hq
    have hq0 : q = 0 := by omega
    refine ⟨[], rfl, ?_⟩
    simp [hq0]
  | succ k ih =>
    intro q hq
    have hq_div : q / 2 < 2 ^ k := by
      rw [pow_succ] at hq
      omega
    rcases ih (q / 2) hq_div with ⟨w, hlen, hsum⟩
    let bit : Bool := decide (q % 2 = 1)
    refine ⟨w ++ [bit], by simp [hlen], ?_⟩
    rw [← List.append_assoc, prefSum_append (u ++ w) [bit], hsum]
    simp only [List.length_singleton, List.length_append, hlen, Fin.sum_univ_one,
      Fin.val_zero, add_zero, List.getElem_cons_zero]
    have hmod : q % 2 = 0 ∨ q % 2 = 1 := by omega
    have hq_eq : (q : ℝ) = 2 * ((q / 2 : ℕ) : ℝ) + ((q % 2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod q 2).symm
    have hpow : ((1 : ℝ) / 2) ^ (u.length + (k + 1)) =
        ((1 : ℝ) / 2) ^ (u.length + k) * (1 / 2) := by
      rw [← add_assoc, pow_succ]
    have hpow2 : ((1 : ℝ) / 2) ^ (u.length + k + 1) =
        ((1 : ℝ) / 2) ^ (u.length + k) * (1 / 2) := by
      rw [pow_succ]
    rcases hmod with h0 | h1
    · have hbit : bit = false := by simp [bit, h0]
      rw [hbit]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [hq_eq, h0, Nat.cast_zero, add_zero, hpow]
      ring
    · have hbit : bit = true := by simp [bit, h1]
      rw [hbit]
      simp only [↓reduceIte]
      rw [hq_eq, h1, Nat.cast_one, hpow, hpow2]
      ring

private lemma isNowhereDense_preimage_binVal {N : Set ℝ} (hN : IsNowhereDense N) :
    IsNowhereDense (binVal ⁻¹' N ∩ NonEvConst) := by
  rw [IsNowhereDense]
  ext x
  simp only [mem_interior_iff_mem_nhds, mem_empty_iff_false, iff_false]
  intro hx
  have hopen : IsOpen (interior (closure (binVal ⁻¹' N ∩ NonEvConst))) := isOpen_interior
  have hx' : x ∈ interior (closure (binVal ⁻¹' N ∩ NonEvConst)) :=
    mem_interior_iff_mem_nhds.mpr hx
  rcases exists_cyl_subset_of_isOpen hopen hx' with ⟨m, hm⟩
  let u : List Bool := List.ofFn (fun i : Fin m => x i.1)
  have hu_len : u.length = m := by simp [u]
  let a : ℝ := prefSum u
  let I : Set ℝ := Set.Ioo a (a + ((1 : ℝ) / 2) ^ m)
  have hI_open : IsOpen I := isOpen_Ioo
  have hI_ne : I.Nonempty := ⟨a + ((1 : ℝ) / 2) ^ (m + 1), by
    constructor
    · linarith [show (0 : ℝ) < ((1 : ℝ) / 2) ^ (m + 1) by positivity]
    · have : ((1 : ℝ) / 2) ^ (m + 1) < ((1 : ℝ) / 2) ^ m := by
        rw [pow_succ]; linarith [show (0 : ℝ) < ((1 : ℝ) / 2) ^ m by positivity]
      linarith⟩
  have hdense : Dense (closure N)ᶜ :=
    (isClosed_isNowhereDense_iff_compl.mp ⟨isClosed_closure, hN.closure⟩).2
  rcases hdense.inter_open_nonempty I hI_open hI_ne with ⟨y, hyI, hyN⟩
  have hy_open : IsOpen (I ∩ (closure N)ᶜ) := hI_open.inter isClosed_closure.isOpen_compl
  have hy_nhds : I ∩ (closure N)ᶜ ∈ 𝓝 y := hy_open.mem_nhds ⟨hyI, hyN⟩
  rw [Metric.mem_nhds_iff] at hy_nhds
  rcases hy_nhds with ⟨r, hr, hball⟩
  rcases exists_pow_lt_of_lt_one (half_pos hr) (show (1 : ℝ) / 2 < 1 by norm_num) with ⟨k, hk⟩
  have hstep : ((1 : ℝ) / 2) ^ (m + k) < r / 2 := by
    have hle : ((1 : ℝ) / 2) ^ (m + k) ≤ ((1 : ℝ) / 2) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left k m)
    exact lt_of_le_of_lt hle hk
  have hya_pos : 0 < y - a := sub_pos.mpr hyI.1
  have hya_lt : y - a < ((1 : ℝ) / 2) ^ m := by linarith [hyI.2]
  let z : ℝ := (y - a) * (2 : ℝ) ^ (m + k)
  have hz_nonneg : 0 ≤ z := by positivity
  have hz_lt : z < (2 : ℝ) ^ k := by
    have hmul : ((1 : ℝ) / 2) ^ m * (2 : ℝ) ^ (m + k) = (2 : ℝ) ^ k := by
      rw [pow_add, one_div, inv_pow, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    calc z = (y - a) * (2 : ℝ) ^ (m + k) := rfl
      _ < ((1 : ℝ) / 2) ^ m * (2 : ℝ) ^ (m + k) :=
        mul_lt_mul_of_pos_right hya_lt (by positivity)
      _ = (2 : ℝ) ^ k := hmul
  let q : ℕ := Nat.floor z
  have hq_lt : q < 2 ^ k := by
    have h1 : (q : ℝ) < (2 : ℝ) ^ k := lt_of_le_of_lt (Nat.floor_le hz_nonneg) hz_lt
    exact_mod_cast h1
  rcases exists_bits_prefSum u k q hq_lt with ⟨w, hw_len, hw_sum⟩
  have hdisj : Disjoint (cyl (u ++ w)) (binVal ⁻¹' N ∩ NonEvConst) := by
    rw [Set.disjoint_left]
    intro z0 hz0_cyl ⟨hz0_N, hz0_E⟩
    have hmem := binVal_mem_Ioo hz0_cyl hz0_E
    rw [List.length_append, hw_sum, hu_len, hw_len] at hmem
    have hq_le : (q : ℝ) ≤ z := Nat.floor_le hz_nonneg
    have hz_lt_q1 : z < (q : ℝ) + 1 := Nat.lt_floor_add_one z
    have hinv : (2 : ℝ) ^ (m + k) * ((1 : ℝ) / 2) ^ (m + k) = 1 := by
      rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
    have hya_ge : (q : ℝ) * ((1 : ℝ) / 2) ^ (m + k) ≤ y - a := by
      have := mul_le_mul_of_nonneg_right hq_le (show (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ (m + k) by positivity)
      dsimp [z] at this
      rw [mul_assoc, hinv, mul_one] at this
      exact this
    have hya_le : y - a < ((q : ℝ) + 1) * ((1 : ℝ) / 2) ^ (m + k) := by
      have := mul_lt_mul_of_pos_right hz_lt_q1 (show (0 : ℝ) < ((1 : ℝ) / 2) ^ (m + k) by positivity)
      dsimp [z] at this
      rw [mul_assoc, hinv, mul_one] at this
      exact this
    have hya_ge' : (q : ℝ) * ((1 : ℝ) / 2) ^ (m + k) ≤ y - prefSum u := hya_ge
    have hya_le' : y - prefSum u < (q : ℝ) * ((1 : ℝ) / 2) ^ (m + k) + ((1 : ℝ) / 2) ^ (m + k) := by
      linarith
    have hdist : dist (binVal z0) y < r := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hmem.1, hmem.2, hya_ge', hya_le', hstep]
    have hnot : binVal z0 ∉ closure N := (hball hdist).2
    exact hnot (subset_closure hz0_N)
  have hsub_cl : cyl (u ++ w) ⊆ closure (binVal ⁻¹' N ∩ NonEvConst) :=
    (cyl_append_subset u w).trans (hm.trans interior_subset)
  rcases cyl_nonempty (u ++ w) with ⟨z0, hz0⟩
  have hz0_cl : z0 ∈ closure (binVal ⁻¹' N ∩ NonEvConst) := hsub_cl hz0
  rcases mem_closure_iff.mp hz0_cl (cyl (u ++ w)) (isOpen_cyl (u ++ w)) hz0 with ⟨z1, hz1_cyl, hz1_mem⟩
  exact Set.disjoint_left.mp hdisj hz1_cyl hz1_mem

private lemma meagre_cantor
    (hM : ∀ S : Set ℝ, #S = ℵ₁ → IsMeagre S)
    {S : Set (ℕ → Bool)} (hS : #S ≤ ℵ₁) : IsMeagre S := by
  have himg_card : #(binVal '' S) ≤ ℵ₁ := le_trans Cardinal.mk_image_le hS
  have himg_meagre : IsMeagre (binVal '' S) := meagre_real_le hM himg_card
  rw [isMeagre_iff_countable_union_isNowhereDense] at himg_meagre
  rcases himg_meagre with ⟨T, hT_nwd, hT_cnt, hT_cov⟩
  have hS_sub : S ⊆ NonEvConstᶜ ∪ ⋃ N ∈ T, (binVal ⁻¹' N ∩ NonEvConst) := by
    intro x hx
    by_cases hxE : x ∈ NonEvConst
    · right
      have hbx : binVal x ∈ ⋃₀ T := hT_cov ⟨x, hx, rfl⟩
      rcases hbx with ⟨N, hNT, hbxN⟩
      exact mem_biUnion hNT ⟨hbxN, hxE⟩
    · left; exact hxE
  refine IsMeagre.mono hS_sub (IsMeagre.union ?_ ?_)
  · exact isMeagre_of_countable_cantor countable_nonEvConst_compl
  · exact isMeagre_biUnion hT_cnt (fun N hNT => (isNowhereDense_preimage_binVal (hT_nwd N hNT)).isMeagre)

/-! ## Section 2: Block-cover characterization of meagre sets in `ℕ → Bool` -/

/-- A nonempty finite bit-block `(len, bits)` of length `len + 1`. -/
private abbrev Block := (len : ℕ) × (Fin (len + 1) → Bool)

private def blockEnd (n : ℕ) (b : Block) : ℕ := n + b.1 + 1

private def matchesBlock (x : ℕ → Bool) (n : ℕ) (b : Block) : Prop :=
  ∀ j : Fin (b.1 + 1), x (n + j.1) = b.2 j

private lemma block_get_eq {b₁ b₂ : Block} (hb : b₁ = b₂) {i₁ i₂ : ℕ}
    (h₁ : i₁ < b₁.1 + 1) (h₂ : i₂ < b₂.1 + 1) (hi : i₁ = i₂) :
    b₁.2 ⟨i₁, h₁⟩ = b₂.2 ⟨i₂, h₂⟩ := by
  subst hb; subst hi; rfl

private lemma exists_word_avoiding_all
    {D : Set (ℕ → Bool)} (hD_open : IsOpen D) (hD_dense : Dense D)
    (n : ℕ) (L : List (List Bool)) (hL : ∀ t ∈ L, t.length = n) :
    ∃ w : List Bool, ∀ t ∈ L, cyl (t ++ w) ⊆ D := by
  induction L with
  | nil => exact ⟨[], by simp⟩
  | cons t ts ih =>
    have hts : ∀ s ∈ ts, s.length = n := fun s hs => hL s (List.mem_cons_of_mem t hs)
    rcases ih hts with ⟨w, hw⟩
    have hne : (cyl (t ++ w) ∩ D).Nonempty :=
      hD_dense.inter_open_nonempty (cyl (t ++ w)) (isOpen_cyl _) (cyl_nonempty _)
    rcases hne with ⟨x, hx_cyl, hxD⟩
    rcases exists_cyl_ext_subset_of_isOpen hD_open (t ++ w) hx_cyl hxD with ⟨u, hu⟩
    refine ⟨w ++ u, ?_⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hmem
    · rwa [← List.append_assoc]
    · have hsub : cyl (s ++ (w ++ u)) ⊆ cyl (s ++ w) := by
        rw [← List.append_assoc]
        exact cyl_append_subset (s ++ w) u
      exact hsub.trans (hw s hmem)

private lemma exists_block_cover_of_isMeagre
    {X : Set (ℕ → Bool)} (hX : IsMeagre X) :
    ∃ c : ℕ → Block, ∀ x ∈ X, ∃ N : ℕ, ∀ n ≥ N, ¬ matchesBlock x n (c n) := by
  rw [isMeagre_iff_countable_union_isNowhereDense] at hX
  rcases hX with ⟨S, hS_nwd, hS_cnt, hS_cov⟩
  have hex_seq : ∃ e : ℕ → Set (ℕ → Bool),
      (∀ i, IsOpen (e i) ∧ Dense (e i)) ∧ X ⊆ ⋃ i, (e i)ᶜ := by
    by_cases hSne : S.Nonempty
    · rcases hS_cnt.exists_eq_range hSne with ⟨f, rfl⟩
      refine ⟨fun i => (closure (f i))ᶜ, fun i => ?_, ?_⟩
      · exact isClosed_isNowhereDense_iff_compl.mp ⟨isClosed_closure, (hS_nwd (f i) ⟨i, rfl⟩).closure⟩
      · intro x hx
        rcases hS_cov hx with ⟨t, ⟨i, rfl⟩, hxt⟩
        exact mem_iUnion.mpr ⟨i, fun hnot => hnot (subset_closure hxt)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hSne
      subst hSne
      have hX_empty : X = ∅ := Set.subset_empty_iff.mp (by simpa using hS_cov)
      subst hX_empty
      exact ⟨fun _ => Set.univ, fun _ => ⟨isOpen_univ, dense_univ⟩, by simp⟩
  rcases hex_seq with ⟨e, he, hX_sub⟩
  let D : ℕ → Set (ℕ → Bool) := fun n => ⋂ i ∈ Finset.range (n + 1), e i
  have hD_open : ∀ n, IsOpen (D n) := fun n =>
    isOpen_biInter_finset (fun i _ => (he i).1)
  have hD_dense : ∀ n, Dense (D n) := by
    intro n
    induction n with
    | zero =>
      simpa [D] using (he 0).2
    | succ n ih =>
      have hEq : D (n + 1) = D n ∩ e (n + 1) := by
        simp only [D, Finset.range_add_one, Finset.set_biInter_insert, inter_comm]
      rw [hEq]
      exact ih.inter_of_isOpen_left (he (n + 1)).2 (hD_open n)
  have hD_anti : ∀ {m n : ℕ}, m ≤ n → D n ⊆ D m := by
    intro m n hmn x hx
    simp only [D, mem_iInter, Finset.mem_range] at hx ⊢
    intro i hi
    exact hx i (lt_of_lt_of_le hi (Nat.add_le_add_right hmn 1))
  have hchoice : ∀ n : ℕ, ∃ b : Block,
      ∀ t : Fin n → Bool, ∀ x : ℕ → Bool,
        (∀ i : Fin n, x i.1 = t i) → matchesBlock x n b → x ∈ D n := by
    intro n
    let allPrefs : List (List Bool) :=
      (Finset.univ : Finset (Fin n → Bool)).toList.map (fun t => List.ofFn t)
    have hall : ∀ s ∈ allPrefs, s.length = n := by
      intro s hs
      simp only [allPrefs, List.mem_map] at hs
      rcases hs with ⟨t, _, rfl⟩
      simp
    rcases exists_word_avoiding_all (hD_open n) (hD_dense n) n allPrefs hall with ⟨w, hw⟩
    let w' : List Bool := w ++ [false]
    let b : Block := ⟨w.length, fun j => w'[j.1]'(by simp [w', j.2])⟩
    refine ⟨b, ?_⟩
    intro t x hxt hmatch
    have ht_mem : List.ofFn t ∈ allPrefs := by
      simp only [allPrefs, List.mem_map]
      exact ⟨t, Finset.mem_toList.mpr (Finset.mem_univ t), rfl⟩
    apply hw (List.ofFn t) ht_mem
    intro i hi
    have hi_len : i < n + w.length := by simpa using hi
    by_cases hlt : i < n
    · have hlt' : i < (List.ofFn t).length := by simp [hlt]
      rw [List.getElem_append_left hlt']
      simp only [List.getElem_ofFn]
      exact hxt ⟨i, hlt⟩
    · have hge : n ≤ i := Nat.le_of_not_lt hlt
      have hge' : (List.ofFn t).length ≤ i := by simp [hge]
      rw [List.getElem_append_right hge']
      simp only [List.length_ofFn]
      have hdiff : i - n < w.length := by omega
      have hdiff' : i - n < b.1 + 1 := by simp [b]; omega
      have hm := hmatch ⟨i - n, hdiff'⟩
      have hadd : n + (i - n) = i := by omega
      rw [hadd] at hm
      rw [hm]
      simp [b, w', List.getElem_append_left hdiff]
  choose c hc using hchoice
  refine ⟨c, ?_⟩
  intro x hx
  rcases mem_iUnion.mp (hX_sub hx) with ⟨N, hN⟩
  refine ⟨N, fun n hn hmatch => ?_⟩
  have hxD : x ∈ D n := hc n (fun i => x i.1) x (fun _ => rfl) hmatch
  have hxDN : x ∈ D N := hD_anti hn hxD
  have hxeN : x ∈ e N := by
    simp only [D, mem_iInter, Finset.mem_range] at hxDN
    exact hxDN N (Nat.lt_succ_self N)
  exact hN hxeN

/-! ## Section 3: Bartoszyński–Miller (`non(ℳ) = 𝔟(≠*)`) -/

private lemma exists_equiv_nat_block : Nonempty (ℕ ≃ Block) := by
  have hinf : Infinite Block :=
    Infinite.of_injective (fun n : ℕ => (⟨n, fun _ => false⟩ : Block)) (by
      intro a b h
      exact congrArg Sigma.fst h)
  exact ⟨Equiv.ulift.symm.trans (Cardinal.eq.mp (Cardinal.mk_eq_aleph0 Block)).some.symm⟩

/-- Given strictly increasing `x : ℕ → ℕ` and `a : ℕ → Block`, construct a Cantor real
matching `a (x k)` at every `k` where `blockEnd (x k) (a (x k)) < x (k + 1)`. -/
private noncomputable def assembleCantor (x : ℕ → ℕ) (a : ℕ → Block) : ℕ → Bool :=
  fun m =>
    if h : ∃ k : ℕ, x k ≤ m ∧ m < blockEnd (x k) (a (x k)) ∧ blockEnd (x k) (a (x k)) < x (k + 1)
    then
      let k := Classical.choose h
      have hk := Classical.choose_spec h
      (a (x k)).2 ⟨m - x k, by
        have h1 : x k ≤ m := hk.1
        have h2 : m < x k + (a (x k)).1 + 1 := hk.2.1
        omega⟩
    else false

private lemma assembleCantor_matches {x : ℕ → ℕ} (hx : StrictMono x) (a : ℕ → Block)
    {k : ℕ} (hk : blockEnd (x k) (a (x k)) < x (k + 1)) :
    matchesBlock (assembleCantor x a) (x k) (a (x k)) := by
  intro j
  let m : ℕ := x k + j.1
  have hm_ge : x k ≤ m := Nat.le_add_right _ _
  have hm_lt : m < blockEnd (x k) (a (x k)) := by
    dsimp [m, blockEnd]
    omega
  have hex : ∃ k' : ℕ, x k' ≤ m ∧ m < blockEnd (x k') (a (x k')) ∧
      blockEnd (x k') (a (x k')) < x (k' + 1) :=
    ⟨k, hm_ge, hm_lt, hk⟩
  change assembleCantor x a m = (a (x k)).2 j
  simp only [assembleCantor, dif_pos hex]
  have huniq : Classical.choose hex = k := by
    set k' := Classical.choose hex
    have hk'1 : x k' ≤ m := (Classical.choose_spec hex).1
    have hk'2 : m < blockEnd (x k') (a (x k')) := (Classical.choose_spec hex).2.1
    have hk'3 : blockEnd (x k') (a (x k')) < x (k' + 1) := (Classical.choose_spec hex).2.2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hx_le : x (k' + 1) ≤ x k := hx.monotone hlt
      omega
    · have hx_le : x (k + 1) ≤ x k' := hx.monotone hgt
      omega
  refine block_get_eq (congrArg (fun r => a (x r)) huniq) _ j.2 ?_
  rw [huniq]
  simp [m]

/-- Build a strictly increasing function `x_b` from `b : ℕ → ℕ` for the `≤⁺` relation. -/
private def stepSeq (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let prev := stepSeq b k
    max (prev + 1) ((Finset.range (prev + 1)).sup b + 1)

private lemma stepSeq_strictMono (b : ℕ → ℕ) : StrictMono (stepSeq b) := by
  refine strictMono_nat_of_lt_succ (fun k => ?_)
  simp only [stepSeq]
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

private lemma lt_stepSeq_succ (b : ℕ → ℕ) {k n : ℕ} (hn : n ≤ stepSeq b k) :
    b n < stepSeq b (k + 1) := by
  simp only [stepSeq]
  have hle : b n ≤ (Finset.range (stepSeq b k + 1)).sup b :=
    Finset.le_sup (f := b) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  exact lt_of_le_of_lt hle (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))

/-- If `b` is NOT eventually bounded by `ỹ ∘ ỹ`, then `stepSeq b` has infinitely many `k`
with `y (stepSeq b k) < stepSeq b (k + 1)`. -/
private lemma stepSeq_unbounded_of_le_plus (b y : ℕ → ℕ) :
    let ytilde : ℕ → ℕ := fun m => (Finset.range (m + 1)).sup y + m + 1
    (∀ N : ℕ, ∃ n ≥ N, ytilde (ytilde n) < b n) →
    ∀ K : ℕ, ∃ k ≥ K, y (stepSeq b k) < stepSeq b (k + 1) := by
  intro ytilde hunb K
  by_contra hfin
  push Not at hfin
  have hyt_mono : Monotone ytilde := by
    intro m₁ m₂ hle
    dsimp [ytilde]
    have hsup : (Finset.range (m₁ + 1)).sup y ≤ (Finset.range (m₂ + 1)).sup y :=
      Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hle 1))
    omega
  have hy_le_yt : ∀ m, y m ≤ ytilde m := by
    intro m
    dsimp [ytilde]
    have hsup : y m ≤ (Finset.range (m + 1)).sup y :=
      Finset.le_sup (f := y) (Finset.mem_range.mpr (Nat.lt_succ_self m))
    omega
  rcases hunb (stepSeq b K) with ⟨n, hn_ge, hn_gt⟩
  have hex_k : ∃ k ≥ K, stepSeq b k ≤ n ∧ n < stepSeq b (k + 1) := by
    have hstrict := stepSeq_strictMono b
    have hex_gt : ∃ j, n < stepSeq b j :=
      ⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self n) (hstrict.id_le (n + 1))⟩
    let j := Nat.find hex_gt
    have hj_gt : n < stepSeq b j := Nat.find_spec hex_gt
    have hj_pos : 0 < j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      rw [hj0, stepSeq] at hj_gt
      omega
    refine ⟨j - 1, ?_, ?_, ?_⟩
    · by_contra hltK
      have hle : j ≤ K := by omega
      have := hstrict.monotone hle
      omega
    · have hlt_j : j - 1 < j := by omega
      have hnot := Nat.find_min hex_gt hlt_j
      omega
    · have hadd : j - 1 + 1 = j := by omega
      rw [hadd]
      exact hj_gt
  rcases hex_k with ⟨k, hkK, hxk_le, hn_lt⟩
  have hbn : b n < stepSeq b (k + 2) := lt_stepSeq_succ b (le_of_lt hn_lt)
  have h1 : stepSeq b (k + 1) ≤ ytilde n :=
    le_trans (hfin k hkK) (le_trans (hy_le_yt (stepSeq b k)) (hyt_mono hxk_le))
  have h2 : stepSeq b (k + 2) ≤ ytilde (ytilde n) :=
    le_trans (hfin (k + 1) (Nat.le_succ_of_le hkK))
      (le_trans (hy_le_yt (stepSeq b (k + 1))) (hyt_mono h1))
  omega

/-- Bartoszyński–Miller Part A: Every family `F ⊆ ℕ → ℕ` of size `≤ ℵ₁` has an infinite set `w`
and a function `g : ℕ → ℕ` such that every `f ∈ F` agrees with `g` only finitely often on `w`. -/
private lemma exists_ed_on_inf
    (hM : ∀ S : Set ℝ, #S = ℵ₁ → IsMeagre S)
    (F : Set (ℕ → ℕ)) (hF : #F ≤ ℵ₁) :
    ∃ (w : Set ℕ), w.Infinite ∧ ∃ g : ℕ → ℕ, ∀ f ∈ F, ∃ N : ℕ, ∀ n ∈ w, N ≤ n → f n ≠ g n := by
  by_cases hb : ∀ B : Set (ℕ → ℕ), #B ≤ ℵ₁ → ∃ h : ℕ → ℕ, ∀ b ∈ B, ∃ N : ℕ, ∀ n ≥ N, b n ≤ h n
  · rcases hb F hF with ⟨h, hh⟩
    refine ⟨Set.univ, Set.infinite_univ, fun n => h n + 1, ?_⟩
    intro f hf
    rcases hh f hf with ⟨N, hN⟩
    refine ⟨N, fun n _ hn => ?_⟩
    have := hN n hn
    dsimp only
    omega
  · push Not at hb
    rcases hb with ⟨B, hB_card, hB_unb⟩
    rcases exists_equiv_nat_block with ⟨e⟩
    let A : Set (ℕ → Block) := (fun f : ℕ → ℕ => fun n => e (f n)) '' F
    have hA_card : #A ≤ ℵ₁ := le_trans Cardinal.mk_image_le hF
    let S : Set (ℕ → Bool) :=
      (fun p : (ℕ → ℕ) × (ℕ → Block) => assembleCantor (stepSeq p.1) p.2) '' (B ×ˢ A)
    have hprod_card : #(B ×ˢ A : Set _) = #B * #A := by
      calc #(B ×ˢ A : Set _) = #(↥B × ↥A) := Cardinal.mk_congr (Equiv.Set.prod B A)
        _ = #B * #A := by simp [Cardinal.mk_prod]
    have hS_card : #S ≤ ℵ₁ := by
      calc #S ≤ #(B ×ˢ A : Set _) := Cardinal.mk_image_le
        _ = #B * #A := hprod_card
        _ ≤ ℵ₁ * ℵ₁ := mul_le_mul' hB_card hA_card
        _ = ℵ₁ := by
          rw [Cardinal.mul_eq_max (le_of_lt Cardinal.aleph0_lt_aleph_one)
            (le_of_lt Cardinal.aleph0_lt_aleph_one), max_self]
    have hS_meagre : IsMeagre S := meagre_cantor hM hS_card
    rcases exists_block_cover_of_isMeagre hS_meagre with ⟨c, hc⟩
    let gc : ℕ → ℕ := fun n => blockEnd n (c n)
    let ytilde : ℕ → ℕ := fun m => (Finset.range (m + 1)).sup gc + m + 1
    rcases hB_unb (fun n => ytilde (ytilde n)) with ⟨b, hbB, hb_inf⟩
    have hstep_inf : ∀ K : ℕ, ∃ k ≥ K, gc (stepSeq b k) < stepSeq b (k + 1) := by
      refine stepSeq_unbounded_of_le_plus b gc ?_
      intro N
      exact hb_inf N
    let w : Set ℕ := {n | ∃ k : ℕ, n = stepSeq b k ∧ gc (stepSeq b k) < stepSeq b (k + 1)}
    have hw_inf : w.Infinite := by
      rw [Set.infinite_iff_exists_gt]
      intro M
      rcases hstep_inf (M + 1) with ⟨k, hk, hlt⟩
      refine ⟨stepSeq b k, ⟨k, rfl, hlt⟩, ?_⟩
      have hid : k ≤ stepSeq b k := (stepSeq_strictMono b).id_le k
      omega
    refine ⟨w, hw_inf, fun n => e.symm (c n), ?_⟩
    intro f hf
    let a : ℕ → Block := fun n => e (f n)
    have haA : a ∈ A := ⟨f, hf, rfl⟩
    have hyS : assembleCantor (stepSeq b) a ∈ S := ⟨(b, a), ⟨hbB, haA⟩, rfl⟩
    rcases hc (assembleCantor (stepSeq b) a) hyS with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro n hnw hnN heq
    rcases hnw with ⟨k, rfl, hgc_lt⟩
    have ha_eq : a (stepSeq b k) = c (stepSeq b k) := by
      dsimp [a]
      rw [heq, Equiv.apply_symm_apply]
    have hga_lt : blockEnd (stepSeq b k) (a (stepSeq b k)) < stepSeq b (k + 1) := by
      rw [ha_eq]
      exact hgc_lt
    have hmatch : matchesBlock (assembleCantor (stepSeq b) a) (stepSeq b k) (a (stepSeq b k)) :=
      assembleCantor_matches (stepSeq_strictMono b) a hga_lt
    rw [ha_eq] at hmatch
    exact hN (stepSeq b k) hnN hmatch

/-- Finite partial functions of domain size `j + 1`, represented as nodup-key lists of length `j + 1`. -/
private abbrev PartFn (j : ℕ) :=
  { l : List (ℕ × ℕ) // l.length = j + 1 ∧ (l.map Prod.fst).Nodup }

private lemma exists_equiv_nat_partFn (j : ℕ) : Nonempty (ℕ ≃ PartFn j) := by
  have hinf : Infinite (PartFn j) := by
    let mk : ℕ → PartFn j := fun k =>
      ⟨(0, k) :: (List.range j).map (fun i => (i + 1, 0)), by
        constructor
        · simp
        · simp only [List.map_cons, List.map_map, Function.comp_def, List.nodup_cons]
          constructor
          · simp
          · exact List.Nodup.map (fun _ _ h => Nat.succ.inj h) List.nodup_range⟩
    refine Infinite.of_injective mk (fun a b h => ?_)
    have hval := congrArg Subtype.val h
    have hhead := congrArg (fun l => l.head?) hval
    simpa [mk] using hhead
  exact ⟨Equiv.ulift.symm.trans (Cardinal.eq.mp (Cardinal.mk_eq_aleph0 (PartFn j))).some.symm⟩

private lemma partFn_exists_fresh {j : ℕ} (p : PartFn j) (used : Finset ℕ) (hused : used.card ≤ j) :
    ∃ m : ℕ, m ∉ used ∧ ∃ v : ℕ, (m, v) ∈ p.1 := by
  let dom : Finset ℕ := (p.1.map Prod.fst).toFinset
  have hcard : dom.card = j + 1 := by
    rw [List.toFinset_card_of_nodup p.2.2, List.length_map, p.2.1]
  have hne : (dom \ used).Nonempty := by
    rw [← Finset.card_pos]
    have := Finset.card_sdiff_add_card_inter dom used
    have hinter : (dom ∩ used).card ≤ used.card := Finset.card_le_card Finset.inter_subset_right
    omega
  rcases hne with ⟨m, hm⟩
  rw [Finset.mem_sdiff] at hm
  have hm_dom : m ∈ p.1.map Prod.fst := List.mem_toFinset.mp hm.1
  rcases List.mem_map.mp hm_dom with ⟨⟨m', v⟩, hmem, rfl⟩
  exact ⟨m', hm.2, v, hmem⟩

/-- One extension step for `pickPrefix`, factored out so `pickPrefix` is purely structural. -/
private noncomputable def pickPrefixStep (x : ∀ j : ℕ, PartFn j) (n : ℕ)
    (prev : { l : List (ℕ × ℕ) // l.length = n ∧
      (∀ (i : ℕ) (hi : i < l.length), l[i] ∈ (x i).1) ∧ (l.map Prod.fst).Nodup }) :
    { l : List (ℕ × ℕ) // l.length = n + 1 ∧
      (∀ (i : ℕ) (hi : i < l.length), l[i] ∈ (x i).1) ∧ (l.map Prod.fst).Nodup } :=
  let used : Finset ℕ := (prev.1.map Prod.fst).toFinset
  have hused : used.card ≤ n := by
    calc used.card ≤ (prev.1.map Prod.fst).length := List.toFinset_card_le _
      _ = n := by rw [List.length_map, prev.2.1]
  let h := partFn_exists_fresh (x n) used hused
  let m : ℕ := Classical.choose h
  let hm_not : m ∉ used := (Classical.choose_spec h).1
  let v : ℕ := Classical.choose (Classical.choose_spec h).2
  let hmv : (m, v) ∈ (x n).1 := Classical.choose_spec (Classical.choose_spec h).2
  ⟨prev.1 ++ [(m, v)], by
    have hlen : prev.1.length = n := prev.2.1
    refine ⟨by simp [hlen], ?_, ?_⟩
    · intro i hi
      simp only [List.length_append, List.length_singleton, hlen] at hi
      by_cases hlt : i < n
      · have hlt' : i < prev.1.length := by omega
        rw [List.getElem_append_left hlt']
        exact prev.2.2.1 i hlt'
      · have heq : i = n := by omega
        subst heq
        have hge : prev.1.length ≤ i := by omega
        rw [List.getElem_append_right hge]
        simp [hlen, hmv]
    · rw [List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨prev.2.2.2, List.nodup_singleton m, ?_⟩
      intro a ha b hb hab
      simp only [List.mem_singleton] at hb
      subst hb
      subst hab
      exact hm_not (List.mem_toFinset.mpr ha)⟩

/-- Build a prefix list of length `n` picking pairwise distinct `(m_j, v_j) ∈ x j`. -/
private noncomputable def pickPrefix (x : ∀ j : ℕ, PartFn j) :
    (n : ℕ) → { l : List (ℕ × ℕ) // l.length = n ∧
      (∀ (i : ℕ) (hi : i < l.length), l[i] ∈ (x i).1) ∧ (l.map Prod.fst).Nodup }
  | 0 => ⟨[], rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim, List.nodup_nil⟩
  | n + 1 => pickPrefixStep x n (pickPrefix x n)

private lemma pickPrefix_get_eq (x : ∀ j : ℕ, PartFn j) :
    ∀ {n₁ n₂ i : ℕ} (h₁ : i < n₁) (h₂ : i < n₂),
      (pickPrefix x n₁).1[i]'(by rw [(pickPrefix x n₁).2.1]; exact h₁) =
      (pickPrefix x n₂).1[i]'(by rw [(pickPrefix x n₂).2.1]; exact h₂) := by
  have hstep : ∀ (n i : ℕ) (hi : i < n),
      (pickPrefix x (n + 1)).1[i]'(by rw [(pickPrefix x (n + 1)).2.1]; omega) =
      (pickPrefix x n).1[i]'(by rw [(pickPrefix x n).2.1]; exact hi) := by
    intro n i hi
    have hlt : i < (pickPrefix x n).1.length := by rw [(pickPrefix x n).2.1]; exact hi
    change ((pickPrefix x n).1 ++ [_])[i]'(by simp; omega) = (pickPrefix x n).1[i]'hlt
    rw [List.getElem_append_left hlt]
  have hle : ∀ {n₁ n₂ i : ℕ} (h₁ : i < n₁) (hle : n₁ ≤ n₂),
      (pickPrefix x n₂).1[i]'(by rw [(pickPrefix x n₂).2.1]; omega) =
      (pickPrefix x n₁).1[i]'(by rw [(pickPrefix x n₁).2.1]; exact h₁) := by
    intro n₁ n₂ i h₁ hle
    induction hle with
    | refl => rfl
    | @step m hm ih =>
      rw [hstep m i (lt_of_lt_of_le h₁ hm), ih]
  intro n₁ n₂ i h₁ h₂
  rcases le_total n₁ n₂ with h | h
  · exact (hle h₁ h).symm
  · exact hle h₂ h

private noncomputable def pickDistinct (x : ∀ j : ℕ, PartFn j) (j : ℕ) : ℕ × ℕ :=
  (pickPrefix x (j + 1)).1[j]'(by rw [(pickPrefix x (j + 1)).2.1]; omega)

private lemma pickDistinct_mem (x : ∀ j : ℕ, PartFn j) (j : ℕ) :
    pickDistinct x j ∈ (x j).1 :=
  (pickPrefix x (j + 1)).2.2.1 j (by rw [(pickPrefix x (j + 1)).2.1]; omega)

private lemma pickDistinct_fst_injective (x : ∀ j : ℕ, PartFn j) :
    Function.Injective (fun j => (pickDistinct x j).1) := by
  intro i j heq
  let N : ℕ := max i j + 1
  have hiN : i < N := by omega
  have hjN : j < N := by omega
  let l := (pickPrefix x N).1
  have hl_len : l.length = N := (pickPrefix x N).2.1
  have hnodup : (l.map Prod.fst).Nodup := (pickPrefix x N).2.2.2
  have hi_eq : pickDistinct x i = l[i]'(by omega) :=
    pickPrefix_get_eq x (Nat.lt_succ_self i) hiN
  have hj_eq : pickDistinct x j = l[j]'(by omega) :=
    pickPrefix_get_eq x (Nat.lt_succ_self j) hjN
  have hmap_eq : (l.map Prod.fst)[i]'(by rw [List.length_map]; omega) =
      (l.map Prod.fst)[j]'(by rw [List.length_map]; omega) := by
    simp only [List.getElem_map]
    rw [← hi_eq, ← hj_eq]
    exact heq
  exact (List.Nodup.getElem_inj_iff hnodup).mp hmap_eq

private noncomputable def compressFn (x : ∀ j : ℕ, PartFn j) : ℕ → ℕ :=
  fun m =>
    if h : ∃ j : ℕ, (pickDistinct x j).1 = m then (pickDistinct x (Classical.choose h)).2 else 0

private lemma compressFn_apply (x : ∀ j : ℕ, PartFn j) (j : ℕ) :
    compressFn x (pickDistinct x j).1 = (pickDistinct x j).2 := by
  have hex : ∃ j' : ℕ, (pickDistinct x j').1 = (pickDistinct x j).1 := ⟨j, rfl⟩
  simp only [compressFn, dif_pos hex]
  have huniq : Classical.choose hex = j :=
    pickDistinct_fst_injective x (Classical.choose_spec hex)
  rw [huniq]

/-- Bartoszyński–Miller Theorem (`non(ℳ) = 𝔟(≠*)`): every family `F ⊆ ℕ → ℕ` of cardinality `≤ ℵ₁`
has an eventually different function `g : ℕ → ℕ`. -/
private lemma exists_eventually_different
    (hM : ∀ S : Set ℝ, #S = ℵ₁ → IsMeagre S)
    (F : Set (ℕ → ℕ)) (hF : #F ≤ ℵ₁) :
    ∃ g : ℕ → ℕ, ∀ f ∈ F, ∃ N : ℕ, ∀ j ≥ N, g j ≠ f j := by
  have he_all : ∀ j : ℕ, Nonempty (ℕ ≃ PartFn j) := exists_equiv_nat_partFn
  let e : ∀ j : ℕ, ℕ ≃ PartFn j := fun j => Classical.choice (he_all j)
  let liftF : (ℕ → ℕ) → (∀ j : ℕ, PartFn j) := fun f j => e j (f j)
  let F' : Set (ℕ → ℕ) := (fun f => compressFn (liftF f)) '' F
  have hF'_card : #F' ≤ ℵ₁ := le_trans Cardinal.mk_image_le hF
  rcases exists_ed_on_inf hM F' hF'_card with ⟨w, hw_inf, y, hy⟩
  let enum : ℕ → ℕ := Nat.nth (· ∈ w)
  have henum_mem : ∀ i : ℕ, enum i ∈ w := fun i => Nat.nth_mem_of_infinite hw_inf i
  have henum_strict : StrictMono enum := Nat.nth_strictMono hw_inf
  let gPart : ∀ j : ℕ, PartFn j := fun j =>
    ⟨(List.range (j + 1)).map (fun i => (enum i, y (enum i))), by
      constructor
      · simp
      · simp only [List.map_map, Function.comp_def]
        exact List.Nodup.map henum_strict.injective List.nodup_range⟩
  refine ⟨fun j => (e j).symm (gPart j), ?_⟩
  intro f hf
  have hcf_mem : compressFn (liftF f) ∈ F' := ⟨f, hf, rfl⟩
  rcases hy (compressFn (liftF f)) hcf_mem with ⟨N, hN⟩
  have hbad_sub : {j : ℕ | (e j).symm (gPart j) = f j} ⊆
      (fun j => (pickDistinct (liftF f) j).1) ⁻¹' (Finset.range N : Set ℕ) := by
    intro j hj
    have hgp : liftF f j = gPart j := by
      dsimp [liftF]
      rw [← hj, Equiv.apply_symm_apply]
    have hmem : pickDistinct (liftF f) j ∈ (gPart j).1 := by
      rw [← hgp]
      exact pickDistinct_mem (liftF f) j
    simp only [gPart, List.mem_map, List.mem_range] at hmem
    rcases hmem with ⟨i, _, hi_eq⟩
    have hfst : (pickDistinct (liftF f) j).1 = enum i := by
      have := congrArg Prod.fst hi_eq; simpa using this.symm
    have hsnd : (pickDistinct (liftF f) j).2 = y (enum i) := by
      have := congrArg Prod.snd hi_eq; simpa using this.symm
    have hagree : compressFn (liftF f) (enum i) = y (enum i) := by
      calc compressFn (liftF f) (enum i)
          = compressFn (liftF f) (pickDistinct (liftF f) j).1 := by rw [hfst]
        _ = (pickDistinct (liftF f) j).2 := compressFn_apply (liftF f) j
        _ = y (enum i) := hsnd
    have hltN : enum i < N := by
      by_contra hge
      exact hN (enum i) (henum_mem i) (Nat.le_of_not_lt hge) hagree
    simp only [mem_preimage, Finset.mem_coe, Finset.mem_range, hfst]
    exact hltN
  have hfin : {j : ℕ | (e j).symm (gPart j) = f j}.Finite := by
    refine Set.Finite.subset ?_ hbad_sub
    exact (Finset.finite_toSet (Finset.range N)).preimage
      (pickDistinct_fst_injective (liftF f)).injOn
  rcases hfin.bddAbove with ⟨M, hM_ub⟩
  refine ⟨M + 1, fun j hj heq => ?_⟩
  have hle : j ≤ M := hM_ub heq
  omega

/-! ## Section 4: Infinite Parabola 2-Avoidance Lemma in `ℝ × ℝ` -/

private noncomputable def tSeq (c : ℕ) : ℝ := ((1 : ℝ) / 2) ^ (c + 1)

private lemma tSeq_pos (c : ℕ) : 0 < tSeq c := by
  dsimp [tSeq]; positivity

private lemma tSeq_le_half (c : ℕ) : tSeq c ≤ 1 / 2 := by
  dsimp [tSeq]
  calc ((1 : ℝ) / 2) ^ (c + 1) ≤ ((1 : ℝ) / 2) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ (Nat.zero_le c))
    _ = 1 / 2 := pow_one _

private lemma tSeq_ratio_half {a b : ℕ} (hab : a < b) : tSeq b ≤ tSeq a / 2 := by
  dsimp [tSeq]
  have hle : a + 2 ≤ b + 1 := by omega
  calc ((1 : ℝ) / 2) ^ (b + 1)
      ≤ ((1 : ℝ) / 2) ^ (a + 2) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
    _ = ((1 : ℝ) / 2) ^ (a + 1) / 2 := by rw [pow_succ]; ring

private lemma tSeq_ratio_quarter {a c : ℕ} (hac : a + 1 < c) : tSeq c ≤ tSeq a / 4 := by
  dsimp [tSeq]
  have hle : a + 3 ≤ c + 1 := by omega
  calc ((1 : ℝ) / 2) ^ (c + 1)
      ≤ ((1 : ℝ) / 2) ^ (a + 3) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
    _ = ((1 : ℝ) / 2) ^ (a + 1) / 4 := by rw [pow_succ, pow_succ]; ring

/-- Open sup-norm square ball around `p_c = (x₀ + r t_c, y₀ + r t_c²)` of radius `r t_c² / 100`. -/
private noncomputable def parabolaCenter (x₀ y₀ r : ℝ) (c : ℕ) : ℝ × ℝ :=
  (x₀ + r * tSeq c, y₀ + r * (tSeq c) ^ 2)

private noncomputable def parabolaRadius (r : ℝ) (c : ℕ) : ℝ :=
  r * (tSeq c) ^ 2 / 100

private noncomputable def parabolaBall (x₀ y₀ r : ℝ) (c : ℕ) : Set (ℝ × ℝ) :=
  Metric.ball (parabolaCenter x₀ y₀ r c) (parabolaRadius r c)

private lemma isOpen_parabolaBall (x₀ y₀ r : ℝ) (c : ℕ) :
    IsOpen (parabolaBall x₀ y₀ r c) :=
  Metric.isOpen_ball

private lemma parabolaBall_nonempty (x₀ y₀ : ℝ) {r : ℝ} (hr : 0 < r) (c : ℕ) :
    (parabolaBall x₀ y₀ r c).Nonempty := by
  refine ⟨parabolaCenter x₀ y₀ r c, Metric.mem_ball_self ?_⟩
  dsimp [parabolaRadius]
  have := tSeq_pos c
  positivity

/-- If `z₀ = (a + δ/4, b + δ/4)` and `r = δ/2` (`δ > 0`), then every parabola ball lies inside
the open square `(a, a + δ) × (b, b + δ)`. -/
private lemma parabolaBall_subset_square (a b : ℝ) {δ : ℝ} (hδ : 0 < δ) (c : ℕ) :
    parabolaBall (a + δ / 4) (b + δ / 4) (δ / 2) c ⊆ Set.Ioo a (a + δ) ×ˢ Set.Ioo b (b + δ) := by
  intro q hq
  rw [parabolaBall, Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hq
  rcases hq with ⟨hx, hy⟩
  rw [Real.dist_eq, abs_lt] at hx hy
  dsimp [parabolaCenter, parabolaRadius] at hx hy
  have ht_pos : 0 < tSeq c := tSeq_pos c
  have ht_le : tSeq c ≤ 1 / 2 := tSeq_le_half c
  have ht2_pos : 0 < (tSeq c) ^ 2 := by positivity
  have ht2_le : (tSeq c) ^ 2 ≤ 1 / 4 := by
    have : (tSeq c) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ ht_pos.le ht_le 2
    linarith
  have hrt_pos : 0 < δ / 2 * tSeq c := by positivity
  have hrt_le : δ / 2 * tSeq c ≤ δ / 4 := by
    have := mul_le_mul_of_nonneg_left ht_le (show (0 : ℝ) ≤ δ / 2 by positivity)
    linarith
  have hrt2_pos : 0 < δ / 2 * (tSeq c) ^ 2 := by positivity
  have hrt2_le : δ / 2 * (tSeq c) ^ 2 ≤ δ / 8 := by
    have := mul_le_mul_of_nonneg_left ht2_le (show (0 : ℝ) ≤ δ / 2 by positivity)
    linarith
  have hrad_le : δ / 2 * (tSeq c) ^ 2 / 100 ≤ δ / 800 := by linarith
  constructor <;> constructor <;> linarith

/-- Algebraic perturbation inequality for three points near `(r t_a, r t_a²)`, `(r t_b, r t_b²)`,
`(r t_c, r t_c²)`. -/
private lemma det_pos_of_deviations {r ta tb tc dxa dya dxb dyb dxc dyc : ℝ}
    (hr : 0 < r) (hta_pos : 0 < ta) (htb_pos : 0 < tb) (htc_pos : 0 < tc)
    (hta_half : ta ≤ 1 / 2) (htb_ta : tb ≤ ta / 2) (htc_tb : tc ≤ tb / 2) (_htc_ta : tc ≤ ta / 4)
    (hdxa : |dxa| ≤ r * ta ^ 2 / 100) (hdya : |dya| ≤ r * ta ^ 2 / 100)
    (hdxb : |dxb| ≤ r * tb ^ 2 / 100) (hdyb : |dyb| ≤ r * tb ^ 2 / 100)
    (hdxc : |dxc| ≤ r * tc ^ 2 / 100) (hdyc : |dyc| ≤ r * tc ^ 2 / 100) :
    0 < (r * (ta - tb) + (dxa - dxb)) * (r * (tc ^ 2 - tb ^ 2) + (dyc - dyb)) -
        (r * (ta ^ 2 - tb ^ 2) + (dya - dyb)) * (r * (tc - tb) + (dxc - dxb)) := by
  let M : ℝ := r ^ 2 * (ta - tb) * (ta - tc) * (tb - tc)
  have hdet_eq :
      (r * (ta - tb) + (dxa - dxb)) * (r * (tc ^ 2 - tb ^ 2) + (dyc - dyb)) -
      (r * (ta ^ 2 - tb ^ 2) + (dya - dyb)) * (r * (tc - tb) + (dxc - dxb)) =
      M
      + (dxa - dxb) * (r * (tc ^ 2 - tb ^ 2)) - (dya - dyb) * (r * (tc - tb))
      + (r * (ta - tb)) * (dyc - dyb) - (r * (ta ^ 2 - tb ^ 2)) * (dxc - dxb)
      + (dxa - dxb) * (dyc - dyb) - (dya - dyb) * (dxc - dxb) := by
    dsimp [M]; ring
  let K : ℝ := r ^ 2 * ta ^ 2 * tb
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hta_tb : ta / 2 ≤ ta - tb := by linarith
  have hta_tc : 3 * ta / 4 ≤ ta - tc := by linarith
  have htb_tc : tb / 2 ≤ tb - tc := by linarith
  have hM_lb : (3 : ℝ) / 16 * K ≤ M := by
    have h1 : (ta / 2) * (3 * ta / 4) ≤ (ta - tb) * (ta - tc) :=
      mul_le_mul hta_tb hta_tc (by positivity) (by linarith)
    have h2 : (ta / 2) * (3 * ta / 4) * (tb / 2) ≤ (ta - tb) * (ta - tc) * (tb - tc) :=
      mul_le_mul h1 htb_tc (by positivity) (mul_nonneg (by linarith) (by linarith))
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ r ^ 2 by positivity)
    have hL : r ^ 2 * (ta / 2 * (3 * ta / 4) * (tb / 2)) = (3 : ℝ) / 16 * K := by dsimp [K]; ring
    have hR : r ^ 2 * ((ta - tb) * (ta - tc) * (tb - tc)) = M := by dsimp [M]; ring
    linarith
  have htb_le_ta : tb ≤ ta := by linarith
  have htc_le_tb : tc ≤ tb := by linarith
  have htb2_le_ta2 : tb ^ 2 ≤ ta ^ 2 := pow_le_pow_left₀ htb_pos.le htb_le_ta 2
  have htc2_le_tb2 : tc ^ 2 ≤ tb ^ 2 := pow_le_pow_left₀ htc_pos.le htc_le_tb 2
  have htb2_le_tatb : tb ^ 2 ≤ ta * tb / 2 := by
    have := mul_le_mul_of_nonneg_right htb_ta htb_pos.le
    linarith
  have h1x : |dxa - dxb| ≤ r * ta ^ 2 / 50 := by
    have hr2 : r * tb ^ 2 ≤ r * ta ^ 2 := mul_le_mul_of_nonneg_left htb2_le_ta2 hr.le
    calc |dxa - dxb| ≤ |dxa| + |dxb| := abs_sub _ _
      _ ≤ r * ta ^ 2 / 100 + r * tb ^ 2 / 100 := add_le_add hdxa hdxb
      _ ≤ r * ta ^ 2 / 50 := by linarith
  have h1y : |dya - dyb| ≤ r * ta ^ 2 / 50 := by
    have hr2 : r * tb ^ 2 ≤ r * ta ^ 2 := mul_le_mul_of_nonneg_left htb2_le_ta2 hr.le
    calc |dya - dyb| ≤ |dya| + |dyb| := abs_sub _ _
      _ ≤ r * ta ^ 2 / 100 + r * tb ^ 2 / 100 := add_le_add hdya hdyb
      _ ≤ r * ta ^ 2 / 50 := by linarith
  have h2x : |dxc - dxb| ≤ r * ta * tb / 100 := by
    have hr1 : r * tc ^ 2 ≤ r * tb ^ 2 := mul_le_mul_of_nonneg_left htc2_le_tb2 hr.le
    have hr2 : r * tb ^ 2 ≤ r * (ta * tb / 2) := mul_le_mul_of_nonneg_left htb2_le_tatb hr.le
    calc |dxc - dxb| ≤ |dxc| + |dxb| := abs_sub _ _
      _ ≤ r * tc ^ 2 / 100 + r * tb ^ 2 / 100 := add_le_add hdxc hdxb
      _ ≤ r * ta * tb / 100 := by linarith
  have h2y : |dyc - dyb| ≤ r * ta * tb / 100 := by
    have hr1 : r * tc ^ 2 ≤ r * tb ^ 2 := mul_le_mul_of_nonneg_left htc2_le_tb2 hr.le
    have hr2 : r * tb ^ 2 ≤ r * (ta * tb / 2) := mul_le_mul_of_nonneg_left htb2_le_tatb hr.le
    calc |dyc - dyb| ≤ |dyc| + |dyb| := abs_sub _ _
      _ ≤ r * tc ^ 2 / 100 + r * tb ^ 2 / 100 := add_le_add hdyc hdyb
      _ ≤ r * ta * tb / 100 := by linarith
  have hc_sub_b : |r * (tc - tb)| ≤ r * tb := by
    rw [abs_mul, abs_of_pos hr, abs_of_neg (by linarith)]
    have : -(tc - tb) ≤ tb := by linarith
    exact mul_le_mul_of_nonneg_left this hr.le
  have htb_half : tb ≤ 1 / 2 := by linarith
  have htb2_le_half : tb ^ 2 ≤ tb / 2 := by
    have := mul_le_mul_of_nonneg_left htb_half htb_pos.le
    linarith
  have hta2_le_half : ta ^ 2 ≤ ta / 2 := by
    have := mul_le_mul_of_nonneg_left hta_half hta_pos.le
    linarith
  have hc2_sub_b2 : |r * (tc ^ 2 - tb ^ 2)| ≤ r * tb / 2 := by
    have hneg : tc ^ 2 - tb ^ 2 < 0 := by
      have : tc ^ 2 < tb ^ 2 := by
        have hlt : tc < tb := by linarith
        exact pow_lt_pow_left₀ hlt htc_pos.le (by norm_num)
      linarith
    rw [abs_mul, abs_of_pos hr, abs_of_neg hneg]
    have hle : -(tc ^ 2 - tb ^ 2) ≤ tb / 2 := by
      have : 0 ≤ tc ^ 2 := by positivity
      linarith
    have := mul_le_mul_of_nonneg_left hle hr.le
    linarith
  have ha_sub_b : |r * (ta - tb)| ≤ r * ta := by
    rw [abs_mul, abs_of_pos hr, abs_of_pos (by linarith)]
    have : ta - tb ≤ ta := by linarith
    exact mul_le_mul_of_nonneg_left this hr.le
  have ha2_sub_b2 : |r * (ta ^ 2 - tb ^ 2)| ≤ r * ta / 2 := by
    have hpos : 0 < ta ^ 2 - tb ^ 2 := by
      have : tb ^ 2 < ta ^ 2 := by
        have hlt : tb < ta := by linarith
        exact pow_lt_pow_left₀ hlt htb_pos.le (by norm_num)
      linarith
    rw [abs_mul, abs_of_pos hr, abs_of_pos hpos]
    have hle : ta ^ 2 - tb ^ 2 ≤ ta / 2 := by
      have : 0 ≤ tb ^ 2 := by positivity
      linarith
    have := mul_le_mul_of_nonneg_left hle hr.le
    linarith
  have he1 : |(dxa - dxb) * (r * (tc ^ 2 - tb ^ 2))| ≤ K / 100 := by
    rw [abs_mul]
    calc |dxa - dxb| * |r * (tc ^ 2 - tb ^ 2)|
        ≤ (r * ta ^ 2 / 50) * (r * tb / 2) := mul_le_mul h1x hc2_sub_b2 (abs_nonneg _) (by positivity)
      _ = K / 100 := by dsimp [K]; ring
  have he2 : |(dya - dyb) * (r * (tc - tb))| ≤ K / 50 := by
    rw [abs_mul]
    calc |dya - dyb| * |r * (tc - tb)|
        ≤ (r * ta ^ 2 / 50) * (r * tb) := mul_le_mul h1y hc_sub_b (abs_nonneg _) (by positivity)
      _ = K / 50 := by dsimp [K]; ring
  have he3 : |(r * (ta - tb)) * (dyc - dyb)| ≤ K / 100 := by
    rw [abs_mul]
    calc |r * (ta - tb)| * |dyc - dyb|
        ≤ (r * ta) * (r * ta * tb / 100) := mul_le_mul ha_sub_b h2y (abs_nonneg _) (by positivity)
      _ = K / 100 := by dsimp [K]; ring
  have he4 : |(r * (ta ^ 2 - tb ^ 2)) * (dxc - dxb)| ≤ K / 200 := by
    rw [abs_mul]
    calc |r * (ta ^ 2 - tb ^ 2)| * |dxc - dxb|
        ≤ (r * ta / 2) * (r * ta * tb / 100) :=
          mul_le_mul ha2_sub_b2 h2x (abs_nonneg _) (by positivity)
      _ = K / 200 := by dsimp [K]; ring
  have hKta : K * ta ≤ K := by
    have hta1 : ta ≤ 1 := by linarith
    simpa using mul_le_mul_of_nonneg_left hta1 hK_pos.le
  have he5 : |(dxa - dxb) * (dyc - dyb)| ≤ K / 5000 := by
    rw [abs_mul]
    calc |dxa - dxb| * |dyc - dyb|
        ≤ (r * ta ^ 2 / 50) * (r * ta * tb / 100) :=
          mul_le_mul h1x h2y (abs_nonneg _) (by positivity)
      _ = K * ta / 5000 := by dsimp [K]; ring
      _ ≤ K / 5000 := by linarith
  have he6 : |(dya - dyb) * (dxc - dxb)| ≤ K / 5000 := by
    rw [abs_mul]
    calc |dya - dyb| * |dxc - dxb|
        ≤ (r * ta ^ 2 / 50) * (r * ta * tb / 100) :=
          mul_le_mul h1y h2x (abs_nonneg _) (by positivity)
      _ = K * ta / 5000 := by dsimp [K]; ring
      _ ≤ K / 5000 := by linarith
  have h1_l := (abs_le.mp he1).1
  have h2_u := (abs_le.mp he2).2
  have h3_l := (abs_le.mp he3).1
  have h4_u := (abs_le.mp he4).2
  have h5_l := (abs_le.mp he5).1
  have h6_u := (abs_le.mp he6).2
  rw [hdet_eq]
  linarith

/-- Core determinant non-collinearity lemma: no three points chosen from distinct parabola balls
`a < b < c` can be collinear. -/
private lemma det_ne_zero_of_parabolaBalls (x₀ y₀ : ℝ) {r : ℝ} (hr : 0 < r)
    {a b c : ℕ} (hab : a < b) (hbc : b < c)
    {qa qb qc : ℝ × ℝ}
    (hqa : qa ∈ parabolaBall x₀ y₀ r a)
    (hqb : qb ∈ parabolaBall x₀ y₀ r b)
    (hqc : qc ∈ parabolaBall x₀ y₀ r c) :
    (qa.1 - qb.1) * (qc.2 - qb.2) - (qa.2 - qb.2) * (qc.1 - qb.1) ≠ 0 := by
  rw [parabolaBall, Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hqa hqb hqc
  simp only [Real.dist_eq, parabolaCenter, parabolaRadius] at hqa hqb hqc
  let dxa := qa.1 - (x₀ + r * tSeq a)
  let dya := qa.2 - (y₀ + r * tSeq a ^ 2)
  let dxb := qb.1 - (x₀ + r * tSeq b)
  let dyb := qb.2 - (y₀ + r * tSeq b ^ 2)
  let dxc := qc.1 - (x₀ + r * tSeq c)
  let dyc := qc.2 - (y₀ + r * tSeq c ^ 2)
  have hqa1 : qa.1 - qb.1 = r * (tSeq a - tSeq b) + (dxa - dxb) := by dsimp [dxa, dxb]; ring
  have hqa2 : qa.2 - qb.2 = r * (tSeq a ^ 2 - tSeq b ^ 2) + (dya - dyb) := by dsimp [dya, dyb]; ring
  have hqc1 : qc.1 - qb.1 = r * (tSeq c - tSeq b) + (dxc - dxb) := by dsimp [dxc, dxb]; ring
  have hqc2 : qc.2 - qb.2 = r * (tSeq c ^ 2 - tSeq b ^ 2) + (dyc - dyb) := by dsimp [dyc, dyb]; ring
  rw [hqa1, hqa2, hqc1, hqc2]
  exact ne_of_gt (det_pos_of_deviations hr (tSeq_pos a) (tSeq_pos b) (tSeq_pos c)
    (tSeq_le_half a) (tSeq_ratio_half hab) (tSeq_ratio_half hbc) (tSeq_ratio_quarter (by omega))
    (le_of_lt hqa.1) (le_of_lt hqa.2) (le_of_lt hqb.1) (le_of_lt hqb.2)
    (le_of_lt hqc.1) (le_of_lt hqc.2))

private lemma line_det_zero {p v qa qb qc : ℝ × ℝ}
    (ha : ∃ t : ℝ, qa = p + t • v)
    (hb : ∃ t : ℝ, qb = p + t • v)
    (hc : ∃ t : ℝ, qc = p + t • v) :
    (qa.1 - qb.1) * (qc.2 - qb.2) - (qa.2 - qb.2) * (qc.1 - qb.1) = 0 := by
  rcases ha with ⟨ta, rfl⟩
  rcases hb with ⟨tb, rfl⟩
  rcases hc with ⟨tc, rfl⟩
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Every line in `ℝ × ℝ` intersects at most two of the parabola balls `{parabolaBall x₀ y₀ r c}`. -/
private lemma line_hits_at_most_two (x₀ y₀ : ℝ) {r : ℝ} (hr : 0 < r)
    {l : Set (ℝ × ℝ)} (hl : ∃ p v : ℝ × ℝ, v ≠ 0 ∧ l = {x | ∃ t : ℝ, x = p + t • v}) :
    ∃ c₁ c₂ : ℕ, ∀ c : ℕ, c ≠ c₁ → c ≠ c₂ → Disjoint l (parabolaBall x₀ y₀ r c) := by
  rcases hl with ⟨p, v, _, rfl⟩
  let hits : Set ℕ := {c | ({x : ℝ × ℝ | ∃ t : ℝ, x = p + t • v} ∩ parabolaBall x₀ y₀ r c).Nonempty}
  have hno3 : ∀ a b c : ℕ, a ∈ hits → b ∈ hits → c ∈ hits → a < b → b < c → False := by
    intro a b c ha hb hc hab hbc
    rcases ha with ⟨qa, hqa_l, hqa_b⟩
    rcases hb with ⟨qb, hqb_l, hqb_b⟩
    rcases hc with ⟨qc, hqc_l, hqc_b⟩
    exact det_ne_zero_of_parabolaBalls x₀ y₀ hr hab hbc hqa_b hqb_b hqc_b
      (line_det_zero hqa_l hqb_l hqc_l)
  by_cases h1 : hits.Nonempty
  · rcases h1 with ⟨c₁, hc₁⟩
    by_cases h2 : (hits \ {c₁}).Nonempty
    · rcases h2 with ⟨c₂, hc₂, hc₂_ne⟩
      refine ⟨c₁, c₂, fun c hne1 hne2 => ?_⟩
      rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
      intro q hq
      have hc : c ∈ hits := ⟨q, hq⟩
      have hne12 : c₁ ≠ c₂ := fun h => hc₂_ne h.symm
      rcases lt_or_gt_of_ne hne12 with h12 | h21
      · rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
        · exact hno3 c c₁ c₂ hc hc₁ hc₂ hlt1 h12
        · rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
          · exact hno3 c₁ c c₂ hc₁ hc hc₂ hgt1 hlt2
          · exact hno3 c₁ c₂ c hc₁ hc₂ hc h12 hgt2
      · rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
        · exact hno3 c c₂ c₁ hc hc₂ hc₁ hlt2 h21
        · rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
          · exact hno3 c₂ c c₁ hc₂ hc hc₁ hgt2 hlt1
          · exact hno3 c₂ c₁ c hc₂ hc₁ hc h21 hgt1
    · rw [Set.not_nonempty_iff_eq_empty] at h2
      refine ⟨c₁, c₁, fun c hne1 _ => ?_⟩
      rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
      intro q hq
      have hmem : c ∈ hits \ {c₁} := ⟨⟨q, hq⟩, hne1⟩
      rw [h2] at hmem
      exact hmem
  · rw [Set.not_nonempty_iff_eq_empty] at h1
    refine ⟨0, 0, fun c _ _ => ?_⟩
    rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
    intro q hq
    have hmem : c ∈ hits := ⟨q, hq⟩
    rw [h1] at hmem
    exact hmem

/-! ## Section 5: Main Theorem Assembly -/

/-- Countable type of rational open square parameters `(a, b, δ)` with `δ > 0`. -/
private abbrev RatSquare := ℚ × ℚ × { d : ℚ // 0 < d }

private lemma exists_surj_nat_ratSquare : ∃ q : ℕ → RatSquare, Function.Surjective q := by
  have hne : Nonempty RatSquare := ⟨(0, 0, ⟨1, by norm_num⟩)⟩
  exact exists_surjective_nat RatSquare

private lemma main_proof :
    (∀ S : Set ℝ, #S = ℵ₁ → IsMeagre S) →
      ∀ L : Set (Set (ℝ × ℝ)), #L = ℵ₁ →
        (∀ l ∈ L, ∃ p v : ℝ × ℝ, v ≠ 0 ∧ l = {x | ∃ t : ℝ, x = p + t • v}) →
        IsMeagre (⋃₀ L) := by
  intro hM L hL hlines
  rcases exists_surj_nat_ratSquare with ⟨qRaw, hqRaw⟩
  let q : ℕ → RatSquare := fun n => qRaw (Nat.unpair n).1
  let B : ℕ → ℕ → Set (ℝ × ℝ) := fun n c =>
    let sq := q n
    parabolaBall ((sq.1 : ℝ) + (sq.2.2.1 : ℝ) / 4)
                 ((sq.2.1 : ℝ) + (sq.2.2.1 : ℝ) / 4)
                 ((sq.2.2.1 : ℝ) / 2) c
  have hB_open : ∀ n c, IsOpen (B n c) := fun n c => isOpen_parabolaBall _ _ _ c
  have hB_ne : ∀ n c, (B n c).Nonempty := fun n c =>
    parabolaBall_nonempty _ _ (half_pos (Rat.cast_pos.mpr (q n).2.2.2)) c
  have hB_sub : ∀ n c, B n c ⊆
      Set.Ioo ((q n).1 : ℝ) (((q n).1 : ℝ) + ((q n).2.2.1 : ℝ)) ×ˢ
      Set.Ioo ((q n).2.1 : ℝ) (((q n).2.1 : ℝ) + ((q n).2.2.1 : ℝ)) := fun n c =>
    parabolaBall_subset_square _ _ (Rat.cast_pos.mpr (q n).2.2.2) c
  have hpair : ∀ l : L, ∀ n : ℕ,
      ∃ p : ℕ × ℕ, ∀ c : ℕ, c ≠ p.1 → c ≠ p.2 → Disjoint l.1 (B n c) := by
    intro ⟨l, hl⟩ n
    rcases line_hits_at_most_two _ _ (half_pos (Rat.cast_pos.mpr (q n).2.2.2)) (hlines l hl) with
      ⟨c₁, c₂, hc⟩
    exact ⟨(c₁, c₂), hc⟩
  choose fp hfp using hpair
  let f₁ : L → (ℕ → ℕ) := fun l n => (fp l n).1
  let f₂ : L → (ℕ → ℕ) := fun l n => (fp l n).2
  let F : Set (ℕ → ℕ) := Set.range f₁ ∪ Set.range f₂
  have hF_card : #F ≤ ℵ₁ := by
    calc #F ≤ #(Set.range f₁) + #(Set.range f₂) := Cardinal.mk_union_le _ _
      _ ≤ #L + #L := add_le_add Cardinal.mk_range_le Cardinal.mk_range_le
      _ = ℵ₁ + ℵ₁ := by rw [hL]
      _ = ℵ₁ := by
        rw [Cardinal.add_eq_max (le_of_lt Cardinal.aleph0_lt_aleph_one), max_self]
  rcases exists_eventually_different hM F hF_card with ⟨g, hg⟩
  let U : ℕ → Set (ℝ × ℝ) := fun m => ⋃ n ≥ m, B n (g n)
  have hU_open : ∀ m, IsOpen (U m) := fun m =>
    isOpen_iUnion (fun n => isOpen_iUnion (fun _ => hB_open n (g n)))
  have hU_dense : ∀ m, Dense (U m) := by
    intro m
    rw [Metric.dense_iff]
    intro ⟨x, y⟩ r hr
    rcases exists_rat_btwn (show x - r / 2 < x - r / 4 by linarith) with ⟨a, ha1, ha2⟩
    rcases exists_rat_btwn (show y - r / 2 < y - r / 4 by linarith) with ⟨b, hb1, hb2⟩
    rcases exists_rat_btwn (show r / 2 < 3 * r / 4 by linarith) with ⟨d, hd1, hd2⟩
    have hd_pos : (0 : ℚ) < d := by
      have : (0 : ℝ) < (d : ℝ) := by linarith
      exact_mod_cast this
    rcases hqRaw (a, b, ⟨d, hd_pos⟩) with ⟨k, hk⟩
    let n : ℕ := Nat.pair k m
    have hn_ge : m ≤ n := Nat.right_le_pair k m
    have hqn : q n = (a, b, ⟨d, hd_pos⟩) := by
      dsimp [q, n]
      rw [Nat.unpair_pair, hk]
    rcases hB_ne n (g n) with ⟨z, hzB⟩
    refine ⟨z, ?_, ?_⟩
    · have hz_sq := hB_sub n (g n) hzB
      rw [hqn] at hz_sq
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      constructor
      · rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hz_sq.1.1, hz_sq.1.2, ha1, ha2, hd1, hd2]
      · rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hz_sq.2.1, hz_sq.2.2, hb1, hb2, hd1, hd2]
    · exact mem_biUnion hn_ge hzB
  have hL_sub : ⋃₀ L ⊆ ⋃ m : ℕ, (U m)ᶜ := by
    intro z hz
    rcases hz with ⟨l, hl, hzl⟩
    rcases hg (f₁ ⟨l, hl⟩) (Or.inl ⟨⟨l, hl⟩, rfl⟩) with ⟨N₁, hN₁⟩
    rcases hg (f₂ ⟨l, hl⟩) (Or.inr ⟨⟨l, hl⟩, rfl⟩) with ⟨N₂, hN₂⟩
    refine mem_iUnion.mpr ⟨max N₁ N₂, ?_⟩
    intro hzU
    simp only [U, mem_iUnion] at hzU
    rcases hzU with ⟨n, hn, hzB⟩
    have hne1 : g n ≠ (fp ⟨l, hl⟩ n).1 := hN₁ n (le_trans (le_max_left _ _) hn)
    have hne2 : g n ≠ (fp ⟨l, hl⟩ n).2 := hN₂ n (le_trans (le_max_right _ _) hn)
    exact Set.disjoint_left.mp (hfp ⟨l, hl⟩ n (g n) hne1 hne2) hzl hzB
  refine IsMeagre.mono hL_sub (isMeagre_iUnion (fun m => ?_))
  have hcompl : IsClosed (U m)ᶜ ∧ IsNowhereDense (U m)ᶜ := by
    rw [isClosed_isNowhereDense_iff_compl, compl_compl]
    exact ⟨hU_open m, hU_dense m⟩
  exact hcompl.2.isMeagre

end OMA.P_mo_225412

theorem OMA.solution : type_of% @OMA.S_mo_225412.main :=
  OMA.P_mo_225412.main_proof
