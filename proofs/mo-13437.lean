/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @jwr404 (upstream commit c702f7ece73f1f03c3ecc9132767896d73037cbe).
Proof from @bufoproover (PR #195644, commit 52e72ec05ebc19dcfa2a3d3dd6e7c67cf33567f3).
Source: https://github.com/bufoproover/open-math-agents/blob/52e72ec05ebc19dcfa2a3d3dd6e7c67cf33567f3/proofs/mo-13437.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_13437

open Filter Cardinal
open scoped Topology BigOperators

namespace OMA.Counter13437

abbrev Stream := ℕ → ℚ
abbrev Vertex := Stream → ℚ

def pre (q : ℚ) (a : Stream) : Stream := fun n => Nat.casesOn n q a

def slot (q : ℚ) (n : ℕ) : Stream := pre q (fun _ => n)

def tag (x : Vertex) : Stream := fun n => x (slot 0 n)

def targets (x : Vertex) (j : ℕ) : Stream := fun n => x (slot 1 (Nat.pair j n))

def coords (x : Vertex) (j : ℕ) : Stream := fun n => x (slot 2 (Nat.pair j n))

def recordAt (x y : Vertex) : Stream := fun n => x (coords y n)

noncomputable def mat (x y : Vertex) : ℚ := by
  classical
  exact if tag x ∈ Set.range (targets y) ∧ tag y ∉ Set.range (targets x) then
    y (pre 3 (recordAt x y))
  else if tag y ∈ Set.range (targets x) ∧ tag x ∉ Set.range (targets y) then
    x (pre 3 (recordAt y x))
  else 0

lemma mat_symm (x y : Vertex) : mat x y = mat y x := by
  classical
  unfold mat
  split_ifs <;> tauto

lemma extend (s : ℕ → Vertex) (r : Vertex → ℚ) : ∃ y, ∀ n, mat (s n) y = r (s n) := by
  classical
  let t : Stream := fun k => (targets (s k.unpair.1) k.unpair.2) k + 1
  have ht (n j : ℕ) : t ≠ targets (s n) j := by
    intro he
    have he' := congrFun he (Nat.pair n j)
    simp [t] at he'
  have separate (j k : ℕ) (h : s j ≠ s k) : ∃ a : Stream, s j a ≠ s k a := by
    by_contra! hh
    exact h (funext hh)
  let c : ℕ → Stream := fun i => if h : s i.unpair.1 ≠ s i.unpair.2 then (separate _ _ h).choose else 0
  let sig : Vertex → Stream := fun x n => x (c n)
  have hs (j k : ℕ) (h : sig (s j) = sig (s k)) : s j = s k := by
    by_contra he
    have hh := congrFun h (Nat.pair j k)
    exact (separate j k he).choose_spec (by simpa [sig, c, he] using hh)
  let tab : Stream → ℚ := fun a => if h : ∃ n, sig (s n) = a then r (s h.choose) else 0
  have htab (n : ℕ) : tab (sig (s n)) = r (s n) := by
    have h : ∃ j, sig (s j) = sig (s n) := ⟨n, rfl⟩
    simp only [tab, dif_pos h]
    rw [hs _ _ h.choose_spec]
  let y : Vertex := fun a =>
    let k := (a 1).num.toNat
    if a 0 = 0 then t k else
    if a 0 = 1 then tag (s k.unpair.1) k.unpair.2 else
    if a 0 = 2 then c k.unpair.1 k.unpair.2 else
    tab (fun i => a (i+1))
  have htag : tag y = t := by
    funext n
    simp [tag, y, slot, pre]
  have htar (j : ℕ) : targets y j = tag (s j) := by
    funext n
    simp [targets, y, slot, pre]
  have hcoord (j : ℕ) : coords y j = c j := by
    funext n
    simp [coords, y, slot, pre]
  refine ⟨y, fun n => ?_⟩
  have ha : tag (s n) ∈ Set.range (targets y) := ⟨n, htar n⟩
  have hb : tag y ∉ Set.range (targets (s n)) := by
    rintro ⟨j, hj⟩
    rw [htag] at hj
    exact ht n j hj.symm
  have he : recordAt (s n) y = sig (s n) := by
    funext j
    simp [recordAt, hcoord, sig]
  rw [mat, if_pos ⟨ha, hb⟩, he]
  simpa [y, pre] using htab n

lemma big : Cardinal.mk ℝ < Cardinal.mk (Vertex →₀ ℝ) := by
  classical
  have h₁ : Cardinal.mk ℝ ≤ Cardinal.mk Stream := by
    let f : ℝ → Stream := fun x => (Real.exists_seq_rat_strictMono_tendsto x).choose
    apply Cardinal.mk_le_of_injective (f := f)
    intro x y h
    have hx := (Real.exists_seq_rat_strictMono_tendsto x).choose_spec.2.2
    have hy := (Real.exists_seq_rat_strictMono_tendsto y).choose_spec.2.2
    change Tendsto (fun n => (f x n : ℝ)) atTop (𝓝 x) at hx
    change Tendsto (fun n => (f y n : ℝ)) atTop (𝓝 y) at hy
    rw [h] at hx
    exact tendsto_nhds_unique hx hy
  have h₂ : Cardinal.mk Stream < Cardinal.mk Vertex := by
    have he : Cardinal.mk Vertex = Cardinal.mk ℚ ^ Cardinal.mk Stream := by
      simpa only [Cardinal.lift_id] using (Cardinal.mk_arrow Stream ℚ)
    rw [he]
    exact (Cardinal.cantor (Cardinal.mk Stream)).trans_le
      (Cardinal.power_le_power_right (Cardinal.two_le_iff.mpr ⟨(0 : ℚ), 1, zero_ne_one⟩))
  exact (h₁.trans_lt h₂).trans_le (Cardinal.mk_le_of_injective
    (f := fun i : Vertex => Finsupp.single i (1 : ℝ))
    (Finsupp.single_left_injective one_ne_zero))

variable {I : Type*}

noncomputable def eval (x : I →₀ ℝ) (r : I → ℚ) : ℝ := x.sum fun i a => a * r i

lemma eval_update [DecidableEq I] (x : I →₀ ℝ) (i : I) (hi : i ∈ x.support) (r : I → ℚ) (q : ℚ) :
    eval x (fun j => if j = i then q else r j) =
    x i * q + ∑ j ∈ x.support.erase i, x j * r j := by
  unfold eval Finsupp.sum
  rw [← Finset.add_sum_erase _ _ hi]
  dsimp only
  rw [if_pos rfl]
  congr 1
  exact Finset.sum_congr rfl (fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)])

lemma unbounded (x : ℕ → I →₀ ℝ)
    (h : ∀ T : Finset I, ∃ n, ¬ (x n).support ⊆ T) :
    ∃ r : I → ℚ, ∀ N : ℕ, ∃ n, (N : ℝ) < eval (x n) r := by
  classical
  have step (N : ℕ) (T : Finset I) (r : I → ℚ) :
      ∃ (z : Finset I × (I → ℚ)), T ⊆ z.1 ∧ (∀ i ∈ T, z.2 i = r i) ∧
      ∃ n, (x n).support ⊆ z.1 ∧ (N : ℝ) < eval (x n) z.2 := by
    obtain ⟨n, hn⟩ := h T
    obtain ⟨i, hi, hi'⟩ : ∃ i ∈ (x n).support, i ∉ T := by
      by_contra! hh
      exact hn (fun j hj => hh j hj)
    let z := ∑ j ∈ (x n).support.erase i, x n j * (r j : ℝ)
    have hx : x n i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have hq : ∃ q : ℚ, (N : ℝ) < x n i * (q : ℝ) + z := by
      have aux (q : ℚ) (hq : (N : ℝ) - z < (q : ℝ) * x n i) :
          (N : ℝ) < x n i * (q : ℝ) + z := by
        rw [mul_comm, ← sub_lt_iff_lt_add]
        exact hq
      rcases lt_or_gt_of_ne hx with hn | hp
      · obtain ⟨q, _, hq⟩ := exists_rat_btwn (sub_lt_self (((N : ℝ) - z) / x n i) zero_lt_one)
        exact ⟨q, aux q ((lt_div_iff_of_neg hn).1 hq)⟩
      · obtain ⟨q, hq, _⟩ := exists_rat_btwn (lt_add_of_pos_right (((N : ℝ) - z) / x n i) zero_lt_one)
        exact ⟨q, aux q ((div_lt_iff₀ hp).1 hq)⟩
    obtain ⟨q, hq⟩ := hq
    refine ⟨⟨T ∪ (x n).support, fun j => if j = i then q else r j⟩, Finset.subset_union_left,
      ?_, n, Finset.subset_union_right, ?_⟩
    · intro j hj
      exact if_neg (fun he : j = i => hi' (he ▸ hj))
    · rwa [eval_update (x n) i hi r q]
  let a : ℕ → Finset I × (I → ℚ) := Nat.rec (∅, 0) (fun n z => (step n z.1 z.2).choose)
  have ha (n : ℕ) := (step n (a n).1 (a n).2).choose_spec
  have hm : Monotone (fun n => (a n).1) := monotone_nat_of_le_succ fun n => (ha n).1
  have he (j k : ℕ) (hjk : j ≤ k) (i : I) (hi : i ∈ (a j).1) : (a k).2 i = (a j).2 i := by
    induction k, hjk using Nat.le_induction with
    | base => rfl
    | succ k hjk ih => exact ((ha k).2.1 i (hm hjk hi)).trans ih
  let r : I → ℚ := fun i => if h : ∃ n, i ∈ (a n).1 then (a h.choose).2 i else 0
  have hr (i : I) (k : ℕ) (hi : i ∈ (a k).1) : r i = (a k).2 i := by
    have hh : ∃ n, i ∈ (a n).1 := ⟨k, hi⟩
    simp only [r, dif_pos hh]
    rcases le_total hh.choose k with h₁ | h₂
    · exact (he _ _ h₁ i hh.choose_spec).symm
    · exact he _ _ h₂ i hi
  refine ⟨r, fun N => ?_⟩
  obtain ⟨n, hn, hb⟩ := (ha N).2.2
  refine ⟨n, ?_⟩
  convert hb using 1
  exact Finset.sum_congr rfl (fun i hi => by dsimp only; rw [hr i (N + 1) (hn hi)])

noncomputable def form (m : I → I → ℚ) : LinearMap.BilinForm ℝ (I →₀ ℝ) :=
  Finsupp.lsum ℝ fun i => LinearMap.smulRight LinearMap.id
    (Finsupp.lsum ℝ fun j => (m i j : ℝ) • LinearMap.id)

lemma form_apply (m : I → I → ℚ) (x y : I →₀ ℝ) :
    form m x y = ∑ i ∈ x.support, x i * (∑ j ∈ y.support, y j * (m i j : ℝ)) := by
  simp [form, Finsupp.lsum_apply, Finsupp.sum, Finset.sum_apply, smul_eq_mul, mul_comm]

lemma form_single (m : I → I → ℚ) (x : I →₀ ℝ) (j : I) :
    form m x (Finsupp.single j 1) = eval x (fun i => m i j) := by
  classical
  simp [form_apply, eval, Finsupp.sum]

lemma form_symm (m : I → I → ℚ) (hm : ∀ i j, m i j = m j i) : (form m).IsSymm := by
  refine ⟨?_⟩
  intro x y
  simp only [form_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  rw [hm i j]
  ring

lemma expand (m : I → I → ℚ) (x y : I →₀ ℝ) (T : Finset I) (hx : x.support ⊆ T) :
    form m x y = ∑ i ∈ T, x i * (∑ j ∈ y.support, y j * (m i j : ℝ)) := by
  rw [form_apply]
  apply Finset.sum_subset hx
  intro i hi hn
  simp [Finsupp.notMem_support_iff.mp hn]

lemma expand_diag (m : I → I → ℚ) (x : I →₀ ℝ) (T : Finset I) (hx : x.support ⊆ T) :
    form m x x = ∑ i ∈ T, x i * (∑ j ∈ T, x j * (m i j : ℝ)) := by
  rw [expand m x x T hx]
  refine Finset.sum_congr rfl fun i _ => congrArg (x i * ·) ?_
  apply Finset.sum_subset hx
  intro j _ hj
  simp [Finsupp.notMem_support_iff.mp hj]

abbrev Extends (m : I → I → ℚ) := ∀ (s : ℕ → I) (r : I → ℚ), ∃ j, ∀ n, m (s n) j = r (s n)

lemma extendSet [Nonempty I] (m : I → I → ℚ) (he : Extends m)
    (S : Set I) (hS : S.Countable) (r : I → ℚ) : ∃ j, ∀ i ∈ S, m i j = r i := by
  obtain ⟨s, hs⟩ := Set.countable_iff_exists_subset_range.mp hS
  obtain ⟨j, hj⟩ := he s r
  refine ⟨j, fun i hi => ?_⟩
  obtain ⟨n, rfl⟩ := hs hi
  exact hj n

lemma coordTest (m : I → I → ℚ) (he : Extends m) (T : Finset I) (i : I) :
    ∃ j, ∀ x : I →₀ ℝ, x.support ⊆ T → form m x (Finsupp.single j 1) = x i := by
  classical
  let : Nonempty I := ⟨i⟩
  obtain ⟨j, hj⟩ := extendSet m he T T.finite_toSet.countable (fun k => if k = i then 1 else 0)
  refine ⟨j, fun x hx => ?_⟩
  rw [form_single]
  unfold eval Finsupp.sum
  trans ∑ k ∈ x.support, if k = i then x k else 0
  · apply Finset.sum_congr rfl
    intro k hk
    dsimp only
    rw [hj k (hx hk)]
    split_ifs <;> simp
  · rw [Finset.sum_ite_eq']
    split_ifs with hi
    · rfl
    · exact (Finsupp.notMem_support_iff.mp hi).symm

lemma nd (m : I → I → ℚ) (he : Extends m) (hms : (form m).IsSymm) : (form m).Nondegenerate := by
  have left : (form m).SeparatingLeft := by
    intro x hx
    ext i
    obtain ⟨j, hj⟩ := coordTest m he x.support i
    simpa only [Finsupp.zero_apply, hj x (Finset.Subset.refl _)] using hx (Finsupp.single j 1)
  exact ⟨left, fun x hx => left x (fun y => (hms.eq x y).trans (hx y))⟩

lemma supportTest [Nonempty I] (m : I → I → ℚ) (he : Extends m) (x : ℕ → I →₀ ℝ)
    (hh : ∀ y, CauchySeq (fun n => form m (x n) y)) : ∃ T : Finset I, ∀ n, (x n).support ⊆ T := by
  classical
  by_contra! hu
  obtain ⟨r, hr⟩ := unbounded x hu
  let S : Set I := ⋃ n, (↑(x n).support : Set I)
  have hs : S.Countable := Set.countable_iUnion fun n => (x n).support.finite_toSet.countable
  obtain ⟨j, hj⟩ := extendSet m he S hs r
  have heq (n : ℕ) : form m (x n) (Finsupp.single j 1) = eval (x n) r := by
    rw [form_single]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only
    rw [hj i (Set.mem_iUnion_of_mem n hi)]
  obtain ⟨C, hC⟩ := (hh (Finsupp.single j 1)).isBounded_range.bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt C
  obtain ⟨n, hn⟩ := hr N
  have hc := hC (Set.mem_range_self n)
  change form m (x n) (Finsupp.single j 1) ≤ C at hc
  rw [heq] at hc
  exact (not_lt_of_ge hc) (hN.trans hn)

lemma wsc [Nonempty I] (m : I → I → ℚ) (he : Extends m) (x : ℕ → I →₀ ℝ)
    (hh : ∀ y, CauchySeq (fun n => form m (x n) y)) :
    ∃ z, ∀ y, Tendsto (fun n => form m (x n - z) y) atTop (𝓝 0) := by
  classical
  obtain ⟨T, hT⟩ := supportTest m he x hh
  have hc (i : I) : ∃ l : ℝ, Tendsto (fun n => x n i) atTop (𝓝 l) := by
    obtain ⟨j, hj⟩ := coordTest m he T i
    apply cauchySeq_tendsto_of_complete
    simpa only [hj _ (hT _)] using hh (Finsupp.single j 1)
  choose l hl using hc
  let z := Finsupp.onFinset T (fun i => if i ∈ T then l i else 0) (by intro i; split_ifs <;> simp_all)
  have hz : z.support ⊆ T := Finsupp.support_onFinset_subset
  have hzl (i : I) (hi : i ∈ T) : z i = l i := by simp [z, hi]
  refine ⟨z, fun y => ?_⟩
  have hs (n : ℕ) : (x n - z).support ⊆ T := (Finsupp.support_sub).trans (Finset.union_subset (hT n) hz)
  simp only [expand m _ y T (hs _), Finsupp.sub_apply]
  have hlim := tendsto_finsetSum T (fun i _ => ((hl i).sub_const (z i)).mul_const
    (∑ j ∈ y.support, y j * (m i j : ℝ)))
  have hzero : (∑ i ∈ T, (l i - z i) * (∑ j ∈ y.support, y j * (m i j : ℝ))) = 0 :=
    Finset.sum_eq_zero (fun i hi => by rw [hzl i hi, sub_self, zero_mul])
  rwa [hzero] at hlim

lemma dpg [Nonempty I] (m : I → I → ℚ) (he : Extends m) (x : ℕ → I →₀ ℝ)
    (hh : ∀ y, Tendsto (fun n => form m (x n) y) atTop (𝓝 0)) :
    Tendsto (fun n => form m (x n) (x n)) atTop (𝓝 0) := by
  obtain ⟨T, hT⟩ := supportTest m he x (fun y => (hh y).cauchySeq)
  have hc (i : I) : Tendsto (fun n => x n i) atTop (𝓝 0) := by
    obtain ⟨j, hj⟩ := coordTest m he T i
    simpa only [hj _ (hT _)] using hh (Finsupp.single j 1)
  simp only [expand_diag m _ T (hT _)]
  have hlim := tendsto_finsetSum T (fun i _ => (hc i).mul
    (tendsto_finsetSum T (fun j _ => (hc j).mul_const (m i j : ℝ))))
  simpa using hlim

lemma memLP (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ (1/2 : ℝ)^n) : Memℓp a 2 := by
  apply memℓp_gen
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
  have hr (x : ℝ) : x ^ (2 : ℝ) = x ^ (2 : ℕ) := by exact_mod_cast Real.rpow_natCast x 2
  simp only [hr]
  have H := summable_geometric_of_abs_lt_one (r := (1/2 : ℝ)^2) (by norm_num)
  have he (n : ℕ) : ((1/2 : ℝ)^n)^2 = ((1/2 : ℝ)^2)^n := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  apply Summable.of_nonneg_of_le (fun n => sq_nonneg _) _ H
  intro n
  rw [← he]
  exact pow_le_pow_left₀ (abs_nonneg _) (ha n) _

lemma chooseSeq (K : Subfield ℝ) [Countable K] : ∃ (a : ℕ → ℝ),
    LinearIndependent K a ∧ ∀ n, |a n| ≤ (1/2 : ℝ)^n := by
  let L : Set ℝ := { x | IsAlgebraic K x }
  have hc : Countable L := Algebraic.countable K ℝ
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t ∉ L := by
    by_contra! hh
    have hinj : Function.Injective (fun x : ℝ => (⟨x, hh x⟩ : L)) := fun _ _ e => congrArg Subtype.val e
    exact not_countable hinj.countable
  have htr : Transcendental K t := ht
  obtain ⟨M, hM⟩ := exists_nat_gt |t|
  let c : ℕ → K := fun n => -((M : K) + ((2 : ℕ) : K)^n)
  have hcast (n : ℕ) : algebraMap K ℝ (c n) = -((M : ℝ) + (2 : ℝ)^n) := by
    dsimp only [c]
    rw [map_neg, map_add, map_pow, map_natCast, map_natCast]
    rfl
  have hi : Function.Injective c := by
    intro i j e
    have ee := congrArg (algebraMap K ℝ) e
    rw [hcast, hcast] at ee
    exact (pow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective (by linarith)
  refine ⟨fun n => (t - algebraMap K ℝ (c n))⁻¹, htr.linearIndependent_sub_inv.comp c hi, ?_⟩
  intro n
  dsimp only
  rw [hcast]
  have h₁ : (0 : ℝ) < (2 : ℝ)^n := by positivity
  have h₂ : (2 : ℝ)^n ≤ t - -((M : ℝ) + (2 : ℝ)^n) := by linarith [neg_abs_le t]
  rw [abs_of_nonneg (inv_nonneg.mpr (h₁.le.trans h₂)), div_pow, one_pow, one_div]
  exact inv_anti₀ h₁ h₂

lemma ratIn (K : Subfield ℝ) (q : ℚ) : (q : ℝ) ∈ K := by
  rw [Rat.cast_def]
  apply K.div_mem (K.intCast_mem _)
  simpa only [Int.cast_natCast] using K.intCast_mem (q.den : ℤ)

lemma noHilbert (m : I → I → ℚ) (f : lp (fun _ : ℕ => ℝ) 2 →ₗ[ℝ] I →₀ ℝ)
    (hf : ∀ a b, form m (f a) (f b) = inner ℝ a b) : False := by
  classical
  let e (n : ℕ) : lp (fun _ : ℕ => ℝ) 2 := lp.single 2 n (1 : ℝ)
  let S : Set ℝ := ⋃ n, (f (e n) : I → ℝ) '' (↑(f (e n)).support : Set I)
  have hS : S.Countable := Set.countable_iUnion fun n => ((f (e n)).support.finite_toSet.countable.image _)
  let K := Subfield.closure S
  have : Countable K := Cardinal.mk_le_aleph0_iff.mp ((Subfield.cardinalMk_closure_le_max S).trans
    (max_le (Cardinal.mk_le_aleph0_iff.mpr (Set.countable_coe_iff.mpr hS)) le_rfl))
  obtain ⟨a, ha, hab⟩ := chooseSeq K
  let A : lp (fun _ : ℕ => ℝ) 2 := ⟨a, memLP a hab⟩
  let x := f A
  let T : Finset ℝ := x.support.image (fun i => x i)
  let P := Submodule.span K (T : Set ℝ)
  have : FiniteDimensional K P := FiniteDimensional.span_of_finite K T.finite_toSet
  have hm (n : ℕ) : a n ∈ P := by
    have hinner : inner ℝ A (e n) = a n := by
      rw [lp.inner_eq_tsum, tsum_eq_single n] <;> simp_all [A, e]
    rw [← hinner, ← hf, form_apply]
    apply Submodule.sum_mem
    intro i hi
    have hcoef : (∑ j ∈ (f (e n)).support, f (e n) j * (m i j : ℝ)) ∈ K := by
      apply Subfield.sum_mem
      intro j hj
      exact K.mul_mem (Subfield.subset_closure (Set.mem_iUnion.mpr ⟨n, ⟨j, hj, rfl⟩⟩)) (ratIn K _)
    have hx : x i ∈ P := Submodule.subset_span (Finset.mem_image_of_mem _ hi)
    have hmem := P.smul_mem (⟨_, hcoef⟩ : K) hx
    change (∑ j ∈ (f (e n)).support, f (e n) j * (m i j : ℝ)) * x i ∈ P at hmem
    simpa only [mul_comm] using hmem
  let v : ℕ → P := fun n => ⟨a n, hm n⟩
  have hv : LinearIndependent K v := LinearIndependent.of_comp P.subtype ha
  have : Finite ℕ := hv.finite
  exact not_finite ℕ

end OMA.Counter13437

open OMA.Counter13437

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_13437.main) := by
  intro h
  have hs := form_symm mat mat_symm
  obtain ⟨f, hf⟩ := h (Vertex →₀ ℝ) (form mat) hs (nd mat extend hs)
    (wsc mat extend) (dpg mat extend) big
  exact noHilbert mat f hf
