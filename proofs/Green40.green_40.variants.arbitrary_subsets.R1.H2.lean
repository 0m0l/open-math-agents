import OMAReductions.R_Green40_green_40_variants_arbitrary_subsets_R1

/-! Proof of the one-step density bound for binary covering codes. -/


theorem q1 {I J A : Type*} [Fintype I] [Fintype J] [DecidableEq A]
    (x y : (I → A) × (J → A)) :
    hammingDist (Sum.elim x.1 x.2) (Sum.elim y.1 y.2) =
      hammingDist x.1 y.1 + hammingDist x.2 y.2 := by
  have z10 :
      (Finset.univ.filter fun i : I ⊕ J => Sum.elim x.1 x.2 i ≠ Sum.elim y.1 y.2 i) =
        (Finset.univ.filter fun i => x.1 i ≠ y.1 i).disjSum
          (Finset.univ.filter fun j => x.2 j ≠ y.2 j) := by
    ext i
    cases i <;> simp
  simp only [hammingDist, z10, Finset.card_disjSum]

theorem q2 {I J A : Type*} [Fintype I] [Fintype J] [DecidableEq A]
    (e : I ≃ J) (x y : J → A) :
    hammingDist (fun i => x (e i)) (fun i => y (e i)) = hammingDist x y := by
  unfold hammingDist
  rw [← Finset.card_map e.toEmbedding]
  rw [Finset.map_filter, Finset.map_univ_equiv]
  simp only [Function.comp_apply, Equiv.apply_symm_apply]

def q3 {n m : ℕ} {A : Type*} :
    ((Fin n → A) × (Fin m → A)) ≃ (Fin (n + m) → A) :=
  (Equiv.sumArrowEquivProdArrow (Fin n) (Fin m) A).symm.trans
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl A))

theorem q4 {n m : ℕ} {A : Type*} [DecidableEq A]
    (x y : (Fin n → A) × (Fin m → A)) :
    hammingDist (q3 x) (q3 y) =
      hammingDist x.1 y.1 + hammingDist x.2 y.2 := by
  have z11 := q2 finSumFinEquiv (q3 x) (q3 y)
  have z27 (p : (Fin n → A) × (Fin m → A)) :
      (fun i => q3 p (finSumFinEquiv i)) = Sum.elim p.1 p.2 := by
    funext i
    obtain ⟨left, right⟩ := p
    cases i <;> simp [q3]
  rw [z27 x, z27 y, q1] at z11
  exact z11.symm


open scoped Pointwise
open scoped ENNReal

theorem q5 (n r : ℕ) (z1 : Finset (𝔽₂ n)) :
    Green40.IsCoveringFinset n r z1 ↔
      ∀ x, ∃ c ∈ z1, hammingDist x c ≤ r := by
  unfold Green40.IsCoveringFinset
  constructor
  · intro covers x
    have z30 : x ∈ z1 + Green40.hammingBallFinset n r := by
      rw [covers]
      exact Finset.mem_univ _
    obtain ⟨c, hc, offset, hoffset, rfl⟩ := Finset.mem_add.mp z30
    have z32 := (Finset.mem_filter.mp hoffset).2
    refine ⟨c, hc, ?_⟩
    rw [hammingDist_comm, hammingDist_eq_hammingNorm]
    simpa [← add_assoc] using z32
  · intro covers
    ext x
    simp only [Finset.mem_univ, iff_true]
    obtain ⟨c, hc, hdist⟩ := covers x
    refine Finset.mem_add.mpr ⟨c, hc, -c + x, ?_, by simp [← add_assoc]⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rwa [hammingDist_comm, hammingDist_eq_hammingNorm] at hdist

theorem q6 (n m r s : ℕ)
    (first : Finset (𝔽₂ n)) (second : Finset (𝔽₂ m))
    (hfirst : Green40.IsCoveringFinset n r first)
    (hsecond : Green40.IsCoveringFinset m s second) :
    ∃ cover : Finset (𝔽₂ (n + m)), Green40.IsCoveringFinset (n + m) (r + s) cover ∧
      cover.card = first.card * second.card := by
  classical
  refine ⟨(first ×ˢ second).map q3.toEmbedding, ?_, by
    simp only [Finset.card_map, Finset.card_product]⟩
  rw [q5]
  intro x
  let split := (q3 (n := n) (m := m)).symm x
  obtain ⟨a, ha, closeA⟩ := (q5 n r first).mp hfirst split.1
  obtain ⟨b, hb, closeB⟩ := (q5 m s second).mp hsecond split.2
  refine ⟨q3 (a, b), Finset.mem_map.mpr ⟨(a, b), Finset.mk_mem_product ha hb, rfl⟩, ?_⟩
  calc
    hammingDist x (q3 (a, b)) =
        hammingDist (q3 split) (q3 (a, b)) := by simp [split]
    _ ≤ r + s := by
      rw [q4]
      exact Nat.add_le_add closeA closeB



open scoped BigOperators Pointwise

theorem q7 (n : ℕ) : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
  simp [ZMod.card]

theorem q8 (n : ℕ) (j : Fin n) :
    hammingNorm (Pi.single j 1 : Fin n → ZMod 2) = 1 := by
  have z10 :
      (Finset.univ.filter fun i : Fin n => (Pi.single j 1 : Fin n → ZMod 2) i ≠ 0) = {j} := by
    ext i
    by_cases hi : i = j <;> simp [Pi.single_apply, hi]
  simp [hammingNorm, z10]

def q9 {n k : ℕ} (z5 : Fin n → (Fin k → ZMod 2)) :
    (Fin n → ZMod 2) →+ (Fin k → ZMod 2) where
  toFun x := ∑ i, x i • z5 i
  map_zero' := by simp
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]

theorem q10 {n k : ℕ} (z5 : Fin n → (Fin k → ZMod 2)) (j : Fin n) :
    q9 z5 (Pi.single j (1 : ZMod 2)) = z5 j := by
  change (∑ i, (Pi.single j 1 : Fin n → ZMod 2) i • z5 i) = _
  simp [Pi.single_apply]

theorem q11 (n k : ℕ) (hsize : 2 ^ k ≤ n + 1) :
    ∃ code : Finset (Fin n → ZMod 2), Green40.IsCoveringFinset n 1 code ∧
      code.card * 2 ^ k = 2 ^ n := by
  classical
  have z24 : Fintype.card {v : Fin k → ZMod 2 // v ≠ 0} ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_subtype_compl, q7, Fintype.card_fin]
    simpa using Nat.sub_le_of_le_add hsize
  obtain ⟨z3⟩ := Function.Embedding.nonempty_of_card_le z24
  let z5 (i : Fin n) : Fin k → ZMod 2 :=
    if h : ∃ v, z3 v = i then (Classical.choose h).1 else 0
  have z29 (v : {v : Fin k → ZMod 2 // v ≠ 0}) : z5 (z3 v) = v.1 := by
    have z13 : ∃ w, z3 w = z3 v := ⟨v, rfl⟩
    unfold z5
    rw [dif_pos z13]
    exact congrArg Subtype.val (z3.injective (Classical.choose_spec z13))
  let z2 := q9 z5
  let z0 (v : Fin k → ZMod 2) : Fin n → ZMod 2 :=
    if hv : v = 0 then 0 else Pi.single (z3 ⟨v, hv⟩) 1
  have z4 (v : Fin k → ZMod 2) : z2 (z0 v) = v := by
    by_cases hv : v = 0
    · simp [z0, hv]
    · rw [show z0 v = Pi.single (z3 ⟨v, hv⟩) 1 by simp [z0, hv]]
      exact (q10 z5 _).trans (z29 ⟨v, hv⟩)
  have z26 (v : Fin k → ZMod 2) : hammingNorm (z0 v) ≤ 1 := by
    by_cases hv : v = 0
    · simp [z0, hv]
    · simp [z0, hv, q8]
  let code : Finset (Fin n → ZMod 2) := Finset.univ.filter fun x => z2 x = 0
  refine ⟨code, ?_, ?_⟩
  · unfold Green40.IsCoveringFinset
    ext x
    simp only [Finset.mem_univ, iff_true]
    refine Finset.mem_add.mpr ⟨x - z0 (z2 x), ?_,
      z0 (z2 x), ?_, sub_add_cancel _ _⟩
    · simp [code, map_sub, z4]
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, z26 _⟩
  · let e : (Fin n → ZMod 2) ≃ (code × (Fin k → ZMod 2)) :=
      { toFun := fun x => (⟨x - z0 (z2 x), by
          simp [code, map_sub, z4]⟩, z2 x)
        invFun := fun p => p.1.1 + z0 p.2
        left_inv := fun _ => sub_add_cancel _ _
        right_inv := by
          rintro ⟨c, v⟩
          have hc : z2 c.1 = 0 := (Finset.mem_filter.mp c.2).2
          have hv : z2 (c.1 + z0 v) = v := by simp [hc, z4]
          apply Prod.ext
          · apply Subtype.ext
            change c.1 + z0 v - z0 (z2 (c.1 + z0 v)) = c.1
            rw [hv, add_sub_cancel_right]
          · exact hv }
    have hc := Fintype.card_congr e.symm
    simpa [Fintype.card_prod, q7] using hc

theorem q12 (n : ℕ) :
    ∃ code : Finset (Fin n → ZMod 2), Green40.IsCoveringFinset n 1 code ∧
      code.card * (n + 1) ≤ 2 * 2 ^ n := by
  let k := Nat.log 2 (n + 1)
  obtain ⟨code, cover, hcard⟩ :=
    q11 n k (Nat.pow_log_le_self 2 (Nat.succ_ne_zero n))
  refine ⟨code, cover, ?_⟩
  have z14 : n + 1 < 2 ^ (k + 1) := Nat.lt_pow_of_log_lt (by decide) (Nat.lt_succ_self _)
  calc
    code.card * (n + 1) ≤ code.card * 2 ^ (k + 1) := Nat.mul_le_mul_left _ z14.le
    _ = 2 * 2 ^ n := by rw [pow_succ, ← mul_assoc, hcard, mul_comm]



open scoped BigOperators Pointwise ENNReal
open Filter Topology

def q13 (n : ℕ) : (Fin n → ZMod 2) ≃ Finset (Fin n) where
  toFun x := Finset.univ.filter fun i => x i ≠ 0
  invFun s i := if i ∈ s then 1 else 0
  left_inv x := by
    have z18 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    funext i
    rcases z18 (x i) with h | h <;> simp [h]
  right_inv s := by
    ext i
    by_cases h : i ∈ s <;> simp [h]

theorem q14 (n : ℕ) (x : Fin n → ZMod 2) :
    (q13 n x).card = hammingNorm x := rfl

theorem q15 (n k : ℕ) :
    (Finset.univ.filter fun x : Fin n → ZMod 2 => hammingNorm x = k).card = n.choose k := by
  let e := q13 n
  let z16 := Finset.univ.filter fun x : Fin n → ZMod 2 => hammingNorm x = k
  have z25 : z16.map e.toEmbedding =
      (Finset.univ : Finset (Fin n)).powersetCard k := by
    ext s
    rw [Finset.mem_map_equiv, Finset.mem_powersetCard]
    simp only [z16, Finset.mem_filter, Finset.mem_univ, true_and, Finset.subset_univ]
    rw [← q14, show q13 n = e from rfl, Equiv.apply_symm_apply]
  change z16.card = _
  rw [← Finset.card_map e.toEmbedding, z25, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

theorem q16 (n r : ℕ) :
    (Green40.hammingBallFinset n r).card = ∑ k ∈ Finset.range (r + 1), n.choose k := by
  let z8 := Green40.hammingBallFinset n r
  have z34 (x : Fin n → ZMod 2) (hx : x ∈ z8) :
      hammingNorm x ∈ Finset.range (r + 1) := by
    have z48 : hammingNorm x ≤ r := (Finset.mem_filter.mp hx).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le z48)
  have z28 (k : ℕ) (hk : k ∈ Finset.range (r + 1)) :
      (z8.filter fun x => hammingNorm x = k) =
        Finset.univ.filter fun x : Fin n → ZMod 2 => hammingNorm x = k := by
    have z21 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    ext x
    simp only [z8, Green40.hammingBallFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx => hx.2, fun h => ⟨by simpa only [h] using z21, h⟩⟩
  change z8.card = _
  calc
    z8.card = ∑ _ ∈ z8, (1 : ℕ) := by simp
    _ = ∑ k ∈ Finset.range (r + 1), ∑ x ∈ z8 with hammingNorm x = k, (1 : ℕ) := by
      exact (Finset.sum_fiberwise_of_maps_to z34 (fun _ => (1 : ℕ))).symm
    _ = ∑ k ∈ Finset.range (r + 1), n.choose k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [z28 k hk, q15] <;> rfl

theorem q17 (n r : ℕ) :
    Nat.card (Green40.hammingBall n r) = ∑ k ∈ Finset.range (r + 1), n.choose k := by
  have z44 : (↑(Green40.hammingBallFinset n r) : Set (Fin n → ZMod 2)) =
      Green40.hammingBall n r := by
    ext x
    simp [Green40.hammingBallFinset, Green40.hammingBall]
  rw [← z44, Nat.card_coe_set_eq, Set.ncard_coe_finset, q16]

theorem q18 (k : ℕ) :
    Tendsto (fun n : ℕ => (n.choose k : ℝ) / (n : ℝ) ^ k)
      atTop (𝓝 ((k.factorial : ℝ)⁻¹)) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have z17 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    simp [z17]
  simpa [div_eq_mul_inv, inv_pow] using ProbabilityTheory.tendsto_choose_mul_pow_atTop k h

theorem q19 (r : ℕ) :
    Tendsto (fun n : ℕ => (Nat.card (Green40.hammingBall n r) : ℝ) / (n : ℝ) ^ r)
      atTop (𝓝 ((r.factorial : ℝ)⁻¹)) := by
  have z45 (k : ℕ) (hk : k ∈ Finset.range (r + 1)) :
      Tendsto (fun n : ℕ => (n.choose k : ℝ) / (n : ℝ) ^ r)
        atTop (𝓝 (if k = r then (r.factorial : ℝ)⁻¹ else 0)) := by
    have z21 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    by_cases z20 : k = r
    · subst k
      simpa using q18 r
    · have z43 : r - k ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt (lt_of_le_of_ne z21 z20))
      have z39 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have z15 : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) ^ (r - k)) atTop (𝓝 0) := by
        simpa only [zero_pow z43] using z39.pow (r - k)
      simp only [if_neg z20]
      have h := (q18 k).mul z15
      simp only [mul_zero] at h
      convert h using 1
      ext n
      simp only [div_eq_mul_inv, ← inv_pow, mul_assoc, ← pow_add,
        Nat.add_sub_of_le z21]
  have h := tendsto_finsetSum (Finset.range (r + 1)) z45
  simpa only [q17, Nat.cast_sum, Finset.sum_div, Finset.sum_ite_eq',
    Finset.mem_range, Nat.lt_succ_self, if_pos] using h



theorem q20 (r : ℕ) (hr : 0 < r) :
    (1 + 1 / (r : ℝ)) ^ r < 3 := by
  have z37 : 0 < (r : ℝ) := by exact_mod_cast hr
  have z33 : 1 + 1 / (r : ℝ) ≤ Real.exp (1 / (r : ℝ)) := by
    simpa [add_comm] using Real.add_one_le_exp (1 / (r : ℝ))
  have z15 : (1 + 1 / (r : ℝ)) ^ r ≤ (Real.exp (1 / (r : ℝ))) ^ r :=
    pow_le_pow_left₀ (by positivity) z33 r
  have z42 : (Real.exp (1 / (r : ℝ))) ^ r = Real.exp 1 := by
    rw [← Real.exp_nat_mul, mul_one_div_cancel (ne_of_gt z37)]
  rw [z42] at z15
  exact z15.trans_lt Real.exp_one_lt_three



open Filter Topology
open scoped ENNReal

theorem q21 (r : ℕ) (hr : 0 < r) :
    Tendsto (fun n : ℕ => ((n / r : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 / (r : ℝ))) := by
  have z52 : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_mod_div_atTop_nhds_zero_nat hr)
  have h' := h.div_const (r : ℝ)
  simp only [sub_zero] at h'
  apply h'.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have z17 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have z36 : ((n % r : ℕ) : ℝ) + (r : ℝ) * ((n / r : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.mod_add_div n r
  field_simp
  linarith

theorem q22 (r : ℕ) (hr : 0 < r) :
    ∀ᶠ n in atTop, Nat.card (Green40.hammingBall (n + n / r) (r + 1)) ≤
      3 * Nat.card (Green40.hammingBall n r) * (n / r + 1) := by
  let m (n : ℕ) := n / r
  let N (n : ℕ) := n + m n
  let v (n k : ℕ) : ℝ := Nat.card (Green40.hammingBall n k)
  have z37 : 0 < (r : ℝ) := by exact_mod_cast hr
  have z49 : 0 < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hN : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n (m n)) tendsto_id
  have hm : Tendsto (fun n : ℕ => (m n : ℝ) / (n : ℝ)) atTop (𝓝 (1 / (r : ℝ))) :=
    q21 r hr
  have z46 : Tendsto (fun n : ℕ => ((m n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 (1 / (r : ℝ))) := by
    simpa only [add_div, add_zero] using hm.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have z23 : Tendsto (fun n : ℕ => (N n : ℝ) / (n : ℝ))
      atTop (𝓝 (1 + 1 / (r : ℝ))) := by
    apply (hm.const_add 1).congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have z17 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp [N, Nat.cast_add, add_div, z17]
  have hL : Tendsto (fun n : ℕ => v (N n) (r + 1) / (n : ℝ) ^ (r + 1))
      atTop (𝓝 ((((r + 1).factorial : ℝ)⁻¹) * (1 + 1 / (r : ℝ)) ^ (r + 1))) := by
    apply (((q19 (r + 1)).comp hN).mul
      (z23.pow (r + 1))).congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have z17 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have z51 : (N n : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le (Nat.lt_of_succ_le hn) (Nat.le_add_right _ _)))
    change v (N n) (r + 1) / (N n : ℝ) ^ (r + 1) * ((N n : ℝ) / (n : ℝ)) ^ (r + 1) =
      v (N n) (r + 1) / (n : ℝ) ^ (r + 1)
    rw [div_pow]
    field_simp
  have hR : Tendsto (fun n : ℕ => 3 * ((v n r / (n : ℝ) ^ r) *
      (((m n : ℝ) + 1) / (n : ℝ)))) atTop
      (𝓝 (3 * ((r.factorial : ℝ)⁻¹ * (1 / (r : ℝ))))) :=
    ((q19 r).mul z46).const_mul 3
  have z40 :
      ((r + 1).factorial : ℝ)⁻¹ * (1 + 1 / (r : ℝ)) ^ (r + 1) <
        3 * ((r.factorial : ℝ)⁻¹ * (1 / (r : ℝ))) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    have z20 :
        (((r : ℝ) + 1) * (r.factorial : ℝ))⁻¹ *
            ((1 + 1 / (r : ℝ)) ^ r * (1 + 1 / (r : ℝ))) =
          (1 + 1 / (r : ℝ)) ^ r * ((r.factorial : ℝ)⁻¹ * (1 / (r : ℝ))) := by
      field_simp
    rw [z20]
    exact mul_lt_mul_of_pos_right (q20 r hr) (by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hL.eventually_lt hR z40] with n hn h
  have z47 : 0 < (n : ℝ) := by exact_mod_cast hn
  have z19 :
      3 * (v n r / (n : ℝ) ^ r * (((m n : ℝ) + 1) / (n : ℝ))) =
        (3 * v n r * ((m n : ℝ) + 1)) / (n : ℝ) ^ (r + 1) := by
    rw [pow_succ]
    ring
  rw [z19] at h
  have z22 := (div_lt_div_iff_of_pos_right (pow_pos z47 _)).mp h
  dsimp only [v, N, m] at z22
  exact_mod_cast z22.le

theorem q23 (n m r : ℕ) (z1 : Finset (Fin n → ZMod 2))
    (covers : Green40.IsCoveringFinset n r z1)
    (hvol : Nat.card (Green40.hammingBall (n + m) (r + 1)) ≤
      3 * Nat.card (Green40.hammingBall n r) * (m + 1)) :
    Green40.minDensityFinset (n + m) (r + 1) ≤
      6 * ((z1.card : ℝ≥0∞) * Nat.card (Green40.hammingBall n r) / 2 ^ n) := by
  obtain ⟨z6, hauxiliary, hauxCard⟩ := q12 m
  obtain ⟨cover, hcover, hcard⟩ := q6 n m r 1 z1 z6 covers hauxiliary
  have z41 : cover.card * Nat.card (Green40.hammingBall (n + m) (r + 1)) ≤
      (6 * (z1.card * Nat.card (Green40.hammingBall n r))) * 2 ^ m := by
    rw [hcard]
    calc
      _ ≤ (z1.card * z6.card) *
          (3 * Nat.card (Green40.hammingBall n r) * (m + 1)) :=
        Nat.mul_le_mul_left _ hvol
      _ = (3 * (z1.card * Nat.card (Green40.hammingBall n r))) *
            (z6.card * (m + 1)) := by ring
      _ ≤ (3 * (z1.card * Nat.card (Green40.hammingBall n r))) * (2 * 2 ^ m) :=
        Nat.mul_le_mul_left _ hauxCard
      _ = _ := by ring
  have z50 : (cover.card : ℝ≥0∞) * Nat.card (Green40.hammingBall (n + m) (r + 1)) ≤
      (6 * ((z1.card : ℝ≥0∞) * Nat.card (Green40.hammingBall n r))) * 2 ^ m := by
    exact_mod_cast z41
  calc
    Green40.minDensityFinset (n + m) (r + 1) ≤
        (cover.card : ℝ≥0∞) * Nat.card (Green40.hammingBall (n + m) (r + 1)) /
          2 ^ (n + m) := iInf₂_le cover hcover
    _ ≤ ((6 * ((z1.card : ℝ≥0∞) * Nat.card (Green40.hammingBall n r))) * 2 ^ m) /
        2 ^ (n + m) := by gcongr
    _ = 6 * ((z1.card : ℝ≥0∞) * Nat.card (Green40.hammingBall n r) / 2 ^ n) := by
      rw [pow_add, ENNReal.mul_div_mul_right _ _ (by simp) (by simp), mul_div_assoc]

theorem q24 (r : ℕ) (hr : 0 < r) :
    Green40.f_tilde (r + 1) ≤ 6 * Green40.f_tilde r := by
  by_contra! bad
  obtain ⟨z7, hlower, hupper⟩ := exists_between bad
  let z9 : ℝ≥0∞ := z7 / 6
  have z12 : (6 : ℝ≥0∞) * z9 = z7 := by
    dsimp [z9]
    rw [mul_comm, ENNReal.div_mul_cancel (by simp) (by simp)]
  have z22 : Green40.f_tilde r < z9 :=
    (ENNReal.mul_lt_mul_iff_right (a := (6 : ℝ≥0∞)) (by simp) (by simp)).mp
      (by simpa only [z12] using hlower)
  have z35 : ∃ᶠ n in atTop, Green40.minDensityFinset n r < z9 :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) z22
  have z14 : ∃ᶠ n in atTop, Green40.minDensityFinset (n + n / r) (r + 1) ≤ z7 := by
    refine (z35.and_eventually (q22 r hr)).mono ?_
    intro n hn
    obtain ⟨z38, hvol⟩ := hn
    simp only [Green40.minDensityFinset, iInf_lt_iff, exists_prop] at z38
    obtain ⟨z1, covers, hcenters⟩ := z38
    refine (q23 n (n / r) r z1 covers hvol).trans ?_
    rw [← z12]
    exact (ENNReal.mul_le_mul_iff_right (a := (6 : ℝ≥0∞)) (by simp) (by simp)).mpr hcenters.le
  apply not_le_of_gt hupper
  unfold Green40.f_tilde
  apply liminf_le_of_frequently_le'
  rw [frequently_atTop]
  intro z31
  obtain ⟨n, hn, good⟩ := frequently_atTop.mp z14 z31
  exact ⟨n + n / r, hn.trans (Nat.le_add_right n _), good⟩



theorem OMA.solution : OMA.R_Green40_green_40_variants_arbitrary_subsets_R1.H2 := by
  exact q24
