import OMAStatements.S_mo_346880

open OMA.S_mo_346880 Module
open scoped BigOperators

private abbrev Taxicab (n : ℕ) := PiLp 1 (fun _ : Fin n => ℝ)
private abbrev Cube (n : ℕ) := Fin n → ℝ
private abbrev Entries (n : ℕ) := Fin n × Fin n → ℝ

private def entries {n : ℕ} : (Taxicab n →L[ℝ] Cube n) →ₗ[ℝ] Entries n where
  toFun A ij := A (PiLp.single 1 ij.1 (1 : ℝ)) ij.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem entries_norm {n : ℕ} (A : Taxicab n →L[ℝ] Cube n) :
    ‖entries A‖ = ‖A‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg A)).2
    intro ij
    calc
      _ ≤ ‖A (PiLp.single 1 ij.1 (1 : ℝ))‖ := norm_le_pi_norm _ _
      _ ≤ _ := by simpa [PiLp.norm_single] using A.le_opNorm (PiLp.single 1 ij.1 (1 : ℝ))
  · apply A.opNorm_le_bound (norm_nonneg _)
    intro x
    have hx : x = ∑ i : Fin n, x i • PiLp.single 1 i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    conv_lhs => rw [hx, map_sum]
    calc
      _ ≤ ∑ i : Fin n, ‖A (x i • PiLp.single 1 i (1 : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin n, ‖entries A‖ * ‖x i‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [map_smul, norm_smul, mul_comm]
        gcongr
        apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
        intro j
        exact norm_le_pi_norm (entries A) (i,j)
      _ = _ := by rw [PiLp.norm_eq_of_L1, Finset.mul_sum]

private def entriesIsometry (n : ℕ) : (Taxicab n →L[ℝ] Cube n) →ₗᵢ[ℝ] Entries n :=
  ⟨entries, entries_norm⟩

private theorem projectionColumns {ι : Type} [Fintype ι] (V : Submodule ℝ (ι → ℝ)) :
    ∃ P : ι → ι → ℝ,
      (∀ i, P i ∈ V) ∧ (∀ i j, P i j = P j i) ∧
      (∀ i, ∑ j, (P i j)^2 ≤ 1) ∧ ∑ i, P i i = (finrank ℝ V : ℝ) := by
  classical
  let e := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm
  let W := V.map e.toLinearMap
  let u (i : ι) := EuclideanSpace.single i (1 : ℝ)
  let P (i : ι) := W.starProjection (u i)
  refine ⟨fun i j => P i j, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨v, hv, he⟩ := W.starProjection_apply_mem (u i)
    change (W.starProjection (u i)).ofLp ∈ V
    rw [← he]
    exact hv
  · intro i j
    have h := W.inner_starProjection_left_eq_right (u i) (u j)
    simpa [P, u, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using h
  · intro i
    have h : ‖P i‖ ≤ 1 := by simpa [P, u] using W.norm_starProjection_apply_le (u i)
    have hsq : ‖P i‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (P i)]
    simpa [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs] using hsq
  · have hp : LinearMap.IsProj W W.starProjection.toLinearMap :=
      ⟨W.starProjection_apply_mem, fun _ h => W.starProjection_eq_self_iff.mpr h⟩
    have ht := hp.trace
    rw [LinearMap.trace_eq_matrix_trace ℝ (PiLp.basisFun 2 ℝ ι)] at ht
    have hd := (Submodule.equivMapOfInjective e.toLinearMap e.injective V).finrank_eq
    rw [hd]
    simpa [Matrix.trace, LinearMap.toMatrix_apply, PiLp.basisFun_apply,
      PiLp.basisFun_repr, P, u, W] using ht

private theorem fewLargeEntries {ι : Type} [Fintype ι] (v : ι → ℝ)
    (hv : ∑ i, (v i)^2 ≤ 1) {t : ℝ} (ht : 0 < t) :
    (Finset.univ.filter fun i => t ≤ |v i|).card ≤ ⌈1 / t^2⌉₊ := by
  classical
  let s := Finset.univ.filter fun i => t ≤ |v i|
  have h1 : (s.card : ℝ) * t^2 ≤ ∑ i ∈ s, (v i)^2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    calc
      _ ≤ |v i|^2 := by gcongr
      _ = _ := sq_abs _
  have h2 : ∑ i ∈ s, (v i)^2 ≤ ∑ i, (v i)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
  have hh : (s.card : ℝ) ≤ 1 / t^2 := (le_div_iff₀ (by positivity)).2 (h1.trans (h2.trans hv))
  exact_mod_cast hh.trans (Nat.le_ceil _)

private theorem findHeavyDiagonal {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (h1 : ∀ i, a i ≤ 1) (s : Finset ι) (r : ℝ) (hr : 0 ≤ r)
    (h : (s.card : ℝ) + Fintype.card ι * r < ∑ i, a i) :
    ∃ i, i ∉ s ∧ r ≤ a i := by
  classical
  by_contra! hf
  have hb (i : ι) : a i ≤ (if i ∈ s then 1 else 0) + r := by
    split_ifs with hi
    · linarith [h1 i]
    · simpa using (hf i hi).le
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
  simp [Finset.sum_add_distrib, nsmul_eq_mul] at hh
  linarith

private theorem selectColumns {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : ι → ι → ℝ) (hsym : ∀ i j, P i j = P j i)
    (henergy : ∀ i, ∑ j, (P i j)^2 ≤ 1) {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (k : ℕ) (B : ℕ) (hB : ⌈1 / t^2⌉₊ ≤ B)
    (htrace : ((k * (1 + B * B) : ℕ) : ℝ) + Fintype.card ι * r < ∑ i, P i i) :
    ∃ s : Finset ι, s.card = k ∧ (∀ i ∈ s, r ≤ P i i) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a, t ≤ |P i a| → |P j a| < t := by
  classical
  let H (i : ι) := Finset.univ.filter fun a => t ≤ |P i a|
  have hH (i : ι) : (H i).card ≤ B := (fewLargeEntries _ (henergy i) ht).trans hB
  have diag (i : ι) : P i i ≤ 1 := by
    have hh := Finset.single_le_sum (f := fun j => (P i j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [henergy i]
  suffices h : ∀ m ≤ k, ∃ s : Finset ι, s.card = m ∧ (∀ i ∈ s, r ≤ P i i) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a, t ≤ |P i a| → |P j a| < t from h k le_rfl
  intro m
  induction m with
  | zero => exact fun _ => ⟨∅, by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨s, hs, hd, hpair⟩ := ih (by omega)
    let neighbors (i : ι) := (H i).biUnion H
    let blocked := s ∪ s.biUnion neighbors
    have hn (i : ι) : (neighbors i).card ≤ B * B := calc
      _ ≤ ∑ j ∈ H i, (H j).card := Finset.card_biUnion_le
      _ ≤ (H i).card * B := by simpa using
          (Finset.sum_le_sum (s := H i) (fun j _ => hH j))
      _ ≤ _ := Nat.mul_le_mul_right _ (hH i)
    have hb : blocked.card ≤ k * (1 + B * B) := calc
      _ ≤ s.card + (s.biUnion neighbors).card := Finset.card_union_le _ _
      _ ≤ s.card + ∑ j ∈ s, (neighbors j).card := Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ s.card + s.card * (B * B) := by
        gcongr
        simpa using Finset.sum_le_sum (s := s) (fun j _ => hn j)
      _ = m * (1 + B * B) := by rw [hs]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨i, hfree, hi⟩ := findHeavyDiagonal (fun a => P a a) diag blocked r hr.le
      ((add_le_add_left (Nat.cast_le.mpr hb) _).trans_lt htrace)
    have his : i ∉ s := fun hij => hfree (Finset.mem_union_left _ hij)
    have hsep (j : ι) (hj : j ∈ s) (a : ι) (hja : t ≤ |P j a|) : |P i a| < t := by
      by_contra! hia
      apply hfree
      apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr ⟨j, hj, ?_⟩
      apply Finset.mem_biUnion.mpr
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hja⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hsym a i]⟩⟩
    refine ⟨insert i s, by simp [his, hs], ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hi
      · exact hd j hj
    · intro j hj l hl hjl a hja
      rcases Finset.mem_insert.mp hj with rfl | hj
      · have hl' := (Finset.mem_insert.mp hl).resolve_left (Ne.symm hjl)
        exact lt_of_not_ge (fun hla => (hsep l hl' a hla).not_ge hja)
      · rcases Finset.mem_insert.mp hl with rfl | hl
        · exact hsep j ((Finset.mem_insert.mp hj).resolve_left hjl) a hja
        · exact hpair j hj l hl hjl a hja

private theorem normAtCoordinate {ι : Type} [Fintype ι] [Nonempty ι] (v : ι → ℝ) :
    ∃ j, |v j| = ‖v‖ := by
  classical
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) Finset.univ_nonempty
  refine ⟨j, le_antisymm (norm_le_pi_norm v j) ?_⟩
  exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => hj i (Finset.mem_univ _)

private theorem cubeFromColumns {ι : Type} [Fintype ι] {k : ℕ}
    (V : Submodule ℝ (ι → ℝ)) (v : Fin k → V) {ε : ℝ}
    (hε : 0 ≤ ε) (hεk : (k : ℝ) * ε ≤ 1/4)
    (hunit : ∀ i a, |(v i : ι → ℝ) a| ≤ 1)
    (hdom : ∀ a, ∃ l, ∀ i, i ≠ l → |(v i : ι → ℝ) a| ≤ ε)
    (hpeak : ∀ l, ∃ a, |(v l : ι → ℝ) a| = 1 ∧
      ∀ i, i ≠ l → |(v i : ι → ℝ) a| ≤ ε) : ContainsTwoIsoCopyLInf k V := by
  classical
  let T : (Fin k → ℝ) →ₗ[ℝ] V := ∑ i : Fin k, (LinearMap.proj i).smulRight (v i)
  refine ⟨T, 3/4, by norm_num, fun x => ?_⟩
  let term (a : ι) (i : Fin k) := x i * (v i : ι → ℝ) a
  have hsum (a : ι) : (T x : ι → ℝ) a = ∑ i, term a i := by
    simp [T, term, LinearMap.sum_apply, Finset.sum_apply]
  have hsplit (a : ι) (l : Fin k) : (T x : ι → ℝ) a =
      (∑ i ∈ Finset.univ.erase l, term a i) + term a l := by
    rw [hsum, Finset.sum_erase_add _ _ (Finset.mem_univ l)]
  have hrest (a : ι) (l : Fin k) (h : ∀ i, i ≠ l → |(v i : ι → ℝ) a| ≤ ε) :
      |∑ i ∈ Finset.univ.erase l, term a i| ≤ ‖x‖ / 4 := by
    calc
      _ ≤ ∑ i ∈ Finset.univ.erase l, |term a i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.univ.erase l, ‖x‖ * ε := by
        apply Finset.sum_le_sum
        intro i hi
        simp only [term, abs_mul]
        exact mul_le_mul (norm_le_pi_norm x i) (h i (Finset.ne_of_mem_erase hi))
          (abs_nonneg _) (norm_nonneg _)
      _ ≤ ∑ _i : Fin k, ‖x‖ * ε := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (by intros; positivity)
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        nlinarith [mul_nonneg (norm_nonneg x) (sub_nonneg.mpr hεk)]
  constructor
  · have hcomp : ‖x‖ ≤ ‖T x‖ + ‖x‖ / 4 := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).2
      intro l
      obtain ⟨a, ha, hsmall⟩ := hpeak l
      have ha' : |term a l| = |x l| := by simp [term, abs_mul, ha]
      have htri := abs_sub ((T x : ι → ℝ) a) (∑ i ∈ Finset.univ.erase l, term a i)
      rw [show (T x : ι → ℝ) a - (∑ i ∈ Finset.univ.erase l, term a i) = term a l by
        linarith [hsplit a l], ha'] at htri
      exact htri.trans (add_le_add (norm_le_pi_norm (T x : ι → ℝ) a) (hrest a l hsmall))
    linarith
  · change ‖(T x : ι → ℝ)‖ ≤ _
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro a
    obtain ⟨l, hl⟩ := hdom a
    change |(T x : ι → ℝ) a| ≤ _
    rw [hsplit a l]
    have hterm : |term a l| ≤ ‖x‖ := by
      simp only [term, abs_mul]
      simpa using mul_le_mul (norm_le_pi_norm x l) (hunit l a) (abs_nonneg _) (norm_nonneg _)
    linarith [abs_add_le (∑ i ∈ Finset.univ.erase l, term a i) (term a l),
      hrest a l hl, norm_nonneg x]

private theorem normalizeSelected {ι : Type} [Fintype ι] [Nonempty ι]
    (V : Submodule ℝ (ι → ℝ)) (P : ι → ι → ℝ) (hV : ∀ i, P i ∈ V)
    (s : Finset ι) {k : ℕ} (hk : 0 < k) (hs : s.card = k) {r ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε) (hε1 : ε ≤ 1) (hkε : (k : ℝ) * ε ≤ 1/4)
    (hd : ∀ i ∈ s, r ≤ P i i)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a, r * ε ≤ |P i a| → |P j a| < r * ε) :
    ContainsTwoIsoCopyLInf k V := by
  classical
  let e : Fin k ≃ s := (Fintype.equivFinOfCardEq (by simpa using hs)).symm
  let idx (i : Fin k) : ι := (e i).val
  have hin (i) : idx i ∈ s := (e i).property
  have hinj : Function.Injective idx := Subtype.val_injective.comp e.injective
  have hnorm (i) : r ≤ ‖P (idx i)‖ :=
    (hd _ (hin i)).trans ((le_abs_self _).trans (norm_le_pi_norm (P (idx i)) (idx i)))
  let v (i : Fin k) : V := ‖P (idx i)‖⁻¹ • (⟨P (idx i), hV _⟩ : V)
  have habs (i a) : |(v i : ι → ℝ) a| = |P (idx i) a| / ‖P (idx i)‖ := by
    simp [v, abs_mul, div_eq_inv_mul]
  have hsmall (i a) (h : |P (idx i) a| < r * ε) : |(v i : ι → ℝ) a| ≤ ε := by
    rw [habs, div_le_iff₀ (hr.trans_le (hnorm _))]
    nlinarith [mul_le_mul_of_nonneg_right (hnorm i) hε.le]
  have hrest (l : Fin k) (a : ι) (h : r * ε ≤ |P (idx l) a|)
      (i : Fin k) (hil : i ≠ l) : |(v i : ι → ℝ) a| ≤ ε :=
    hsmall i a (hp _ (hin l) _ (hin i) (hinj.ne hil.symm) a h)
  apply cubeFromColumns V v hε.le hkε
  · intro i a
    rw [habs, div_le_one (hr.trans_le (hnorm i))]
    exact norm_le_pi_norm (P (idx i)) a
  · intro a
    by_cases h : ∃ l, r * ε ≤ |P (idx l) a|
    · obtain ⟨l, hl⟩ := h
      exact ⟨l, hrest l a hl⟩
    · push Not at h
      exact ⟨⟨0, hk⟩, fun i _ => hsmall i a (h i)⟩
  · intro l
    obtain ⟨a, ha⟩ := normAtCoordinate (P (idx l))
    refine ⟨a, ?_, hrest l a ?_⟩
    · rw [habs, ha, div_self (hr.trans_le (hnorm l)).ne']
    · rw [ha]
      exact (mul_le_of_le_one_right hr.le hε1).trans (hnorm l)

private def DenseCubeTheorem : Prop :=
  ∀ (k : ℕ) (c : ℝ), 0 < k → 0 < c → ∀ N : ℕ, ∃ n ≥ N,
    ∀ V : Submodule ℝ (Entries n), c * (n : ℝ)^2 ≤ (finrank ℝ V : ℝ) →
      ContainsTwoIsoCopyLInf k V

private theorem denseCubeProof : DenseCubeTheorem := by
  intro k c hk hc N
  let r := c / 2
  let ε := 1 / (4 * (k : ℝ))
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr : 0 < r := by dsimp [r]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp [ε]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hkε : (k : ℝ) * ε ≤ 1/4 := by
    dsimp [ε]
    field_simp
    linarith
  let B := ⌈1 / (r * ε)^2⌉₊
  let C := k * (1 + B * B)
  obtain ⟨M, hM⟩ := exists_nat_gt ((C : ℝ) / r)
  let n := max N (M+1)
  have hn : 0 < n := by dsimp [n]; omega
  have hMn : (M : ℝ) ≤ n := by exact_mod_cast (show M ≤ n by dsimp [n]; omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hbig : (C : ℝ) < (n : ℝ)^2 * r := by
    have h := (div_lt_iff₀ hr).1 (hM.trans_le hMn)
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hn1)) hr.le]
  refine ⟨n, le_max_left _ _, fun V hdim => ?_⟩
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨P, hV, hsym, henergy, htr⟩ := projectionColumns V
  have htrace : (C : ℝ) + Fintype.card (Fin n × Fin n) * r < ∑ i, P i i := by
    rw [htr]
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    dsimp [r] at hbig ⊢
    nlinarith
  obtain ⟨s, hs, hd, hp⟩ := selectColumns P hsym henergy hr (mul_pos hr hε) k B le_rfl htrace
  exact normalizeSelected V P hV s hk hs hr hε hε1 hkε hd hp

private theorem refuteOfDenseCube (h : DenseCubeTheorem) :
    ¬ (type_of% @OMA.S_mo_346880.main) := by
  rintro ⟨k, d, hk, _, ⟨c, hc, N, hd⟩, hZ⟩
  obtain ⟨n, hn, hall⟩ := h k c hk hc N
  have hX : finrank ℝ (Taxicab n) = n := by
    simpa using (WithLp.linearEquiv 1 ℝ (Fin n → ℝ)).finrank_eq
  obtain ⟨Z, hz, havoid⟩ := hZ n (Taxicab n) (Cube n) hX (by simp [Cube])
  let f := entriesIsometry n
  let e := Submodule.equivMapOfInjective f.toLinearMap f.injective Z
  have he := e.finrank_eq
  obtain ⟨T, a, ha, hT⟩ := hall (Z.map f.toLinearMap) (by rw [← he, hz]; exact hd n hn)
  apply havoid
  refine ⟨e.symm.toLinearMap.comp T, a, ha, fun x => ?_⟩
  have heq : ‖e.symm (T x)‖ = ‖T x‖ := by
    change ‖((e.symm (T x) : Z) : Taxicab n →L[ℝ] Cube n)‖ = _
    rw [← f.norm_map]
    exact congrArg (fun z : Z.map f.toLinearMap => ‖z‖) (e.apply_symm_apply (T x))
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, heq] using hT x

-- An elementary proof of the proportional-dimensional case of the cube theorem of
-- Schechtman and Tomczak-Jaegermann suffices for this counterexample.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346880.main) := by
  exact refuteOfDenseCube denseCubeProof
