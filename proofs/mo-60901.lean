import OMAStatements.S_mo_60901

namespace OMA.S_mo_60901
open Module Submodule
open scoped BigOperators RealInnerProductSpace

private theorem le_maximum {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (i : α) :
    f i ≤ maximum f := Finset.le_sup' _ (Finset.mem_univ i)

private theorem max_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) {a : ℝ}
    (h : ∀ i, f i ≤ a) : maximum f ≤ a := Finset.sup'_le _ _ (fun i _ => h i)

private theorem min_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (i : α) :
    minimum f ≤ f i := Finset.inf'_le _ (Finset.mem_univ i)

private theorem le_minimum {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) {a : ℝ}
    (h : ∀ i, a ≤ f i) : a ≤ minimum f := Finset.le_inf' _ _ (fun i _ => h i)

private theorem minimum_attained {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    ∃ i, f i = minimum f := by
  classical
  obtain ⟨i, _, h⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨i,le_antisymm (le_minimum f (fun j => h j (Finset.mem_univ j))) (min_le f i)⟩

private theorem grid_eq_tables (n d k : ℕ) :
    grid n d k = minimum (fun t : Table n (n-d) k =>
      maximum (fun v => ‖unitVertex v - combination t v‖)) := by
  classical
  let F := fun (A : Fin (n-d) → Fin n → Digit k) (v : Vertex n) (b : Fin (n-d) → Digit k) =>
    ‖unitVertex v - ∑ j, value (b j) • gridVector (A j)‖
  apply le_antisymm
  · apply le_minimum
    intro t
    apply (min_le (fun A => maximum (fun v => minimum (F A v))) t.1).trans
    apply max_le
    intro v
    exact (min_le (F t.1 v) (t.2 v)).trans
      (le_maximum (fun w => ‖unitVertex w - combination t w‖) v)
  · change _ ≤ minimum (fun A => maximum (fun v => minimum (F A v)))
    apply le_minimum
    intro A
    choose B hB using fun v => minimum_attained (F A v)
    apply (min_le (fun t : Table n (n-d) k =>
      maximum (fun v => ‖unitVertex v - combination t v‖)) (A,B)).trans
    apply max_le
    intro v
    change F A v (B v) ≤ _
    rw [hB]
    exact le_maximum (fun v => minimum (F A v)) v

private theorem unit_small {n : ℕ} (v : Vertex n) : ‖unitVertex v‖ ≤ 1 := by
  unfold unitVertex
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
  exact inv_mul_le_one_of_le₀ le_rfl (norm_nonneg _)

private theorem round_exists (k : ℕ) (x : ℝ) (hx : |x| ≤ 1) :
    ∃ i : Digit k, |value i - x| ≤ 1/(k+1) := by
  let K : ℝ := k+1
  have hk : 0 < K := by dsimp [K]; positivity
  have hx' := abs_le.mp hx
  have h0 : 0 ≤ (x+1)*K := mul_nonneg (by linarith) hk.le
  have h2 : (x+1)*K ≤ ((2*(k+1):ℕ):ℝ) := by
    push_cast
    dsimp [K]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx'.2) hk.le]
  let j := ⌊(x+1)*K⌋₊
  have hj : j ≤ 2*(k+1) := (Nat.floor_le_floor h2).trans_eq (Nat.floor_natCast _)
  refine ⟨⟨j, by omega⟩, ?_⟩
  have lo : (j:ℝ) ≤ (x+1)*K := Nat.floor_le h0
  have hi : (x+1)*K < (j:ℝ)+1 := Nat.lt_floor_add_one _
  change |(j:ℝ)/K-1-x| ≤ 1/K
  rw [abs_le]
  constructor <;> field_simp <;> nlinarith

private theorem value_small {k : ℕ} (i : Digit k) : |value i| ≤ 1 := by
  have hh : (i.val:ℝ) ≤ (2:ℝ)*(k+1) := by
    exact_mod_cast (show i.val ≤ 2*(k+1) by have := i.isLt; omega)
  have hk : 0 < (k:ℝ)+1 := by positivity
  rw [value, abs_le]
  constructor <;> field_simp <;> linarith [Nat.cast_nonneg (α:=ℝ) i.val]

private theorem vec_close {n k : ℕ} (x : E n) (a : Fin n → Digit k)
    (h : ∀ i, |value (a i) - x i| ≤ 1/(k+1)) :
    ‖x-gridVector a‖ ≤ (n:ℝ)/(k+1) := by
  classical
  let z := x-gridVector a
  have e : z = ∑ i, PiLp.single 2 i (z i) := by
    ext j
    simp
  change ‖z‖ ≤ _
  calc
    ‖z‖ = ‖∑ i, (PiLp.single 2 i (z i) : E n)‖ := congrArg norm e
    _ ≤ ∑ i, ‖(PiLp.single 2 i (z i) : E n)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin n, (1:ℝ)/(k+1) := by
      apply Finset.sum_le_sum
      intro i _
      rw [PiLp.norm_single, Real.norm_eq_abs]
      simpa [z, gridVector, abs_sub_comm] using h i
    _ = _ := by simp [div_eq_mul_inv]

private theorem subspace_of_rank {n d : ℕ} (S : Submodule ℝ (E n))
    (h : d ≤ finrank ℝ S) :
    ∃ L : Submodule ℝ (E n), finrank ℝ L = d ∧ L ≤ S := by
  obtain ⟨w, hw⟩ := exists_linearIndependent_of_le_finrank (R:=ℝ) (M:=S) h
  let T := span ℝ (Set.range w)
  refine ⟨T.map S.subtype, ?_, ?_⟩
  · rw [Submodule.finrank_map_subtype_eq]
    simpa [T] using (finrank_span_eq_card hw)
  · rintro _ ⟨x, _, rfl⟩
    exact x.property

private theorem projected_le_grid {n d k : ℕ} (hd : d ≤ n) :
    width n d ≤ grid n d k := by
  classical
  rw [grid_eq_tables]
  apply le_minimum
  intro t
  let S := span ℝ (Set.range (fun j : Fin (n-d) => gridVector (t.1 j)))
  have hsr : finrank ℝ S ≤ n-d := by
    simpa [S,Set.finrank] using (finrank_range_le_card (R:=ℝ) (fun j : Fin (n-d) => gridVector (t.1 j)))
  have ht := S.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at ht
  have hsperp : d ≤ finrank ℝ ↥Sᗮ := by omega
  obtain ⟨L,hL,hLS⟩ := subspace_of_rank (n:=n) (d:=d) Sᗮ hsperp
  let F := fun V : {W : Submodule ℝ (E n) // finrank ℝ W = d} =>
    maximum (fun v : Vertex n => ‖V.val.starProjection (unitVertex v)‖)
  have hb : BddBelow (Set.range F) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨V,rfl⟩
    exact (norm_nonneg _).trans (le_maximum (fun v : Vertex n => ‖V.val.starProjection (unitVertex v)‖) (fun _ => false))
  change sInf (Set.range F) ≤ _
  apply (csInf_le hb (show F ⟨L,hL⟩ ∈ Set.range F from ⟨⟨L,hL⟩,rfl⟩)).trans
  apply max_le
  intro v
  have hm : combination t v ∈ S := by
    apply Submodule.sum_mem
    intro j _
    exact S.smul_mem _ (subset_span (Set.mem_range_self j))
  have ort : combination t v ∈ Lᗮ :=
    (Submodule.orthogonal_le hLS) (S.le_orthogonal_orthogonal hm)
  have hzero : L.starProjection (combination t v) = 0 := by
    change ((L.orthogonalProjectionOnto _ : L) : E n) = 0
    simp [Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal ort]
  have he : L.starProjection (unitVertex v - combination t v) = L.starProjection (unitVertex v) := by
    rw [map_sub, hzero, sub_zero]
  calc
    ‖L.starProjection (unitVertex v)‖ = ‖L.starProjection (unitVertex v-combination t v)‖ := by rw [he]
    _ ≤ ‖unitVertex v - combination t v‖ := L.norm_starProjection_apply_le _
    _ ≤ _ := le_maximum (fun w : Vertex n => ‖unitVertex w - combination t w‖) v

private theorem grid_le_projected {n d k : ℕ} (_hd : d ≤ n)
    (L : Submodule ℝ (E n)) (hL : finrank ℝ L = d) :
    grid n d k ≤ maximum (fun v : Vertex n => ‖L.starProjection (unitVertex v)‖) +
      ((n-d:ℕ):ℝ)*(n+1)/(k+1) := by
  classical
  have ht := L.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin, hL] at ht
  have hq : finrank ℝ Lᗮ = n-d := by omega
  let b := (stdOrthonormalBasis ℝ Lᗮ).reindex (finCongr hq)
  let col := fun j : Fin (n-d) => (b j : E n)
  let c := fun (v : Vertex n) (j : Fin (n-d)) => inner ℝ (col j) (unitVertex v)
  have cn j : ‖col j‖ = 1 := b.orthonormal.norm_eq_one j
  have ab j i : |col j i| ≤ 1 := by
    exact (PiLp.norm_apply_le (col j) i).trans (cn j).le
  have cb v j : |c v j| ≤ 1 := by
    have h := abs_real_inner_le_norm (col j) (unitVertex v)
    simpa [cn] using h.trans (mul_le_mul_of_nonneg_left (unit_small v) (norm_nonneg _))
  choose A hA using (fun j i => round_exists k (col j i) (ab j i))
  choose B hB using (fun v j => round_exists k (c v j) (cb v j))
  let t : Table n (n-d) k := (A,B)
  rw [grid_eq_tables]
  apply (min_le _ t).trans
  apply max_le
  intro v
  have proj : Lᗮ.starProjection (unitVertex v) = ∑ j, c v j • col j := by
    have p := congrArg (fun x : Lᗮ => (x : E n)) (b.orthogonalProjectionOnto_apply_eq_sum (unitVertex v))
    simpa [c,col] using p
  have he (j : Fin (n-d)) :
      ‖c v j • col j - value (B v j) • gridVector (A j)‖ ≤ ((n:ℝ)+1)/(k+1) := by
    have hh : c v j • col j - value (B v j) • gridVector (A j) =
        (c v j-value (B v j)) • col j + value (B v j) • (col j-gridVector (A j)) := by module
    rw [hh]
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, cn, mul_one]
    have top := (mul_le_mul (value_small (B v j)) (vec_close (col j) (A j) (hA j)) (norm_nonneg _) zero_le_one)
    have co : |c v j - value (B v j)| ≤ 1/(k+1) := by simpa [abs_sub_comm] using hB v j
    linarith [add_le_add co top, add_div (n:ℝ) 1 (k+1)]
  have het : ‖Lᗮ.starProjection (unitVertex v)-combination t v‖ ≤ ((n-d:ℕ):ℝ)*(n+1)/(k+1) := by
    rw [proj]
    unfold combination
    rw [← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ : Fin (n-d), ((n:ℝ)+1)/(k+1) := Finset.sum_le_sum (fun j _ => he j)
      _ = _ := by simp [mul_div_assoc]
  have en : unitVertex v - combination t v =
      L.starProjection (unitVertex v) + (Lᗮ.starProjection (unitVertex v)-combination t v) := by
    rw [Submodule.starProjection_orthogonal_val]; abel
  rw [en]
  exact (norm_add_le _ _).trans (add_le_add (le_maximum (fun v : Vertex n => ‖L.starProjection (unitVertex v)‖) v) het)

private theorem bounds {n d : ℕ} (hn : d < n) (k : ℕ) :
    grid n d k - ((n-d:ℕ):ℝ)*(n+1)/(k+1) ≤ width n d ∧ width n d ≤ grid n d k := by
  refine ⟨?_, projected_le_grid hn.le⟩
  unfold width
  apply le_csInf
  · obtain ⟨L,hL,_⟩ := subspace_of_rank (d:=d) (⊤ : Submodule ℝ (E n))
      (by simpa using hn.le)
    exact ⟨_, Set.mem_range_self ⟨L,hL⟩⟩
  · rintro _ ⟨L,rfl⟩
    exact sub_le_iff_le_add.mpr (grid_le_projected hn.le L.val L.property)

private abbrev Box := Set.Icc (-1 : ℝ) 1
private abbrev RealTable (n q : ℕ) := (Fin q → Fin n → Box) × (Vertex n → Fin q → Box)

private noncomputable def realScore {n q : ℕ} (t : RealTable n q) : ℝ :=
  maximum fun v : Vertex n => ‖unitVertex v -
    ∑ j, (t.2 v j : ℝ) • (WithLp.toLp 2 (fun i => (t.1 j i : ℝ)) : E n)‖

private theorem score_cont (n q : ℕ) : Continuous (@realScore n q) := by
  unfold realScore maximum
  apply Continuous.finset_sup'_apply
  intro v _
  fun_prop

set_option maxHeartbeats 800000 in
private theorem compact_score (n d : ℕ) (hd : d ≤ n)
    (lim : Filter.Tendsto (grid n d) Filter.atTop (nhds (width n d))) :
    ∃ L : Submodule ℝ (E n), finrank ℝ L = d ∧
      maximum (fun v : Vertex n => ‖L.starProjection (unitVertex v)‖) = width n d := by
  classical
  let _ : Nonempty Box := ⟨⟨0, by constructor <;> norm_num⟩⟩
  obtain ⟨t, _, hmin⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty (α:=RealTable n (n-d))) (score_cont n (n-d)).continuousOn
  have hmin_grid (k : ℕ) : realScore t ≤ grid n d k := by
    rw [grid_eq_tables]
    apply le_minimum
    intro g
    let box := fun i : Digit k => (⟨value i, abs_le.mp (value_small i)⟩ : Box)
    let z : RealTable n (n-d) := (fun j i => box (g.1 j i), fun v j => box (g.2 v j))
    have hz : realScore t ≤ realScore z := hmin (Set.mem_univ z)
    exact hz
  have hmin_w : realScore t ≤ width n d :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds lim hmin_grid
  let w := fun j : Fin (n-d) => (WithLp.toLp 2 (fun i => (t.1 j i : ℝ)) : E n)
  let S := span ℝ (Set.range w)
  have hs : finrank ℝ S ≤ n-d := by
    simpa [S,Set.finrank] using finrank_range_le_card (R:=ℝ) w
  have ht := S.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at ht
  have hsperp : d ≤ finrank ℝ ↥Sᗮ := by omega
  obtain ⟨L,hL,hLS⟩ := subspace_of_rank (n:=n) (d:=d) Sᗮ hsperp
  refine ⟨L,hL,le_antisymm (le_trans ?_ hmin_w) ?_⟩
  · apply max_le
    intro v
    let y : E n := ∑ j, (t.2 v j : ℝ) • w j
    have hm : y ∈ S := Submodule.sum_mem _ (fun j _ =>
      S.smul_mem _ (subset_span (Set.mem_range_self j)))
    have ort : y ∈ Lᗮ := (Submodule.orthogonal_le hLS) (S.le_orthogonal_orthogonal hm)
    have hzero : L.starProjection y = 0 := by
      change ((L.orthogonalProjectionOnto y : L) : E n) = 0
      simp [Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal ort]
    have he : L.starProjection (unitVertex v-y) = L.starProjection (unitVertex v) := by
      rw [map_sub,hzero,sub_zero]
    calc
      ‖L.starProjection (unitVertex v)‖ = ‖L.starProjection (unitVertex v-y)‖ := by rw [he]
      _ ≤ ‖unitVertex v-y‖ := L.norm_starProjection_apply_le _
      _ ≤ realScore t := le_maximum (fun v : Vertex n => ‖unitVertex v -
        ∑ j, (t.2 v j : ℝ) • w j‖) v
  · unfold width
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro _ ⟨V, rfl⟩
      exact (norm_nonneg _).trans (le_maximum (fun v : Vertex n =>
        ‖V.val.starProjection (unitVertex v)‖) (fun _ => false))
    · exact ⟨⟨L,hL⟩,rfl⟩


private theorem grid_limit {n d : ℕ} (hn : d < n) :
    Filter.Tendsto (grid n d) Filter.atTop (nhds (width n d)) := by
  have herr : Filter.Tendsto (fun k : ℕ => ((n-d:ℕ):ℝ)*((n:ℝ)+1)/(k+1))
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (tendsto_const_div_atTop_nhds_zero_nat (((n-d:ℕ):ℝ)*((n:ℝ)+1))).comp (Filter.tendsto_add_atTop_nat 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Filter.Tendsto (fun k : ℕ => width n d + ((n-d:ℕ):ℝ)*(n+1)/(k+1))
      Filter.atTop (nhds (width n d)) from by simpa using herr.const_add (width n d))
    (fun k => (bounds hn k).2)
  intro k
  exact sub_le_iff_le_add.mp (bounds hn k).1

private theorem trace_bound {n d : ℕ} (hn : 0 < n) (hd : d ≤ n) :
    Real.sqrt ((d:ℝ)/n) ≤ width n d := by
  classical
  unfold width
  apply le_csInf
  · obtain ⟨L,hL,_⟩ := subspace_of_rank (d:=d) (⊤ : Submodule ℝ (E n)) (by simpa using hd)
    exact ⟨_, Set.mem_range_self ⟨L,hL⟩⟩
  · rintro _ ⟨⟨L,hL⟩,rfl⟩
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    let M := maximum (fun v : Vertex n => ‖L.starProjection (unitVertex v)‖)
    have htrace : ∑ i, ‖L.starProjection (b i)‖^2 = (d:ℝ) := by
      have hp : IsIdempotentElem L.starProjection.toLinearMap :=
        congrArg (fun f : E n →L[ℝ] E n => f.toLinearMap) L.isIdempotentElem_starProjection
      have tr := (LinearMap.IsIdempotentElem.isProj_range _ hp).trace
      rw [show LinearMap.range L.starProjection.toLinearMap = L from L.range_starProjection, hL,
        LinearMap.trace_eq_sum_inner _ b] at tr
      convert tr using 1
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_comm]
      exact (L.re_inner_starProjection_eq_normSq (b i)).symm
    have hi (i : Fin n) : ‖L.starProjection (b i)‖ ≤ M := by
      let v : Vertex n := fun j => decide (j=i)
      have he : (WithLp.toLp 2 (fun j => if v j then (1:ℝ) else 0) : E n) = b i := by
        ext j
        simp [b, EuclideanSpace.basisFun_apply, v]
      have hv : unitVertex v = b i := by
        simp [unitVertex, he, b.orthonormal.norm_eq_one i]
      simpa [← hv] using (le_maximum (fun w => ‖L.starProjection (unitVertex w)‖) v)
    have hM : 0 ≤ M := (norm_nonneg _).trans (hi ⟨0, hn⟩)
    apply (Real.sqrt_le_iff).mpr
    refine ⟨hM, (div_le_iff₀ (by exact_mod_cast hn)).mpr ?_⟩
    calc
      (d:ℝ) = ∑ i, ‖L.starProjection (b i)‖^2 := htrace.symm
      _ ≤ ∑ _ : Fin n, M^2 := Finset.sum_le_sum (fun i _ => by nlinarith [hi i, norm_nonneg (L.starProjection (b i))])
      _ = M^2 * n := by simp [mul_comm]

private theorem block_variance {g : ℕ} (hg : 0 < g) (r : Fin g → Bool) :
    (∑ j, (((r j).toNat:ℝ) - ((∑ z, (r z).toNat : ℕ):ℝ)/g)^2) ≤
      (1-1/(g:ℝ)) * ∑ j, ((r j).toNat:ℝ)^2 := by
  let t := ∑ j, (r j).toNat
  have hgr : (0:ℝ) < g := by exact_mod_cast hg
  have sum₁ : (∑ j, ((r j).toNat:ℝ)) = t := by simp [t]
  have powb (j : Fin g) : ((r j).toNat:ℝ)^2 = ((r j).toNat:ℝ) := by cases r j <;> norm_num
  have ht : (t:ℝ) ≤ (t:ℝ)*(t:ℝ) := by exact_mod_cast Nat.le_mul_self t
  change (∑ j, (((r j).toNat:ℝ) - (t:ℝ)/g)^2) ≤ _
  have expand (j : Fin g) : (((r j).toNat:ℝ) - (t:ℝ)/g)^2 =
      ((r j).toNat:ℝ)^2 - (2*(t:ℝ)/g)*((r j).toNat:ℝ) + ((t:ℝ)/g)^2 := by ring
  simp_rw [expand, powb]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum₁]
  simp
  field_simp
  nlinarith

private theorem equal_blocks {n d : ℕ} (hd : d < n) (hdiv : n-d ∣ n) :
    width n d = Real.sqrt ((d:ℝ)/n) := by
  classical
  have hn : 0 < n := by omega
  refine le_antisymm ?_ (trace_bound hn hd.le)
  let q := n-d
  obtain ⟨g, hg⟩ := hdiv
  change n = q*g at hg
  have hgpos : 0 < g := Nat.pos_of_mul_pos_left (hg ▸ hn)
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have gpos : (0:ℝ) < g := by exact_mod_cast hgpos
  have eqratio : 1-1/(g:ℝ) = (d:ℝ)/n := by
    have eq1 : (n:ℝ) = (q:ℝ)*g := by exact_mod_cast hg
    have eq2 : (q:ℝ)+(d:ℝ) = n := by exact_mod_cast (show q+d=n by dsimp [q]; omega)
    field_simp
    nlinarith
  let e : Fin n ≃ (Fin q × Fin g) := Fintype.equivOfCardEq (by simpa using hg)
  let B (a : Fin q) : E n := WithLp.toLp 2 (fun i => if (e i).1 = a then (1:ℝ) else 0)
  let S := span ℝ (Set.range B)
  have hs : finrank ℝ S ≤ q := by simpa [S,Set.finrank] using finrank_range_le_card (R:=ℝ) B
  have hs' := S.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at hs'
  obtain ⟨L,hL,hLS⟩ := subspace_of_rank (d:=d) Sᗮ (by dsimp [q] at hs; omega)
  let F := fun V : {W : Submodule ℝ (E n) // finrank ℝ W = d} =>
    maximum (fun v : Vertex n => ‖V.val.starProjection (unitVertex v)‖)
  have hb : BddBelow (Set.range F) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨V,rfl⟩
    exact (norm_nonneg _).trans (le_maximum (fun v : Vertex n => ‖V.val.starProjection (unitVertex v)‖) (fun _ => false))
  change sInf (Set.range F) ≤ _
  let V : {W : Submodule ℝ (E n) // finrank ℝ W = d} := ⟨L,hL⟩
  have hm : F V ∈ Set.range F := ⟨V,rfl⟩
  apply (csInf_le hb hm).trans
  apply max_le
  intro v
  let x : E n := WithLp.toLp 2 (fun i => if v i then (1:ℝ) else 0)
  let t (a : Fin q) : ℕ := ∑ j : Fin g, (v (e.symm (a,j))).toNat
  let y : E n := ∑ a : Fin q, ((t a:ℝ)/g) • B a
  have hy : y ∈ S := by
    apply Submodule.sum_mem
    intro a _
    exact S.smul_mem _ (subset_span (Set.mem_range_self a))
  have yp : L.starProjection y = 0 := by
    change ((L.orthogonalProjectionOnto _ : L) : E n) = 0
    simp [Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
      ((Submodule.orthogonal_le hLS) (S.le_orthogonal_orthogonal hy))]
  have xval (i : Fin n) : x i = ((v i).toNat:ℝ) := by cases hh : v i <;> simp [x,hh]
  have yval (i : Fin n) : y i = (t (e i).1:ℝ)/g := by
    simp [y, B, mul_ite, Finset.sum_ite_eq]
  have err : ‖x-y‖^2 ≤ ((d:ℝ)/n)*‖x‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← eqratio]
    simp only [PiLp.sub_apply, xval, yval]
    rw [← e.symm.sum_comp (fun i => (((v i).toNat:ℝ) - (t (e i).1:ℝ)/g)^2),
      ← e.symm.sum_comp (fun i => ((v i).toNat:ℝ)^2)]
    simp only [Fintype.sum_prod_type, Equiv.apply_symm_apply, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    simpa only [t, Finset.mul_sum] using block_variance hgpos (fun j => v (e.symm (a,j)))
  have p : ‖L.starProjection x‖ ≤ ‖x-y‖ := by
    simpa [map_sub, yp] using L.norm_starProjection_apply_le (x-y)
  apply Real.le_sqrt_of_sq_le
  change ‖L.starProjection (‖x‖⁻¹ • x)‖^2 ≤ _
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
  by_cases h : ‖x‖=0
  · simp [h]
    positivity
  · have hpp : ‖L.starProjection x‖^2 ≤ ((d:ℝ)/n)*‖x‖^2 :=
      (sq_le_sq' (by linarith [norm_nonneg (L.starProjection x),norm_nonneg (x-y)]) p).trans err
    rw [mul_pow, inv_pow, ← div_eq_inv_mul, div_le_iff₀ (sq_pos_of_ne_zero h)]
    exact hpp

private theorem reciprocal_of_projection_entries {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a)
    (Q : Fin n → Fin n → ℝ) (nonneg : ∀ i j, 0 ≤ Q i j) (upper : ∀ i j, Q i j ≤ a)
    (rows : ∀ i, ∑ j, (Q i j)^2 = a) (total : (∑ i, ∑ j, Q i j) ≤ (n:ℝ)) :
    ∃ c : ℕ, (c:ℝ)*a=1 := by
  classical
  let D (i j : Fin n) := Q i j*(a-Q i j)
  have pos i j : 0 ≤ D i j := mul_nonneg (nonneg i j) (sub_nonneg.mpr (upper i j))
  have rowD i : (∑ j, D i j) = a*(∑ j, Q i j)-a := by
    simp_rw [show ∀ j, D i j = a*Q i j-(Q i j)^2 by intro j; dsimp [D]; ring]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, rows]
  have ptotal : (∑ i, ∑ j, D i j) ≤ 0 := by
    simp_rw [rowD]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simpa [mul_comm] using (sub_nonpos.mpr (mul_le_mul_of_nonneg_left total ha.le))
  have totzero : (∑ i, ∑ j, D i j) = 0 := le_antisymm ptotal
    (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => pos i j)))
  have rowzero (i : Fin n) : ∑ j, D i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => Finset.sum_nonneg (fun j _ => pos z j))).mp totzero i (by simp)
  have each (i j : Fin n) : Q i j = 0 ∨ Q i j = a := by
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => pos i z)).mp (rowzero i) j (by simp)
    rcases mul_eq_zero.mp hh with h|h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h).symm
  let i : Fin n := ⟨0,hn⟩
  let c := (Finset.univ.filter (fun j => Q i j=a)).card
  have val (j : Fin n) : (Q i j)^2 = if Q i j=a then a^2 else 0 := by
    by_cases h : Q i j=a
    · simp [h]
    · rw [if_neg h, (each i j).resolve_right h]; norm_num
  have eq : (c:ℝ)*a^2 = a := by simpa [val, Finset.sum_ite, c] using rows i
  refine ⟨c, ?_⟩
  apply mul_right_cancel₀ (b:=a) ha.ne'
  nlinarith

private theorem attaining_trace_requires_divisibility {n d : ℕ} (hd : d < n)
    (L : Submodule ℝ (E n)) (hL : finrank ℝ L = d)
    (att : maximum (fun v : Vertex n => ‖L.starProjection (unitVertex v)‖) =
      Real.sqrt ((d:ℝ)/n)) : n-d ∣ n := by
  classical
  have hn : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let a : ℝ := (n-d:ℕ)/ (n:ℝ)
  have ha : 0 < a := div_pos (by exact_mod_cast (show 0<n-d by omega)) hn'
  have an : a*(n:ℝ) = (n-d:ℕ) := by dsimp [a]; field_simp
  have ad : a + (d:ℝ)/n = 1 := by dsimp [a]; rw [Nat.cast_sub hd.le]; field_simp; ring
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let A := Lᗮ.starProjection
  let Q (i j : Fin n) : ℝ := inner ℝ (A (b i)) (A (b j))
  let bits (v : Vertex n) : E n := WithLp.toLp 2 (fun i => if v i then (1:ℝ) else 0)
  have lower (v : Vertex n) : a*‖bits v‖^2 ≤ ‖A (bits v)‖^2 := by
    let x := bits v
    have p := le_maximum (fun w => ‖L.starProjection (unitVertex w)‖) v
    rw [att] at p
    have pp := (Real.le_sqrt (norm_nonneg _) (by positivity)).mp p
    change ‖L.starProjection (‖x‖⁻¹ • x)‖^2 ≤ _ at pp
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, mul_pow] at pp
    change a*‖x‖^2 ≤ ‖A x‖^2
    by_cases hx : x = 0
    · simp [hx, A]
    · rw [inv_pow, ← div_eq_inv_mul, div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))] at pp
      have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection x L
      change ‖x‖^2 = ‖L.starProjection x‖^2 + ‖A x‖^2 at hpyth
      nlinarith [congrArg (fun z : ℝ => z*‖x‖^2) ad]
  have hl (i : Fin n) : a ≤ ‖A (b i)‖^2 := by
    let v : Vertex n := fun j => decide (j=i)
    have h : bits v = b i := by ext j; simp [bits,v,b, EuclideanSpace.basisFun_apply]
    simpa [h,b.orthonormal.norm_eq_one i] using lower v
  have tr : ∑ i, ‖A (b i)‖^2 = (n-d:ℕ) := by
    have hlr := L.finrank_add_finrank_orthogonal
    rw [hL, finrank_euclideanSpace_fin] at hlr
    have hr : finrank ℝ Lᗮ = n-d := by omega
    have hp : IsIdempotentElem A.toLinearMap :=
      congrArg (fun f : E n →L[ℝ] E n => f.toLinearMap) Lᗮ.isIdempotentElem_starProjection
    have htr := (LinearMap.IsIdempotentElem.isProj_range _ hp).trace
    rw [show LinearMap.range A.toLinearMap = Lᗮ from Lᗮ.range_starProjection, hr,
      LinearMap.trace_eq_sum_inner _ b] at htr
    convert htr using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm]
    exact (Lᗮ.re_inner_starProjection_eq_normSq (b i)).symm
  have diag (i : Fin n) : ‖A (b i)‖^2 = a := by
    have sumzero : (∑ j, (‖A (b j)‖^2-a))=0 := by
      rw [Finset.sum_sub_distrib, tr]
      simp [← an, mul_comm]
    exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (hl j))).mp sumzero i (by simp))
  have nonneg (i j : Fin n) : 0 ≤ Q i j := by
    by_cases hij : i=j
    · subst j; exact real_inner_self_nonneg
    let v : Vertex n := fun k => decide (k=i ∨ k=j)
    have hv : bits v = b i + b j := by
      ext k
      by_cases hi : k=i <;> by_cases hj : k=j <;> simp_all [bits,v,b,EuclideanSpace.basisFun_apply]
    have huv : inner ℝ (b i) (b j) = 0 := b.orthonormal.inner_eq_zero hij
    have p := lower v
    rw [hv, map_add, norm_add_sq_real, norm_add_sq_real, b.orthonormal.norm_eq_one i,
      b.orthonormal.norm_eq_one j, huv, diag, diag] at p
    dsimp [Q]
    linarith
  have upper (i j : Fin n) : Q i j ≤ a := by
    have h := sq_nonneg ‖A (b i)-A (b j)‖
    rw [norm_sub_sq_real, diag, diag] at h
    dsimp [Q]
    linarith
  have rows (i : Fin n) : ∑ j, (Q i j)^2 = a := by
    have e (j : Fin n) : Q i j = inner ℝ (A (b i)) (b j) := by
      dsimp only [Q,A]
      rw [← Submodule.inner_starProjection_left_eq_right]
      congr 1
      exact Lᗮ.starProjection_eq_self_iff.mpr (Lᗮ.orthogonalProjectionOnto (b i)).property
    simp_rw [e]
    rw [b.sum_sq_inner_left, diag]
  have total : (∑ i, ∑ j, Q i j) ≤ (n:ℝ) := by
    let x := ∑ i, b i
    have hx (i : Fin n) : x i=1 := by simp [x,b,EuclideanSpace.basisFun_apply]
    have nx : ‖x‖^2 = n := by simp [EuclideanSpace.real_norm_sq_eq, hx]
    have id : (∑ i, ∑ j, Q i j) = ‖A x‖^2 := by
      rw [← real_inner_self_eq_norm_sq (A x)]
      simp only [Q, x, map_sum, sum_inner, inner_sum]
      exact Finset.sum_comm
    rw [id, ← nx]
    exact pow_le_pow_left₀ (norm_nonneg _) (Lᗮ.norm_starProjection_apply_le x) _
  obtain ⟨c,hc⟩ := reciprocal_of_projection_entries hn ha Q nonneg upper rows total
  have hh : (n:ℝ) = ((n-d:ℕ):ℝ)*c := by
    have h₁ := congrArg (fun z : ℝ => z*n) hc
    have h₂ := congrArg (fun z : ℝ => z*c) an
    nlinarith
  exact ⟨c, by exact_mod_cast hh⟩

end OMA.S_mo_60901

open OMA.S_mo_60901 in
theorem OMA.solution : type_of% @OMA.S_mo_60901.main := by
  intro n d _ hn
  have attained := compact_score n d hn.le (grid_limit hn)
  refine ⟨bounds hn, grid_limit hn, attained, trace_bound (by omega) hn.le, ?_, equal_blocks hn⟩
  intro equality
  obtain ⟨L, hL, hscore⟩ := attained
  exact attaining_trace_requires_divisibility hn L hL (hscore.trans equality)
