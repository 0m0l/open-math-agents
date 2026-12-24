import OMAStatements.S_mo_40589

/- Crux: For every real linear subspace V of the 3 by 3 real matrices,
if every two elements of V commute and, for each coordinate plane, every
rotation in that plane conjugates every element of V into V, then for
every A in V there exists a real c such that A = c • 1. -/

open OMA.S_mo_40589 Matrix

private abbrev M := RealMatrix 3
private abbrev L := RealGL 3

private theorem fin01 : (0 : Fin 3) ≠ 1 := by decide
private theorem fin02 : (0 : Fin 3) ≠ 2 := by decide
private theorem fin10 : (1 : Fin 3) ≠ 0 := by decide
private theorem fin12 : (1 : Fin 3) ≠ 2 := by decide
private theorem fin20 : (2 : Fin 3) ≠ 0 := by decide
private theorem fin21 : (2 : Fin 3) ≠ 1 := by decide

private theorem fin_three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private def spin (k : Fin 3) (a b : ℝ) : M :=
  let i : Fin 3 := if k = 2 then 1 else 0
  let j : Fin 3 := if k = 0 then 1 else 2
  fun r s =>
    if r = s then (if r = i ∨ r = j then a else 1)
    else if r = i ∧ s = j then -b
    else if r = j ∧ s = i then b else 0

private def turn (k : Fin 3) (a b : ℝ) (A : M) : M :=
  spin k a b * A * (spin k a b)ᵀ

private theorem mul_entry (A B : M) (i j : Fin 3) :
    (A * B) i j =
      A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j := by
  simp only [Matrix.mul_apply, Fin.sum_univ_three]

private theorem transpose_entry (A : M) (i j : Fin 3) : Aᵀ i j = A j i := rfl

private theorem zero_of_square {a : ℝ} (h : a ^ 2 = 0) : a = 0 := by
  by_contra hn
  exact (pow_ne_zero 2 hn) h

set_option maxHeartbeats 3000000 in
private theorem scalar_of_rotations (V : Submodule ℝ M)
    (hc : ∀ A ∈ V, ∀ B ∈ V, A * B = B * A)
    (hr : ∀ (k : Fin 3) (a b : ℝ), a ^ 2 + b ^ 2 = 1 →
      ∀ A ∈ V, turn k a b A ∈ V)
    (A : M) (hA : A ∈ V) : ∃ c : ℝ, A = c • (1 : M) := by
  have hd (B : M) (hB : B ∈ V) : diagonal (fun i => B i i) ∈ V := by
    have he : diagonal (fun i => B i i) =
        (1 / 4 : ℝ) • (B + turn 0 (-1) 0 B + turn 1 (-1) 0 B + turn 2 (-1) 0 B) := by
      ext i j
      rcases fin_three_cases i with rfl | rfl | rfl <;>
        rcases fin_three_cases j with rfl | rfl | rfl <;>
        simp only [turn, mul_entry, transpose_entry, Matrix.diagonal_apply, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul] <;> norm_num [spin, fin01, fin02, fin10, fin12, fin20, fin21] <;> ring
    rw [he]
    exact V.smul_mem _ (V.add_mem (V.add_mem (V.add_mem hB
      (hr 0 (-1) 0 (by norm_num) B hB)) (hr 1 (-1) 0 (by norm_num) B hB))
      (hr 2 (-1) 0 (by norm_num) B hB))
  have heq (B : M) (hB : B ∈ V) : B 0 0 = B 1 1 ∧ B 0 0 = B 2 2 := by
    let D := diagonal (fun i => B i i)
    have hD : D ∈ V := hd B hB
    have h (k : Fin 3) := hc D hD _ (hr k (3 / 5) (4 / 5) (by norm_num) D hD)
    have h01 := congrArg (fun X : M => X 0 1) (h 0)
    have h02 := congrArg (fun X : M => X 0 2) (h 1)
    simp only [D, turn, mul_entry, transpose_entry, Matrix.diagonal_apply] at h01 h02
    norm_num [spin, fin01, fin02, fin10, fin12, fin20, fin21] at h01 h02
    constructor
    · have hs : (B 0 0 - B 1 1) ^ 2 = 0 := by nlinarith only [h01]
      exact sub_eq_zero.mp (zero_of_square hs)
    · have hs : (B 0 0 - B 2 2) ^ 2 = 0 := by nlinarith only [h02]
      exact sub_eq_zero.mp (zero_of_square hs)
  have hskew (B : M) (hB : B ∈ V) :
      B 0 1 = -B 1 0 ∧ B 0 2 = -B 2 0 ∧ B 1 2 = -B 2 1 := by
    have h (k : Fin 3) (b : ℝ) (hb : (3 / 5 : ℝ) ^ 2 + b ^ 2 = 1) :=
      heq _ (hr k (3 / 5) b hb B hB)
    have hp0 := (h 0 (4 / 5) (by norm_num)).2
    have hm0 := (h 0 (-(4 / 5)) (by norm_num)).2
    have hp1 := (h 1 (4 / 5) (by norm_num)).1
    have hm1 := (h 1 (-(4 / 5)) (by norm_num)).1
    have hp2 := (h 2 (4 / 5) (by norm_num)).1
    have hm2 := (h 2 (-(4 / 5)) (by norm_num)).1
    simp only [turn, mul_entry, transpose_entry] at hp0 hm0 hp1 hm1 hp2 hm2
    norm_num [spin, fin01, fin02, fin10, fin12, fin20, fin21] at hp0 hm0 hp1 hm1 hp2 hm2
    exact ⟨by linarith only [hp0, hm0], by linarith only [hp1, hm1],
      by linarith only [hp2, hm2]⟩
  let W := A - diagonal (fun i => A i i)
  have hW : W ∈ V := V.sub_mem hA (hd A hA)
  have hwdiag (i : Fin 3) : W i i = 0 := by simp [W]
  obtain ⟨w01, w02, w12⟩ := hskew W hW
  let E (k : Fin 3) := (1 / 2 : ℝ) • (W + turn k (-1) 0 W)
  have hE (k : Fin 3) : E k ∈ V :=
    V.smul_mem _ (V.add_mem hW (hr k (-1) 0 (by norm_num) W hW))
  have h (k j : Fin 3) := hc (E k) (hE k) _ (hr j 0 1 (by norm_num) (E k) (hE k))
  have h10 := congrArg (fun X : M => X 0 2) (h 0 1)
  have h20 := congrArg (fun X : M => X 0 1) (h 1 0)
  have h21 := congrArg (fun X : M => X 1 0) (h 2 0)
  simp only [E, turn, mul_entry, transpose_entry, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul] at h10 h20 h21
  norm_num [spin, fin01, fin02, fin10, fin12, fin20, fin21, hwdiag, w01, w02, w12] at h10 h20 h21
  have z10 : W 1 0 = 0 := zero_of_square (by nlinarith only [h10])
  have z20 : W 2 0 = 0 := zero_of_square (by nlinarith only [h20])
  have z21 : W 2 1 = 0 := zero_of_square (by nlinarith only [h21])
  have hzero : W = 0 := by
    ext i j
    rcases fin_three_cases i with rfl | rfl | rfl <;>
        rcases fin_three_cases j with rfl | rfl | rfl <;> simp [hwdiag, w01, w02, w12, z10, z20, z21]
  obtain ⟨d1, d2⟩ := heq A hA
  refine ⟨A 0 0, (sub_eq_zero.mp hzero).trans ?_⟩
  ext i j
  rcases fin_three_cases i with rfl | rfl | rfl <;>
        rcases fin_three_cases j with rfl | rfl | rfl <;>
    simp [Matrix.diagonal_apply, Matrix.one_apply, fin01, fin02, fin10, fin12, fin20, fin21, ← d1, ← d2]

private theorem spin_det (k : Fin 3) (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    (spin k a b).det = 1 := by
  rw [Matrix.det_fin_three]
  rcases fin_three_cases k with rfl | rfl | rfl <;> norm_num [spin, fin01, fin02, fin10, fin12, fin20, fin21] <;> nlinarith only [h]

private theorem spin_mul_transpose (k : Fin 3) (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    spin k a b * (spin k a b)ᵀ = 1 := by
  ext i j
  rcases fin_three_cases k with rfl | rfl | rfl <;>
    rcases fin_three_cases i with rfl | rfl | rfl <;>
    rcases fin_three_cases j with rfl | rfl | rfl <;>
    simp only [mul_entry, transpose_entry, Matrix.one_apply] <;>
    norm_num [spin, fin01, fin02, fin10, fin12, fin20, fin21] <;>
    nlinarith only [h]

private theorem spin_transpose_mul (k : Fin 3) (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    (spin k a b)ᵀ * spin k a b = 1 := by
  ext i j
  rcases fin_three_cases k with rfl | rfl | rfl <;>
    rcases fin_three_cases i with rfl | rfl | rfl <;>
    rcases fin_three_cases j with rfl | rfl | rfl <;>
    simp only [mul_entry, transpose_entry, Matrix.one_apply] <;>
    norm_num [spin, fin01, fin02, fin10, fin12, fin20, fin21] <;>
    nlinarith only [h]

private def coordinateRotation (k : Fin 3) (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : L :=
  ⟨spin k a b, (spin k a b)ᵀ, spin_mul_transpose k a b h, spin_transpose_mul k a b h⟩

private theorem scalar_det_one {A : M} (hd : A.det = 1)
    (h : ∃ c : ℝ, A = c • (1 : M)) : A = 1 := by
  obtain ⟨c, rfl⟩ := h
  have hc : c ^ 3 = 1 := by
    norm_num [Matrix.det_fin_three, Matrix.one_apply, fin01, fin02, fin10, fin12, fin20, fin21] at hd
    nlinarith only [hd]
  have hc' : c = 1 := by
    have hprod : (c - 1) * (c ^ 2 + c + 1) = 0 := by nlinarith only [hc]
    rcases mul_eq_zero.mp hprod with h | h
    · linarith only [h]
    · nlinarith only [h, sq_nonneg (c + 1 / 2)]
  simp [hc']

private theorem abelian_normal_trivial (H : Subgroup L)
    (hdet : ∀ g ∈ H, (g : M).det = 1)
    (hrot : ∀ (k : Fin 3) (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1), coordinateRotation k a b h ∈ H)
    (N : Subgroup H) (hn : N.Normal) (hc : N ≤ Subgroup.centralizer (N : Set H)) :
    N = ⊥ := by
  let S : Set M := {A | ∃ x : H, x ∈ N ∧ ((x : L) : M) = A}
  let V := Submodule.span ℝ S
  have hcS (A : M) (hA : A ∈ S) (B : M) (hB : B ∈ S) : A * B = B * A := by
    obtain ⟨x, hx, rfl⟩ := hA
    obtain ⟨y, hy, rfl⟩ := hB
    exact congrArg (fun z : H => ((z : L) : M))
      (Subgroup.mem_centralizer_iff.mp (hc hy) x hx)
  have hlin (A : M) (hA : A ∈ S) (B : M) (hB : B ∈ V) : A * B = B * A := by
    induction hB using Submodule.span_induction with
    | mem B hB => exact hcS A hA B hB
    | zero => simp
    | add X Y _ _ hX hY => simp only [mul_add, add_mul, hX, hY]
    | smul t X _ hX => simp only [Matrix.mul_smul, Matrix.smul_mul, hX]
  have hcomm (A : M) (hA : A ∈ V) (B : M) (hB : B ∈ V) : A * B = B * A := by
    induction hA using Submodule.span_induction with
    | mem A hA => exact hlin A hA B hB
    | zero => simp
    | add X Y _ _ hX hY => simp only [mul_add, add_mul, hX, hY]
    | smul t X _ hX => simp only [Matrix.mul_smul, Matrix.smul_mul, hX]
  have hstable (k : Fin 3) (a b : ℝ) (ha : a ^ 2 + b ^ 2 = 1)
      (A : M) (hA : A ∈ V) : turn k a b A ∈ V := by
    induction hA using Submodule.span_induction with
    | mem A hA =>
      obtain ⟨x, hx, rfl⟩ := hA
      let u : H := ⟨coordinateRotation k a b ha, hrot k a b ha⟩
      exact Submodule.subset_span ⟨u * x * u⁻¹, hn.conj_mem x hx u, rfl⟩
    | zero => simp [turn, V]
    | add X Y _ _ hX hY => simpa only [turn, mul_add, add_mul] using V.add_mem hX hY
    | smul t X _ hX =>
      simpa only [turn, Matrix.mul_smul, Matrix.smul_mul] using V.smul_mem t hX
  apply (Subgroup.eq_bot_iff_forall N).mpr
  intro x hx
  have hs : ((x : L) : M) ∈ V := Submodule.subset_span ⟨x, hx, rfl⟩
  exact Subtype.ext (Units.ext (scalar_det_one (hdet x x.property)
    (scalar_of_rotations V hcomm hstable _ hs)))

private theorem solvable_normal_trivial (H : Subgroup L)
    (hdet : ∀ g ∈ H, (g : M).det = 1)
    (hrot : ∀ (k : Fin 3) (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1), coordinateRotation k a b h ∈ H)
    (N : Subgroup H) (hn : N.Normal) (hs : Group.IsSolvable N) : N = ⊥ := by
  let D (n : ℕ) := (derivedSeries N n).map N.subtype
  have hz : D 0 = N := by
    change (derivedSeries N 0).map N.subtype = N
    rw [derivedSeries_zero]
    ext x
    constructor
    · rintro ⟨y, _, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, Subgroup.mem_top _, rfl⟩
  have hsucc (n : ℕ) : D (n + 1) = ⁅D n, D n⁆ := by
    simp only [D, derivedSeries_succ, Subgroup.map_commutator]
  have hnorm (n : ℕ) : (D n).Normal := by
    induction n with
    | zero => rwa [hz]
    | succ n ih =>
      rw [hsucc]
      letI := ih
      exact Subgroup.commutator_normal _ _
  have hdown (n : ℕ) (h : D n = ⊥) : N = ⊥ := by
    induction n with
    | zero => rwa [hz] at h
    | succ n ih =>
      apply ih
      rw [hsucc, Subgroup.commutator_eq_bot_iff_le_centralizer] at h
      exact abelian_normal_trivial H hdet hrot (D n) (hnorm n) h
  obtain ⟨n, hn⟩ := hs.solvable
  exact hdown n (by simp [D, hn])

private def special : Subgroup L where
  carrier := {g | (g : M).det = 1}
  one_mem' := Matrix.det_one
  mul_mem' := by
    intro g u hg hu
    change ((g : M) * (u : M)).det = 1
    rw [Matrix.det_mul, show (g : M).det = 1 from hg, show (u : M).det = 1 from hu, mul_one]
  inv_mem' := by
    intro g hg
    have he : (↑g⁻¹ : M) * (g : M) = 1 := congrArg Units.val (inv_mul_cancel g)
    have hd := congrArg Matrix.det he
    simpa [Matrix.det_mul, show (g : M).det = 1 from hg] using hd

private def orthogonal : Subgroup L where
  carrier := {g | (↑g⁻¹ : M) = (g : M)ᵀ}
  one_mem' := by change (1 : M) = (1 : M)ᵀ; simp
  mul_mem' := by
    intro g u hg hu
    change (↑(g * u)⁻¹ : M) = ((g : M) * (u : M))ᵀ
    rw [_root_.mul_inv_rev]
    change (↑u⁻¹ : M) * (↑g⁻¹ : M) = ((g : M) * (u : M))ᵀ
    rw [Matrix.transpose_mul, show (↑g⁻¹ : M) = (g : M)ᵀ from hg,
      show (↑u⁻¹ : M) = (u : M)ᵀ from hu]
  inv_mem' := by
    intro g hg
    change (↑(g⁻¹)⁻¹ : M) = (↑g⁻¹ : M)ᵀ
    rw [inv_inv, show (↑g⁻¹ : M) = (g : M)ᵀ from hg, Matrix.transpose_transpose]

private def component (H : Subgroup L) : Subgroup L :=
  (Subgroup.connectedComponentOfOne H).map H.subtype

private theorem component_set (H : Subgroup L) :
    (component H : Set L) = connectedComponentIn (H : Set L) 1 :=
  (connectedComponentIn_eq_image H.one_mem).symm

private theorem component_le (H : Subgroup L) : component H ≤ H := by
  change (component H : Set L) ⊆ (H : Set L)
  rw [component_set]
  exact connectedComponentIn_subset _ _

private theorem component_mono {H J : Subgroup L} (h : H ≤ J) :
    component H ≤ component J := by
  change (component H : Set L) ⊆ (component J : Set L)
  rw [component_set, component_set]
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn H.one_mem) ((connectedComponentIn_subset _ _).trans h)

private theorem component_closed {H : Subgroup L} (hH : IsClosed (H : Set L)) :
    IsClosed (component H : Set L) := by
  rw [component_set, connectedComponentIn_eq_image H.one_mem]
  exact hH.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent

private theorem component_connected (H : Subgroup L) :
    IsConnected (component H : Set L) := by
  rw [component_set, connectedComponentIn_eq_image H.one_mem]
  exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn

private theorem component_mem {H : Subgroup L} {f : ℝ → L} (hf : Continuous f)
    (h0 : f 0 = 1) (hH : ∀ t, f t ∈ H) (t : ℝ) : f t ∈ component H := by
  change f t ∈ (component H : Set L)
  rw [component_set]
  exact (isConnected_range hf).isPreconnected.subset_connectedComponentIn
    ⟨0, h0⟩ (by rintro _ ⟨u, rfl⟩; exact hH u) ⟨t, rfl⟩

private def middle : Subgroup L := component (special ⊓ orthogonal)
private def ambient : Subgroup L := component special

private theorem middle_le_ambient : middle ≤ ambient := component_mono inf_le_left

private theorem ambient_det (g : L) (hg : g ∈ ambient) : (g : M).det = 1 :=
  component_le special hg

private theorem middle_det (g : L) (hg : g ∈ middle) : (g : M).det = 1 :=
  ambient_det g (middle_le_ambient hg)

private theorem special_closed : IsClosed (special : Set L) := by
  change IsClosed {g : L | (g : M).det = 1}
  exact isClosed_eq (Units.continuous_val.matrix_det) continuous_const

private theorem transpose_continuous {X : Type*} [TopologicalSpace X] {f : X → M}
    (hf : Continuous f) : Continuous fun x => (f x)ᵀ :=
  continuous_pi fun i => continuous_pi fun j => (continuous_apply_apply j i).comp hf

private theorem rotation_mem_middle (k : Fin 3) (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    coordinateRotation k a b h ∈ middle := by
  let f (t : ℝ) := coordinateRotation k (Real.cos t) (Real.sin t) (by
    linarith only [Real.sin_sq_add_cos_sq t])
  have hc : Continuous (fun t => spin k (Real.cos t) (Real.sin t)) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    simp only [spin]
    split_ifs <;> fun_prop
  have hf : Continuous f := Units.continuous_iff.mpr ⟨hc, transpose_continuous hc⟩
  have h0 : f 0 = 1 := by
    apply Units.ext
    change spin k (Real.cos 0) (Real.sin 0) = 1
    ext i j
    simp [spin, Matrix.one_apply]
  have hm (t : ℝ) : f t ∈ special ⊓ orthogonal :=
    ⟨spin_det _ _ _ (by linarith only [Real.sin_sq_add_cos_sq t]), rfl⟩
  let z : ℂ := ⟨a, b⟩
  have hzsq : ‖z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change a * a + b * b = 1
    simpa only [pow_two] using h
  have hz : ‖z‖ = 1 := by
    have hprod : (‖z‖ - 1) * (‖z‖ + 1) = 0 := by nlinarith only [hzsq]
    rcases mul_eq_zero.mp hprod with h | h
    · linarith only [h]
    · linarith only [h, norm_nonneg z]
  have hzne : z ≠ 0 := by
    intro hzero
    simp [hzero] at hz
  have ha : Real.cos z.arg = a := by rw [Complex.cos_arg hzne, hz, div_one]
  have hb : Real.sin z.arg = b := by rw [Complex.sin_arg, hz, div_one]
  have he : f z.arg = coordinateRotation k a b h := Units.ext (by
    change spin k (Real.cos z.arg) (Real.sin z.arg) = spin k a b
    rw [ha, hb])
  rw [← he]
  exact component_mem hf h0 hm z.arg

private theorem orthogonal_compact : IsCompact (orthogonal : Set L) := by
  let K : Set M := {A | A * Aᵀ = 1 ∧ Aᵀ * A = 1}
  have htrans : Continuous (fun A : M => Aᵀ) := transpose_continuous continuous_id
  have hclosed : IsClosed K :=
    (isClosed_eq (continuous_id.mul htrans) continuous_const).inter
      (isClosed_eq (htrans.mul continuous_id) continuous_const)
  let box : Set M := Set.univ.pi (fun _ => Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1)
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hbound : K ⊆ box := by
    intro A hA
    change A * Aᵀ = 1 ∧ Aᵀ * A = 1 at hA
    intro i _ j _
    change -1 ≤ A i j ∧ A i j ≤ 1
    have hrow := congrArg (fun X : M => X i i) hA.1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hrow
    have he : A i j * A i j ≤ 1 := by
      rw [← hrow]
      exact Finset.single_le_sum (fun k _ => mul_self_nonneg (A i k)) (Finset.mem_univ j)
    constructor
    · by_contra! hn
      nlinarith only [he, hn, sq_nonneg (A i j + 1)]
    · by_contra! hn
      nlinarith only [he, hn, sq_nonneg (A i j - 1)]
  let f : K → L := fun A => ⟨A, (A : M)ᵀ, A.property.1, A.property.2⟩
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp (hbox.of_isClosed_subset hclosed hbound)
  have hf : Continuous f :=
    Units.continuous_iff.mpr ⟨continuous_subtype_val, transpose_continuous continuous_subtype_val⟩
  have he : Set.range f = (orthogonal : Set L) := by
    ext g
    constructor
    · rintro ⟨A, rfl⟩
      rfl
    · intro hg
      have hg' : (↑g⁻¹ : M) = (g : M)ᵀ := hg
      have h1 : (g : M) * (↑g⁻¹ : M) = 1 := congrArg Units.val (mul_inv_cancel g)
      have h2 : (↑g⁻¹ : M) * (g : M) = 1 := congrArg Units.val (inv_mul_cancel g)
      rw [hg'] at h1 h2
      exact ⟨⟨(g : M), h1, h2⟩, Units.ext rfl⟩
  rw [← he]
  exact isCompact_range hf

private theorem middle_closed : IsClosed (middle : Set L) :=
  component_closed (special_closed.inter orthogonal_compact.isClosed)

private theorem middle_compact : IsCompact (middle : Set L) :=
  orthogonal_compact.of_isClosed_subset middle_closed fun _ hg =>
    (show _ ∈ special ⊓ orthogonal from component_le _ hg).2

private theorem ambient_algebraic : IsConnectedRealAlgebraicGroup ambient := by
  refine ⟨special, ?_, component_set special⟩
  let B : Matrix (Fin 3) (Fin 3) (MvPolynomial ((Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)) ℝ) :=
    Matrix.of fun i j => MvPolynomial.X (Sum.inl (i, j))
  refine ⟨{B.det - 1}, fun g => ?_⟩
  change (g : M).det = 1 ↔ _
  simp only [Set.mem_singleton_iff, forall_eq, forall_eq', map_sub, map_one, sub_eq_zero]
  rw [Matrix.det_fin_three (g : M), Matrix.det_fin_three B]
  simp [B]

private theorem star_val (g : L) : (↑(star g) : M) = (g : M)ᵀ := by
  ext i j
  rfl

private theorem middle_stable : IsCartanStable middle := by
  intro g hg
  have ho : (↑g⁻¹ : M) = (g : M)ᵀ :=
    (show g ∈ special ⊓ orthogonal from component_le _ hg).2
  have he : star (g⁻¹) = g := Units.ext (by
    rw [star_val, ho, Matrix.transpose_transpose])
  rwa [he]

private theorem ambient_stable : IsCartanStable ambient := by
  let f (g : L) := star (g⁻¹)
  have hf : Continuous f := by
    apply Units.continuous_iff.mpr
    constructor
    · change Continuous fun g : L => (↑(star (g⁻¹)) : M)
      simp only [star_val]
      exact transpose_continuous (Units.continuous_val.comp continuous_inv)
    · change Continuous fun g : L => (↑(star (g⁻¹))⁻¹ : M)
      simp only [← star_inv, inv_inv, star_val]
      exact transpose_continuous Units.continuous_val
  have hs : Set.MapsTo f (special : Set L) (special : Set L) := by
    intro g hg
    change (↑(star (g⁻¹)) : M).det = 1
    rw [star_val, Matrix.det_transpose]
    exact special.inv_mem hg
  intro g hg
  change f g ∈ (ambient : Set L)
  change g ∈ (ambient : Set L) at hg
  rw [show (ambient : Set L) = connectedComponentIn (special : Set L) 1 from
    component_set special] at hg ⊢
  have he : f 1 = 1 := by simp [f]
  rw [← he]
  have hp : IsPreconnected (connectedComponentIn (special : Set L) 1) :=
    isPreconnected_connectedComponentIn
  have hs₂ : Set.image f (connectedComponentIn (special : Set L) 1) ⊆ (special : Set L) := by
    rintro _ ⟨u, hu, rfl⟩
    exact hs (connectedComponentIn_subset _ _ hu)
  exact (hp.image f hf.continuousOn).subset_connectedComponentIn
    ⟨1, mem_connectedComponentIn special.one_mem, rfl⟩ hs₂ ⟨g, hg, rfl⟩

private theorem middle_semisimple : IsConnectedSemisimple middle :=
  ⟨middle_closed, component_connected _, fun N hn _ _ hs =>
    solvable_normal_trivial middle middle_det rotation_mem_middle N hn hs⟩

private theorem ambient_semisimple : IsConnectedSemisimple ambient :=
  ⟨component_closed special_closed, component_connected _, fun N hn _ _ hs =>
    solvable_normal_trivial ambient ambient_det
      (fun k a b h => middle_le_ambient (rotation_mem_middle k a b h)) N hn hs⟩

private theorem bottom_semisimple : IsConnectedSemisimple (⊥ : Subgroup L) := by
  have hset : ((⊥ : Subgroup L) : Set L) = {1} := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hset]
    exact isClosed_singleton
  · rw [hset]
    exact isConnected_singleton
  · intro N _ _ _ _
    exact (Subgroup.eq_bot_iff_forall N).mpr fun x _ => Subtype.ext x.property

private theorem bottom_stable : IsCartanStable (⊥ : Subgroup L) := by
  intro g hg
  have he : g = 1 := hg
  simp [he]

private theorem bottom_centralizer (H : Subgroup L) :
    Subgroup.centralizer ((⊥ : Subgroup L) : Set L) ⊓ H = H := by
  ext g
  simp [Subgroup.mem_centralizer_iff]

private theorem centralizer_middle_trivial :
    Subgroup.centralizer (middle : Set L) ⊓ ambient = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro g hg
  let A : M := g
  have h (k : Fin 3) (a b : ℝ) (ha : a ^ 2 + b ^ 2 = 1) (i j : Fin 3) :
      (spin k a b * A) i j = (A * spin k a b) i j := by
    exact congrArg (fun x : L => (x : M) i j) (Subgroup.mem_centralizer_iff.mp hg.1
      (coordinateRotation k a b ha) (rotation_mem_middle k a b ha))
  have h01 := h 2 (-1) 0 (by norm_num) 0 1
  have h10 := h 2 (-1) 0 (by norm_num) 1 0
  have h02 := h 0 (-1) 0 (by norm_num) 0 2
  have h20 := h 0 (-1) 0 (by norm_num) 2 0
  have h12 := h 0 (-1) 0 (by norm_num) 1 2
  have h21 := h 0 (-1) 0 (by norm_num) 2 1
  have h00 := h 0 0 1 (by norm_num) 0 1
  have h11 := h 2 0 1 (by norm_num) 1 2
  simp only [mul_entry] at h01 h10 h02 h20 h12 h21 h00 h11
  norm_num [spin, fin01, fin02, fin10, fin12, fin20, fin21] at h01 h10 h02 h20 h12 h21 h00 h11
  have z01 : A 0 1 = 0 := by linarith only [h01]
  have z10 : A 1 0 = 0 := by linarith only [h10]
  have z02 : A 0 2 = 0 := by linarith only [h02]
  have z20 : A 2 0 = 0 := by linarith only [h20]
  have z12 : A 1 2 = 0 := by linarith only [h12]
  have z21 : A 2 1 = 0 := by linarith only [h21]
  have d1 : A 1 1 = A 0 0 := by linarith only [h00]
  have d2 : A 2 2 = A 0 0 := by linarith only [h00, h11]
  apply Units.ext
  exact scalar_det_one (ambient_det g hg.2) ⟨A 0 0, by
    change A = A 0 0 • (1 : M)
    ext i j
    rcases fin_three_cases i with rfl | rfl | rfl <;>
        rcases fin_three_cases j with rfl | rfl | rfl <;>
      simp [Matrix.one_apply, fin01, fin02, fin10, fin12, fin20, fin21, z01, z10, z02, z20, z12, z21, d1, d2]⟩

private noncomputable def diagonalCurveMatrix (t : ℝ) : M :=
  diagonal fun i => if i = 0 then Real.exp t else if i = 1 then Real.exp (-t) else 1

private theorem diagonalCurve_mul (t : ℝ) :
    diagonalCurveMatrix t * diagonalCurveMatrix (-t) = 1 := by
  rw [diagonalCurveMatrix, diagonalCurveMatrix, Matrix.diagonal_mul_diagonal]
  ext i j
  rcases fin_three_cases i with rfl | rfl | rfl <;>
        rcases fin_three_cases j with rfl | rfl | rfl <;>
    norm_num [Matrix.diagonal_apply, Matrix.one_apply, fin01, fin02, fin10, fin12, fin20, fin21, ← Real.exp_add]

private noncomputable def diagonalCurve (t : ℝ) : L :=
  ⟨diagonalCurveMatrix t, diagonalCurveMatrix (-t), diagonalCurve_mul t,
    by simpa only [neg_neg] using diagonalCurve_mul (-t)⟩

private theorem diagonalCurve_mem (t : ℝ) : diagonalCurve t ∈ ambient := by
  have hc : Continuous diagonalCurveMatrix := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    simp only [diagonalCurveMatrix, Matrix.diagonal_apply]
    split_ifs <;> fun_prop
  have hf : Continuous diagonalCurve :=
    Units.continuous_iff.mpr ⟨hc, hc.comp continuous_neg⟩
  have h0 : diagonalCurve 0 = 1 := by
    apply Units.ext
    change diagonalCurveMatrix 0 = 1
    ext i j
    simp [diagonalCurveMatrix, Matrix.diagonal_apply, Matrix.one_apply]
  have hs (u : ℝ) : diagonalCurve u ∈ special := by
    change (diagonalCurveMatrix u).det = 1
    rw [diagonalCurveMatrix, Matrix.det_diagonal, Fin.prod_univ_three]
    norm_num [fin01, fin10, fin20, fin21, ← Real.exp_add]
  exact component_mem hf h0 hs t

private theorem ambient_not_compact : ¬ IsCompact (ambient : Set L) := by
  intro h
  let f (g : L) : ℝ := (g : M) 0 0
  have hv : Continuous (fun g : L => (g : M)) := Units.continuous_val
  have hf : Continuous f := (continuous_apply_apply 0 0).comp hv
  obtain ⟨b, hb⟩ := h.bddAbove_image hf.continuousOn
  have hm : f (diagonalCurve b) ∈ f '' (ambient : Set L) :=
    ⟨diagonalCurve b, diagonalCurve_mem b, rfl⟩
  have he : f (diagonalCurve b) = Real.exp b := by
    change diagonalCurveMatrix b 0 0 = Real.exp b
    simp [diagonalCurveMatrix]
  have hle := hb hm
  rw [he] at hle
  linarith only [hle, Real.add_one_le_exp b]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_40589.main) := by
  intro h
  have h₁ : HasCompactCentralizer (⊥ : Subgroup L) middle := by
    rw [HasCompactCentralizer, bottom_centralizer]
    exact middle_compact
  have h₂ : HasCompactCentralizer middle ambient := by
    rw [HasCompactCentralizer, centralizer_middle_trivial]
    exact isCompact_singleton
  have hc := h 3 ⊥ middle ambient bot_le middle_le_ambient ambient_algebraic
    bottom_semisimple middle_semisimple ambient_semisimple bottom_stable middle_stable
    ambient_stable h₁ h₂
  rw [HasCompactCentralizer, bottom_centralizer] at hc
  exact ambient_not_compact hc
