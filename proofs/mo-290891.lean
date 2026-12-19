import OMAStatements.S_mo_290891

namespace OMA.S_mo_290891
open Matrix Filter
open scoped ContDiff Matrix Topology

-- The two transverse directions are warped on disjoint half-spaces.
noncomputable def a (t : ℝ) : ℝ := 1 + expNegInvGlue (t - 1)
noncomputable def b (t : ℝ) : ℝ := a (-t)
noncomputable def w (t : ℝ) : Fin 4 → ℝ := ![1, a t, b t, 1]
noncomputable def wp (t : ℝ) : Fin 4 → ℝ := ![0, deriv a t, deriv b t, 0]
lemma a_smooth : ContDiff ℝ ∞ a :=
  contDiff_const.add (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const))
lemma b_smooth : ContDiff ℝ ∞ b := a_smooth.comp contDiff_id.neg
lemma w_smooth (j : Fin 4) : ContDiff ℝ ∞ (fun t => w t j) := by
  fin_cases j
  · exact contDiff_const
  · exact a_smooth
  · exact b_smooth
  · exact contDiff_const
lemma w_pos (t : ℝ) (j : Fin 4) : 0 < w t j := by
  have ha (s : ℝ) : 0 < a s := by unfold a; linarith [expNegInvGlue.nonneg (s - 1)]
  fin_cases j
  · exact zero_lt_one
  · exact ha t
  · exact ha (-t)
  · exact zero_lt_one
lemma wn (t : ℝ) (j : Fin 4) : w t j ≠ 0 := (w_pos t j).ne'
lemma w_der (t : ℝ) (j : Fin 4) : HasDerivAt (fun s => w s j) (wp t j) t := by
  fin_cases j
  · exact hasDerivAt_const t 1
  · exact (a_smooth.differentiable (by simp) t).hasDerivAt
  · exact (b_smooth.differentiable (by simp) t).hasDerivAt
  · exact hasDerivAt_const t 1
lemma a_one {t : ℝ} (ht : t ≤ 1) : a t = 1 := by
  simp [a, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr ht)]
lemma da_zero {t : ℝ} (ht : t < 1) : deriv a t = 0 := by
  have h : a =ᶠ[𝓝 t] (fun _ => (1 : ℝ)) :=
    Filter.mem_of_superset (Iio_mem_nhds ht) (fun r hr => a_one (le_of_lt hr))
  exact (hasDerivAt_const t (1 : ℝ) |>.congr_of_eventuallyEq h).deriv
lemma db_zero {t : ℝ} (ht : -1 < t) : deriv b t = 0 := by
  have h : b =ᶠ[𝓝 t] (fun _ => (1 : ℝ)) :=
    Filter.mem_of_superset (Ioi_mem_nhds ht) (fun r (hr : -1 < r) => a_one (by linarith))
  exact (hasDerivAt_const t (1 : ℝ) |>.congr_of_eventuallyEq h).deriv
lemma nonzero_der {f : ℝ → ℝ} (hf : Differentiable ℝ f) {r s : ℝ} (hne : f r ≠ f s) :
    ∃ t, deriv f t ≠ 0 := by
  by_contra! h
  exact hne (Convex.is_const_of_fderivWithin_eq_zero (convex_univ : Convex ℝ (Set.univ : Set ℝ))
    hf.differentiableOn (fun x _ => by rw [fderivWithin_univ, (hf x).hasDerivAt.hasFDerivAt.fderiv, h]; simp)
    (Set.mem_univ r) (Set.mem_univ s))
lemma a_ne : a 2 ≠ a 0 := by
  rw [a_one (by norm_num : (0 : ℝ) ≤ 1)]
  unfold a
  linarith [expNegInvGlue.pos_of_pos (by norm_num : (0 : ℝ) < 2 - 1)]
lemma wp_one : ∃ t, wp t 1 ≠ 0 := nonzero_der (a_smooth.differentiable (by simp)) a_ne
lemma wp_two : ∃ t, wp t 2 ≠ 0 := by
  exact nonzero_der (b_smooth.differentiable (by simp)) (r := -2) (s := 0) (by simpa [b] using a_ne)
lemma wp_zero (i : Fin 4) : wp 0 i = 0 := by
  fin_cases i
  · rfl
  · exact da_zero (by norm_num)
  · exact db_zero (by norm_num)
  · rfl

noncomputable def e (i : Fin 4) : R4 := Pi.single i 1
noncomputable def path (x : R4) (i : Fin 4) (s : ℝ) : R4 := x + s • e i
noncomputable abbrev cd := coordDerivative Set.univ
lemma path_der (x : R4) (i : Fin 4) (s : ℝ) : HasDerivAt (path x i) (e i) s := by
  have h := ((hasDerivAt_id s).smul_const (e i)).const_add x
  change HasDerivAt (fun r : ℝ => x + r • e i) ((1 : ℝ) • e i) s at h
  rwa [one_smul] at h
lemma path_zero (x : R4) (i : Fin 4) : path x i 0 = x := by simp [path]
lemma line_der {F : R4 → Mat4} (x : R4) (i j k : Fin 4) (s : ℝ)
    (h : DifferentiableAt ℝ (fun y => F y j k) (path x i s)) :
    HasDerivAt (fun r => F (path x i r) j k) (cd F (path x i s) i j k) s := by
  simpa [cd, coordDerivative, e, Function.comp_def] using
    h.hasFDerivAt.comp_hasDerivAt s (path_der x i s)
lemma const_line {F : R4 → Mat4} (x : R4) (i : Fin 4)
    (hF : ∀ j k, Differentiable ℝ (fun y => F y j k))
    (h : ∀ s : ℝ, cd F (path x i s) i = 0) (s : ℝ) : F (path x i s) = F x := by
  ext j k
  have h0 (r : ℝ) : HasDerivAt (fun z => F (path x i z) j k) 0 r := by
    simpa only [h, Matrix.zero_apply] using line_der x i j k r (hF j k _)
  have hm : (fun z => F (path x i z) j k) s = (fun z => F (path x i z) j k) 0 := by
    exact Convex.is_const_of_fderivWithin_eq_zero (convex_univ : Convex ℝ (Set.univ : Set ℝ))
      (fun r _ => (h0 r).differentiableAt.differentiableWithinAt)
      (fun r _ => by rw [fderivWithin_univ, (h0 r).hasFDerivAt.fderiv]; simp)
      (Set.mem_univ s) (Set.mem_univ 0)
  simpa only [path_zero] using hm
noncomputable def ds (i : Fin 4) : ℝ := e i 0
lemma line_w (x : R4) (i j : Fin 4) (s : ℝ) :
    HasDerivAt (fun r => w (path x i r 0) j) (wp (path x i s 0) j * ds i) s := by
  have h : HasDerivAt (fun r => path x i r 0) (ds i) s := by
    simpa [path, ds, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      ((hasDerivAt_id s).mul_const (ds i)).const_add (x 0)
  exact (w_der _ _).comp s h
lemma wc (j : Fin 4) : ContDiff ℝ ∞ (fun x : R4 => w (x 0) j) :=
  (w_smooth j).comp (contDiff_apply ℝ ℝ 0)

noncomputable def D (t : ℝ) : Mat4 := diagonal (w t)
noncomputable def E (t : ℝ) : Mat4 := diagonal (fun j => (w t j)⁻¹)
noncomputable def g (x : R4) : Mat4 := diagonal (fun j => w (x 0) j ^ 2)
lemma g_smooth (j k : Fin 4) : ContDiff ℝ ∞ (fun x => g x j k) := by
  by_cases h : j = k
  · subst k; simpa [g] using (wc j).pow 2
  · simpa [g, diagonal_apply_ne _ h] using (contDiff_const : ContDiff ℝ ∞ (fun _ : R4 => (0 : ℝ)))
lemma g_pos (x : R4) : (g x).PosDef := PosDef.diagonal (fun j => pow_pos (w_pos (x 0) j) _)
lemma g_split (x : R4) : g x = D (x 0) * D (x 0) := by simp [g, D, diagonal_mul_diagonal, pow_two]
@[simp] lemma de (t : ℝ) : D t * E t = 1 := by
  simp [D, E, diagonal_mul_diagonal, wn, diagonal_one]
@[simp] lemma ed (t : ℝ) : E t * D t = 1 := by
  simp [D, E, diagonal_mul_diagonal, wn, diagonal_one]
lemma g_inv (x : R4) : (g x)⁻¹ = E (x 0) * E (x 0) := by
  apply Matrix.inv_eq_left_inv
  rw [g_split, mul_assoc, ← mul_assoc (E (x 0)) (D (x 0)) (D (x 0))]
  simp
lemma dg (x : R4) (i j k : Fin 4) :
    cd g x i j k = if j = k then 2 * w (x 0) j * wp (x 0) j * ds i else 0 := by
  have hl := line_der x i j k 0 ((g_smooth j k).differentiable (by simp) _)
  simp only [path_zero] at hl
  rw [← hl.deriv]
  by_cases h : j = k
  · subst k
    have hh := ((line_w x i j 0).mul (line_w x i j 0)).deriv
    change deriv (fun r => w (path x i r 0) j * w (path x i r 0) j) 0 = _ at hh
    simp only [path_zero] at hh
    simp only [g, diagonal_apply_eq, pow_two, if_pos trivial]
    rw [hh]
    ring
  · simp [g, h]
noncomputable def A (i : Fin 4) : Mat4 := of fun j k =>
  (if j = i ∧ k = 0 then 1 else 0) - (if j = 0 ∧ k = i then 1 else 0)
noncomputable def T (t : ℝ) (i : Fin 4) : Mat4 := diagonal (fun j => wp t j * ds i / w t j)
noncomputable def B (t : ℝ) (i : Fin 4) : Mat4 := wp t i • A i
set_option maxHeartbeats 1500000 in
lemma conn (x : R4) (i : Fin 4) :
    leviCivitaMatrix g x i = E (x 0) * (T (x 0) i + B (x 0) i) * D (x 0) := by
  have ha : a (x 0) ≠ 0 := wn (x 0) 1
  have hb : b (x 0) ≠ 0 := wn (x 0) 2
  ext j k
  unfold leviCivitaMatrix
  simp only [g_inv, D, E, diagonal_mul_diagonal, diagonal_mul, dg, of_apply,
    mul_diagonal, Matrix.add_apply, T, B, Matrix.smul_apply, A]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [w, wp, ds, e, Pi.single_apply, Matrix.diagonal, Fin.ext_iff, smul_eq_mul] <;>
    field_simp [ha, hb]

-- In the orthonormal frame the connection matrices are just B.
noncomputable def N (J : R4 → Mat4) (x : R4) : Mat4 := D (x 0) * J x * E (x 0)
lemma N_smooth (J : R4 → Mat4) (hJ : ∀ j k, ContDiff ℝ ∞ (fun x => J x j k)) (j k : Fin 4) :
    ContDiff ℝ ∞ (fun x => N J x j k) := by
  simpa only [N, D, E, mul_diagonal, diagonal_mul, Pi.inv_apply] using
    ((wc j).mul (hJ j k)).mul ((wc k).inv (fun x => wn (x 0) k))
lemma frame_der (J : R4 → Mat4) (hJ : ∀ j k, ContDiff ℝ ∞ (fun x => J x j k))
    (x : R4) (i : Fin 4) :
    D (x 0) * cd J x i * E (x 0) =
      cd (N J) x i - T (x 0) i * N J x + N J x * T (x 0) i := by
  ext j k
  have h1 := line_der (F := J) x i j k 0 ((hJ j k).differentiable (by simp) _)
  have h2 := line_der (F := N J) x i j k 0 ((N_smooth J hJ j k).differentiable (by simp) _)
  have h3 := ((line_w x i j 0).mul h1).mul ((line_w x i k 0).inv (wn _ _))
  simp only [N, D, E, mul_diagonal, diagonal_mul] at h2
  have hh := h2.unique h3
  simp only [Pi.inv_apply, Pi.mul_apply, path_zero] at hh
  simp only [N, D, E, T, Matrix.add_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, hh]
  field_simp [wn]
  ring

lemma frame_eq (J : R4 → Mat4) (hJ : ∀ j k, ContDiff ℝ ∞ (fun x => J x j k))
    (x : R4) (i : Fin 4) :
    (cd J x i + leviCivitaMatrix g x i * J x - J x * leviCivitaMatrix g x i = 0) ↔
    (cd (N J) x i + B (x 0) i * N J x - N J x * B (x 0) i = 0) := by
  let Y := cd J x i + leviCivitaMatrix g x i * J x - J x * leviCivitaMatrix g x i
  have h1 : D (x 0) * (leviCivitaMatrix g x i * J x) * E (x 0) =
      (T (x 0) i + B (x 0) i) * N J x := by
    simp [conn, N, ← mul_assoc]
  have h2 : D (x 0) * (J x * leviCivitaMatrix g x i) * E (x 0) =
      N J x * (T (x 0) i + B (x 0) i) := by
    simp [conn, N, mul_assoc]
  have h : D (x 0) * Y * E (x 0) = cd (N J) x i + B (x 0) i * N J x - N J x * B (x 0) i := by
    simp only [Y, mul_sub, mul_add, sub_mul, add_mul, h1, h2, frame_der J hJ]
    noncomm_ring
  change Y = 0 ↔ _
  rw [← h]
  constructor
  · intro hh
    simp [hh]
  · intro hh
    calc
      Y = (E (x 0) * D (x 0)) * Y * (E (x 0) * D (x 0)) := by simp
      _ = E (x 0) * (D (x 0) * Y * E (x 0)) * D (x 0) := by simp only [mul_assoc]
      _ = 0 := by simp [hh]

lemma conjugate_sq (L C R : Mat4) (hLR : L * R = 1) (hRL : R * L = 1) (h : C * C = -1) :
    (L * C * R) * (L * C * R) = -1 := by
  calc
    _ = L * (C * (R * L) * C) * R := by simp only [mul_assoc]
    _ = -1 := by simp [hRL, h, hLR]

noncomputable def F (C : Mat4) (x : R4) : Mat4 := E (x 0) * C * D (x 0)
lemma F_smooth (C : Mat4) (j k : Fin 4) : ContDiff ℝ ∞ (fun x => F C x j k) := by
  simpa only [F, D, E, mul_diagonal, diagonal_mul, Pi.inv_apply] using
    (((wc j).inv (fun x => wn (x 0) j)).mul (contDiff_const (c := C j k))).mul (wc k)
lemma N_F (C : Mat4) : N (F C) = fun _ => C := by
  funext x
  calc
    N (F C) x = ((D (x 0) * E (x 0)) * C) * (D (x 0) * E (x 0)) := by
      simp only [N, F, mul_assoc]
    _ = C := by simp
lemma F_orth (C : Mat4) (hC : C.transpose * C = 1) (x : R4) :
    (F C x).transpose * g x * F C x = g x := by
  calc
    _ = D (x 0) * (C.transpose * ((E (x 0) * D (x 0)) * (D (x 0) * E (x 0))) * C) * D (x 0) := by
      simp only [F, g_split, transpose_mul, D, E, diagonal_transpose, mul_assoc]
    _ = g x := by simp [hC, g_split]
lemma local_of_constant (C : Mat4) (hC : C * C = -1) (ho : C.transpose * C = 1)
    (U : Set R4) (hU : IsOpen U) (hc : ∀ x ∈ U, ∀ i, B (x 0) i * C = C * B (x 0) i) :
    HasParallelComplexStructure g U := by
  refine ⟨F C, fun j k => (F_smooth C j k).contDiffOn, fun x hx => ⟨?_, F_orth C ho x, ?_⟩⟩
  · exact conjugate_sq _ _ _ (ed _) (de _) hC
  · intro i
    have hd : coordDerivative U (F C) x i = cd (F C) x i := by
      ext j k
      simp [coordDerivative, fderivWithin_of_isOpen hU hx]
    rw [hd, frame_eq _ (F_smooth C), N_F]
    have hz : cd (fun _ => C) x i = 0 := by ext j k; simp [coordDerivative]
    rw [hz, zero_add, hc x hx i, sub_self]

noncomputable def C₁ : Mat4 := !![0,-1,0,0;1,0,0,0;0,0,0,-1;0,0,1,0]
noncomputable def C₂ : Mat4 := !![0,0,-1,0;0,0,0,-1;1,0,0,0;0,1,0,0]
lemma c1_sq : C₁ * C₁ = -1 := by
  ext j k; fin_cases j <;> fin_cases k <;> norm_num [C₁, mul_apply, Fin.sum_univ_succ, one_apply]
lemma c2_sq : C₂ * C₂ = -1 := by
  ext j k; fin_cases j <;> fin_cases k <;> norm_num [C₂, mul_apply, Fin.sum_univ_succ, one_apply]
lemma c1_orth : C₁.transpose * C₁ = 1 := by
  ext j k; fin_cases j <;> fin_cases k <;> norm_num [C₁, mul_apply, Fin.sum_univ_succ, one_apply]
lemma c2_orth : C₂.transpose * C₂ = 1 := by
  ext j k; fin_cases j <;> fin_cases k <;> norm_num [C₂, mul_apply, Fin.sum_univ_succ, one_apply]
lemma ac1 : A 1 * C₁ = C₁ * A 1 := by
  ext j k; fin_cases j <;> fin_cases k <;> norm_num [A, C₁, mul_apply, Fin.sum_univ_succ]
lemma ac2 : A 2 * C₂ = C₂ * A 2 := by
  have h2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
  ext j k; fin_cases j <;> fin_cases k <;> norm_num [A, C₂, mul_apply, Fin.sum_univ_succ] <;>
    first | decide | simp [h2]
lemma bc1 {t : ℝ} (ht : -1 < t) (i : Fin 4) : B t i * C₁ = C₁ * B t i := by
  fin_cases i
  · change (0 : ℝ) • A 0 * C₁ = C₁ * ((0 : ℝ) • A 0)
    simp
  · change B t 1 * C₁ = C₁ * B t 1
    rw [B, smul_mul_assoc, mul_smul_comm, ac1]
  · change deriv b t • A 2 * C₁ = C₁ * (deriv b t • A 2)
    simp [db_zero ht]
  · change (0 : ℝ) • A 3 * C₁ = C₁ * ((0 : ℝ) • A 3)
    simp
lemma bc2 {t : ℝ} (ht : t < 1) (i : Fin 4) : B t i * C₂ = C₂ * B t i := by
  fin_cases i
  · change (0 : ℝ) • A 0 * C₂ = C₂ * ((0 : ℝ) • A 0)
    simp
  · change deriv a t • A 1 * C₂ = C₂ * (deriv a t • A 1)
    simp [da_zero ht]
  · change B t 2 * C₂ = C₂ * B t 2
    rw [B, smul_mul_assoc, mul_smul_comm, ac2]
  · change (0 : ℝ) • A 3 * C₂ = C₂ * ((0 : ℝ) • A 3)
    simp
lemma local_g (x : R4) : ∃ U : Set R4, IsOpen U ∧ x ∈ U ∧ HasParallelComplexStructure g U := by
  by_cases h : -1 < x 0
  · let U : Set R4 := (fun y : R4 => y 0) ⁻¹' Set.Ioi (-1)
    have hU : IsOpen U := isOpen_Ioi.preimage (continuous_apply 0)
    exact ⟨U, hU, h, local_of_constant C₁ c1_sq c1_orth U hU (fun y hy => bc1 hy)⟩
  · let U : Set R4 := (fun y : R4 => y 0) ⁻¹' Set.Iio 1
    have hU : IsOpen U := isOpen_Iio.preimage (continuous_apply 0)
    have hx : x ∈ U := by change x 0 < 1; linarith
    exact ⟨U, hU, hx, local_of_constant C₂ c2_sq c2_orth U hU (fun y hy => bc2 hy)⟩

lemma obstruction (K : Mat4) (h1 : A 1 * K = K * A 1) (h2 : A 2 * K = K * A 2)
    (hs : K * K = -1) : False := by
  have h30 := congrArg (fun M : Mat4 => M 3 1) h1
  have h31 := congrArg (fun M : Mat4 => M 3 0) h1
  have h32 := congrArg (fun M : Mat4 => M 3 0) h2
  simp [A, mul_apply] at h30 h31 h32
  have h33 := congrArg (fun M : Mat4 => M 3 3) hs
  norm_num [mul_apply, Fin.sum_univ_succ, one_apply, h30, h31.symm, h32.symm] at h33
  change K 3 3 * K 3 3 = -1 at h33
  nlinarith [sq_nonneg (K 3 3)]

lemma not_global : ¬ HasParallelComplexStructure g Set.univ := by
  rintro ⟨J, hJ, h⟩
  have hJs (j k : Fin 4) : ContDiff ℝ ∞ (fun x => J x j k) := contDiffOn_univ.mp (hJ j k)
  let K := N J
  have hK (j k : Fin 4) : Differentiable ℝ (fun x => K x j k) :=
    (N_smooth J hJs j k).differentiable (by simp)
  have hp (x : R4) (i : Fin 4) : cd K x i + B (x 0) i * K x - K x * B (x 0) i = 0 :=
    (frame_eq J hJs x i).mp ((h x (Set.mem_univ x)).2.2 i)
  have hV (x : R4) (s : ℝ) : K (path x 0 s) = K x := by
    apply const_line x 0 hK
    intro r
    have hz (t : ℝ) : B t 0 = 0 := zero_smul ℝ (A 0)
    simpa [hz] using hp (path x 0 r) 0
  -- Translate the flat transverse lines at height zero to any height.
  have hc (i : Fin 4) (hi : ds i = 0) (t : ℝ) (ht : wp t i ≠ 0) : A i * K 0 = K 0 * A i := by
    have hH (r : ℝ) : K (path 0 i r) = K 0 := by
      apply const_line 0 i hK
      intro s
      have hi' : e i 0 = 0 := hi
      have hz : path 0 i s 0 = 0 := by simp [path, Pi.smul_apply, hi']
      simpa [hz, B, wp_zero] using hp (path 0 i s) i
    let p := path 0 0 t
    have hline (r : ℝ) : K (path p i r) = K 0 := by
      have hpath : path p i r = path (path 0 i r) 0 t := by simp [p, path, add_comm]
      rw [hpath, hV, hH]
    have hd : cd K p i = 0 := by
      ext j k
      have hl := line_der (F := K) p i j k 0 (hK j k _)
      simp only [hline, path_zero] at hl
      exact hl.unique (hasDerivAt_const 0 (K 0 j k))
    have hp0 : p 0 = t := by simp [p, path, e, Pi.smul_apply]
    have he : B t i * K 0 = K 0 * B t i := by
      apply sub_eq_zero.mp
      simpa [hd, hp0, show K p = K 0 from hV 0 t] using hp p i
    have hs := congrArg (fun M : Mat4 => (wp t i)⁻¹ • M) he
    simpa [B, smul_mul_assoc, mul_smul_comm, smul_smul, ht] using hs
  obtain ⟨t, ht⟩ := wp_one
  obtain ⟨s, hs⟩ := wp_two
  apply obstruction (K 0) (hc 1 (by simp [ds, e]) t ht)
    (hc 2 (by norm_num [ds, e, Pi.single_apply, Fin.ext_iff]) s hs)
  exact conjugate_sq _ _ _ (de _) (ed _) (h 0 (Set.mem_univ 0)).1

end OMA.S_mo_290891

open OMA.S_mo_290891 in
theorem OMA.solution : type_of% @OMA.S_mo_290891.main := by
  exact ⟨g, g_smooth, g_pos, local_g, not_global⟩
