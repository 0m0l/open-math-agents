import OMAStatements.S_mo_338767

namespace OMA.S_mo_338767

open scoped TensorProduct BigOperators
open Equiv Finset Function

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {W : Type*} [AddCommGroup W] [Module ℂ W]

@[simp] private theorem epsilon_mul (s t : Perm I) :
    epsilon (s * t) = epsilon s * epsilon t := by
  simp [epsilon]

@[simp] private theorem epsilon_one : epsilon (1 : Perm I) = 1 := by
  simp [epsilon]

@[simp] private theorem epsilon_inv (s : Perm I) : epsilon s⁻¹ = epsilon s := by
  simp [epsilon]

private theorem epsilon_sq (s : Perm I) : epsilon s * epsilon s = 1 := by
  calc
    epsilon s * epsilon s = epsilon s⁻¹ * epsilon s := by rw [epsilon_inv]
    _ = 1 := by rw [← epsilon_mul, inv_mul_cancel, epsilon_one]

private theorem epsilon_smul (s : Perm I) (a : ℂ) : s.sign • a = epsilon s * a := by
  simp [epsilon, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul]

-- Coordinate inclusions and projections on the standard tensor factor.
noncomputable def includeAt (i : I) : W →ₗ[ℂ] WithStandard I W :=
  TensorProduct.mk ℂ (I → ℂ) W (Pi.single i 1)

noncomputable def projectAt (i : I) : WithStandard I W →ₗ[ℂ] W :=
  (TensorProduct.lid ℂ W).toLinearMap ∘ₗ TensorProduct.map (LinearMap.proj i) LinearMap.id

omit [Fintype I] [DecidableEq I] in
@[simp] private theorem projectAt_tmul (i : I) (v : I → ℂ) (w : W) :
    projectAt i (v ⊗ₜ[ℂ] w) = v i • w := by
  simp [projectAt]

private theorem sum_include_project :
    (∑ i : I, includeAt (W := W) i ∘ₗ projectAt i) = LinearMap.id := by
  apply TensorProduct.ext'
  intro v w
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, projectAt_tmul, includeAt,
    TensorProduct.mk_apply, TensorProduct.tmul_smul, LinearMap.id_apply]
  simp_rw [TensorProduct.smul_tmul']
  rw [← TensorProduct.sum_tmul]
  congr 1
  ext j
  simp [Pi.single_apply]

noncomputable def put (f : I → I) :
    Power I W →ₗ[ℂ] Power I (WithStandard I W) :=
  PiTensorProduct.map fun i => includeAt (f i)

noncomputable def get (f : I → I) :
    Power I (WithStandard I W) →ₗ[ℂ] Power I W :=
  PiTensorProduct.map fun i => projectAt (f i)

private theorem sum_put_get :
    (∑ f : I → I, put (W := W) f ∘ₗ get f) = LinearMap.id := by
  classical
  have h := (PiTensorProduct.mapMultilinear ℂ
    (fun _ : I => WithStandard I W) (fun _ : I => WithStandard I W)).map_sum
      (fun _ i => includeAt i ∘ₗ projectAt i)
  change PiTensorProduct.map (fun _ : I => ∑ i : I, includeAt i ∘ₗ projectAt i) =
    ∑ f : I → I, PiTensorProduct.map (fun i : I => includeAt (f i) ∘ₗ projectAt (f i)) at h
  simpa only [sum_include_project, PiTensorProduct.map_id, PiTensorProduct.map_comp, put, get]
    using h.symm

private theorem eq_of_get_eq {x y : Power I (WithStandard I W)}
    (h : ∀ f : I → I, get f x = get f y) : x = y := by
  have hx := LinearMap.congr_fun (sum_put_get (I := I) (W := W)) x
  have hy := LinearMap.congr_fun (sum_put_get (I := I) (W := W)) y
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply, h] at hx hy
  exact hx.symm.trans hy

private theorem entry_formula (A : Matrix I I ℂ) (f h : I → I)
    (w : Power I W) :
    get f (actMatrix A (put h w)) = (∏ i, A (f i) (h i)) • w := by
  suffices get f ∘ₗ (actMatrix A ∘ₗ put h) =
      (∏ i, A (f i) (h i)) • (LinearMap.id : Power I W →ₗ[ℂ] _) from
    LinearMap.congr_fun this w
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  simp only [LinearMap.comp_apply, get, actMatrix, put, PiTensorProduct.map_tprod,
    LinearMap.smul_apply, LinearMap.id_apply, includeAt, TensorProduct.mk_apply,
    TensorProduct.map_tmul, projectAt_tmul, Matrix.toLin'_apply, Matrix.mulVec_single_one,
    LinearMap.compMultilinearMap_apply, Matrix.col_apply]
  exact (PiTensorProduct.tprod ℂ).map_smul_univ (fun i => A (f i) (h i)) v

private theorem get_put (f h : I → I) (w : Power I W) :
    get f (put h w) = if f = h then w else 0 := by
  classical
  have hId : actMatrix (W := W) (1 : Matrix I I ℂ) = LinearMap.id := by
    simp [actMatrix, Matrix.toLin'_one, TensorProduct.map_id, PiTensorProduct.map_id]
  have ee := entry_formula (1 : Matrix I I ℂ) f h w
  simp only [hId, LinearMap.id_apply] at ee
  rw [ee]
  split_ifs with he
  · subst h
    simp
  · obtain ⟨i, hi⟩ : ∃ i, f i ≠ h i := by simpa [funext_iff] using he
    have hz : (1 : Matrix I I ℂ) (f i) (h i) = 0 := Matrix.one_apply_ne hi
    have hp : (∏ j : I, (1 : Matrix I I ℂ) (f j) (h j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hz
    rw [hp, zero_smul]

private theorem get_act (A : Matrix I I ℂ) (f : I → I)
    (x : Power I (WithStandard I W)) :
    get f (actMatrix A x) =
      ∑ h : I → I, (∏ i, A (f i) (h i)) • get h x := by
  have h := LinearMap.congr_fun (sum_put_get (I := I) (W := W)) x
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
  conv_lhs => rw [← h]
  simp [map_sum, entry_formula]

-- Insert the alternating tensor of the standard coordinate basis.
noncomputable def detEmbed : Power I W →ₗ[ℂ] Power I (WithStandard I W) :=
  ∑ s : Perm I, epsilon s • put s

private theorem get_detEmbed_nonbijective (f : I → I) (hf : ¬ Bijective f) (w : Power I W) :
    get f (detEmbed w) = 0 := by
  classical
  simp only [detEmbed, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, get_put]
  exact Finset.sum_eq_zero fun s _ => by
    have h : f ≠ ⇑s := fun e => hf (e ▸ s.bijective)
    simp [h]

private theorem get_detEmbed_perm (s : Perm I) (w : Power I W) :
    get s (detEmbed w) = epsilon s • w := by
  classical
  simp only [detEmbed, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, get_put]
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ hts
    have h : (⇑s : I → I) ≠ ⇑t := fun e => hts (Equiv.ext (congrFun e.symm))
    simp [h]
  · simp

private theorem get_detEmbed_id (w : Power I W) :
    get id (detEmbed w) = w := by
  simpa using get_detEmbed_perm (1 : Perm I) w

private theorem detEmbed_fixed (A : Matrix.SpecialLinearGroup I ℂ) (w : Power I W) :
    actMatrix A.val (detEmbed w) = detEmbed w := by
  classical
  apply eq_of_get_eq
  intro f
  have hc : get f (actMatrix A.val (detEmbed w)) =
      (A.val.submatrix f id).det • w := by
    simp only [detEmbed, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
      entry_formula, ← mul_smul, ← Finset.sum_smul]
    rw [← Matrix.det_transpose (A.val.submatrix f id), Matrix.det_apply]
    simp [epsilon_smul]
  rw [hc]
  by_cases hf : Bijective f
  · let s : Perm I := Equiv.ofBijective f hf
    change _ = get s (detEmbed w)
    rw [get_detEmbed_perm]
    change (A.val.submatrix s id).det • w = _
    rw [Matrix.det_permute, A.property, mul_one]
    rfl
  · have hni : ¬ Injective f := fun hi =>
      hf ⟨hi, Finite.injective_iff_surjective.mp hi⟩
    obtain ⟨i, j, hij, hef⟩ : ∃ i j, i ≠ j ∧ f i = f j := by
      simpa [Injective, not_forall, and_comm] using hni
    have hz : (A.val.submatrix f id).det = 0 :=
      Matrix.det_zero_of_row_eq hij (funext fun k => by simp [hef])
    rw [get_detEmbed_nonbijective f hf, hz, zero_smul]

private theorem get_monomial (A : Matrix I I ℂ) (f h : I → I) (d : I → ℂ)
    (hA : ∀ i j, A (f i) j = if j = h i then d i else 0)
    (x : Power I (WithStandard I W)) :
    get f (actMatrix A x) = (∏ i, d i) • get h x := by
  classical
  rw [get_act, Finset.sum_eq_single h]
  · simp [hA]
  · intro k _ hkh
    obtain ⟨i, hi⟩ : ∃ i, k i ≠ h i := by simpa [funext_iff] using hkh
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hA, if_neg hi]), zero_smul]
  · simp

private theorem fixed_iff (x : Power I (WithStandard I W)) :
    x ∈ fixed ↔ ∀ A : Matrix.SpecialLinearGroup I ℂ, actMatrix A.val x = x :=
  Iff.rfl

-- Diagonal invariance forces every coordinate with a missing basis label to vanish.
private theorem get_fixed_nonbijective {x : Power I (WithStandard I W)}
    (hx : x ∈ fixed) (f : I → I) (hf : ¬ Bijective f) : get f x = 0 := by
  have hns : ¬ Surjective f := fun h =>
    hf ⟨Finite.injective_iff_surjective.mpr h, h⟩
  obtain ⟨b, hb⟩ : ∃ b, ∀ i, f i ≠ b := by simpa [Surjective] using hns
  let a := f b
  have hab : a ≠ b := hb b
  let d : I → ℂ := Function.update (fun i => if i = b then (2 : ℂ)⁻¹ else 1) a 2
  have hD : (Matrix.diagonal d).det = 1 := by
    rw [Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ a)]
    rw [Finset.prod_ite_eq_of_mem']
    · norm_num
    · simp [hab.symm]
  let A : Matrix.SpecialLinearGroup I ℂ := ⟨Matrix.diagonal d, hD⟩
  have eq := get_monomial (Matrix.diagonal d) f f (d ∘ f)
    (fun i j => by simp [Matrix.diagonal_apply, eq_comm]) x
  change get f (actMatrix A.val x) = _ at eq
  rw [(fixed_iff x).mp hx A] at eq
  have hd : (∏ i, (d ∘ f) i) = (2 : ℂ) ^ ({i | f i = a} : Finset I).card := by
    simp [d, Function.update_apply, hb, Finset.prod_ite]
  have hk : 0 < ({i | f i = a} : Finset I).card :=
    Finset.card_pos.mpr ⟨b, by simp [a]⟩
  have hne : (2 : ℂ) ^ ({i | f i = a} : Finset I).card ≠ 1 := by
    intro h
    have hreal : (2 : ℝ) ^ ({i | f i = a} : Finset I).card = 1 := by exact_mod_cast h
    exact (ne_of_gt (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (Nat.ne_of_gt hk))) hreal
  have hz : ((2 : ℂ) ^ ({i | f i = a} : Finset I).card - 1) • get f x = 0 := by
    rw [sub_smul, one_smul, ← hd, ← eq, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

private theorem epsilon_pow_odd (s : Perm I) (h : Odd (Fintype.card I)) :
    epsilon s ^ Fintype.card I = epsilon s := by
  obtain ⟨k, hk⟩ := h
  rw [hk, pow_add, pow_mul, pow_two, epsilon_sq, one_pow, one_mul, pow_one]

-- Since the degree is odd, scaling a permutation matrix by its sign gives determinant one.
private theorem get_fixed_perm {x : Power I (WithStandard I W)}
    (hx : x ∈ fixed) (ho : Odd (Fintype.card I)) (s : Perm I) :
    get s x = epsilon s • get id x := by
  have hD : (epsilon s • s.permMatrix ℂ).det = 1 := by
    rw [Matrix.det_smul, epsilon_pow_odd s ho, Matrix.det_permutation]
    exact epsilon_sq s
  let A : Matrix.SpecialLinearGroup I ℂ := ⟨epsilon s • s.permMatrix ℂ, hD⟩
  have eq := get_monomial (epsilon s • s.permMatrix ℂ) id s (fun _ => epsilon s)
    (fun i j => by simp [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, eq_comm]) x
  change get id (actMatrix A.val x) = _ at eq
  rw [(fixed_iff x).mp hx A, Finset.prod_const, Finset.card_univ, epsilon_pow_odd s ho] at eq
  calc
    get s x = epsilon s • (epsilon s • get s x) := by rw [smul_smul, epsilon_sq, one_smul]
    _ = epsilon s • get id x := by rw [← eq]

private theorem detEmbed_get {x : Power I (WithStandard I W)}
    (hx : x ∈ fixed) (ho : Odd (Fintype.card I)) :
    detEmbed (get id x) = x := by
  apply eq_of_get_eq
  intro f
  by_cases hf : Bijective f
  · let s : Perm I := Equiv.ofBijective f hf
    change get s (detEmbed (get id x)) = get s x
    rw [get_detEmbed_perm, get_fixed_perm hx ho]
  · rw [get_detEmbed_nonbijective f hf, get_fixed_nonbijective hx f hf]

omit [Fintype I] [DecidableEq I] in
private theorem get_slot (s : Perm I) (f : I → I)
    (x : Power I (WithStandard I W)) :
    get f (slot s x) = slot s (get (f ∘ s) x) := by
  simpa [get, slot, Function.comp_def] using
    (PiTensorProduct.map_reindex (fun i => projectAt (W := W) (f (s i))) s x)

omit [Fintype I] [DecidableEq I] in
private theorem actW_slot (g : W →ₗ[ℂ] W) (s : Perm I) (x : Power I W) :
    actW g (slot s x) = slot s (actW g x) :=
  PiTensorProduct.map_reindex (fun _ => g) s x

private theorem slot_detEmbed (ho : Odd (Fintype.card I)) (s : Perm I) (w : Power I W) :
    slot s (detEmbed w) = detEmbed (epsilon s • slot s w) := by
  have h : slot s (detEmbed w) ∈ fixed := (fixed_iff _).mpr fun A => by
    change actW (TensorProduct.map A.val.toLin' LinearMap.id) (slot s (detEmbed w)) = _
    rw [actW_slot]
    change slot s (actMatrix A.val (detEmbed w)) = _
    rw [detEmbed_fixed]
  calc
    slot s (detEmbed w) = detEmbed (get id (slot s (detEmbed w))) :=
      (detEmbed_get h ho).symm
    _ = detEmbed (epsilon s • slot s w) := by rw [get_slot]; simp [get_detEmbed_perm]

-- The signed coordinate average intertwines the slot actions on the full powers.
noncomputable def detExtract :
    Power I (WithStandard I W) →ₗ[ℂ] Power I W :=
  ((Fintype.card (Perm I) : ℂ)⁻¹) • ∑ s : Perm I, epsilon s • get s

private theorem detExtract_detEmbed (w : Power I W) : detExtract (detEmbed w) = w := by
  have hc : (Fintype.card (Perm I) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [detExtract, LinearMap.smul_apply, LinearMap.sum_apply, get_detEmbed_perm,
    smul_smul, epsilon_sq, one_smul, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul]

private theorem detExtract_slot (s : Perm I) (x : Power I (WithStandard I W)) :
    detExtract (slot s x) = epsilon s • slot s (detExtract x) := by
  have he (t : Perm I) : epsilon t = epsilon s * epsilon (t * s) := by
    rw [epsilon_mul, ← mul_left_comm, epsilon_sq, mul_one]
  have hs : (∑ t : Perm I, epsilon t • slot s (get (t * s : Perm I) x)) =
      ∑ t : Perm I, (epsilon s * epsilon t) • slot s (get t x) := by
    calc
      _ = ∑ t : Perm I, (epsilon s * epsilon (t * s)) • slot s (get (t * s : Perm I) x) :=
        Finset.sum_congr rfl fun t _ => by rw [← he]
      _ = _ := Equiv.sum_comp (Equiv.mulRight s)
        (fun t => (epsilon s * epsilon t) • slot s (get t x))
  simp only [detExtract, LinearMap.smul_apply, LinearMap.sum_apply,
    get_slot, map_smul, map_sum]
  change _ • (∑ t : Perm I, epsilon t • slot s (get (t * s : Perm I) x)) = _
  rw [hs]
  simp_rw [mul_smul, ← Finset.smul_sum]
  exact smul_comm _ _ _

private theorem flipped_weight (signed : Bool) (s : Perm I) :
    (if signed then epsilon s else 1) * epsilon s =
      (if !signed then epsilon s else 1) := by
  cases signed <;> simp [epsilon_sq]

private theorem symmetrize_detEmbed (ho : Odd (Fintype.card I))
    (label : I → ℕ) (signed : Bool) (w : Power I W) :
    symmetrize label signed (detEmbed w) = detEmbed (symmetrize label (!signed) w) := by
  classical
  simp only [symmetrize, LinearMap.sum_apply, LinearMap.smul_apply, slot_detEmbed ho,
    map_sum, map_smul, smul_smul, flipped_weight]

private theorem detExtract_symmetrize (label : I → ℕ) (signed : Bool)
    (x : Power I (WithStandard I W)) :
    detExtract (symmetrize label signed x) = symmetrize label (!signed) (detExtract x) := by
  classical
  simp only [symmetrize, LinearMap.sum_apply, LinearMap.smul_apply, detExtract_slot,
    map_sum, map_smul, smul_smul, flipped_weight]

private theorem actRight_detEmbed (g : W →ₗ[ℂ] W) (w : Power I W) :
    actRight g (detEmbed w) = detEmbed (actW g w) := by
  have h (f : I → I) : actRight g ∘ₗ put f = put f ∘ₗ actW g := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    simp [actRight, actW, put, includeAt]
  simp only [detEmbed, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro s _
  have he := LinearMap.congr_fun (h s) w
  simp only [LinearMap.comp_apply] at he
  rw [he]

private theorem actW_symmetrize (label : I → ℕ) (signed : Bool)
    (g : W →ₗ[ℂ] W) (x : Power I W) :
    actW g (symmetrize label signed x) = symmetrize label signed (actW g x) := by
  classical
  simp only [symmetrize, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    actW_slot]

private theorem makeEquivariant (m : ℕ) (hm : 0 < m) (W : Type*)
    [AddCommGroup W] [Module ℂ W] :
    ∃ e : horizontal m W ≃ₗ[ℂ] invariantSchur m W,
      ∀ (g : W ≃ₗ[ℂ] W) (x : horizontal m W), ∃ y : horizontal m W,
        (y : Power (Fin (2 * m - 1)) W) = actW g.toLinearMap x ∧
        (e y : Power (Fin (2 * m - 1)) (WithStandard (Fin (2 * m - 1)) W)) =
          actRight g.toLinearMap (e x) := by
  let I := Fin (2 * m - 1)
  let row : I → ℕ := fun i => i.val / 2
  let col : I → ℕ := fun i => i.val % 2
  have ho : Odd (Fintype.card I) := by
    rw [Fintype.card_fin, Nat.odd_iff]
    omega
  have hmem (x : horizontal m W) : detEmbed x.val ∈ invariantSchur m W := by
    refine ⟨?_, (fixed_iff _).mpr fun A => detEmbed_fixed A x.val⟩
    obtain ⟨w, hw⟩ := x.property
    refine ⟨detEmbed w, ?_⟩
    change symmetrize col true (symmetrize row false (detEmbed w)) = detEmbed x.val
    rw [symmetrize_detEmbed ho, symmetrize_detEmbed ho]
    exact congrArg (detEmbed (I := I)) hw
  let F : horizontal m W →ₗ[ℂ] invariantSchur m W :=
    (detEmbed ∘ₗ (horizontal m W).subtype).codRestrict (invariantSchur m W) hmem
  have hi : Injective F := by
    intro x y h
    apply Subtype.ext
    have hc := congrArg (fun z : invariantSchur m W => get id z.val) h
    change get id (detEmbed x.val) = get id (detEmbed y.val) at hc
    simpa [get_detEmbed_id] using hc
  have hs : Surjective F := by
    intro x
    have he : detEmbed (get id x.val) = x.val := detEmbed_get x.property.2 ho
    have hr : detExtract x.val ∈ horizontal m W := by
      obtain ⟨z, hz⟩ := x.property.1
      refine ⟨detExtract z, ?_⟩
      change symmetrize col false (symmetrize row true (detExtract z)) = detExtract x.val
      rw [← hz]
      change _ = detExtract (symmetrize col true (symmetrize row false z))
      rw [detExtract_symmetrize, detExtract_symmetrize]
      rfl
    refine ⟨⟨detExtract x.val, hr⟩, Subtype.ext ?_⟩
    change detEmbed (detExtract x.val) = x.val
    rw [← he, detExtract_detEmbed]
  refine ⟨LinearEquiv.ofBijective F ⟨hi, hs⟩, ?_⟩
  intro g x
  have hg : actW g.toLinearMap x.val ∈ horizontal m W := by
    obtain ⟨w, hw⟩ := x.property
    refine ⟨actW g.toLinearMap w, ?_⟩
    change symmetrize col false (symmetrize row true (actW g.toLinearMap w)) =
      actW g.toLinearMap x.val
    rw [← actW_symmetrize, ← actW_symmetrize]
    exact congrArg (actW g.toLinearMap) hw
  refine ⟨⟨actW g.toLinearMap x.val, hg⟩, rfl, ?_⟩
  exact (actRight_detEmbed g.toLinearMap x.val).symm

end OMA.S_mo_338767

theorem OMA.solution : type_of% @OMA.S_mo_338767.main :=
  OMA.S_mo_338767.makeEquivariant
