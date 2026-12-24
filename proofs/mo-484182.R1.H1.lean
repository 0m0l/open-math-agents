import OMAReductions.R_mo_484182_R1

-- Credit: @bigdegenenergy

open Set MvPolynomial OMA.S_mo_484182
open scoped BigOperators

private abbrev V := Fin 4 → ℝ

private theorem scale_ne {c : ℝ} (hc : c ≠ 0) {x : V} (hx : x ≠ 0) : c • x ≠ 0 :=
  smul_ne_zero hc hx

private def proj (e : V ≃ₗ[ℝ] V) (x : NZVec) : RP3 :=
  Quotient.mk rpSetoid ⟨e x.val, fun h => x.property (e.injective (h.trans e.map_zero.symm))⟩

private theorem proj_cont (e : V ≃ₗ[ℝ] V) : Continuous (proj e) := by
  apply continuous_quot_mk.comp
  exact (e.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _

private theorem proj_scale (e : V ≃ₗ[ℝ] V) (x : NZVec) {c : ℝ} (hc : c ≠ 0) :
    proj e x = proj e ⟨c • x.val, scale_ne hc x.property⟩ := by
  apply Quotient.sound
  exact ⟨c, hc, fun i => by simp [proj, map_smul, Pi.smul_apply, smul_eq_mul]⟩

private def cone (e : V ≃ₗ[ℝ] V) (T : Set V) : Set RP3 :=
  proj e '' {x : NZVec | x.val ∈ T}

private theorem cone_eq (e : V ≃ₗ[ℝ] V) (T : Set V) (P : MvPolynomial (Fin 4) ℝ)
    (h : ∀ x, x ∈ T ↔ eval (e x) P = 0)
    (hs : ∀ (c : ℝ) (x : V), x ∈ T → c • x ∈ T) : cone e T = realZeroSet P := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩ y hy
    obtain ⟨c, _, hc⟩ := Quotient.exact hy.symm
    have hy' : y.val = e (c • x.val) := by
      funext i
      simpa [proj, map_smul, Pi.smul_apply, smul_eq_mul] using hc i
    rw [hy']
    exact (h _).mp (hs _ _ hx)
  · intro hq
    obtain ⟨y, rfl⟩ := Quotient.mk_surjective q
    have hne : e.symm y.val ≠ 0 := fun hz => y.property (by simpa using congrArg e hz)
    have he : proj e ⟨e.symm y.val, hne⟩ = Quotient.mk rpSetoid y := by
      apply congrArg (Quotient.mk rpSetoid)
      exact Subtype.ext (e.apply_symm_apply _)
    exact ⟨⟨e.symm y.val, hne⟩, (h _).mpr (by simpa using hq y rfl), he⟩

-- Every point can be joined to the same projective point by a segment, after
-- choosing the sign of its representative so that the segment avoids zero.
private theorem cone_star (e : V ≃ₗ[ℝ] V) {T : Set V} {a : V} {j : Fin 4}
    (ha : a ∈ T) (hj : 0 < a j) (hn : ∀ x ∈ T, (-1 : ℝ) • x ∈ T)
    (hs : ∀ x ∈ T, ∀ t ∈ Icc (0 : ℝ) 1, (1-t) • x + t • a ∈ T) :
    IsPreconnected (cone e T) := by
  let a' : NZVec := ⟨a, fun h => hj.ne' (congrFun h j)⟩
  refine isPreconnected_of_forall (proj e a') ?_
  rintro q ⟨x, hx, rfl⟩
  have path (y : NZVec) (hy : y.val ∈ T) (hyj : 0 ≤ y.val j) :
      ∃ s ⊆ cone e T, proj e a' ∈ s ∧ proj e y ∈ s ∧ IsPreconnected s := by
    let f (t : Icc (0 : ℝ) 1) : V := (1-t.val) • y.val + t.val • a
    have hf (t : Icc (0 : ℝ) 1) : f t ≠ 0 := by
      by_cases ht : t.val = 0
      · simpa [f, ht] using y.property
      · have ht' : 0 < t.val := lt_of_le_of_ne t.property.1 (Ne.symm ht)
        have ht1 := t.property.2
        have hp : 0 < f t j := by
          change 0 < (1-t.val) * y.val j + t.val * a j
          exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1) hyj) (mul_pos ht' hj)
        exact fun h => hp.ne' (congrFun h j)
    let g (t : Icc (0 : ℝ) 1) := proj e ⟨f t, hf t⟩
    have hg : Continuous g := (proj_cont e).comp (Continuous.subtype_mk (by
      dsimp [f]
      fun_prop) _)
    have hI : IsPreconnected (Icc (0 : ℝ) 1) := isPreconnected_Icc
    letI : PreconnectedSpace (Icc (0 : ℝ) 1) := isPreconnected_iff_preconnectedSpace.mp hI
    refine ⟨range g, ?_, ?_, ?_, isPreconnected_range hg⟩
    · rintro q ⟨t, rfl⟩
      exact ⟨⟨f t, hf t⟩, hs _ hy _ t.property, rfl⟩
    · refine ⟨⟨1, by simp⟩, congrArg (proj e) (Subtype.ext ?_)⟩
      simp [f, a']
    · refine ⟨⟨0, by simp⟩, congrArg (proj e) (Subtype.ext ?_)⟩
      simp [f]
  by_cases hp : 0 ≤ x.val j
  · exact path x hx hp
  · have he := proj_scale e x (c := -1) (by norm_num)
    rw [he]
    exact path _ (hn _ hx) (by simpa using (le_of_lt (lt_of_not_ge hp) : x.val j ≤ 0))

private theorem eval_euler {P : MvPolynomial (Fin 4) ℝ} {n : ℕ} (h : P.IsHomogeneous n)
    (x : V) : (∑ i, x i * eval x (pderiv i P)) = (n : ℝ) * eval x P := by
  simpa [map_sum, nsmul_eq_mul] using congrArg (eval x) h.sum_X_mul_pderiv

private theorem eval_linear {P : MvPolynomial (Fin 4) ℝ} (h : P.IsHomogeneous 1) (x : V) :
    eval x P = ∑ i, x i * (pderiv i P).coeff 0 := by
  have hc (i : Fin 4) : eval x (pderiv i P) = (pderiv i P).coeff 0 := by
    have he := totalDegree_eq_zero_iff_eq_C.mp
      ((totalDegree_zero_iff_isHomogeneous (p := pderiv i P)).mpr h.pderiv)
    exact (congrArg (eval x) he).trans (eval_C _)
  simpa only [hc, Nat.cast_one, one_mul] using (eval_euler h x).symm

private noncomputable def lin (P : MvPolynomial (Fin 4) ℝ) : V →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i * (pderiv i P).coeff 0
  map_add' x y := by simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem linear_case {P : MvPolynomial (Fin 4) ℝ} (h : P.IsHomogeneous 1) :
    IsPreconnected (realZeroSet P) := by
  let T : Set V := {x | lin P x = 0}
  let e : V ≃ₗ[ℝ] V := LinearEquiv.refl ℝ V
  have hs (c : ℝ) (x : V) (hx : x ∈ T) : c • x ∈ T := by
    change lin P x = 0 at hx
    change lin P (c • x) = 0
    simp [hx]
  rw [← cone_eq e T P (fun x => by change lin P x = 0 ↔ eval x P = 0; rw [eval_linear h]; rfl) hs]
  by_cases hn : (cone e T).Nonempty
  · obtain ⟨_, x, hx, rfl⟩ := hn
    have : ∃ j, x.val j ≠ 0 := by
      by_contra! h0
      exact x.property (funext h0)
    obtain ⟨j, hj⟩ := this
    have aux (a : V) (ha : a ∈ T) (hj : 0 < a j) : IsPreconnected (cone e T) := by
      refine cone_star e ha hj (hs (-1)) ?_
      intro y hy t _
      change lin P y = 0 at hy
      change lin P a = 0 at ha
      change lin P ((1-t) • y + t • a) = 0
      simp [hy, ha]
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · exact aux ((-1 : ℝ) • x.val) (hs _ _ hx) (by simpa using hlt)
    · exact aux x.val hx hgt
  · rw [Set.not_nonempty_iff_eq_empty.mp hn]
    exact isPreconnected_empty

private noncomputable def quad (P : MvPolynomial (Fin 4) ℝ) : QuadraticForm ℝ V :=
  Matrix.toQuadraticForm' (Matrix.of (fun i j => (pderiv j (pderiv i P)).coeff 0))

private theorem eval_quad {P : MvPolynomial (Fin 4) ℝ} (h : P.IsHomogeneous 2) (x : V) :
    quad P x = 2 * eval x P := by
  rw [show (2 : ℝ) * eval x P = ∑ i, x i * eval x (pderiv i P) by simpa using (eval_euler h x).symm]
  simp_rw [quad, Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply', dotProduct, Matrix.mulVec]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_linear (h.pderiv (i := i))]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

private noncomputable def energy {ι : Type} [Fintype ι] (u : ι → ℝ) : ℝ := ∑ i, u i ^ 2

private theorem energy_scale {ι : Type} [Fintype ι] (c : ℝ) (u : ι → ℝ) :
    energy (c • u) = c ^ 2 * energy u := by
  simp [energy, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private theorem energy_zero {ι : Type} [Fintype ι] {u : ι → ℝ} (h : energy u = 0) : u = 0 := by
  have H := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (u i))).mp h
  funext i
  exact mul_self_eq_zero.mp (by simpa [pow_two] using H i (Finset.mem_univ i))

private def unitSet (ι : Type) [Fintype ι] : Set (ι → ℝ) := {u | energy u = 1}

private theorem unit_preconnected (ι : Type) [Fintype ι] (h : 1 < Fintype.card ι) :
    IsPreconnected (unitSet ι) := by
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ ι) :=
    Module.one_lt_rank_of_one_lt_finrank (by simpa [finrank_euclideanSpace] using h)
  have H := isPreconnected_sphere hr (0 : EuclideanSpace ℝ ι) 1
  let e := EuclideanSpace.equiv ι ℝ
  have hm (v : EuclideanSpace ℝ ι) : v ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↔
      e v ∈ unitSet ι := by
    rw [Metric.mem_sphere, dist_zero_right]
    change ‖v‖ = 1 ↔ (∑ i, v i ^ 2) = 1
    rw [← EuclideanSpace.real_norm_sq_eq]
    constructor <;> intro he <;> nlinarith [norm_nonneg v]
  have he : e '' Metric.sphere (0 : EuclideanSpace ℝ ι) 1 = unitSet ι := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (hm v).mp hv
    · intro hu
      exact ⟨e.symm u, (hm _).mpr (by simpa using hu), by simp⟩
  rw [← he]
  exact H.image _ e.continuous.continuousOn

private def patch (ι : Type) [Fintype ι] : Set (ι → ℝ) :=
  if 1 < Fintype.card ι then unitSet ι else {1}

private theorem patch_preconnected (ι : Type) [Fintype ι] : IsPreconnected (patch ι) := by
  unfold patch
  split_ifs with h
  · exact unit_preconnected ι h
  · exact isPreconnected_singleton

private theorem patch_unit {ι : Type} [Fintype ι] [Nonempty ι] {u : ι → ℝ}
    (h : u ∈ patch ι) : energy u = 1 := by
  unfold patch at h
  split_ifs at h with hc
  · exact h
  · have he : Fintype.card ι = 1 := by have := Fintype.card_pos (α := ι); omega
    rw [Set.mem_singleton_iff.mp h]
    simp [energy, he]

private theorem sign_patch {ι : Type} [Fintype ι] {u : ι → ℝ} (hu : energy u = 1) :
    ∃ c : ℝ, c ^ 2 = 1 ∧ c • u ∈ patch ι := by
  by_cases h : 1 < Fintype.card ι
  · exact ⟨1, by norm_num, by simpa [patch, h, unitSet] using hu⟩
  · haveI : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hn : Nonempty ι := by
      by_contra! hn
      letI : IsEmpty ι := hn
      simp [energy] at hu
    letI : Unique ι := uniqueOfSubsingleton (Classical.choice hn)
    have he : u default ^ 2 = 1 := by simpa [energy, Fintype.sum_unique] using hu
    refine ⟨u default, he, ?_⟩
    simp only [patch, if_neg h, Set.mem_singleton_iff]
    funext i
    have hi : i = default := Subsingleton.elim _ _
    subst i
    simpa [Pi.smul_apply, smul_eq_mul, pow_two] using he

private def glue (p : Fin 4 → Prop) [DecidablePred p]
    (uv : ({i // p i} → ℝ) × ({i // ¬ p i} → ℝ)) : V :=
  fun i => if h : p i then uv.1 ⟨i,h⟩ else uv.2 ⟨i,h⟩

private theorem glue_cont (p : Fin 4 → Prop) [DecidablePred p] : Continuous (glue p) := by
  apply continuous_pi
  intro i
  by_cases hi : p i
  · simpa [glue, hi, Function.comp_def] using (continuous_apply (⟨i,hi⟩ : {i // p i})).comp continuous_fst
  · simpa [glue, hi, Function.comp_def] using (continuous_apply (⟨i,hi⟩ : {i // ¬p i})).comp continuous_snd

private def balanced (p : Fin 4 → Prop) [DecidablePred p] : Set V :=
  {x | energy (fun i : {i // p i} => x i) = energy (fun i : {i // ¬ p i} => x i)}

private theorem balanced_preconnected (e : V ≃ₗ[ℝ] V) (p : Fin 4 → Prop) [DecidablePred p] :
    IsPreconnected (cone e (balanced p)) := by
  let A := {i // p i}
  let B := {i // ¬ p i}
  have both (x : NZVec) (hx : x.val ∈ balanced p) :
      0 < energy (fun i : A => x.val i) ∧ 0 < energy (fun i : B => x.val i) := by
    change energy (fun i : A => x.val i) = energy (fun i : B => x.val i) at hx
    suffices h : 0 < energy (fun i : A => x.val i) from ⟨h, hx ▸ h⟩
    apply lt_of_le_of_ne (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    intro h0
    have hA := energy_zero h0.symm
    have hB := energy_zero (hx.symm.trans h0.symm)
    apply x.property
    funext i
    by_cases hi : p i
    · exact congrFun hA ⟨i,hi⟩
    · exact congrFun hB ⟨i,hi⟩
  by_cases hn : (cone e (balanced p)).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hn]
    exact isPreconnected_empty
  obtain ⟨_, x, hx, rfl⟩ := hn
  obtain ⟨hA, hB⟩ := both x hx
  haveI : Nonempty A := by
    by_contra! hh
    letI : IsEmpty A := hh
    simp [energy] at hA
  haveI : Nonempty B := by
    by_contra! hh
    letI : IsEmpty B := hh
    simp [energy] at hB
  have hc : Fintype.card A + Fintype.card B = 4 := by
    have h := Fintype.card_subtype_compl p
    change Fintype.card B = Fintype.card (Fin 4) - Fintype.card A at h
    have hle : Fintype.card A ≤ Fintype.card (Fin 4) := Fintype.card_le_of_injective _ Subtype.val_injective
    simp at h hle
    omega
  let S := patch A ×ˢ patch B
  have hS : IsPreconnected S := (patch_preconnected A).prod (patch_preconnected B)
  have ng (uv : S) : glue p uv.val ≠ 0 := by
    intro hz
    have hg : uv.val.1 = 0 := by
      funext i
      simpa [glue, i.property] using congrFun hz i.val
    have h := patch_unit uv.property.1
    simp [hg, energy] at h
  let f (uv : S) : RP3 := proj e ⟨glue p uv.val, ng uv⟩
  have hf : Continuous f := (proj_cont e).comp (((glue_cont p).comp continuous_subtype_val).subtype_mk _)
  have he : Set.range f = cone e (balanced p) := by
    ext q
    constructor
    · rintro ⟨uv, rfl⟩
      refine ⟨⟨glue p uv.val, ng uv⟩, ?_, rfl⟩
      change energy (fun i : A => glue p uv.val i) = energy (fun i : B => glue p uv.val i)
      have h1 : (fun i : A => glue p uv.val i) = uv.val.1 := by
        funext i
        exact dif_pos i.property
      have h2 : (fun i : B => glue p uv.val i) = uv.val.2 := by
        funext i
        exact dif_neg i.property
      rw [h1, h2, patch_unit uv.property.1, patch_unit uv.property.2]
    · rintro ⟨y, hy, rfl⟩
      let a : A → ℝ := fun i => y.val i
      let b : B → ℝ := fun i => y.val i
      have hab : energy a = energy b := hy
      have hpos : 0 < energy a := (both y hy).1
      let t := (Real.sqrt (energy a))⁻¹
      have ht : t ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hpos).ne'
      have ha : energy (t • a) = 1 := by
        rw [energy_scale, show t ^ 2 = (energy a)⁻¹ by
          rw [show t = (Real.sqrt (energy a))⁻¹ from rfl, inv_pow, Real.sq_sqrt hpos.le], inv_mul_cancel₀ hpos.ne']
      have hb : energy (t • b) = 1 := by rwa [energy_scale, ← hab, ← energy_scale]
      have hs : ∃ c : ℝ, c ^ 2 = 1 ∧ c • (t • a) ∈ patch A ∧ c • (t • b) ∈ patch B := by
        by_cases h : 1 < Fintype.card A
        · obtain ⟨c, hc', hcb⟩ := sign_patch hb
          exact ⟨c, hc', by simp [patch, h, unitSet, energy_scale, hc', ha], hcb⟩
        · have h' : 1 < Fintype.card B := by omega
          obtain ⟨c, hc', hca⟩ := sign_patch ha
          exact ⟨c, hc', hca, by simp [patch, h', unitSet, energy_scale, hc', hb]⟩
      obtain ⟨c, hc', hca, hcb⟩ := hs
      have hct : c * t ≠ 0 := mul_ne_zero (by intro hh; simp [hh] at hc') ht
      refine ⟨⟨(c • (t • a), c • (t • b)), hca, hcb⟩, ?_⟩
      rw [proj_scale e y hct]
      apply congrArg (proj e)
      apply Subtype.ext
      funext i
      by_cases hi : p i <;> simp [glue, f, a, b, hi, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [← he]
  letI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  exact isPreconnected_range hf

private noncomputable def diag (w : Fin 4 → ℝ) (x : V) : ℝ := ∑ i, w i * x i ^ 2

private theorem diag_scale (w : Fin 4 → ℝ) (c : ℝ) (x : V) :
    diag w (c • x) = c ^ 2 * diag w x := by
  simp only [diag, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem diag_preconnected (e : V ≃ₗ[ℝ] V) (w : Fin 4 → ℝ)
    (hw : ∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) :
    IsPreconnected (cone e {x | diag w x = 0}) := by
  classical
  by_cases hz : ∃ j, w j = 0
  · obtain ⟨j, hj⟩ := hz
    let a : V := fun i => if i = j then 1 else 0
    have ha (c t : ℝ) (x : V) : diag w (c • x + t • a) = diag w (c • x) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i = j
      · subst i; simp [hj]
      · simp [a, hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have ha' : diag w a = 0 := by simpa [diag] using ha 0 1 0
    refine cone_star e (T := {x | diag w x = 0}) (j := j) ha' (by simp [a]) ?_ ?_
    · intro x hx
      change diag w x = 0 at hx
      show diag w ((-1 : ℝ) • x) = 0
      rw [diag_scale, hx, mul_zero]
    · intro x hx t _
      change diag w x = 0 at hx
      show diag w ((1-t) • x + t • a) = 0
      rw [ha, diag_scale, hx, mul_zero]
  · let p : Fin 4 → Prop := fun i => w i = 1
    have hp (i) (hi : ¬ p i) : w i = -1 := (hw i).resolve_right fun h =>
      h.elim (fun h0 => hz ⟨i,h0⟩) hi
    have he (x : V) : diag w x = energy (fun i : {i // p i} => x i) -
        energy (fun i : {i // ¬p i} => x i) := by
      unfold diag energy
      rw [← Fintype.sum_subtype_add_sum_subtype p (fun i => w i * x i ^ 2)]
      have h1 : ∀ i : {i // p i}, w i.val = 1 := fun i => i.property
      have h2 : ∀ i : {i // ¬p i}, w i.val = -1 := fun i => hp _ i.property
      simp only [h1, h2, one_mul, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
    have ht : {x | diag w x = 0} = balanced p := by
      ext x
      change diag w x = 0 ↔ _
      rw [he, sub_eq_zero]
      rfl
    rw [ht]
    exact balanced_preconnected e p

private theorem quad_case {P : MvPolynomial (Fin 4) ℝ} (h : P.IsHomogeneous 2) :
    IsPreconnected (realZeroSet P) := by
  classical
  obtain ⟨w, hw, ⟨E⟩⟩ := (quad P).equivalent_one_zero_neg_one_weighted_sum_squared
  let k : Fin 4 ≃ Fin (Module.finrank ℝ V) := finCongr (by simp [V])
  let w' : Fin 4 → ℝ := fun i => w (k i)
  let J : V ≃ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ k.symm
  let e : V ≃ₗ[ℝ] V := J.trans E.symm.toLinearEquiv
  have he (x : V) : quad P (e x) = diag w' x := by
    rw [show quad P (e x) = QuadraticMap.weightedSumSquares ℝ w (J x) from E.symm.map_app (J x),
      QuadraticMap.weightedSumSquares_apply]
    unfold diag
    refine Fintype.sum_equiv k.symm _ _ ?_
    intro i
    change w i • (x (k.symm i) * x (k.symm i)) = w (k (k.symm i)) * x (k.symm i) ^ 2
    simp [pow_two, smul_eq_mul]
  rw [← cone_eq e {x | diag w' x = 0} P]
  · exact diag_preconnected e w' fun i => hw _
  · intro x
    change diag w' x = 0 ↔ eval (e x) P = 0
    rw [← he, eval_quad h]
    simp
  · intro c x hx
    change diag w' x = 0 at hx
    show diag w' (c • x) = 0
    rw [diag_scale, hx, mul_zero]

theorem OMA.solution : OMA.R_mo_484182_R1.H1 := by
  intro d P hd h
  rcases hd with rfl | rfl
  · exact linear_case h.1
  · exact quad_case h.1
