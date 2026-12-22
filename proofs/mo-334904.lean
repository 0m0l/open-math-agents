import OMAStatements.S_mo_334904

open OMA.S_mo_334904
open scoped Manifold ContDiff

namespace OMA.Mo334904

noncomputable section

private abbrev Torus := Circle × Circle
private abbrev CircleModel := EuclideanSpace ℝ (Fin 1)
private abbrev TorusModel := CircleModel × CircleModel
private instance torusChartedSpace : ChartedSpace TorusModel Torus :=
  inferInstanceAs (ChartedSpace (ModelProd CircleModel CircleModel) Torus)

private abbrev torusI := 𝓘(ℝ, TorusModel)
private abbrev TorusAut := SmoothAut (G := Torus) torusI

private theorem torusModel_prod : torusI = (𝓡 1).prod (𝓡 1) :=
  modelWithCornersSelf_prod

private instance circleLieGroupSmooth : LieGroup (𝓡 1) ∞ Circle :=
  LieGroup.of_le (I := 𝓡 1) (n := ω) le_top

private instance torusLieGroup : LieGroup torusI ∞ Torus := by
  rw [torusModel_prod]
  exact Prod.instLieGroup

private theorem torus_inner_bot : innerSubgroup (G := Torus) torusI = ⊥ := by
  apply le_antisymm _ bot_le
  rintro _ ⟨g, rfl⟩
  change innerAut torusI g = 1
  apply Subtype.ext
  apply MulEquiv.ext
  intro x
  change g * x * g⁻¹ = x
  simp [mul_assoc]

private theorem circle_re_le_one (z : Circle) : (z : ℂ).re ≤ 1 := by
  have hz := Circle.normSq_coe z
  rw [Complex.normSq_apply] at hz
  nlinarith [sq_nonneg (z : ℂ).im, sq_nonneg ((z : ℂ).re - 1)]

/-- No nontrivial cyclic subgroup lies in the open right semicircle. -/
private theorem circle_eq_one_of_pow_re_pos (z : Circle)
    (h : ∀ n : ℕ, 0 < ((z ^ n : Circle) : ℂ).re) : z = 1 := by
  let δ := 1 - (z : ℂ).re
  have hδ : 0 ≤ δ := sub_nonneg.mpr (circle_re_le_one z)
  have hdouble (w : Circle) (hw : 0 ≤ (w : ℂ).re) :
      2 * (1 - (w : ℂ).re) ≤ 1 - ((w ^ 2 : Circle) : ℂ).re := by
    have hn := Circle.normSq_coe w
    rw [Complex.normSq_apply] at hn
    have hw' := circle_re_le_one w
    rw [Circle.coe_pow, pow_two, Complex.mul_re]
    nlinarith [mul_nonneg hw (sub_nonneg.mpr hw')]
  have hgrow (n : ℕ) :
      (n + 1 : ℝ) * δ ≤ 1 - ((z ^ (2 ^ n) : Circle) : ℂ).re := by
    induction n with
    | zero => simp [δ]
    | succ n ih =>
      rw [pow_succ (2 : ℕ), pow_mul, Nat.cast_succ]
      have hd := hdouble (z ^ (2 ^ n)) (h (2 ^ n)).le
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith [mul_nonneg hn hδ]
  have hre : (z : ℂ).re = 1 := by
    by_contra hn
    have hp : 0 < δ := lt_of_le_of_ne hδ (by intro hzero; exact hn (by dsimp [δ] at hzero; linarith))
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    have hlarge := (div_lt_iff₀ hp).mp hn
    have hsmall := h (2 ^ n)
    linarith [hgrow n]
  have hz := Circle.normSq_coe z
  rw [Complex.normSq_apply, hre] at hz
  apply Circle.ext
  apply Complex.ext
  · exact hre
  · change (z : ℂ).im = 0
    nlinarith

private def rightHalf : Set Circle := {z | 0 < (z : ℂ).re}

private theorem rightHalf_open : IsOpen rightHalf :=
  isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)

private theorem torus_inner_open : IsOpen (innerSubgroup (G := Torus) torusI : Set TorusAut) := by
  let U : Set Torus := rightHalf ×ˢ rightHalf
  let W : Set C(Torus, Torus) := {f | Set.range f ⊆ U}
  have hW : IsOpen W :=
    ContinuousMap.isOpen_setOfPred_range_subset (rightHalf_open.prod rightHalf_open)
  let displacement : TorusAut → C(Torus, Torus) := fun f => autMap torusI f / ContinuousMap.id Torus
  have hc : Continuous displacement :=
    (continuous_induced_dom : Continuous (autMap (G := Torus) torusI)).div' continuous_const
  convert hW.preimage hc using 1
  ext f
  rw [torus_inner_bot, Subgroup.coe_bot]
  change f = 1 ↔ Set.range (displacement f) ⊆ U
  constructor
  · rintro rfl
    rintro _ ⟨x, rfl⟩
    change x / x ∈ U
    simp [U, rightHalf]
  · intro hf
    apply Subtype.ext
    apply MulEquiv.ext
    intro x
    change f.val x = x
    let d : Torus := f.val x / x
    have hd (n : ℕ) : d ^ n ∈ U := by
      have hm := hf (Set.mem_range_self (x ^ n))
      change (f.val (x ^ n) / x ^ n) ∈ U at hm
      rw [map_pow, ← div_pow] at hm
      exact hm
    have h₁ : d.1 = 1 := circle_eq_one_of_pow_re_pos d.1 fun n => (hd n).1
    have h₂ : d.2 = 1 := circle_eq_one_of_pow_re_pos d.2 fun n => (hd n).2
    exact div_eq_one.mp (Prod.ext h₁ h₂)

private def angle : Circle := Circle.exp (Real.sqrt 2 * (2 * Real.pi))

private theorem angle_pow_eq_one {n : ℤ} (h : angle ^ n = 1) : n = 0 := by
  by_contra hn
  rw [angle, ← Circle.exp_intCast_mul, Circle.exp_eq_one] at h
  obtain ⟨k, hk⟩ := h
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hπ : 2 * Real.pi ≠ 0 := by positivity
  have he : Real.sqrt 2 = (k : ℝ) / n := by
    apply (eq_div_iff hn').2
    apply mul_right_cancel₀ hπ
    calc
      Real.sqrt 2 * (n : ℝ) * (2 * Real.pi) =
          (n : ℝ) * (Real.sqrt 2 * (2 * Real.pi)) := by ring
      _ = _ := hk
  exact irrational_sqrt_two.ne_rational k n he

private def latticePoint (p : ℤ × ℤ) : Torus := (angle ^ p.1, angle ^ p.2)

private theorem latticePoint_injective : Function.Injective latticePoint := by
  have hi : Function.Injective (fun n : ℤ => angle ^ n) := by
    intro a b hab
    apply sub_eq_zero.mp
    apply angle_pow_eq_one
    change angle ^ a = angle ^ b at hab
    rw [zpow_sub, hab, mul_inv_cancel]
  intro p q hpq
  exact Prod.ext (hi (congrArg Prod.fst hpq)) (hi (congrArg Prod.snd hpq))

private def shearEquiv (k : ℕ) : MulAut Torus where
  toFun p := (p.1 * p.2 ^ k, p.2)
  invFun p := (p.1 / p.2 ^ k, p.2)
  left_inv p := Prod.ext (by change p.1 * p.2 ^ k / p.2 ^ k = p.1; simp) rfl
  right_inv p := Prod.ext (by change p.1 / p.2 ^ k * p.2 ^ k = p.1; simp) rfl
  map_mul' p q := by
    apply Prod.ext
    · change (p.1 * q.1) * (p.2 * q.2) ^ k = (p.1 * p.2 ^ k) * (q.1 * q.2 ^ k)
      rw [mul_pow]
      ac_rfl
    · rfl

private def shear (k : ℕ) : TorusAut :=
  ⟨shearEquiv k, by
    change ContMDiff torusI torusI ∞ (fun p : Torus => (p.1 * p.2 ^ k, p.2)) ∧
      ContMDiff torusI torusI ∞ (fun p : Torus => (p.1 / p.2 ^ k, p.2))
    rw [torusModel_prod]
    exact ⟨(contMDiff_fst.mul (contMDiff_snd.pow k)).prodMk contMDiff_snd,
      (contMDiff_fst.div (contMDiff_snd.pow k)).prodMk contMDiff_snd⟩⟩

private def swapAut : TorusAut := ⟨MulEquiv.prodComm, by
  change ContMDiff torusI torusI ∞ (@Prod.swap Circle Circle) ∧
    ContMDiff torusI torusI ∞ (@Prod.swap Circle Circle)
  rw [torusModel_prod]
  exact ⟨contMDiff_snd.prodMk contMDiff_fst, contMDiff_snd.prodMk contMDiff_fst⟩⟩

private theorem shear_point (k : ℕ) (p : ℤ × ℤ) :
    (shear k).val (latticePoint p) = latticePoint (p.1 + (k : ℤ) * p.2, p.2) := by
  apply Prod.ext
  · change angle ^ p.1 * (angle ^ p.2) ^ k = angle ^ (p.1 + (k : ℤ) * p.2)
    rw [zpow_add, mul_comm (k : ℤ), zpow_mul, zpow_natCast]
  · rfl

private theorem shear_inv_point (k : ℕ) (p : ℤ × ℤ) :
    ((shear k)⁻¹ : TorusAut).val (latticePoint p) = latticePoint (p.1 - (k : ℤ) * p.2, p.2) := by
  apply Prod.ext
  · change angle ^ p.1 / (angle ^ p.2) ^ k = angle ^ (p.1 - (k : ℤ) * p.2)
    rw [zpow_sub, mul_comm (k : ℤ), zpow_mul, zpow_natCast, div_eq_mul_inv]
  · rfl

private def latticeAut : Subgroup TorusAut where
  carrier := {f | Set.MapsTo f.val (Set.range latticePoint) (Set.range latticePoint) ∧
    Set.MapsTo (f⁻¹ : TorusAut).val (Set.range latticePoint) (Set.range latticePoint)}
  one_mem' := ⟨fun _ hx => hx, fun _ hx => hx⟩
  mul_mem' hf hg := ⟨hf.1.comp hg.1, hg.2.comp hf.2⟩
  inv_mem' {f} hf := ⟨hf.2, by simpa only [inv_inv] using hf.1⟩

private def latticeShear (k : ℕ) : latticeAut :=
  ⟨shear k, ⟨by rintro _ ⟨p, rfl⟩; rw [shear_point]; exact Set.mem_range_self _,
    by rintro _ ⟨p, rfl⟩; rw [shear_inv_point]; exact Set.mem_range_self _⟩⟩

private def latticeSwap : latticeAut :=
  ⟨swapAut, ⟨by rintro _ ⟨p, rfl⟩; exact ⟨p.swap, rfl⟩,
    by rintro _ ⟨p, rfl⟩; exact ⟨p.swap, rfl⟩⟩⟩

/-- Coordinates relative to a chosen representative of each right coset. -/
private def rightCoord {K : Type*} [Group K] (H : Subgroup K) (g : K) : H := by
  let q := Quotient.mk (QuotientGroup.rightRel H) g
  exact ⟨g * q.out⁻¹, QuotientGroup.rightRel_apply.mp (Quotient.exact (Quotient.out_eq q))⟩

private theorem rightCoord_mul {K : Type*} [Group K] {H : Subgroup K} (a : H) (g : K) :
    rightCoord H (a.val * g) = a * rightCoord H g := by
  have he : Quotient.mk (QuotientGroup.rightRel H) g =
      Quotient.mk (QuotientGroup.rightRel H) (a.val * g) :=
    Quotient.sound (QuotientGroup.rightRel_apply.mpr (by simp [mul_assoc]))
  apply Subtype.ext
  change (a.val * g) * (Quotient.mk (QuotientGroup.rightRel H) (a.val * g)).out⁻¹ =
    a.val * (g * (Quotient.mk (QuotientGroup.rightRel H) g).out⁻¹)
  rw [← he, mul_assoc]

private theorem coords_exist (g : TorusAut) :
    ∃ p, latticePoint p = (rightCoord latticeAut g).val.val (latticePoint (1, 0)) :=
  (rightCoord latticeAut g).property.1 (Set.mem_range_self (1, 0))

/-- The nonzero lattice vector obtained by applying the subgroup factor to the first basis vector. -/
private def coords (g : TorusAut) : ℤ × ℤ := Classical.choose (coords_exist g)

private theorem coords_spec (g : TorusAut) :
    latticePoint (coords g) = (rightCoord latticeAut g).val.val (latticePoint (1, 0)) :=
  Classical.choose_spec (coords_exist g)

private theorem coords_ne_zero (g : TorusAut) : coords g ≠ (0, 0) := by
  intro h
  have hc := (coords_spec g).symm
  rw [h] at hc
  have hz : latticePoint (0, 0) = 1 := by
    change (angle ^ (0 : ℤ), angle ^ (0 : ℤ)) = (1, 1)
    simp
  have he : ((1, 0) : ℤ × ℤ) = (0, 0) := by
    apply latticePoint_injective
    apply (rightCoord latticeAut g).val.val.injective
    rw [hz, map_one]
    exact hc.trans hz
  exact (by decide : ((1, 0) : ℤ × ℤ) ≠ (0, 0)) he

private theorem coords_mul (a : latticeAut) (g : TorusAut) :
    latticePoint (coords (a.val * g)) = a.val.val (latticePoint (coords g)) := by
  rw [coords_spec (a.val * g), rightCoord_mul, coords_spec g]
  rfl

private theorem coords_shear (k : ℕ) (g : TorusAut) :
    coords (shear k * g) = ((coords g).1 + (k : ℤ) * (coords g).2, (coords g).2) :=
  latticePoint_injective ((coords_mul (latticeShear k) g).trans (shear_point k (coords g)))

private theorem coords_swap (g : TorusAut) : coords (swapAut * g) = (coords g).swap :=
  latticePoint_injective (coords_mul latticeSwap g)

private theorem shear_separated {x y j k : ℤ} (hy : y ≠ 0) (hjk : 3 ≤ |j - k|)
    (hj : |x + j * y| ≤ |y|) (hk : |x + k * y| ≤ |y|) : False := by
  have hd : |(x + j * y) - (x + k * y)| ≤ |x + j*y| + |x + k*y| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (x + j * y) (0 : ℤ) (x + k * y)
  rw [show (x + j*y) - (x + k*y) = (j - k) * y by ring, abs_mul] at hd
  have hl := mul_le_mul_of_nonneg_right hjk (abs_nonneg y)
  have hp := abs_pos.mpr hy
  omega

private theorem shear_scale :
    ∀ j k : Fin 3, j ≠ k → (3 : ℤ) ≤ |3 * (j.val : ℤ) - 3 * (k.val : ℤ)| := by decide

open scoped Pointwise

/-- Three horizontal shears separate one cone, and the swap sends its complement into the cone. -/
private theorem torus_aut_not_amenable : ¬ DiscreteAmenable TorusAut := by
  classical
  rintro ⟨μ, hOne, hPos, hAdd, hInv⟩
  let A : Set TorusAut := {g | |(coords g).1| ≤ |(coords g).2|}
  have hThird (S : Set TorusAut) (hS : S ⊆ A) : 3 * μ S ≤ 1 := by
    let F : Fin 3 → Set TorusAut := fun j => (fun g => shear (3 * j.val) * g) ⁻¹' S
    have hDisj : Pairwise fun j k => Disjoint (F j) (F k) := by
      intro j k hjk
      rw [Set.disjoint_left]
      intro g hj hk
      have hj' := hS hj
      have hk' := hS hk
      change |(coords (shear (3 * j.val) * g)).1| ≤ |(coords (shear (3 * j.val) * g)).2| at hj'
      change |(coords (shear (3 * k.val) * g)).1| ≤ |(coords (shear (3 * k.val) * g)).2| at hk'
      rw [coords_shear] at hj' hk'
      push_cast at hj' hk'
      have hy : (coords g).2 ≠ 0 := by
        intro hy
        simp [hy] at hj'
        exact coords_ne_zero g (Prod.ext (by simpa using hj') hy)
      exact shear_separated hy (shear_scale j k hjk) hj' hk'
    have h01 : Disjoint (F 0) (F 1) := hDisj (by decide)
    have h012 : Disjoint (F 0 ∪ F 1) (F 2) :=
      Set.disjoint_union_left.mpr ⟨hDisj (by decide), hDisj (by decide)⟩
    have hF (j : Fin 3) : μ (F j) = μ S := hInv _ _
    let U := (F 0 ∪ F 1) ∪ F 2
    have hMass : μ U = μ S + μ S + μ S := by
      simp only [U, hAdd _ _ h012, hAdd _ _ h01, hF]
    have hTotal := hAdd U Uᶜ disjoint_compl_right
    rw [Set.union_compl_self, hOne, hMass] at hTotal
    linarith [hPos Uᶜ]
  let B := (fun g => swapAut * g) ⁻¹' Aᶜ
  have hB : B ⊆ A := by
    intro g hg
    change ¬ (|(coords (swapAut * g)).1| ≤ |(coords (swapAut * g)).2|) at hg
    rw [coords_swap] at hg
    exact le_of_lt (lt_of_not_ge hg)
  have hb := hThird B hB
  change 3 * μ ((fun g => swapAut * g) ⁻¹' Aᶜ) ≤ 1 at hb
  rw [hInv] at hb
  have hTotal := hAdd A Aᶜ disjoint_compl_right
  rw [Set.union_compl_self, hOne] at hTotal
  linarith [hThird A (Set.Subset.refl A)]

private theorem amenable_image {K L : Type*} [Group K] [Group L] (f : K →* L)
    (hf : Function.Surjective f) : DiscreteAmenable K → DiscreteAmenable L := by
  rintro ⟨μ, hOne, hPos, hAdd, hInv⟩
  refine ⟨fun S => μ (f ⁻¹' S), by simpa using hOne, fun _ => hPos _, ?_, ?_⟩
  · intro S T h
    exact hAdd _ _ (h.preimage f)
  · intro a S
    obtain ⟨g, rfl⟩ := hf a
    convert hInv g (f ⁻¹' S) using 2
    ext x
    simp [map_mul]

private theorem torus_outer_not_amenable :
    ¬ DiscreteAmenable (Outer (G := Torus) torusI) := by
  let f : Outer (G := Torus) torusI →* TorusAut :=
    QuotientGroup.lift (innerSubgroup torusI) (MonoidHom.id TorusAut) (by rw [torus_inner_bot]; exact bot_le)
  have hf : Function.Surjective f := fun g => ⟨QuotientGroup.mk' (innerSubgroup torusI) g, rfl⟩
  exact fun h => torus_aut_not_amenable (amenable_image f hf h)

end

end OMA.Mo334904

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334904.main) := by
  intro h
  exact OMA.Mo334904.torus_outer_not_amenable
    ((h OMA.Mo334904.TorusModel OMA.Mo334904.Torus).2.2 OMA.Mo334904.torus_inner_open)
