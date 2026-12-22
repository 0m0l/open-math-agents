import OMAStatements.S_mo_295949
import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

open OMA.S_mo_295949

namespace OMA.Mo295949Proof

noncomputable section

private def orbitHome {G M : Type*} [Group G] [TopologicalSpace M] [MulAction G M]
    {s t : M → Prop} (f g : M → M) (hf : Continuous f) (hg : Continuous g)
    (fs : ∀ p : Subtype s, t (f p)) (gt : ∀ p : Subtype t, s (g p))
    (gf : ∀ p : Subtype s, g (f p) = p) (fg : ∀ p : Subtype t, f (g p) = p)
    (fe : ∀ (z : G) p, f (z • p) = z • f p)
    (ge : ∀ (z : G) p, g (z • p) = z • g p) :
    Quot (fun p q : Subtype s => ∃ z : G, z • p.val = q.val) ≃ₜ
      Quot (fun p q : Subtype t => ∃ z : G, z • p.val = q.val) := by
  let e : Subtype s ≃ₜ Subtype t :=
    { toFun := fun p => ⟨f p, fs p⟩
      invFun := fun p => ⟨g p, gt p⟩
      left_inv := fun p => Subtype.ext (gf p)
      right_inv := fun p => Subtype.ext (fg p)
      continuous_toFun := (hf.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hg.comp continuous_subtype_val).subtype_mk _ }
  apply Homeomorph.Quot.congr e
  intro p q
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, (fe z p).symm.trans (congrArg f hz)⟩
  · rintro ⟨z, hz⟩
    change z • f p.val = f q.val at hz
    exact ⟨z, by rw [← gf p, ← gf q, ← ge, hz]⟩

private theorem conic {G M E : Type*} [Group G] [TopologicalSpace M]
    [MulAction G M] [AddCommGroup E] [Module ℝ E]
    (H : ConicHamiltonianSpace G M E) (ξ : E) {l : ℝ} (hl : 0 < l) :
    Nonempty (SymplecticReduction G H.μ ξ ≃ₜ SymplecticReduction G H.μ (l • ξ)) := by
  let a : {x : ℝ // 0 < x} := ⟨l ^ H.deg⁻¹, Real.rpow_pos_of_pos hl _⟩
  let b : {x : ℝ // 0 < x} := ⟨a.val⁻¹, inv_pos.mpr a.property⟩
  have ha : a.val ^ H.deg = l := by
    change (l ^ H.deg⁻¹) ^ H.deg = l
    rw [← Real.rpow_mul hl.le, inv_mul_cancel₀ H.deg_pos.ne', Real.rpow_one]
  have hb : b.val ^ H.deg = l⁻¹ := by
    change a.val⁻¹ ^ H.deg = l⁻¹
    rw [Real.inv_rpow a.property.le, ha]
  refine ⟨orbitHome (H.scale a) (H.scale b) (H.scale_continuous a)
    (H.scale_continuous b) ?_ ?_ ?_ ?_ (H.scale_equivariant a) (H.scale_equivariant b)⟩
  · intro p
    rw [H.μ_homog, ha, p.property]
  · intro p
    rw [H.μ_homog, hb, p.property, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
  · intro p
    rw [← H.scale_mul]
    exact (congrArg (fun x => H.scale x p.val)
      (Subtype.ext (inv_mul_cancel₀ a.property.ne'))).trans (H.scale_one p)
  · intro p
    rw [← H.scale_mul]
    exact (congrArg (fun x => H.scale x p.val)
      (Subtype.ext (mul_inv_cancel₀ a.property.ne'))).trans (H.scale_one p)

variable {m r : ℕ} {k : Fin r → ℕ}

private def A (p : WeightedSpace m r k) : ℝ :=
  ∑ i : Fin m, ‖p.1 i‖ ^ 2

private def B (p : WeightedSpace m r k) : ℝ :=
  ∑ j : Fin r, (k j : ℝ) * ‖p.2 j‖ ^ 2

private theorem B_nonneg (p : WeightedSpace m r k) : 0 ≤ B p :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

private def wscale (a b : ℝ) (p : WeightedSpace m r k) : WeightedSpace m r k :=
  (fun i => (a : ℂ) * p.1 i, fun j => (b : ℂ) * p.2 j)

private theorem A_scale (a b : ℝ) (p : WeightedSpace m r k) :
    A (wscale a b p) = a ^ 2 * A p := by
  simp [A, wscale, mul_pow, Finset.mul_sum, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

private theorem B_scale (a b : ℝ) (p : WeightedSpace m r k) :
    B (wscale a b p) = b ^ 2 * B p := by
  simp only [B, wscale, norm_mul, mul_pow, Finset.mul_sum, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem wscale_smul (a b : ℝ) (z : UnitCircle) (p : WeightedSpace m r k) :
    wscale a b (z • p) = z • wscale a b p := by
  apply Prod.ext
  · funext i
    change (a : ℂ) * (z.val⁻¹ * p.1 i) = z.val⁻¹ * ((a : ℂ) * p.1 i)
    ring
  · funext j
    change (b : ℂ) * (z.val ^ k j * p.2 j) = z.val ^ k j * ((b : ℂ) * p.2 j)
    ring

private theorem wscale_cont {a b : WeightedSpace m r k → ℝ}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun p => wscale (a p) (b p) p) := by
  change Continuous (fun p : (Fin m → ℂ) × (Fin r → ℂ) =>
    ((fun i => (a p : ℂ) * p.1 i), (fun j => (b p : ℂ) * p.2 j)))
  fun_prop

private theorem B_cont : Continuous (B : WeightedSpace m r k → ℝ) := by
  change Continuous (fun p : (Fin m → ℂ) × (Fin r → ℂ) =>
    ∑ j : Fin r, (k j : ℝ) * ‖p.2 j‖ ^ 2)
  fun_prop

private theorem B_smul (z : UnitCircle) (p : WeightedSpace m r k) : B (z • p) = B p := by
  unfold B
  apply Finset.sum_congr rfl
  intro j _
  change (k j : ℝ) * ‖z.val ^ k j * p.2 j‖ ^ 2 = (k j : ℝ) * ‖p.2 j‖ ^ 2
  rw [norm_mul, norm_pow, z.property, one_pow, one_mul]

private theorem wscale_cancel (a b c d : ℝ) (p : WeightedSpace m r k)
    (h₁ : a * c = 1) (h₂ : b * d = 1) :
    wscale a b (wscale c d p) = p := by
  apply Prod.ext
  · funext i
    change (a : ℂ) * ((c : ℂ) * p.1 i) = p.1 i
    rw [← mul_assoc, ← Complex.ofReal_mul, h₁, Complex.ofReal_one, one_mul]
  · funext j
    change (b : ℂ) * ((d : ℂ) * p.2 j) = p.2 j
    rw [← mul_assoc, ← Complex.ofReal_mul, h₂, Complex.ofReal_one, one_mul]

private theorem weighted (ξ : ℝ) {l : ℝ} (hl : 0 < l) :
    Nonempty (SymplecticReduction UnitCircle (weightedMomentMap m r k) ξ ≃ₜ
      SymplecticReduction UnitCircle (weightedMomentMap m r k) (l * ξ)) := by
  let a := Real.sqrt l
  have ha : 0 < a := Real.sqrt_pos.2 hl
  have hsq : a ^ 2 = l := Real.sq_sqrt hl.le
  have hm (c : ℝ) (p : WeightedSpace m r k) :
      weightedMomentMap m r k (wscale c c p) = c ^ 2 * weightedMomentMap m r k p := by
    change A (wscale c c p) - B (wscale c c p) = c ^ 2 * (A p - B p)
    rw [A_scale, B_scale, mul_sub]
  refine ⟨orbitHome (wscale a a) (wscale a⁻¹ a⁻¹)
    (wscale_cont continuous_const continuous_const) (wscale_cont continuous_const continuous_const)
    ?_ ?_ ?_ ?_ (wscale_smul a a) (wscale_smul a⁻¹ a⁻¹)⟩
  · intro p
    rw [hm, hsq, p.property]
  · intro p
    rw [hm, p.property, inv_pow, hsq, ← mul_assoc, inv_mul_cancel₀ hl.ne', one_mul]
  · intro p
    exact wscale_cancel _ _ _ _ p.val (inv_mul_cancel₀ ha.ne') (inv_mul_cancel₀ ha.ne')
  · intro p
    exact wscale_cancel _ _ _ _ p.val (mul_inv_cancel₀ ha.ne') (mul_inv_cancel₀ ha.ne')

private theorem bundle {ξ : ℝ} (hξ : 0 < ξ) :
    Nonempty (SymplecticReduction UnitCircle (weightedMomentMap m r k) ξ ≃ₜ
      WeightedBundleQuotient m r k) := by
  let a (p : WeightedSpace m r k) := Real.sqrt (ξ + B p)
  have ha (p) : 0 < a p := Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg hξ (B_nonneg p))
  have hs (p) : a p ^ 2 = ξ + B p :=
    Real.sq_sqrt (add_nonneg hξ.le (B_nonneg p))
  have hc : Continuous a := Real.continuous_sqrt.comp (continuous_const.add B_cont)
  have he (z : UnitCircle) (p : WeightedSpace m r k) : a (z • p) = a p := by
    simp [a, B_smul]
  have hB (c : ℝ) (p : WeightedSpace m r k) : B (wscale c 1 p) = B p := by
    rw [B_scale, one_pow, one_mul]
  have hA (c : ℝ) (p : WeightedSpace m r k) : a (wscale c 1 p) = a p := by
    simp [a, hB]
  refine ⟨orbitHome (fun p => wscale (a p)⁻¹ 1 p) (fun p => wscale (a p) 1 p)
    (wscale_cont (hc.inv₀ fun p => (ha p).ne') continuous_const)
    (wscale_cont hc continuous_const) ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro p
    change A (wscale (a p.val)⁻¹ 1 p.val) = 1
    have hp : A p.val - B p.val = ξ := p.property
    have hp' : A p.val = a p.val ^ 2 := by rw [hs]; linarith
    rw [A_scale, inv_pow, hp', inv_mul_cancel₀ (pow_ne_zero _ (ha p.val).ne')]
  · intro p
    change A (wscale (a p.val) 1 p.val) - B (wscale (a p.val) 1 p.val) = ξ
    have hp : A p.val = 1 := p.property
    rw [A_scale, hB, hs, hp, mul_one, add_sub_cancel_right]
  · intro p
    rw [hA]
    exact wscale_cancel _ _ _ _ p.val (mul_inv_cancel₀ (ha p.val).ne') (one_mul 1)
  · intro p
    rw [hA]
    exact wscale_cancel _ _ _ _ p.val (inv_mul_cancel₀ (ha p.val).ne') (one_mul 1)
  · intro z p
    rw [he, wscale_smul]
  · intro z p
    rw [he, wscale_smul]

private theorem free (z : UnitCircle) (p : PuncturedC2) (h : z • p = p) : z = 1 := by
  apply Subtype.ext
  change z.val = 1
  have h₁ := congrArg (fun q : PuncturedC2 => q.val.1) h
  have h₂ := congrArg (fun q : PuncturedC2 => q.val.2) h
  change z.val * p.val.1 = p.val.1 at h₁
  change z.val * p.val.2 = p.val.2 at h₂
  by_contra hn
  apply p.property
  apply Prod.ext
  · exact (mul_eq_zero.mp (show (z.val - 1) * p.val.1 = 0 by rw [sub_mul, one_mul, h₁, sub_self])).resolve_left (sub_ne_zero.mpr hn)
  · exact (mul_eq_zero.mp (show (z.val - 1) * p.val.2 = 0 by rw [sub_mul, one_mul, h₂, sub_self])).resolve_left (sub_ne_zero.mpr hn)

private theorem shifted_inv (z : UnitCircle) (p : PuncturedC2) :
    shiftedMomentMap (z • p) = shiftedMomentMap p := by
  change ‖z.val * p.val.1‖ ^ 2 + ‖z.val * p.val.2‖ ^ 2 - 2 =
    ‖p.val.1‖ ^ 2 + ‖p.val.2‖ ^ 2 - 2
  simp [z.property]

private theorem shifted_empty :
    IsEmpty (SymplecticReduction UnitCircle shiftedMomentMap ((2 : ℝ) * (-1))) := by
  constructor
  intro q
  refine Quotient.inductionOn q ?_
  intro p
  have hp := p.property
  change ‖p.val.val.1‖ ^ 2 + ‖p.val.val.2‖ ^ 2 - 2 = 2 * (-1) at hp
  have h₁ : ‖p.val.val.1‖ = 0 := by nlinarith [sq_nonneg ‖p.val.val.2‖]
  have h₂ : ‖p.val.val.2‖ = 0 := by nlinarith [sq_nonneg ‖p.val.val.1‖]
  exact p.val.property (Prod.ext (norm_eq_zero.mp h₁) (norm_eq_zero.mp h₂))

end

end OMA.Mo295949Proof

open OMA.Mo295949Proof in
theorem OMA.solution : type_of% @OMA.S_mo_295949.main := by
  refine ⟨fun H ξ _ h => conic H ξ h, fun m r k => ⟨weighted, @bundle m r k⟩,
    free, shifted_inv, ?_⟩
  let p : PuncturedC2 := ⟨(1, 0), by simp⟩
  have hp : shiftedMomentMap p = -1 := by norm_num [shiftedMomentMap, p]
  let q : SymplecticReduction UnitCircle shiftedMomentMap (-1) := Quotient.mk _ ⟨p, hp⟩
  exact ⟨-1, 2, by norm_num, ⟨q⟩, shifted_empty, ⟨fun e => shifted_empty.false (e q)⟩⟩
