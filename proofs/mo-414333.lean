import OMAStatements.S_mo_414333
import Mathlib

namespace OMA.X_mo_414333

open Matrix Multiplicative

abbrev R := ZMod 32
abbrev Mat := Matrix (Fin 3) (Fin 3) R
abbrev Mat₂ := Matrix (Fin 3) (Fin 3) (ZMod 2)
abbrev Vec := Fin 3 → R
abbrev A := Multiplicative Vec

def N : Mat := !![0,1,0; 0,0,1; 0,0,0]
def M : Mat := !![0,0,0; 1,0,0; 0,1,0]

def red : Mat →+* Mat₂ := (ZMod.castHom (show 2 ∣ 32 by decide) (ZMod 2)).mapMatrix

def W : AddSubgroup Mat₂ where
  carrier := {0, red N, red M, red N + red M}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;> decide
  neg_mem' := by
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
    rcases ha with rfl | rfl | rfl | rfl <;> decide

private theorem W_iff (B : Mat₂) : B ∈ W ↔ B = 0 ∨ B = red N ∨ B = red M ∨ B = red N + red M := by
  change B ∈ ({0, red N, red M, red N + red M} : Set Mat₂) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

def H : Subgroup Matˣ where
  carrier := {u | ∃ B : Mat, u.val = 1 + 2 * B ∧ red B ∈ W}
  one_mem' := ⟨0, by simp, by simp⟩
  mul_mem' := by
    rintro u v ⟨B, hB, hmB⟩ ⟨C, hC, hmC⟩
    refine ⟨B + C + 2 * (B * C), ?_, ?_⟩
    · rw [Units.val_mul, hB, hC]
      noncomm_ring
    · have h2 : (2 : Mat₂) = 0 := by decide
      simpa only [map_add, map_mul, map_ofNat, h2, zero_mul, add_zero] using W.add_mem hmB hmC
  inv_mem' := by
    rintro u ⟨B, hB, hmB⟩
    have hr : red (↑u : Mat) = 1 := by
      have h2 : (2 : Mat₂) = 0 := by decide
      rw [hB, map_add, map_mul, map_one, map_ofNat, h2, zero_mul, add_zero]
    have hi : red (↑(u⁻¹) : Mat) = 1 := by
      have h := congrArg red (Units.mul_inv u)
      simpa only [map_mul, map_one, hr, one_mul] using h
    refine ⟨-B * (↑(u⁻¹) : Mat), ?_, ?_⟩
    · have he := Units.mul_inv u
      rw [hB, add_mul, one_mul, mul_assoc] at he
      rw [neg_mul, mul_neg, ← he]
      abel
    · rw [map_mul, map_neg, hi, mul_one]
      exact W.neg_mem hmB

private theorem units_red (x : R) (hx : ZMod.castHom (show 2 ∣ 32 by decide) (ZMod 2) x ≠ 0) :
    IsUnit x := by
  have hv := ZMod.natCast_zmod_val x
  have hnd : ¬ 2 ∣ x.val := by
    intro hd
    apply hx
    rw [← hv, map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).2 hd
  rw [← hv, ZMod.isUnit_iff_coprime]
  change x.val.Coprime (2 ^ 5)
  rw [Nat.coprime_pow_right_iff (by decide : 0 < 5), Nat.coprime_comm,
    (by decide : Nat.Prime 2).coprime_iff_not_dvd]
  exact hnd

private theorem unit_plus (B : Mat) (hB : red B ∈ W) : IsUnit (1 + B) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  apply units_red
  rw [RingHom.map_det]
  change (red (1 + B)).det ≠ 0
  rw [map_add, map_one]
  rcases (W_iff _).mp hB with h | h | h | h <;> rw [h] <;> decide

noncomputable def uN : H :=
  ⟨(Matrix.GeneralLinearGroup.mk'' (1 + 2 * N) (by
      apply units_red
      rw [RingHom.map_det]
      change (red (1 + 2 * N)).det ≠ 0
      decide)), ⟨N, rfl, (W_iff _).2 (by simp)⟩⟩

noncomputable def uM : H :=
  ⟨(Matrix.GeneralLinearGroup.mk'' (1 + 2 * M) (by
      apply units_red
      rw [RingHom.map_det]
      change (red (1 + 2 * M)).det ≠ 0
      decide)), ⟨M, rfl, (W_iff _).2 (by simp)⟩⟩

def five : Rˣ := ⟨5, 13, by decide, by decide⟩

def z : H :=
  ⟨Matrix.GeneralLinearGroup.scalar (Fin 3) five, ⟨2, by decide, (W_iff _).2 (by left; decide)⟩⟩

private theorem z_comm (g : H) : z * g = g * z :=
  Subtype.ext (Matrix.GeneralLinearGroup.scalar_commute five g.val)

def act : H →* MulAut A where
  toFun h := {
    toFun v := ofAdd (h.val.val *ᵥ v.toAdd)
    invFun v := ofAdd (h.val.inv *ᵥ v.toAdd)
    left_inv v := by change ofAdd (h.val.inv *ᵥ (h.val.val *ᵥ v.toAdd)) = v; rw [Matrix.mulVec_mulVec, h.val.inv_val, one_mulVec]; rfl
    right_inv v := by change ofAdd (h.val.val *ᵥ (h.val.inv *ᵥ v.toAdd)) = v; rw [Matrix.mulVec_mulVec, h.val.val_inv, one_mulVec]; rfl
    map_mul' u v := by change ofAdd (_ *ᵥ (u.toAdd + v.toAdd)) = ofAdd (_ *ᵥ u.toAdd + _ *ᵥ v.toAdd); rw [mulVec_add] }
  map_one' := by ext v : 1; change ofAdd ((1 : Mat) *ᵥ v.toAdd) = v; rw [one_mulVec]; rfl
  map_mul' h k := by
    ext v : 1
    change ofAdd ((h.val.val * k.val.val) *ᵥ v.toAdd) = ofAdd (h.val.val *ᵥ (k.val.val *ᵥ v.toAdd))
    rw [mulVec_mulVec]

abbrev G := A ⋊[act] H
abbrev iA : A →* G := SemidirectProduct.inl
abbrev iH : H →* G := SemidirectProduct.inr

private theorem A_exp (a : A) : a ^ 32 = 1 := by
  change ofAdd (32 • a.toAdd) = ofAdd 0
  congr
  funext i
  change (32 : ℕ) • a.toAdd i = 0
  rw [nsmul_eq_mul]
  rw [show ((32 : ℕ) : R) = 0 by decide, zero_mul]

private theorem H_exp (h : H) : h ^ 16 = 1 := by
  obtain ⟨B,hB,_⟩ := h.property
  have sq1 (D : Mat) : (1 + 2 * D) ^ 2 = 1 + 4 * (D + D ^ 2) := by noncomm_ring
  have sq2 (D : Mat) : (1 + 4 * D) ^ 2 = 1 + 8 * (D + 2 * D ^ 2) := by noncomm_ring
  have sq3 (D : Mat) : (1 + 8 * D) ^ 2 = 1 + 16 * (D + 4 * D ^ 2) := by noncomm_ring
  have sq4 (D : Mat) : (1 + 16 * D) ^ 2 = 1 + 32 * (D + 8 * D ^ 2) := by noncomm_ring
  have h32 : (32 : Mat) = 0 := by decide
  apply Subtype.ext
  apply Units.ext
  change h.val.val ^ 16 = 1
  rw [hB, show (16 : ℕ) = 2 * 2 * 2 * 2 by decide, pow_mul, pow_mul, pow_mul, sq1, sq2, sq3, sq4, h32]
  simp

private theorem group_p : IsPGroup 2 G := by
  intro g
  refine ⟨9, ?_⟩
  rw [show (2 ^ 9 : ℕ) = 16 * 32 by norm_num, pow_mul]
  have h : (g ^ 16).right = 1 := by
    change SemidirectProduct.rightHom (g ^ 16) = 1
    rw [map_pow]
    exact H_exp g.right
  have he : g ^ 16 = iA (g ^ 16).left := by
    exact SemidirectProduct.ext (by rfl) h
  rw [he, ← map_pow, A_exp, map_one]

private theorem action_faithful (h : H) (hh : ∀ a : A, act h a = a) : h = 1 := by
  apply Subtype.ext
  apply Units.ext
  apply Matrix.mulVec_injective
  funext v
  change _ = (1 : Mat) *ᵥ v
  rw [one_mulVec]
  exact congrArg toAdd (hh (ofAdd v))

private theorem center_two (g : G) (hg : g ∈ Subgroup.center G) : g ^ 2 = 1 := by
  have hright : g.right = 1 := by
    apply action_faithful
    intro a
    have h := congrArg SemidirectProduct.left (Subgroup.mem_center_iff.mp hg (iA a))
    simpa using (mul_left_cancel (show g.left * act g.right a = g.left * a by
      simpa [mul_comm] using h.symm))
  have fixed (h : H) : act h g.left = g.left := by
    have he := congrArg SemidirectProduct.left (Subgroup.mem_center_iff.mp hg (iH h))
    simpa using he
  have nfix : (1 + 2 * N) *ᵥ g.left.toAdd = g.left.toAdd := congrArg toAdd (fixed uN)
  have mfix : (1 + 2 * M) *ᵥ g.left.toAdd = g.left.toAdd := congrArg toAdd (fixed uM)
  have nn : (2 : Mat) *ᵥ (N *ᵥ g.left.toAdd) = 0 := by
    rwa [add_mulVec, one_mulVec, ← mulVec_mulVec, add_eq_left] at nfix
  have mm : (2 : Mat) *ᵥ (M *ᵥ g.left.toAdd) = 0 := by
    rwa [add_mulVec, one_mulVec, ← mulVec_mulVec, add_eq_left] at mfix
  rw [ofNat_mulVec] at nn mm
  have v0 : 2 * g.left.toAdd 0 = 0 := by
    simpa [Pi.smul_apply, smul_eq_mul, M, mulVec, dotProduct, Fin.sum_univ_three] using congrFun mm 1
  have v1 : 2 * g.left.toAdd 1 = 0 := by
    simpa [Pi.smul_apply, smul_eq_mul, N, mulVec, dotProduct, Fin.sum_univ_three] using congrFun nn 0
  have v2 : 2 * g.left.toAdd 2 = 0 := by
    simpa [Pi.smul_apply, smul_eq_mul, N, mulVec, dotProduct, Fin.sum_univ_three] using congrFun nn 1
  rw [pow_two]
  ext : 1
  · rw [SemidirectProduct.mul_left, hright, map_one, MulAut.one_apply, SemidirectProduct.one_left]
    change ofAdd (g.left.toAdd + g.left.toAdd) = ofAdd 0
    congr
    funext i
    change g.left.toAdd i + g.left.toAdd i = 0
    rw [← two_mul]
    fin_cases i <;> assumption
  · simp [hright]

private theorem squares_in_image (h : H) (a : A) : ∃ b : A, b * act h b = a ^ 2 := by
  obtain ⟨B, hB, hmB⟩ := h.property
  obtain ⟨u, hu⟩ := unit_plus B hmB
  let b : A := ofAdd (u.inv *ᵥ a.toAdd)
  have hb : (1 + B) *ᵥ b.toAdd = a.toAdd := by
    change (1 + B) *ᵥ (u.inv *ᵥ a.toAdd) = a.toAdd
    rw [← hu, mulVec_mulVec, u.val_inv, one_mulVec]
  refine ⟨b, ?_⟩
  rw [pow_two]
  apply toAdd.injective
  change b.toAdd + h.val.val *ᵥ b.toAdd = a.toAdd + a.toAdd
  rw [hB, ← hb, add_mulVec, add_mulVec, one_mulVec, ← mulVec_mulVec, ofNat_mulVec, two_smul]
  abel

private theorem z_vec (a : A) : act z a = a ^ 5 := by
  apply toAdd.injective
  change (Matrix.scalar (Fin 3) (5 : R)) *ᵥ a.toAdd = (5 : ℕ) • a.toAdd
  rw [show Matrix.scalar (Fin 3) (5 : R) = (5 : Mat) by decide, ofNat_mulVec]
  exact Nat.cast_smul_eq_nsmul R 5 _

private theorem z8 : z ^ 8 = 1 := by
  apply Subtype.ext
  apply Units.ext
  decide

private theorem noncommutes : iA (ofAdd ![(1 : R), 0, 0] ^ 2) * iH (z ^ 2) ≠
    iH (z ^ 2) * iA (ofAdd ![(1 : R), 0, 0] ^ 2) := by
  intro h
  have hv := congrArg (fun g : G => g.left.toAdd 0) h
  exact (by decide : (2 : R) ≠ 18) hv


open CategoryTheory

private theorem orbit_span (V : FDRep ℂ G) [Simple V] (w : V) (hw : w ≠ 0) :
    Submodule.span ℂ (Set.range fun g : G => V.ρ g w) = ⊤ := by
  let P := Submodule.span ℂ (Set.range fun g : G => V.ρ g w)
  have hwP : w ∈ P := Submodule.subset_span ⟨1, by simp⟩
  have hP (g : G) : P ≤ P.comap (V.ρ g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨h, rfl⟩
    change V.ρ g (V.ρ h w) ∈ P
    rw [← Module.End.mul_apply, ← map_mul]
    exact Submodule.subset_span ⟨g * h, rfl⟩
  let σ : Representation ℂ G P :=
    (⟨P, fun g _ hv => hP g hv⟩ : Subrepresentation V.ρ).toRepresentation
  let f : FDRep.of σ ⟶ V :=
    ⟨InducedCategory.homMk (ModuleCat.ofHom P.subtype), fun g => by rfl⟩
  have : Mono f := ConcreteCategory.mono_of_injective f Subtype.val_injective
  have hf : f ≠ 0 := by
    intro he
    have hz := congrArg (fun q : FDRep.of σ ⟶ V => q.hom.hom.hom ⟨w, hwP⟩) he
    exact hw hz
  have := isIso_of_mono_of_nonzero hf
  let e := FDRep.isoToLinearEquiv (asIso f)
  apply top_unique
  intro v _
  obtain ⟨u, rfl⟩ := e.surjective v
  exact u.property

private theorem transport (a : A) (g : G) :
    iA a * g = g * iA (act g.right⁻¹ a) := by
  ext : 1
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      map_one, MulAut.one_apply]
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply, mul_comm]
  · simp

private theorem weight_exists (V : FDRep ℂ G) [Nontrivial V] :
    ∃ (χ : A →* ℂ) (w : V), w ≠ 0 ∧ ∀ a : A, V.ρ (iA a) w = χ a • w := by
  classical
  let f : A → Module.End ℂ V := fun a => V.ρ (iA a)
  have hcomm : Pairwise fun a b => Commute (f a) (f b) := by
    intro a b _
    change f a * f b = f b * f a
    simp only [f, ← map_mul, mul_comm a b]
  have hsem (a : A) : (f a).IsSemisimple := by
    have hp : (f a) ^ 32 = 1 := by simp [f, ← map_pow, A_exp]
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (Polynomial.separable_X_pow_sub_C (1 : ℂ) (by norm_num : (32 : ℂ) ≠ 0) one_ne_zero).squarefree
    simp [hp]
  have htop := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    f hcomm (fun a => Module.End.iSup_maxGenEigenspace_eq_top (f a))
  have htop' : (⨆ μ : A → ℂ, ⨅ a, (f a).eigenspace (μ a)) = ⊤ := by
    simpa only [(hsem _).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] using htop
  have hne : ∃ μ : A → ℂ, (⨅ a, (f a).eigenspace (μ a)) ≠ ⊥ := by
    by_contra! hn
    simp [hn, bot_ne_top] at htop'
  obtain ⟨μ, hμ⟩ := hne
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp hμ
  have he (a : A) : f a w = μ a • w :=
    Module.End.mem_eigenspace_iff.mp (((Submodule.mem_iInf _).mp hw) a)
  let χ : A →* ℂ :=
    { toFun := μ
      map_one' := by
        apply smul_left_injective ℂ hw0
        change μ 1 • w = (1 : ℂ) • w
        rw [← he 1]
        simp [f]
      map_mul' a b := by
        apply smul_left_injective ℂ hw0
        change μ (a * b) • w = (μ a * μ b) • w
        have hm : f (a * b) = f a * f b := by simp [f]
        rw [← he (a * b), hm, Module.End.mul_apply, he b, map_smul, he a, smul_smul, mul_comm (μ b)] }
  exact ⟨χ, w, hw0, he⟩

private def inverseWeight (χ : A →* ℂ) : A →* ℂ where
  toFun a := χ a⁻¹
  map_one' := by simp
  map_mul' a b := by simp [mul_comm]

private theorem conj_weight (χ : A →* ℂ) (a : A) :
    starRingEnd ℂ (χ a) = χ a⁻¹ := by
  have hp : χ a ^ 32 = 1 := by rw [← map_pow, A_exp, map_one]
  have hn := Complex.norm_eq_one_of_pow_eq_one hp (by decide)
  have hi : χ a⁻¹ = (χ a)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, inv_mul_cancel, map_one]
  rw [hi, Complex.inv_def, Complex.normSq_eq_norm_sq, hn]
  simp

section Weights

variable [Fintype A]

private noncomputable def weightProj (V : FDRep ℂ G) (χ : A →* ℂ) : Module.End ℂ V :=
  (Fintype.card A : ℂ)⁻¹ • ∑ b : A, χ b⁻¹ • V.ρ (iA b)

private theorem weightProj_eigen (V : FDRep ℂ G) (χ : A →* ℂ) (w : V) (a : A) :
    V.ρ (iA a) (weightProj V χ w) = χ a • weightProj V χ w := by
  classical
  simp only [weightProj, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  rw [smul_comm (χ a)]
  congr 1
  rw [Finset.smul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft a)
  intro b
  change χ b⁻¹ • V.ρ (iA a) (V.ρ (iA b) w) =
    χ a • (χ (a * b)⁻¹ • V.ρ (iA (a * b)) w)
  rw [← Module.End.mul_apply, ← map_mul, ← map_mul, smul_smul, ← map_mul]
  rw [show a * (a * b)⁻¹ = b⁻¹ by
    rw [_root_.mul_inv_rev, mul_left_comm a, mul_inv_cancel, mul_one]]

private theorem weightProj_fix (V : FDRep ℂ G) (χ : A →* ℂ) (w : V)
    (hw : ∀ a : A, V.ρ (iA a) w = χ a • w) : weightProj V χ w = w := by
  classical
  simp only [weightProj, LinearMap.smul_apply, LinearMap.sum_apply, hw, smul_smul, ← map_mul,
    inv_mul_cancel, map_one, one_smul, Finset.sum_const, Finset.card_univ]
  have hc : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul]

private theorem weightProj_idem (V : FDRep ℂ G) (χ : A →* ℂ) :
    IsIdempotentElem (weightProj V χ) := by
  apply LinearMap.ext
  intro w
  exact weightProj_fix V χ _ (weightProj_eigen V χ w)

private theorem trace_conj_weightProj (V : FDRep ℂ G) (χ : A →* ℂ)
    (hreal : ∀ g : G, (V.character g).im = 0) :
    starRingEnd ℂ (LinearMap.trace ℂ V (weightProj V χ)) =
      LinearMap.trace ℂ V (weightProj V (inverseWeight χ)) := by
  classical
  simp only [weightProj, map_smul, map_sum, smul_eq_mul, map_mul, map_inv₀, map_natCast,
    conj_weight, inverseWeight, MonoidHom.coe_mk, OneHom.coe_mk]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  change χ b⁻¹⁻¹ * starRingEnd ℂ (V.character (iA b)) = χ b⁻¹⁻¹ * V.character (iA b)
  rw [Complex.conj_eq_iff_im.mpr (hreal (iA b))]

private theorem weightProj_commutes (V : FDRep ℂ G) (χ : A →* ℂ) (w : V) (a : A) :
    V.ρ (iA a) (weightProj V χ w) = weightProj V χ (V.ρ (iA a) w) := by
  classical
  simp only [weightProj, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum,
    ← Module.End.mul_apply, ← map_mul, mul_comm a]

private theorem kernel_on_squares (V : FDRep ℂ G) [Simple V]
    (hreal : ∀ g : G, (V.character g).im = 0) (a : A) : V.ρ (iA (a ^ 2)) = 1 := by
  classical
  rcases subsingleton_or_nontrivial V with hsub | hnon
  · exact LinearMap.ext fun _ => Subsingleton.elim _ _
  obtain ⟨χ, w, hw, he⟩ := weight_exists V
  have hp : weightProj V χ ≠ 0 := by
    intro hh
    have heq := weightProj_fix V χ w he
    rw [hh, LinearMap.zero_apply] at heq
    exact hw heq.symm
  have ht : LinearMap.trace ℂ V (weightProj V χ) ≠ 0 :=
    (LinearMap.IsIdempotentElem.trace_eq_zero_iff (weightProj_idem V χ)).not.mpr hp
  let P := weightProj V (inverseWeight χ)
  have hP : P ≠ 0 := by
    intro hz
    have hh := trace_conj_weightProj V χ hreal
    change _ = LinearMap.trace ℂ V P at hh
    rw [hz, map_zero] at hh
    exact ht ((starRingEnd ℂ).injective (by simpa using hh))
  obtain ⟨g, hg⟩ : ∃ g : G, P (V.ρ g w) ≠ 0 := by
    by_contra! hnone
    have hspan : Submodule.span ℂ (Set.range fun g : G => V.ρ g w) ≤ LinearMap.ker P := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g, rfl⟩
      exact LinearMap.mem_ker.mpr (hnone g)
    rw [orbit_span V w hw, top_le_iff, LinearMap.ker_eq_top] at hspan
    exact hP hspan
  have he' (g' : G) (b : A) :
      V.ρ (iA b) (V.ρ g' w) = χ (act g'.right⁻¹ b) • V.ρ g' w := by
    rw [← Module.End.mul_apply, ← map_mul, transport, map_mul, Module.End.mul_apply, he, map_smul]
  have hi (b : A) : χ (act g.right⁻¹ b) = χ b⁻¹ := by
    apply smul_left_injective ℂ hg
    change χ (act g.right⁻¹ b) • P (V.ρ g w) = χ b⁻¹ • P (V.ρ g w)
    rw [← map_smul, ← he']
    change weightProj V (inverseWeight χ) (V.ρ (iA b) (V.ρ g w)) = _
    rw [← weightProj_commutes]
    exact weightProj_eigen V (inverseWeight χ) (V.ρ g w) b
  have hs (b : A) : χ (b ^ 2) = 1 := by
    obtain ⟨c, hc⟩ := squares_in_image g.right⁻¹ b
    rw [← hc, map_mul, hi, ← map_mul, mul_inv_cancel, map_one]
  apply LinearMap.ext
  intro v
  have hspan : Submodule.span ℂ (Set.range fun g : G => V.ρ g w) ≤
      LinearMap.ker (V.ρ (iA (a ^ 2)) - 1) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨h, rfl⟩
    apply LinearMap.mem_ker.mpr
    change V.ρ (iA (a ^ 2)) (V.ρ h w) - V.ρ h w = 0
    rw [he', map_pow, hs, one_smul, sub_self]
  rw [orbit_span V w hw, top_le_iff, LinearMap.ker_eq_top, sub_eq_zero] at hspan
  exact DFunLike.congr_fun hspan v

end Weights

private theorem scalar_in_kernel (V : FDRep ℂ G) [Simple V]
    (hreal : ∀ g : G, (V.character g).im = 0) : V.ρ (iH (z ^ 2)) = 1 := by
  classical
  rcases subsingleton_or_nontrivial V with hv | hv
  · exact LinearMap.ext fun _ => Subsingleton.elim _ _
  have hA (a : A) : Commute (V.ρ (iH z)) (V.ρ (iA a)) := by
    have hzt : iH z * iA a = iA (act z a) * iH z := by
      ext : 1 <;> simp
    change V.ρ (iH z) * V.ρ (iA a) = V.ρ (iA a) * V.ρ (iH z)
    rw [← map_mul V.ρ, hzt, z_vec, map_mul V.ρ]
    have ha : a ^ 5 = (a ^ 2) ^ 2 * a := by rw [← pow_mul, ← pow_succ]
    rw [ha, map_mul iA, map_mul V.ρ, kernel_on_squares V hreal, one_mul]
  have hH (h : H) : Commute (V.ρ (iH z)) (V.ρ (iH h)) := by
    change V.ρ (iH z) * V.ρ (iH h) = V.ρ (iH h) * V.ρ (iH z)
    simp only [← map_mul, z_comm]
  have hG (g : G) : Commute (V.ρ (iH z)) (V.ρ g) := by
    rw [← SemidirectProduct.inl_left_mul_inr_right g]
    change Commute _ (V.ρ (iA g.left * iH g.right))
    rw [map_mul]
    exact (hA g.left).mul_right (hH g.right)
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (V.ρ (iH z))
  obtain ⟨w, hvec, hw⟩ := hc.exists_hasEigenvector
  have he : V.ρ (iH z) w = c • w := Module.End.mem_eigenspace_iff.mp hvec
  have hscalar : V.ρ (iH z) = c • (1 : Module.End ℂ V) := by
    have hspan : Submodule.span ℂ (Set.range fun g : G => V.ρ g w) ≤
        LinearMap.ker (V.ρ (iH z) - c • 1) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g, rfl⟩
      apply LinearMap.mem_ker.mpr
      rw [LinearMap.sub_apply, ← Module.End.mul_apply, (hG g).eq,
        Module.End.mul_apply, he, map_smul, LinearMap.smul_apply, Module.End.one_apply, sub_self]
    rwa [orbit_span V w hw, top_le_iff, LinearMap.ker_eq_top, sub_eq_zero] at hspan
  have him : c.im = 0 := by
    have h := hreal (iH z)
    rw [FDRep.character, hscalar, map_smul, LinearMap.trace_one, smul_eq_mul,
      Complex.mul_im, Complex.natCast_im, mul_zero, zero_add] at h
    have hd : 0 < Module.finrank ℂ V := Module.finrank_pos
    have hn : (Module.finrank ℂ V : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    exact (mul_eq_zero.mp h).resolve_right hn
  have hpow : (V.ρ (iH z)) ^ 8 = 1 := by
    rw [← map_pow, ← map_pow, z8, map_one, map_one]
  rw [hscalar, smul_pow, one_pow] at hpow
  have hn : c ^ 8 = 1 := by
    apply smul_left_injective ℂ hw
    simpa using DFunLike.congr_fun hpow w
  have hc : starRingEnd ℂ c = c := Complex.conj_eq_iff_im.mpr him
  have hs : c ^ 2 = 1 := by
    calc
      c ^ 2 = c * starRingEnd ℂ c := by rw [hc, pow_two]
      _ = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.norm_eq_one_of_pow_eq_one hn (by decide)]
        norm_num
  rw [map_pow, map_pow, hscalar, smul_pow, one_pow, hs, one_smul]

private noncomputable abbrev finiteG : Fintype G := by
  letI : Fintype H := Fintype.ofFinite H
  exact Fintype.ofEquiv (A × H) SemidirectProduct.equivProd.symm

end OMA.X_mo_414333

open OMA.X_mo_414333
open Multiplicative

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414333.main) := by
  intro h
  let : Fintype G := finiteG
  have hx : iA (ofAdd ![(1 : R), 0, 0] ^ 2) ∈ OMA.S_mo_414333.realKernel G :=
    fun V s hreal => kernel_on_squares V hreal _
  have hy : iH (z ^ 2) ∈ OMA.S_mo_414333.realKernel G :=
    fun V s hreal => scalar_in_kernel V hreal
  exact noncommutes (h G group_p center_two _ hx _ hy)

