import OMAStatements.S_mo_457879
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Proof of `mo-457879`: Parabolic Springer Fibers Need Not Be Equidimensional

We prove the main theorem:
1. The Richardson orbit `O_[5,3] ⊂ so₈(ℂ)` is nonempty and `μ : T*(OFl(2,3;8)) → so₈(ℂ)`
   restricts to a bijection over `O_[5,3]`.
2. `spaltensteinX ∈ so₈(ℂ)` is nilpotent of Jordan type `(3,2,2,1)` and lies in the closure
   of `O_[5,3]` via the explicit affine line `y(t) = x + t z`.
3. Under the canonical Plücker Zariski topology, `P_x = μ⁻¹(x)` is connected, has exactly
   two irreducible components `X₃` and `Y₂`, and satisfies `topologicalKrullDim X₃ = 3`
   and `topologicalKrullDim Y₂ = 2`.
-/

namespace OMA.S_mo_457879

section BilinearAndSo8

private def revEquiv : Fin 8 ≃ Fin 8 where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

private lemma symForm_symm (u v : Fin 8 → ℂ) : symForm u v = symForm v u := by
  unfold symForm
  rw [← Equiv.sum_comp revEquiv]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [revEquiv, Equiv.coe_fn_mk, Fin.rev_rev]
  ring

private lemma symForm_add_left (u₁ u₂ v : Fin 8 → ℂ) :
    symForm (u₁ + u₂) v = symForm u₁ v + symForm u₂ v := by
  simp only [symForm, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma symForm_smul_left (c : ℂ) (u v : Fin 8 → ℂ) :
    symForm (c • u) v = c * symForm u v := by
  simp only [symForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma symForm_add_right (u v₁ v₂ : Fin 8 → ℂ) :
    symForm u (v₁ + v₂) = symForm u v₁ + symForm u v₂ := by
  rw [symForm_symm, symForm_add_left, symForm_symm v₁, symForm_symm v₂]

private lemma symForm_smul_right (c : ℂ) (u v : Fin 8 → ℂ) :
    symForm u (c • v) = c * symForm u v := by
  rw [symForm_symm, symForm_smul_left, symForm_symm]

private lemma symForm_single_left (i : Fin 8) (v : Fin 8 → ℂ) :
    symForm (Pi.single i (1 : ℂ)) v = v i.rev := by
  unfold symForm
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma symForm_nondegenerate {v : Fin 8 → ℂ} (hv : ∀ u : Fin 8 → ℂ, symForm u v = 0) :
    v = 0 := by
  ext i
  have h := hv (Pi.single i.rev (1 : ℂ))
  rw [symForm_single_left, Fin.rev_rev] at h
  exact h

private lemma symForm_mulVec_pow {M : Matrix (Fin 8) (Fin 8) ℂ} (hM : IsSo8 M) :
    ∀ (k : ℕ) (u v : Fin 8 → ℂ),
      symForm ((M ^ k).mulVec u) v = (-1 : ℂ) ^ k * symForm u ((M ^ k).mulVec v)
  | 0, u, v => by simp
  | k + 1, u, v => by
    rw [pow_succ, ← Matrix.mulVec_mulVec, symForm_mulVec_pow hM k]
    have hstep : symForm (M.mulVec u) ((M ^ k).mulVec v) =
        -symForm u (M.mulVec ((M ^ k).mulVec v)) :=
      eq_neg_of_add_eq_zero_left (hM u ((M ^ k).mulVec v))
    rw [hstep, Matrix.mulVec_mulVec, ← pow_succ', pow_succ]
    ring

private def symFormDual (W : Submodule ℂ (Fin 8 → ℂ)) :
    (Fin 8 → ℂ) →ₗ[ℂ] Module.Dual ℂ W where
  toFun v :=
    { toFun := fun u => symForm u.1 v
      map_add' := fun u₁ u₂ => symForm_add_left u₁.1 u₂.1 v
      map_smul' := fun c u => by
        simp only [Submodule.coe_smul, RingHom.id_apply, smul_eq_mul]
        exact symForm_smul_left c u.1 v }
  map_add' v₁ v₂ := by
    ext u
    exact symForm_add_right u.1 v₁ v₂
  map_smul' c v := by
    ext u
    exact symForm_smul_right c u.1 v

private lemma ker_symFormDual (W : Submodule ℂ (Fin 8 → ℂ)) :
    LinearMap.ker (symFormDual W) = ortho W := by
  ext v
  constructor
  · intro hv u hu
    exact LinearMap.congr_fun hv ⟨u, hu⟩
  · intro hv
    ext ⟨u, hu⟩
    exact hv u hu

private lemma surjective_symFormDual (W : Submodule ℂ (Fin 8 → ℂ)) :
    Function.Surjective (symFormDual W) := by
  have hfull : Function.Bijective (symFormDual ⊤) := by
    have hinj : Function.Injective (symFormDual ⊤) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      rw [ker_symFormDual] at hv
      exact symForm_nondegenerate fun u => hv u Submodule.mem_top
    refine ⟨hinj, ?_⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Subspace.dual_finrank_eq, finrank_top])).mp hinj
  intro φ
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  let ψ : Module.Dual ℂ (Fin 8 → ℂ) := φ.comp (W.projectionOnto W' hW')
  let ψ' : Module.Dual ℂ (⊤ : Submodule ℂ (Fin 8 → ℂ)) :=
    ψ.comp (Submodule.subtype ⊤)
  obtain ⟨v, hv⟩ := hfull.2 ψ'
  refine ⟨v, ?_⟩
  ext ⟨u, hu⟩
  have h1 := LinearMap.congr_fun hv ⟨u, Submodule.mem_top⟩
  change symForm u v = φ (W.projectionOnto W' hW' u) at h1
  rw [Submodule.projectionOnto_apply_left hW' ⟨u, hu⟩] at h1
  exact h1

private lemma finrank_ortho_add (W : Submodule ℂ (Fin 8 → ℂ)) :
    Module.finrank ℂ (ortho W) + Module.finrank ℂ W = 8 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (symFormDual W)
  rw [LinearMap.range_eq_top.mpr (surjective_symFormDual W), finrank_top,
    Subspace.dual_finrank_eq, ker_symFormDual, Module.finrank_fin_fun] at h1
  omega

private lemma le_ortho_ortho (W : Submodule ℂ (Fin 8 → ℂ)) :
    W ≤ ortho (ortho W) := by
  intro u hu v hv
  rw [symForm_symm]
  exact hv u hu

private lemma ortho_ortho (W : Submodule ℂ (Fin 8 → ℂ)) :
    ortho (ortho W) = W := by
  refine (Submodule.eq_of_le_of_finrank_eq (le_ortho_ortho W) ?_).symm
  have h1 := finrank_ortho_add W
  have h2 := finrank_ortho_add (ortho W)
  omega

private lemma ortho_anti {W₁ W₂ : Submodule ℂ (Fin 8 → ℂ)} (h : W₁ ≤ W₂) :
    ortho W₂ ≤ ortho W₁ :=
  fun _ hv u hu => hv u (h hu)

private lemma ortho_range_pow {M : Matrix (Fin 8) (Fin 8) ℂ} (hM : IsSo8 M) (k : ℕ) :
    ortho (LinearMap.range (M ^ k).mulVecLin) = LinearMap.ker (M ^ k).mulVecLin := by
  ext v
  constructor
  · intro hv
    refine symForm_nondegenerate fun u => ?_
    have h1 : symForm ((M ^ k).mulVec u) v = 0 :=
      hv ((M ^ k).mulVec u) (LinearMap.mem_range.mpr ⟨u, rfl⟩)
    rw [symForm_mulVec_pow hM k] at h1
    have hpow : (-1 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    exact (mul_eq_zero.mp h1).resolve_left hpow
  · intro hv w hw
    rcases LinearMap.mem_range.mp hw with ⟨u, rfl⟩
    change symForm ((M ^ k).mulVec u) v = 0
    have hv' : (M ^ k).mulVec v = 0 := hv
    rw [symForm_mulVec_pow hM k, hv']
    simp [symForm]

private lemma ortho_ker_pow {M : Matrix (Fin 8) (Fin 8) ℂ} (hM : IsSo8 M) (k : ℕ) :
    ortho (LinearMap.ker (M ^ k).mulVecLin) = LinearMap.range (M ^ k).mulVecLin := by
  rw [← ortho_range_pow hM k, ortho_ortho]

end BilinearAndSo8

section Birationality

private lemma finrank_ker_add_rank (M : Matrix (Fin 8) (Fin 8) ℂ) :
    M.rank + Module.finrank ℂ (LinearMap.ker M.mulVecLin) = 8 := by
  have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fin_fun] at h
  exact h

private lemma finrank_range_inf_ker {M : Matrix (Fin 8) (Fin 8) ℂ} (a b : ℕ) :
    Module.finrank ℂ ↥(LinearMap.range (M ^ a).mulVecLin ⊓ LinearMap.ker (M ^ b).mulVecLin) +
      (M ^ (a + b)).rank = (M ^ a).rank := by
  let f : LinearMap.range (M ^ a).mulVecLin →ₗ[ℂ] (Fin 8 → ℂ) :=
    (M ^ b).mulVecLin.comp (LinearMap.range (M ^ a).mulVecLin).subtype
  have hrange : LinearMap.range f = LinearMap.range (M ^ (a + b)).mulVecLin := by
    ext w
    simp only [LinearMap.mem_range, f, LinearMap.comp_apply, Submodule.subtype_apply,
      Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨⟨_, ⟨u, rfl⟩⟩, rfl⟩
      refine ⟨u, ?_⟩
      change (M ^ (a + b)).mulVec u = (M ^ b).mulVec ((M ^ a).mulVec u)
      rw [add_comm, pow_add, ← Matrix.mulVec_mulVec]
    · rintro ⟨u, rfl⟩
      refine ⟨⟨(M ^ a).mulVec u, LinearMap.mem_range.mpr ⟨u, rfl⟩⟩, ?_⟩
      change (M ^ b).mulVec ((M ^ a).mulVec u) = (M ^ (a + b)).mulVec u
      rw [add_comm, pow_add, ← Matrix.mulVec_mulVec]
  have hker : Module.finrank ℂ (LinearMap.ker f) =
      Module.finrank ℂ ↥(LinearMap.range (M ^ a).mulVecLin ⊓ LinearMap.ker (M ^ b).mulVecLin) := by
    let e : LinearMap.ker f ≃ₗ[ℂ]
        ↥(LinearMap.range (M ^ a).mulVecLin ⊓ LinearMap.ker (M ^ b).mulVecLin) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact LinearEquiv.finrank_eq e
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker] at hrn
  change (M ^ (a + b)).rank +
    Module.finrank ℂ ↥(LinearMap.range (M ^ a).mulVecLin ⊓ LinearMap.ker (M ^ b).mulVecLin) =
    (M ^ a).rank at hrn
  omega

private lemma richardson_fiber_unique {M : Matrix (Fin 8) (Fin 8) ℂ}
    (hM : M ∈ RichardsonOrbit) :
    ∃! p : OFl23, InNilradical p M := by
  rcases hM with ⟨hso, hM5, hr1, hr2, hr3, hr4⟩
  let K1 : Submodule ℂ (Fin 8 → ℂ) := LinearMap.ker M.mulVecLin
  let K2 : Submodule ℂ (Fin 8 → ℂ) := LinearMap.ker (M ^ 2).mulVecLin
  let R2 : Submodule ℂ (Fin 8 → ℂ) := LinearMap.range (M ^ 2).mulVecLin
  let R3 : Submodule ℂ (Fin 8 → ℂ) := LinearMap.range (M ^ 3).mulVecLin
  have hK1_dim : Module.finrank ℂ K1 = 2 := by
    have h := finrank_ker_add_rank M
    change M.rank + Module.finrank ℂ K1 = 8 at h
    omega
  have hR2K1_dim : Module.finrank ℂ ↥(R2 ⊓ K1) = 2 := by
    have h := finrank_range_inf_ker (M := M) 2 1
    rw [pow_one] at h
    change Module.finrank ℂ ↥(R2 ⊓ K1) + (M ^ 3).rank = (M ^ 2).rank at h
    omega
  have hK1_le_R2 : K1 ≤ R2 := by
    have hle : R2 ⊓ K1 ≤ K1 := inf_le_right
    have heq : R2 ⊓ K1 = K1 := Submodule.eq_of_le_of_finrank_eq hle (by omega)
    exact heq ▸ inf_le_left
  have hR3K1_dim : Module.finrank ℂ ↥(R3 ⊓ K1) = 1 := by
    have h := finrank_range_inf_ker (M := M) 3 1
    rw [pow_one] at h
    change Module.finrank ℂ ↥(R3 ⊓ K1) + (M ^ 4).rank = (M ^ 3).rank at h
    omega
  let F3 : Submodule ℂ (Fin 8 → ℂ) := R3 ⊔ K1
  have hF3_dim : Module.finrank ℂ F3 = 3 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq R3 K1
    have hR3_dim : Module.finrank ℂ R3 = 2 := hr3
    change Module.finrank ℂ F3 + Module.finrank ℂ ↥(R3 ⊓ K1) =
      Module.finrank ℂ R3 + Module.finrank ℂ K1 at h
    omega
  have hR2K2_dim : Module.finrank ℂ ↥(R2 ⊓ K2) = 3 := by
    have h := finrank_range_inf_ker (M := M) 2 2
    change Module.finrank ℂ ↥(R2 ⊓ K2) + (M ^ 4).rank = (M ^ 2).rank at h
    omega
  have hF3_le_R2K2 : F3 ≤ R2 ⊓ K2 := by
    refine sup_le ?_ ?_
    · refine le_inf ?_ ?_
      · rintro _ ⟨u, rfl⟩
        refine ⟨M.mulVec u, ?_⟩
        change (M ^ 2).mulVec (M.mulVec u) = (M ^ 3).mulVec u
        rw [Matrix.mulVec_mulVec, ← pow_succ]
      · rintro _ ⟨u, rfl⟩
        change (M ^ 2).mulVec ((M ^ 3).mulVec u) = 0
        rw [Matrix.mulVec_mulVec, ← pow_add, hM5, Matrix.zero_mulVec]
    · refine le_inf hK1_le_R2 ?_
      intro v hv
      change (M ^ 2).mulVec v = 0
      have hv' : M.mulVec v = 0 := hv
      rw [pow_two, ← Matrix.mulVec_mulVec, hv', Matrix.mulVec_zero]
  have hF3_eq_R2K2 : F3 = R2 ⊓ K2 :=
    Submodule.eq_of_le_of_finrank_eq hF3_le_R2K2 (by omega)
  have hF3_iso : ∀ u ∈ F3, ∀ v ∈ F3, symForm u v = 0 := by
    have hK1_le_R1 : K1 ≤ LinearMap.range M.mulVecLin := by
      refine hK1_le_R2.trans ?_
      rintro _ ⟨u, rfl⟩
      refine ⟨M.mulVec u, ?_⟩
      change M.mulVec (M.mulVec u) = (M ^ 2).mulVec u
      rw [Matrix.mulVec_mulVec, ← pow_two]
    have hK1_iso : ∀ u ∈ K1, ∀ v ∈ K1, symForm u v = 0 := by
      intro u hu v hv
      have hu' : u ∈ ortho K1 := by
        have hok := ortho_ker_pow hso 1
        rw [pow_one] at hok
        change u ∈ ortho (LinearMap.ker M.mulVecLin)
        rw [hok]
        exact hK1_le_R1 hu
      rw [symForm_symm]
      exact hu' v hv
    have hR3_K1 : ∀ u ∈ R3, ∀ v ∈ K1, symForm u v = 0 := by
      rintro _ ⟨w, rfl⟩ v hv
      change symForm ((M ^ 3).mulVec w) v = 0
      have hv' : M.mulVec v = 0 := hv
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, ← Matrix.mulVec_mulVec]
      have h1 : symForm ((M ^ 2).mulVec (M.mulVec w)) v =
          (-1 : ℂ) ^ 2 * symForm (M.mulVec w) ((M ^ 2).mulVec v) :=
        symForm_mulVec_pow hso 2 (M.mulVec w) v
      rw [h1, show M ^ 2 = M * M from pow_two M, ← Matrix.mulVec_mulVec, hv', Matrix.mulVec_zero]
      simp [symForm]
    have hR3_iso : ∀ u ∈ R3, ∀ v ∈ R3, symForm u v = 0 := by
      rintro _ ⟨w₁, rfl⟩ _ ⟨w₂, rfl⟩
      change symForm ((M ^ 3).mulVec w₁) ((M ^ 3).mulVec w₂) = 0
      rw [symForm_mulVec_pow hso 3, Matrix.mulVec_mulVec, ← pow_add,
        show (3 + 3 : ℕ) = 1 + 5 from rfl, pow_add, hM5, mul_zero, Matrix.zero_mulVec]
      simp [symForm]
    intro u hu v hv
    rcases Submodule.mem_sup.mp hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    rcases Submodule.mem_sup.mp hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    rw [symForm_add_left, symForm_add_right, symForm_add_right,
      hR3_iso u₁ hu₁ v₁ hv₁, hR3_K1 u₁ hu₁ v₂ hv₂,
      symForm_symm u₂ v₁, hR3_K1 v₁ hv₁ u₂ hu₂, hK1_iso u₂ hu₂ v₂ hv₂]
    ring
  let p₀ : OFl23 := ⟨(K1, F3), hK1_dim, hF3_dim, le_sup_right, hF3_iso⟩
  refine ⟨p₀, ?_, ?_⟩
  · refine ⟨hso, ?_, ?_, ?_⟩
    · intro v hv
      exact hv
    · intro v hv
      have hv' : v ∈ R2 ⊓ K2 := hF3_eq_R2K2 ▸ hv
      change M.mulVec (M.mulVec v) = 0
      rw [Matrix.mulVec_mulVec, ← pow_two]
      exact hv'.2
    · intro v hv
      have hv_R1 : v ∈ LinearMap.range M.mulVecLin := by
        have hok := ortho_ker_pow hso 1
        rw [pow_one] at hok
        rw [← hok]
        exact ortho_anti (le_sup_right : K1 ≤ F3) hv
      have hv_K3 : v ∈ LinearMap.ker (M ^ 3).mulVecLin := by
        rw [← ortho_range_pow hso 3]
        exact ortho_anti (le_sup_left : R3 ≤ F3) hv
      change M.mulVec v ∈ F3
      rw [hF3_eq_R2K2]
      refine ⟨?_, ?_⟩
      · rcases hv_R1 with ⟨u, rfl⟩
        refine ⟨u, ?_⟩
        change (M ^ 2).mulVec u = M.mulVec (M.mulVec u)
        rw [Matrix.mulVec_mulVec, ← pow_two]
      · change (M ^ 2).mulVec (M.mulVec v) = 0
        rw [Matrix.mulVec_mulVec, ← pow_succ]
        exact hv_K3
  · intro p hp
    rcases hp with ⟨_, hp1, hp2, hp3⟩
    have h1_le : p.1.1 ≤ K1 := fun v hv => hp1 v hv
    have h1_eq : p.1.1 = K1 := Submodule.eq_of_le_of_finrank_eq h1_le (by
      have := p.2.1; omega)
    have h2_le_K2 : p.1.2 ≤ K2 := by
      intro v hv
      change (M ^ 2).mulVec v = 0
      rw [pow_two, ← Matrix.mulVec_mulVec]
      exact hp1 (M.mulVec v) (hp2 v hv)
    have hortho_le_K3 : ortho p.1.2 ≤ LinearMap.ker (M ^ 3).mulVecLin := by
      intro v hv
      change (M ^ 3).mulVec v = 0
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, ← Matrix.mulVec_mulVec]
      exact h2_le_K2 (hp3 v hv)
    have hR3_le : R3 ≤ p.1.2 := by
      rw [← ortho_ortho p.1.2]
      change LinearMap.range (M ^ 3).mulVecLin ≤ ortho (ortho p.1.2)
      rw [← ortho_ker_pow hso 3]
      exact ortho_anti hortho_le_K3
    have hF3_le : F3 ≤ p.1.2 := sup_le hR3_le (h1_eq ▸ p.2.2.2.1)
    have h2_eq : p.1.2 = F3 := (Submodule.eq_of_le_of_finrank_eq hF3_le (by
      have := p.2.2.1; omega)).symm
    exact Subtype.ext (Prod.ext h1_eq h2_eq)

private lemma springerMap_bijective_over_richardson :
    Function.Bijective (fun q : springerMap ⁻¹' RichardsonOrbit =>
      (⟨springerMap q.1, q.2⟩ : RichardsonOrbit)) := by
  constructor
  · intro q₁ q₂ hq
    have hM : q₁.1.1.2 = q₂.1.1.2 := congrArg Subtype.val hq
    obtain ⟨_, _, huniq⟩ := richardson_fiber_unique q₁.2
    have hq2_nil : InNilradical q₂.1.1.1 (springerMap q₁.1) := by
      change InNilradical q₂.1.1.1 q₁.1.1.2
      rw [hM]
      exact q₂.1.2
    have hp1 : q₁.1.1.1 = q₂.1.1.1 := (huniq q₁.1.1.1 q₁.1.2).trans (huniq q₂.1.1.1 hq2_nil).symm
    exact Subtype.ext (Subtype.ext (Prod.ext hp1 hM))
  · rintro ⟨M, hM⟩
    obtain ⟨p, hp, _⟩ := richardson_fiber_unique hM
    exact ⟨⟨⟨(p, M), hp⟩, hM⟩, rfl⟩

end Birationality

section ExplicitMatrices

private def spaltensteinZ : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 1, 7 => 1
    | 0, 6 => -1
    | 3, 1 => 1
    | 6, 4 => -1
    | 4, 1 => 1
    | 6, 3 => -1
    | 3, 5 => 1
    | 2, 4 => -1
    | _, _ => 0

private def curveY (t : ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  spaltensteinX + t • spaltensteinZ

private lemma isSo8_iff_entries (M : Matrix (Fin 8) (Fin 8) ℂ) :
    IsSo8 M ↔ ∀ i j : Fin 8, M i j + M j.rev i.rev = 0 := by
  constructor
  · intro hM i j
    have h := hM (Pi.single j (1 : ℂ)) (Pi.single i.rev (1 : ℂ))
    have h1 : symForm (M.mulVec (Pi.single j 1)) (Pi.single i.rev 1) = M i j := by
      rw [symForm_symm, symForm_single_left, Fin.rev_rev, Matrix.mulVec_single]
      simp
    have h2 : symForm (Pi.single j 1) (M.mulVec (Pi.single i.rev 1)) = M j.rev i.rev := by
      rw [symForm_single_left, Matrix.mulVec_single]
      simp
    rw [h1, h2] at h
    exact h
  · intro hM u v
    unfold symForm
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    have hsecond :
        ∑ i : Fin 8, ∑ j : Fin 8, u i * (M i.rev j * v j) =
        ∑ i : Fin 8, ∑ j : Fin 8, u j * (M j.rev i.rev * v i.rev) := by
      rw [Finset.sum_comm]
      rw [← Equiv.sum_comp revEquiv]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [revEquiv, Equiv.coe_fn_mk]
    rw [hsecond, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hij := hM i j
    calc M i j * u j * v i.rev + u j * (M j.rev i.rev * v i.rev)
        = (M i j + M j.rev i.rev) * u j * v i.rev := by ring
      _ = 0 := by rw [hij]; ring

private lemma isSo8_spaltensteinX : IsSo8 spaltensteinX := by
  rw [isSo8_iff_entries]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [spaltensteinX, Fin.rev]

private lemma isSo8_spaltensteinZ : IsSo8 spaltensteinZ := by
  rw [isSo8_iff_entries]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [spaltensteinZ, Fin.rev]

private lemma isSo8_curveY (t : ℂ) : IsSo8 (curveY t) := by
  rw [isSo8_iff_entries]
  have hx := (isSo8_iff_entries spaltensteinX).mp isSo8_spaltensteinX
  have hz := (isSo8_iff_entries spaltensteinZ).mp isSo8_spaltensteinZ
  intro i j
  simp only [curveY, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination hx i j + t * hz i j

private lemma spaltensteinX_mulVec (v : Fin 8 → ℂ) :
    spaltensteinX.mulVec v = ![v 1, 0, v 3 + v 4, -v 5, -v 5, 0, -v 7, 0] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, spaltensteinX]

private lemma spaltensteinX_sq_mulVec (v : Fin 8 → ℂ) :
    (spaltensteinX ^ 2).mulVec v = ![0, 0, -2 * v 5, 0, 0, 0, 0, 0] := by
  rw [pow_two, ← Matrix.mulVec_mulVec, spaltensteinX_mulVec, spaltensteinX_mulVec]
  ext i
  fin_cases i <;> (simp; try ring)

private lemma spaltensteinX_cube : spaltensteinX ^ 3 = 0 := by
  ext i j
  have h : ((spaltensteinX ^ 3).mulVec (Pi.single j 1)) i = 0 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one, ← Matrix.mulVec_mulVec,
      spaltensteinX_sq_mulVec, spaltensteinX_mulVec]
    fin_cases i <;> simp
  simpa [Matrix.mulVec_single] using h

private lemma finrank_ker_of_equiv {M : Matrix (Fin 8) (Fin 8) ℂ} {k : ℕ}
    (e : LinearMap.ker M.mulVecLin ≃ₗ[ℂ] (Fin k → ℂ)) :
    M.rank = 8 - k := by
  have h1 := finrank_ker_add_rank M
  have h2 : Module.finrank ℂ (LinearMap.ker M.mulVecLin) = k := by
    rw [LinearEquiv.finrank_eq e, Module.finrank_fin_fun]
  omega

private lemma spaltensteinX_rank : spaltensteinX.rank = 4 := by
  refine finrank_ker_of_equiv (k := 4)
    { toFun := fun v => ![v.1 0, v.1 2, v.1 3, v.1 6]
      invFun := fun a =>
        ⟨![a 0, 0, a 1, a 2, -a 2, 0, a 3, 0], by
          simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, spaltensteinX_mulVec]
          ext i; fin_cases i <;> simp⟩
      map_add' := fun u v => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp
      left_inv := fun ⟨v, hv⟩ => by
        have h : spaltensteinX.mulVec v = 0 := hv
        rw [spaltensteinX_mulVec] at h
        have h0 : v 1 = 0 := congrFun h 0
        have h2 : v 3 + v 4 = 0 := congrFun h 2
        have h3 : -v 5 = 0 := congrFun h 3
        have h6 : -v 7 = 0 := congrFun h 6
        have hv4 : v 4 = -v 3 := by linear_combination h2
        have hv5 : v 5 = 0 := by linear_combination -h3
        have hv7 : v 7 = 0 := by linear_combination -h6
        ext i
        fin_cases i <;> simp [h0, hv4, hv5, hv7]
      right_inv := fun a => by ext i; fin_cases i <;> simp }

private lemma spaltensteinX_sq_rank : (spaltensteinX ^ 2).rank = 1 := by
  refine finrank_ker_of_equiv (k := 7)
    { toFun := fun v => ![v.1 0, v.1 1, v.1 2, v.1 3, v.1 4, v.1 6, v.1 7]
      invFun := fun a =>
        ⟨![a 0, a 1, a 2, a 3, a 4, 0, a 5, a 6], by
          simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, spaltensteinX_sq_mulVec]
          ext i; fin_cases i <;> simp⟩
      map_add' := fun u v => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp
      left_inv := fun ⟨v, hv⟩ => by
        have h : (spaltensteinX ^ 2).mulVec v = 0 := hv
        rw [spaltensteinX_sq_mulVec] at h
        have h2 : -2 * v 5 = 0 := congrFun h 2
        have hv5 : v 5 = 0 := by linear_combination -(1 / 2 : ℂ) * h2
        ext i
        fin_cases i <;> simp [hv5]
      right_inv := fun a => by ext i; fin_cases i <;> simp }

private lemma curveY_mulVec (t : ℂ) (v : Fin 8 → ℂ) :
    (curveY t).mulVec v =
      ![v 1 - t * v 6, t * v 7, v 3 + (1 - t) * v 4,
        t * v 1 + (t - 1) * v 5, t * v 1 - v 5, 0,
        -t * v 3 - t * v 4 - v 7, 0] := by
  ext i
  fin_cases i
  · simp [curveY, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, spaltensteinX, spaltensteinZ]; ring
  · simp [curveY, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, spaltensteinX, spaltensteinZ]
  · simp [curveY, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, spaltensteinX, spaltensteinZ]
    exact Or.inl (by ring)
  · simp [curveY, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, spaltensteinX, spaltensteinZ]
    exact Or.inl (by ring)
  · simp [curveY, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, spaltensteinX, spaltensteinZ]; ring
  · simp [curveY, Matrix.mulVec, dotProduct, spaltensteinX, spaltensteinZ]
  · simp [curveY, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, spaltensteinX, spaltensteinZ]; ring
  · simp [curveY, Matrix.mulVec, dotProduct, spaltensteinX, spaltensteinZ]

private lemma curveY_sq_mulVec (t : ℂ) (v : Fin 8 → ℂ) :
    ((curveY t) ^ 2).mulVec v =
      ![t * (t * v 3 + t * v 4 + 2 * v 7), 0,
        -t * (t - 2) * v 1 + 2 * (t - 1) * v 5,
        t ^ 2 * v 7, t ^ 2 * v 7, 0,
        t * (-2 * t * v 1 - (t - 2) * v 5), 0] := by
  rw [pow_two, ← Matrix.mulVec_mulVec, curveY_mulVec, curveY_mulVec]
  ext i
  fin_cases i <;> (simp; try ring)

private lemma curveY_cube_mulVec (t : ℂ) (v : Fin 8 → ℂ) :
    ((curveY t) ^ 3).mulVec v =
      ![t ^ 2 * (2 * t * v 1 + (t - 2) * v 5), 0,
        t ^ 2 * (2 - t) * v 7, 0, 0, 0, -2 * t ^ 3 * v 7, 0] := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one, ← Matrix.mulVec_mulVec,
    curveY_sq_mulVec, curveY_mulVec]
  ext i
  fin_cases i <;> (simp; try ring)

private lemma curveY_pow4_mulVec (t : ℂ) (v : Fin 8 → ℂ) :
    ((curveY t) ^ 4).mulVec v = ![2 * t ^ 4 * v 7, 0, 0, 0, 0, 0, 0, 0] := by
  rw [show (4 : ℕ) = 1 + 3 from rfl, pow_add, pow_one, ← Matrix.mulVec_mulVec,
    curveY_cube_mulVec, curveY_mulVec]
  ext i
  fin_cases i <;> (simp; try ring)

private lemma curveY_pow5 (t : ℂ) : (curveY t) ^ 5 = 0 := by
  ext i j
  have h : (((curveY t) ^ 5).mulVec (Pi.single j 1)) i = 0 := by
    rw [show (5 : ℕ) = 1 + 4 from rfl, pow_add, pow_one, ← Matrix.mulVec_mulVec,
      curveY_pow4_mulVec, curveY_mulVec]
    fin_cases i <;> simp
  simpa [Matrix.mulVec_single] using h

private lemma curveY_mem_richardson {t : ℂ} (ht : t ≠ 0) :
    curveY t ∈ RichardsonOrbit := by
  refine ⟨isSo8_curveY t, curveY_pow5 t, ?_, ?_, ?_, ?_⟩
  · refine finrank_ker_of_equiv (k := 2)
      { toFun := fun v => ![v.1 0, v.1 2]
        invFun := fun a =>
          ⟨![a 0, 0, a 1, 0, 0, 0, 0, 0], by
            simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, curveY_mulVec]
            ext i; fin_cases i <;> simp⟩
        map_add' := fun u v => by ext i; fin_cases i <;> simp
        map_smul' := fun c v => by ext i; fin_cases i <;> simp
        left_inv := fun ⟨v, hv⟩ => by
          have h : (curveY t).mulVec v = 0 := hv
          rw [curveY_mulVec] at h
          have h0 : v 1 - t * v 6 = 0 := congrFun h 0
          have h1 : t * v 7 = 0 := congrFun h 1
          have h2 : v 3 + (1 - t) * v 4 = 0 := congrFun h 2
          have h3 : t * v 1 + (t - 1) * v 5 = 0 := congrFun h 3
          have h4 : t * v 1 - v 5 = 0 := congrFun h 4
          have h6 : -t * v 3 - t * v 4 - v 7 = 0 := congrFun h 6
          have hv7 : v 7 = 0 := (mul_eq_zero.mp h1).resolve_left ht
          have hv5 : v 5 = 0 := by
            have h34 : t * v 5 = 0 := by linear_combination h3 - h4
            exact (mul_eq_zero.mp h34).resolve_left ht
          have hv1 : v 1 = 0 := by
            have h4' : t * v 1 = 0 := by linear_combination h4 + hv5
            exact (mul_eq_zero.mp h4').resolve_left ht
          have hv6 : v 6 = 0 := by
            have h0' : t * v 6 = 0 := by linear_combination hv1 - h0
            exact (mul_eq_zero.mp h0').resolve_left ht
          have hv4 : v 4 = 0 := by
            have h6' : t * (v 3 + v 4) = 0 := by linear_combination -h6 - hv7
            have hv34 : v 3 + v 4 = 0 := (mul_eq_zero.mp h6').resolve_left ht
            have h4'' : t * v 4 = 0 := by linear_combination hv34 - h2
            exact (mul_eq_zero.mp h4'').resolve_left ht
          have hv3 : v 3 = 0 := by linear_combination h2 - (1 - t) * hv4
          ext i
          fin_cases i <;> simp [hv1, hv3, hv4, hv5, hv6, hv7]
        right_inv := fun a => by ext i; fin_cases i <;> simp }
  · refine finrank_ker_of_equiv (k := 4)
      { toFun := fun v => ![v.1 0, v.1 2, v.1 3, v.1 6]
        invFun := fun a =>
          ⟨![a 0, 0, a 1, a 2, -a 2, 0, a 3, 0], by
            simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, curveY_sq_mulVec]
            ext i; fin_cases i <;> (simp; try ring)⟩
        map_add' := fun u v => by ext i; fin_cases i <;> simp
        map_smul' := fun c v => by ext i; fin_cases i <;> simp
        left_inv := fun ⟨v, hv⟩ => by
          have h : ((curveY t) ^ 2).mulVec v = 0 := hv
          rw [curveY_sq_mulVec] at h
          have h0 : t * (t * v 3 + t * v 4 + 2 * v 7) = 0 := congrFun h 0
          have h2 : -t * (t - 2) * v 1 + 2 * (t - 1) * v 5 = 0 := congrFun h 2
          have h3 : t ^ 2 * v 7 = 0 := congrFun h 3
          have h6 : t * (-2 * t * v 1 - (t - 2) * v 5) = 0 := congrFun h 6
          have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
          have ht3 : t ^ 3 ≠ 0 := pow_ne_zero 3 ht
          have hv7 : v 7 = 0 := (mul_eq_zero.mp h3).resolve_left ht2
          have hv34 : v 3 + v 4 = 0 := by
            have h0' : t ^ 2 * (v 3 + v 4) = 0 := by linear_combination h0 - 2 * t * hv7
            exact (mul_eq_zero.mp h0').resolve_left ht2
          have h6' : 2 * t * v 1 + (t - 2) * v 5 = 0 := by
            have h6'' : t * (2 * t * v 1 + (t - 2) * v 5) = 0 := by linear_combination -h6
            exact (mul_eq_zero.mp h6'').resolve_left ht
          have hv5 : v 5 = 0 := by
            have hdet : t ^ 3 * v 5 = 0 := by
              linear_combination 2 * t * h2 + t * (t - 2) * h6'
            exact (mul_eq_zero.mp hdet).resolve_left ht3
          have hv1 : v 1 = 0 := by
            have h1' : (2 * t) * v 1 = 0 := by linear_combination h6' - (t - 2) * hv5
            exact (mul_eq_zero.mp h1').resolve_left (mul_ne_zero (by norm_num) ht)
          have hv4 : v 4 = -v 3 := by linear_combination hv34
          ext i
          fin_cases i <;> simp [hv1, hv4, hv5, hv7]
        right_inv := fun a => by ext i; fin_cases i <;> simp }
  · refine finrank_ker_of_equiv (k := 6)
      { toFun := fun v => ![v.1 0, v.1 2, v.1 3, v.1 4, v.1 5, v.1 6]
        invFun := fun a =>
          ⟨![a 0, (2 - t) / (2 * t) * a 4, a 1, a 2, a 3, a 4, a 5, 0], by
            simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, curveY_cube_mulVec]
            ext i
            fin_cases i
            · change t ^ 2 * (2 * t * ((2 - t) / (2 * t) * a 4) + (t - 2) * a 4) = 0
              have h2t : (2 : ℂ) * t ≠ 0 := mul_ne_zero (by norm_num) ht
              field_simp [h2t]
              ring
            · simp
            · simp
            · simp
            · simp
            · simp
            · simp
            · simp⟩
        map_add' := fun u v => by ext i; fin_cases i <;> simp
        map_smul' := fun c v => by ext i; fin_cases i <;> simp
        left_inv := fun ⟨v, hv⟩ => by
          have h : ((curveY t) ^ 3).mulVec v = 0 := hv
          rw [curveY_cube_mulVec] at h
          have h0 : t ^ 2 * (2 * t * v 1 + (t - 2) * v 5) = 0 := congrFun h 0
          have h6 : -2 * t ^ 3 * v 7 = 0 := congrFun h 6
          have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
          have h2t3 : (-2 : ℂ) * t ^ 3 ≠ 0 :=
            mul_ne_zero (by norm_num) (pow_ne_zero 3 ht)
          have hv7 : v 7 = 0 := (mul_eq_zero.mp h6).resolve_left h2t3
          have h0' : 2 * t * v 1 + (t - 2) * v 5 = 0 :=
            (mul_eq_zero.mp h0).resolve_left ht2
          have hv1 : v 1 = (2 - t) / (2 * t) * v 5 := by
            have h2t : (2 : ℂ) * t ≠ 0 := mul_ne_zero (by norm_num) ht
            field_simp [h2t]
            linear_combination h0'
          ext i
          fin_cases i <;> simp [hv1, hv7]
        right_inv := fun a => by ext i; fin_cases i <;> simp }
  · refine finrank_ker_of_equiv (k := 7)
      { toFun := fun v => ![v.1 0, v.1 1, v.1 2, v.1 3, v.1 4, v.1 5, v.1 6]
        invFun := fun a =>
          ⟨![a 0, a 1, a 2, a 3, a 4, a 5, a 6, 0], by
            simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, curveY_pow4_mulVec]
            ext i; fin_cases i <;> simp⟩
        map_add' := fun u v => by ext i; fin_cases i <;> simp
        map_smul' := fun c v => by ext i; fin_cases i <;> simp
        left_inv := fun ⟨v, hv⟩ => by
          have h : ((curveY t) ^ 4).mulVec v = 0 := hv
          rw [curveY_pow4_mulVec] at h
          have h0 : 2 * t ^ 4 * v 7 = 0 := congrFun h 0
          have h2t4 : (2 : ℂ) * t ^ 4 ≠ 0 :=
            mul_ne_zero (by norm_num) (pow_ne_zero 4 ht)
          have hv7 : v 7 = 0 := (mul_eq_zero.mp h0).resolve_left h2t4
          ext i
          fin_cases i <;> simp [hv7]
        right_inv := fun a => by ext i; fin_cases i <;> simp }

end ExplicitMatrices

section FiberClassification

private def E026 : Submodule ℂ (Fin 8 → ℂ) :=
  Submodule.span ℂ
    ({Pi.single (0 : Fin 8) (1 : ℂ), Pi.single 2 1, Pi.single 6 1} : Set (Fin 8 → ℂ))

private lemma mem_E026_iff (v : Fin 8 → ℂ) :
    v ∈ E026 ↔ v 1 = 0 ∧ v 3 = 0 ∧ v 4 = 0 ∧ v 5 = 0 ∧ v 7 = 0 := by
  constructor
  · intro hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro u (rfl | rfl | rfl) <;> simp
    · simp
    · intro u₁ u₂ _ _ h₁ h₂
      simp [h₁.1, h₁.2.1, h₁.2.2.1, h₁.2.2.2.1, h₁.2.2.2.2,
            h₂.1, h₂.2.1, h₂.2.2.1, h₂.2.2.2.1, h₂.2.2.2.2]
    · intro c u _ h
      simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]
  · rintro ⟨h1, h3, h4, h5, h7⟩
    have hv : v = v 0 • Pi.single (0 : Fin 8) (1 : ℂ) +
        v 2 • Pi.single 2 1 + v 6 • Pi.single 6 1 := by
      ext i
      fin_cases i <;> simp [h1, h3, h4, h5, h7]
    rw [hv]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

private lemma finrank_E026 : Module.finrank ℂ E026 = 3 := by
  let e : E026 ≃ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun v => ![v.1 0, v.1 2, v.1 6]
      invFun := fun a =>
        ⟨![a 0, 0, a 1, 0, 0, 0, a 2, 0], (mem_E026_iff _).mpr (by simp)⟩
      map_add' := fun u v => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp
      left_inv := fun ⟨v, hv⟩ => by
        obtain ⟨h1, h3, h4, h5, h7⟩ := (mem_E026_iff v).mp hv
        ext i; fin_cases i <;> simp [h1, h3, h4, h5, h7]
      right_inv := fun a => by ext i; fin_cases i <;> simp }
  rw [LinearEquiv.finrank_eq e, Module.finrank_fin_fun]

private lemma E026_isotropic {u v : Fin 8 → ℂ} (hu : u ∈ E026) (hv : v ∈ E026) :
    symForm u v = 0 := by
  obtain ⟨hu1, hu3, hu4, hu5, hu7⟩ := (mem_E026_iff u).mp hu
  obtain ⟨hv1, hv3, hv4, hv5, hv7⟩ := (mem_E026_iff v).mp hv
  simp [symForm, Fin.sum_univ_eight, Fin.rev, hu1, hu3, hu4, hu5, hu7, hv1, hv3, hv4, hv5, hv7]

private lemma mem_fiber_iff (p : OFl23) :
    p ∈ (fun q : CotangentOFl23 => q.1.1) '' (springerMap ⁻¹' {spaltensteinX}) ↔
    InNilradical p spaltensteinX := by
  constructor
  · rintro ⟨⟨⟨p', M⟩, hnil⟩, hM, rfl⟩
    have hMx : M = spaltensteinX := hM
    rwa [← hMx]
  · intro hnil
    exact ⟨⟨(p, spaltensteinX), hnil⟩, rfl, rfl⟩

private lemma fiber_F2_le_E026 (p : parabolicSpringerFiber) : p.1.1.1 ≤ E026 := by
  have hnil : InNilradical p.1 spaltensteinX := (mem_fiber_iff p.1).mp p.2
  intro v hv
  have hx : spaltensteinX.mulVec v = 0 := hnil.2.1 v hv
  rw [spaltensteinX_mulVec] at hx
  have h1 : v 1 = 0 := congrFun hx 0
  have h34 : v 3 + v 4 = 0 := congrFun hx 2
  have h5 : v 5 = 0 := by
    have h := congrFun hx 3
    change -v 5 = 0 at h
    linear_combination -h
  have h7 : v 7 = 0 := by
    have h := congrFun hx 6
    change -v 7 = 0 at h
    linear_combination -h
  have hiso : symForm v v = 0 := p.1.2.2.2.2 v (p.1.2.2.2.1 hv) v (p.1.2.2.2.1 hv)
  have hform : symForm v v = 2 * v 3 * v 4 := by
    simp only [symForm, Fin.sum_univ_eight, Fin.rev]
    simp [h1, h5, h7]
    ring
  have hv34 : v 4 = -v 3 := by linear_combination h34
  have hv3sq : v 3 * v 3 = 0 := by
    rw [hform, hv34] at hiso
    linear_combination -(1 / 2 : ℂ) * hiso
  have hv3 : v 3 = 0 := mul_self_eq_zero.mp hv3sq
  have hv4 : v 4 = 0 := by rw [hv34, hv3, neg_zero]
  exact (mem_E026_iff v).mpr ⟨h1, hv3, hv4, h5, h7⟩

private lemma fiber_union : componentX3 ∪ componentY2 = Set.univ := by
  ext p
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  by_cases he2 : Pi.single (2 : Fin 8) (1 : ℂ) ∈ p.1.1.1
  · exact Or.inl he2
  · right
    change p.1.1.2 = E026
    have hF2_le : p.1.1.1 ≤ E026 := fiber_F2_le_E026 p
    have hnil : InNilradical p.1 spaltensteinX := (mem_fiber_iff p.1).mp p.2
    let proj : p.1.1.1 →ₗ[ℂ] (Fin 2 → ℂ) :=
      { toFun := fun v => ![v.1 0, v.1 6]
        map_add' := fun u v => by ext i; fin_cases i <;> simp
        map_smul' := fun c v => by ext i; fin_cases i <;> simp }
    have hproj_inj : Function.Injective proj := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro ⟨v, hv⟩ hker
      have h0 : v 0 = 0 := congrFun hker 0
      have h6 : v 6 = 0 := congrFun hker 1
      obtain ⟨h1, h3, h4, h5, h7⟩ := (mem_E026_iff v).mp (hF2_le hv)
      have hv_eq : v = v 2 • Pi.single (2 : Fin 8) (1 : ℂ) := by
        ext i; fin_cases i <;> simp [h0, h1, h3, h4, h5, h6, h7]
      by_cases hv2 : v 2 = 0
      · apply Subtype.ext
        change v = 0
        rw [hv_eq, hv2, zero_smul]
      · exfalso
        apply he2
        have hsmul : (v 2)⁻¹ • v = Pi.single (2 : Fin 8) (1 : ℂ) := by
          calc (v 2)⁻¹ • v
              = (v 2)⁻¹ • (v 2 • Pi.single (2 : Fin 8) (1 : ℂ)) := by rw [← hv_eq]
            _ = ((v 2)⁻¹ * v 2) • Pi.single (2 : Fin 8) (1 : ℂ) := smul_smul _ _ _
            _ = Pi.single (2 : Fin 8) (1 : ℂ) := by rw [inv_mul_cancel₀ hv2, one_smul]
        rw [← hsmul]
        exact Submodule.smul_mem _ _ hv
    have hproj_surj : Function.Surjective proj :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
        rw [p.1.2.1, Module.finrank_fin_fun])).mp hproj_inj
    obtain ⟨⟨u₁, hu₁⟩, hu₁_eq⟩ := hproj_surj ![1, 0]
    obtain ⟨⟨u₂, hu₂⟩, hu₂_eq⟩ := hproj_surj ![0, 1]
    have hu₁_0 : u₁ 0 = 1 := congrFun hu₁_eq 0
    have hu₁_6 : u₁ 6 = 0 := congrFun hu₁_eq 1
    have hu₂_0 : u₂ 0 = 0 := congrFun hu₂_eq 0
    have hu₂_6 : u₂ 6 = 1 := congrFun hu₂_eq 1
    obtain ⟨hu₁_1, hu₁_3, hu₁_4, hu₁_5, hu₁_7⟩ := (mem_E026_iff u₁).mp (hF2_le hu₁)
    obtain ⟨hu₂_1, hu₂_3, hu₂_4, hu₂_5, hu₂_7⟩ := (mem_E026_iff u₂).mp (hF2_le hu₂)
    have hF3_le : p.1.1.2 ≤ E026 := by
      intro v hv
      have hxv : spaltensteinX.mulVec v ∈ p.1.1.1 := hnil.2.2.1 v hv
      have hxv_E : spaltensteinX.mulVec v ∈ E026 := hF2_le hxv
      have hxv_3 : (spaltensteinX.mulVec v) 3 = 0 := ((mem_E026_iff _).mp hxv_E).2.1
      rw [spaltensteinX_mulVec] at hxv_3
      have hv5 : v 5 = 0 := by
        change -v 5 = 0 at hxv_3
        linear_combination -hxv_3
      have hsym1 : symForm u₁ v = 0 := p.1.2.2.2.2 u₁ (p.1.2.2.2.1 hu₁) v hv
      have hsym2 : symForm u₂ v = 0 := p.1.2.2.2.2 u₂ (p.1.2.2.2.1 hu₂) v hv
      have hv7 : v 7 = 0 := by
        simp only [symForm, Fin.sum_univ_eight, Fin.rev] at hsym1
        simp [hu₁_0, hu₁_1, hu₁_3, hu₁_4, hu₁_5, hu₁_6, hu₁_7, hv5] at hsym1
        exact hsym1
      have hv1 : v 1 = 0 := by
        simp only [symForm, Fin.sum_univ_eight, Fin.rev] at hsym2
        simp [hu₂_0, hu₂_1, hu₂_3, hu₂_4, hu₂_5, hu₂_6, hu₂_7, hv5] at hsym2
        exact hsym2
      have hxv_eq : spaltensteinX.mulVec v = (v 3 + v 4) • Pi.single (2 : Fin 8) (1 : ℂ) := by
        rw [spaltensteinX_mulVec]
        ext i; fin_cases i <;> simp [hv1, hv5, hv7]
      have hv34 : v 3 + v 4 = 0 := by
        by_contra hne
        apply he2
        have hsmul : (v 3 + v 4)⁻¹ • spaltensteinX.mulVec v = Pi.single (2 : Fin 8) (1 : ℂ) := by
          rw [hxv_eq, smul_smul, inv_mul_cancel₀ hne, one_smul]
        rw [← hsmul]
        exact Submodule.smul_mem _ _ hxv
      have hiso : symForm v v = 0 := p.1.2.2.2.2 v hv v hv
      have hform : symForm v v = 2 * v 3 * v 4 := by
        simp only [symForm, Fin.sum_univ_eight, Fin.rev]
        simp [hv1, hv5, hv7]
        ring
      have hv4_neg : v 4 = -v 3 := by linear_combination hv34
      have hv3 : v 3 = 0 := mul_self_eq_zero.mp (by
        rw [hform, hv4_neg] at hiso
        linear_combination -(1 / 2 : ℂ) * hiso)
      have hv4 : v 4 = 0 := by rw [hv4_neg, hv3, neg_zero]
      exact (mem_E026_iff v).mpr ⟨hv1, hv3, hv4, hv5, hv7⟩
    exact Submodule.eq_of_le_of_finrank_eq hF3_le (by rw [p.1.2.2.1, finrank_E026])

end FiberClassification

section ZariskiAffineEngine

/-- Affine `n`-space `ℂⁿ` equipped with its Zariski topology. -/
private def ZariskiAff (n : ℕ) : Type := Fin n → ℂ

private noncomputable instance instZariskiAffTop (n : ℕ) : TopologicalSpace (ZariskiAff n) :=
  TopologicalSpace.generateFrom
    { U : Set (ZariskiAff n) | ∃ f : MvPolynomial (Fin n) ℂ,
        U = { a : ZariskiAff n | MvPolynomial.eval a f ≠ 0 } }

private lemma isTopologicalBasis_zariskiAff (n : ℕ) :
    TopologicalSpace.IsTopologicalBasis
      { U : Set (ZariskiAff n) | ∃ f : MvPolynomial (Fin n) ℂ,
          U = { a : ZariskiAff n | MvPolynomial.eval a f ≠ 0 } } := by
  refine ⟨?_, ?_, rfl⟩
  · rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩ a ⟨hf, hg⟩
    refine ⟨{ b | MvPolynomial.eval b (f * g) ≠ 0 }, ⟨f * g, rfl⟩, ?_, ?_⟩
    · change MvPolynomial.eval a (f * g) ≠ 0
      rw [map_mul]
      exact mul_ne_zero hf hg
    · intro b hb
      change MvPolynomial.eval b (f * g) ≠ 0 at hb
      rw [map_mul, mul_ne_zero_iff] at hb
      exact hb
  · ext a
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    exact ⟨Set.univ, ⟨1, by ext b; simp⟩, trivial⟩

private noncomputable def toPrimeSpec (n : ℕ) (a : ZariskiAff n) :
    PrimeSpectrum (MvPolynomial (Fin n) ℂ) :=
  ⟨RingHom.ker (MvPolynomial.eval a), RingHom.ker_isPrime _⟩

private lemma zariskiAff_inducing_primeSpectrum (n : ℕ) :
    Topology.IsInducing (toPrimeSpec n) := by
  rw [Topology.isInducing_iff]
  change TopologicalSpace.generateFrom _ =
    TopologicalSpace.induced (toPrimeSpec n) inferInstance
  rw [PrimeSpectrum.isTopologicalBasis_basic_opens.eq_generateFrom,
    induced_generateFrom_eq]
  congr 1
  ext U
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨(PrimeSpectrum.basicOpen f : Set _), ⟨f, rfl⟩, ?_⟩
    ext a
    simp [toPrimeSpec, RingHom.mem_ker]
  · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
    refine ⟨f, ?_⟩
    ext a
    simp [toPrimeSpec, RingHom.mem_ker]

private lemma ringKrullDim_complex : ringKrullDim ℂ = 0 := by
  refine le_antisymm ?_ (ringKrullDim_nonneg_of_nontrivial (R := ℂ))
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim ℂ]
  have : Subsingleton (PrimeSpectrum ℂ) := by
    refine ⟨fun p q => PrimeSpectrum.ext ?_⟩
    have hp : p.asIdeal = ⊥ := (Ideal.eq_bot_or_top p.asIdeal).resolve_right p.isPrime.ne_top
    have hq : q.asIdeal = ⊥ := (Ideal.eq_bot_or_top q.asIdeal).resolve_right q.isPrime.ne_top
    exact hp.trans hq.symm
  have : DiscreteTopology (PrimeSpectrum ℂ) := inferInstance
  exact topologicalKrullDim_zero_of_discreteTopology (PrimeSpectrum ℂ)

private lemma topologicalKrullDim_zariskiAff_le (n : ℕ) :
    topologicalKrullDim (ZariskiAff n) ≤ (n : WithBot ℕ∞) := by
  calc topologicalKrullDim (ZariskiAff n)
      ≤ topologicalKrullDim (PrimeSpectrum (MvPolynomial (Fin n) ℂ)) :=
          (zariskiAff_inducing_primeSpectrum n).topologicalKrullDim_le
    _ = ringKrullDim (MvPolynomial (Fin n) ℂ) :=
          PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (MvPolynomial (Fin n) ℂ)
    _ = ringKrullDim ℂ + Nat.card (Fin n) :=
          MvPolynomial.ringKrullDim_of_isNoetherianRing
    _ = (n : WithBot ℕ∞) := by
          rw [ringKrullDim_complex, Nat.card_fin]
          simp

private lemma irreducibleSpace_zariskiAff (n : ℕ) : IrreducibleSpace (ZariskiAff n) := by
  refine { toNonempty := ⟨fun _ => 0⟩, isPreirreducible_univ := ?_ }
  intro U V hU hV ⟨a, _, ha⟩ ⟨b, _, hb⟩
  obtain ⟨_, ⟨f, rfl⟩, hfa, hfU⟩ :=
    (isTopologicalBasis_zariskiAff n).exists_subset_of_mem_open ha hU
  obtain ⟨_, ⟨g, rfl⟩, hgb, hgV⟩ :=
    (isTopologicalBasis_zariskiAff n).exists_subset_of_mem_open hb hV
  have hfa' : MvPolynomial.eval (a : Fin n → ℂ) f ≠ 0 := hfa
  have hgb' : MvPolynomial.eval (b : Fin n → ℂ) g ≠ 0 := hgb
  have hf0 : f ≠ 0 := by
    intro h; rw [h, map_zero] at hfa'; exact hfa' rfl
  have hg0 : g ≠ 0 := by
    intro h; rw [h, map_zero] at hgb'; exact hgb' rfl
  have hfg0 : f * g ≠ 0 := mul_ne_zero hf0 hg0
  have hex : ∃ c : ZariskiAff n, MvPolynomial.eval (c : Fin n → ℂ) (f * g) ≠ 0 := by
    by_contra hall
    push Not at hall
    have : Infinite ℂ := Infinite.of_injective ((↑) : ℕ → ℂ) Nat.cast_injective
    exact hfg0 (MvPolynomial.funext fun c => by rw [hall c, map_zero])
  obtain ⟨c, hc⟩ := hex
  rw [map_mul, mul_ne_zero_iff] at hc
  exact ⟨c, trivial, hfU hc.1, hgV hc.2⟩

private lemma le_topologicalKrullDim_zariskiAff (n : ℕ) :
    (n : WithBot ℕ∞) ≤ topologicalKrullDim (ZariskiAff n) := by
  let Z : Fin (n + 1) → TopologicalSpace.IrreducibleCloseds (ZariskiAff n) := fun k =>
    { carrier := { a : ZariskiAff n | ∀ i : Fin n, k.val ≤ i.val → a i = 0 }
      isIrreducible' := by
        let pad : ZariskiAff k.val → ZariskiAff n := fun b i =>
          if h : i.val < k.val then b ⟨i.val, h⟩ else 0
        have hcont : Continuous pad := by
          refine continuous_generateFrom_iff.mpr ?_
          rintro _ ⟨f, rfl⟩
          let g : MvPolynomial (Fin k.val) ℂ :=
            MvPolynomial.aeval (fun i : Fin n =>
              if h : i.val < k.val then MvPolynomial.X ⟨i.val, h⟩ else 0) f
          have heq : pad ⁻¹' { a | MvPolynomial.eval a f ≠ 0 } =
              { b : ZariskiAff k.val | MvPolynomial.eval b g ≠ 0 } := by
            ext b
            let b' : Fin k.val → ℂ := b
            let pb' : Fin n → ℂ := pad b
            change MvPolynomial.eval pb' f ≠ 0 ↔ MvPolynomial.eval b' g ≠ 0
            have heval : MvPolynomial.eval pb' f =
                MvPolynomial.eval b' (MvPolynomial.aeval (fun i : Fin n =>
                  if h : i.val < k.val then MvPolynomial.X ⟨i.val, h⟩ else 0) f) := by
              induction f using MvPolynomial.induction_on with
              | C c => simp
              | add p q hp hq => simp [hp, hq]
              | mul_X p i hp =>
                simp only [map_mul, hp, MvPolynomial.aeval_X]
                by_cases hi : i.val < k.val
                · simp only [pb', pad, hi, ↓reduceDIte, MvPolynomial.eval_X]; rfl
                · simp [pb', pad, hi]
            rw [heval]
          rw [heq]
          exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨g, rfl⟩
        have himg : Set.range pad = { a : ZariskiAff n | ∀ i : Fin n, k.val ≤ i.val → a i = 0 } := by
          ext a
          constructor
          · rintro ⟨b, rfl⟩ i hi
            have hlt : ¬ i.val < k.val := Nat.not_lt.mpr hi
            simp [pad, hlt]
          · intro ha
            refine ⟨fun j => a ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩, ?_⟩
            funext i
            by_cases hi : i.val < k.val
            · simp [pad, hi]
            · simp [pad, hi, ha i (Nat.le_of_not_lt hi)]
        rw [← himg, ← Set.image_univ]
        have := irreducibleSpace_zariskiAff k.val
        exact IsIrreducible.image (IrreducibleSpace.isIrreducible_univ (X := ZariskiAff k.val)) pad hcont.continuousOn
      isClosed' := by
        rw [← isOpen_compl_iff]
        have heq : { a : ZariskiAff n | ∀ i : Fin n, k.val ≤ i.val → a i = 0 }ᶜ =
            ⋃ (i : Fin n) (_ : k.val ≤ i.val),
              { a : ZariskiAff n | MvPolynomial.eval a (MvPolynomial.X i) ≠ 0 } := by
          ext a
          let a' : Fin n → ℂ := a
          simp only [Set.mem_compl_iff, Set.mem_iUnion]
          change (¬ ∀ i : Fin n, k.val ≤ i.val → a' i = 0) ↔
            ∃ i : Fin n, ∃ _ : k.val ≤ i.val, MvPolynomial.eval a' (MvPolynomial.X i) ≠ 0
          simp only [MvPolynomial.eval_X, exists_prop]
          push Not
          rfl
        rw [heq]
        refine isOpen_iUnion fun i => isOpen_iUnion fun _ => ?_
        exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨MvPolynomial.X i, rfl⟩ }
  have hmono : StrictMono Z := by
    intro k₁ k₂ hlt
    refine lt_of_le_of_ne ?_ ?_
    · intro a ha i hi
      exact ha i (le_trans (le_of_lt hlt) hi)
    · intro heq
      have hmem : Pi.single ⟨k₁.val, lt_of_lt_of_le hlt (Nat.le_of_lt_succ k₂.isLt)⟩ (1 : ℂ) ∈
          (Z k₂ : Set (ZariskiAff n)) := by
        intro i hi
        have hne : i ≠ ⟨k₁.val, lt_of_lt_of_le hlt (Nat.le_of_lt_succ k₂.isLt)⟩ := by
          intro h
          have : i.val = k₁.val := congrArg Fin.val h
          omega
        exact Pi.single_eq_of_ne hne _
      rw [← heq] at hmem
      have hzero := hmem ⟨k₁.val, lt_of_lt_of_le hlt (Nat.le_of_lt_succ k₂.isLt)⟩ le_rfl
      simp at hzero
  let s : LTSeries (TopologicalSpace.IrreducibleCloseds (ZariskiAff n)) :=
    { length := n
      toFun := Z
      step := fun _ => hmono Fin.castSucc_lt_succ }
  have hle : (s.length : WithBot ℕ∞) ≤ topologicalKrullDim (ZariskiAff n) :=
    le_iSup (fun p : LTSeries (TopologicalSpace.IrreducibleCloseds (ZariskiAff n)) =>
      (p.length : WithBot ℕ∞)) s
  exact hle

private lemma topologicalKrullDim_zariskiAff (n : ℕ) :
    topologicalKrullDim (ZariskiAff n) = (n : WithBot ℕ∞) :=
  le_antisymm (topologicalKrullDim_zariskiAff_le n) (le_topologicalKrullDim_zariskiAff n)

private lemma irreducibleSpace_of_open_cover_common_point {X : Type*} [TopologicalSpace X]
    {ι : Type*} (U : ι → Set X) (hopen : ∀ i, IsOpen (U i))
    (hirr : ∀ i, IsIrreducible (U i)) (hcover : ∀ x : X, ∃ i, x ∈ U i)
    (x₀ : X) (hx₀ : ∀ i, x₀ ∈ U i) :
    IrreducibleSpace X := by
  refine { toNonempty := ⟨x₀⟩, isPreirreducible_univ := ?_ }
  intro A B hA hB ⟨a, _, ha⟩ ⟨b, _, hb⟩
  obtain ⟨i, hi⟩ := hcover a
  obtain ⟨j, hj⟩ := hcover b
  have hAi : (U i ∩ (A ∩ U j)).Nonempty :=
    (hirr i).2 A (U j) hA (hopen j) ⟨a, hi, ha⟩ ⟨x₀, hx₀ i, hx₀ j⟩
  obtain ⟨c, _, hcA, hcUj⟩ := hAi
  have hABj := (hirr j).2 A B hA hB ⟨c, hcUj, hcA⟩ ⟨b, hj, hb⟩
  obtain ⟨d, _, hdA, hdB⟩ := hABj
  exact ⟨d, trivial, hdA, hdB⟩

private lemma isIrreducible_subset_union_closed {X : Type*} [TopologicalSpace X]
    {s A B : Set X} (hs : IsIrreducible s) (hA : IsClosed A) (hB : IsClosed B)
    (hsub : s ⊆ A ∪ B) : s ⊆ A ∨ s ⊆ B := by
  by_contra h
  push Not at h
  rcases h with ⟨hA', hB'⟩
  rw [Set.not_subset] at hA' hB'
  obtain ⟨a, ha_s, ha_A⟩ := hA'
  obtain ⟨b, hb_s, hb_B⟩ := hB'
  obtain ⟨c, hc_s, hc_A, hc_B⟩ :=
    hs.isPreirreducible Aᶜ Bᶜ hA.isOpen_compl hB.isOpen_compl ⟨a, ha_s, ha_A⟩ ⟨b, hb_s, hb_B⟩
  rcases hsub hc_s with h1 | h2
  · exact hc_A h1
  · exact hc_B h2

private lemma topologicalKrullDim_le_of_open_cover {X : Type*} [TopologicalSpace X]
    {ι : Type*} (U : ι → Set X) (hopen : ∀ i, IsOpen (U i))
    (hcover : ∀ x : X, ∃ i, x ∈ U i) {d : WithBot ℕ∞}
    (hdim : ∀ i, topologicalKrullDim (U i) ≤ d) :
    topologicalKrullDim X ≤ d := by
  unfold topologicalKrullDim Order.krullDim
  refine iSup_le fun p => ?_
  obtain ⟨x, hx⟩ := (p 0).isIrreducible.1
  obtain ⟨i, hi⟩ := hcover x
  have hmem : ∀ j : Fin (p.length + 1), x ∈ (p j : Set X) := fun j =>
    p.monotone (Fin.zero_le j) hx
  let q : Fin (p.length + 1) → TopologicalSpace.IrreducibleCloseds (U i) := fun j =>
    { carrier := Subtype.val ⁻¹' (p j : Set X)
      isIrreducible' := by
        refine ⟨⟨⟨x, hi⟩, hmem j⟩, ?_⟩
        intro A B hA hB
        rw [isOpen_induced_iff] at hA hB
        obtain ⟨A', hA', rfl⟩ := hA
        obtain ⟨B', hB', rfl⟩ := hB
        rintro ⟨⟨a, haU⟩, haP, haA⟩ ⟨⟨b, hbU⟩, hbP, hbB⟩
        obtain ⟨c, hcP, hcA, hcB⟩ :=
          (p j).isIrreducible.2 (A' ∩ U i) (B' ∩ U i) (hA'.inter (hopen i)) (hB'.inter (hopen i))
            ⟨a, haP, haA, haU⟩ ⟨b, hbP, hbB, hbU⟩
        exact ⟨⟨c, hcA.2⟩, hcP, hcA.1, hcB.1⟩
      isClosed' := (p j).isClosed.preimage continuous_subtype_val }
  have hq_strict : ∀ j : Fin p.length, q j.castSucc < q j.succ := by
    intro j
    have hstep : p j.castSucc < p j.succ := p.step j
    refine lt_of_le_of_ne (fun y hy => hstep.le hy) ?_
    intro heq
    have hsub : (p j.succ : Set X) ⊆ (p j.castSucc : Set X) ∪ (U i)ᶜ := by
      intro y hy
      by_cases hyU : y ∈ U i
      · left
        have hy' : (⟨y, hyU⟩ : U i) ∈ (q j.succ : Set (U i)) := hy
        rw [← heq] at hy'
        exact hy'
      · exact Or.inr hyU
    rcases isIrreducible_subset_union_closed (p j.succ).isIrreducible
        (p j.castSucc).isClosed (hopen i).isClosed_compl hsub with h1 | h2
    · exact not_le_of_gt hstep h1
    · exact h2 (hmem j.succ) hi
  let s : LTSeries (TopologicalSpace.IrreducibleCloseds (U i)) :=
    { length := p.length
      toFun := q
      step := hq_strict }
  calc (p.length : WithBot ℕ∞)
      = (s.length : WithBot ℕ∞) := rfl
    _ ≤ topologicalKrullDim (U i) :=
        le_iSup (fun r : LTSeries (TopologicalSpace.IrreducibleCloseds (U i)) =>
          (r.length : WithBot ℕ∞)) s
    _ ≤ d := hdim i

end ZariskiAffineEngine

section PluckerCharts

private lemma plucker2_change_basis (u v : Fin 8 → ℂ) (a b c d : ℂ) :
    plucker2 (a • u + b • v) (c • u + d • v) = (a * d - b * c) • plucker2 u v := by
  ext ⟨i, j⟩
  simp only [plucker2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma plucker3_change_basis (u v w : Fin 8 → ℂ)
    (a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : ℂ) :
    plucker3 (a₁ • u + a₂ • v + a₃ • w) (b₁ • u + b₂ • v + b₃ • w) (c₁ • u + c₂ • v + c₃ • w) =
      (a₁ * (b₂ * c₃ - b₃ * c₂) - a₂ * (b₁ * c₃ - b₃ * c₁) + a₃ * (b₁ * c₂ - b₂ * c₁)) •
        plucker3 u v w := by
  ext ⟨i, j, k⟩
  simp only [plucker3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma plucker2_ne_zero_of_linIndep {u v : Fin 8 → ℂ}
    (hli : LinearIndependent ℂ ![u, v]) :
    ∃ ij : Fin 8 × Fin 8, plucker2 u v ij ≠ 0 := by
  by_contra h
  push Not at h
  have hu0 : u ≠ 0 := hli.ne_zero 0
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 8, u i₀ ≠ 0 := by
    by_contra hu; push Not at hu; exact hu0 (funext hu)
  have hv_eq : v = (v i₀ / u i₀) • u := by
    ext j
    have hij := h (i₀, j)
    simp only [plucker2] at hij
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hi₀]
    linear_combination hij
  have hrel : (-(v i₀ / u i₀)) • u + (1 : ℂ) • v = 0 := by
    nth_rw 2 [hv_eq]
    rw [one_smul, neg_smul, neg_add_cancel]
  have hsum : ∑ k : Fin 2, (![-(v i₀ / u i₀), (1 : ℂ)] k) • (![u, v] k) = 0 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hrel
  have h1 := Fintype.linearIndependent_iff.mp hli ![-(v i₀ / u i₀), 1] hsum 1
  simp at h1

private lemma plucker3_ne_zero_of_linIndep {u v w : Fin 8 → ℂ}
    (hli : LinearIndependent ℂ ![u, v, w]) :
    ∃ ijk : Fin 8 × Fin 8 × Fin 8, plucker3 u v w ijk ≠ 0 := by
  by_contra h
  push Not at h
  have hli2 : LinearIndependent ℂ ![u, v] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : ∑ k : Fin 3, (![g 0, g 1, 0] k) • (![u, v, w] k) = 0 := by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_smul, add_zero]
      simpa [Fin.sum_univ_two] using hg
    have hz := Fintype.linearIndependent_iff.mp hli ![g 0, g 1, 0] hsum
    intro i
    fin_cases i
    · exact hz 0
    · exact hz 1
  obtain ⟨⟨i₀, j₀⟩, hij₀⟩ := plucker2_ne_zero_of_linIndep hli2
  set d := plucker2 u v (i₀, j₀)
  set α := (v i₀ * w j₀ - v j₀ * w i₀) / d
  set β := (u j₀ * w i₀ - u i₀ * w j₀) / d
  have hw_eq : α • u + β • v + (1 : ℂ) • w = 0 := by
    ext k
    have hijk := h (i₀, j₀, k)
    simp only [plucker3] at hijk
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hmul : d * (α * u k + β * v k + 1 * w k) = 0 := by
      dsimp only [α, β]
      field_simp [hij₀]
      dsimp only [d, plucker2]
      linear_combination hijk
    exact (mul_eq_zero.mp hmul).resolve_left hij₀
  have hsum : ∑ k : Fin 3, (![α, β, (1 : ℂ)] k) • (![u, v, w] k) = 0 := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact hw_eq
  have h1 := Fintype.linearIndependent_iff.mp hli ![α, β, 1] hsum 2
  simp at h1

private lemma exists_plucker2_scale {F₂ : Submodule ℂ (Fin 8 → ℂ)}
    (hdim : Module.finrank ℂ F₂ = 2) {u v : Fin 8 → ℂ}
    (hu : u ∈ F₂) (hv : v ∈ F₂) (hli : LinearIndependent ℂ ![u, v]) :
    let b₂ := Module.finBasisOfFinrankEq ℂ F₂ hdim
    ∃ c : ℂ, c ≠ 0 ∧ plucker2 (b₂ 0).1 (b₂ 1).1 = c • plucker2 u v := by
  intro b₂
  let uv : Fin 2 → F₂ := ![⟨u, hu⟩, ⟨v, hv⟩]
  have hli' : LinearIndependent ℂ uv := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∑ k : Fin 2, g k • (![u, v] k) = 0 := by
      have := congrArg Subtype.val hg
      simpa [uv, Fin.sum_univ_two] using this
    exact Fintype.linearIndependent_iff.mp hli g hg'
  let Buv : Module.Basis (Fin 2) ℂ F₂ :=
    basisOfLinearIndependentOfCardEqFinrank hli' (by rw [Fintype.card_fin, hdim])
  have hb0 : (b₂ 0).1 = Buv.repr (b₂ 0) 0 • u + Buv.repr (b₂ 0) 1 • v := by
    have h := (Buv.sum_repr (b₂ 0)).symm
    have hval := congrArg Subtype.val h
    simpa [Buv, uv, Fin.sum_univ_two] using hval
  have hb1 : (b₂ 1).1 = Buv.repr (b₂ 1) 0 • u + Buv.repr (b₂ 1) 1 • v := by
    have h := (Buv.sum_repr (b₂ 1)).symm
    have hval := congrArg Subtype.val h
    simpa [Buv, uv, Fin.sum_univ_two] using hval
  have hpl := plucker2_change_basis u v
    (Buv.repr (b₂ 0) 0) (Buv.repr (b₂ 0) 1) (Buv.repr (b₂ 1) 0) (Buv.repr (b₂ 1) 1)
  rw [← hb0, ← hb1] at hpl
  refine ⟨_, ?_, hpl⟩
  intro hc
  rw [hc, zero_smul] at hpl
  have hb_li : LinearIndependent ℂ ![(b₂ 0).1, (b₂ 1).1] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∑ k : Fin 2, g k • b₂ k = 0 := by
      apply Subtype.ext
      simpa [Fin.sum_univ_two] using hg
    exact Fintype.linearIndependent_iff.mp b₂.linearIndependent g hg'
  obtain ⟨ij, hij⟩ := plucker2_ne_zero_of_linIndep hb_li
  exact hij (congrFun hpl ij)

private lemma exists_plucker3_scale {F₃ : Submodule ℂ (Fin 8 → ℂ)}
    (hdim : Module.finrank ℂ F₃ = 3) {u v w : Fin 8 → ℂ}
    (hu : u ∈ F₃) (hv : v ∈ F₃) (hw : w ∈ F₃) (hli : LinearIndependent ℂ ![u, v, w]) :
    let b₃ := Module.finBasisOfFinrankEq ℂ F₃ hdim
    ∃ c : ℂ, c ≠ 0 ∧ plucker3 (b₃ 0).1 (b₃ 1).1 (b₃ 2).1 = c • plucker3 u v w := by
  intro b₃
  let uvw : Fin 3 → F₃ := ![⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩]
  have hli' : LinearIndependent ℂ uvw := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∑ k : Fin 3, g k • (![u, v, w] k) = 0 := by
      have := congrArg Subtype.val hg
      simpa [uvw, Fin.sum_univ_three] using this
    exact Fintype.linearIndependent_iff.mp hli g hg'
  let Buvw : Module.Basis (Fin 3) ℂ F₃ :=
    basisOfLinearIndependentOfCardEqFinrank hli' (by rw [Fintype.card_fin, hdim])
  have hrep : ∀ m : Fin 3, (b₃ m).1 =
      Buvw.repr (b₃ m) 0 • u + Buvw.repr (b₃ m) 1 • v + Buvw.repr (b₃ m) 2 • w := by
    intro m
    have h := (Buvw.sum_repr (b₃ m)).symm
    have hval := congrArg Subtype.val h
    simpa [Buvw, uvw, Fin.sum_univ_three, add_assoc] using hval
  have hpl := plucker3_change_basis u v w
    (Buvw.repr (b₃ 0) 0) (Buvw.repr (b₃ 0) 1) (Buvw.repr (b₃ 0) 2)
    (Buvw.repr (b₃ 1) 0) (Buvw.repr (b₃ 1) 1) (Buvw.repr (b₃ 1) 2)
    (Buvw.repr (b₃ 2) 0) (Buvw.repr (b₃ 2) 1) (Buvw.repr (b₃ 2) 2)
  rw [← hrep 0, ← hrep 1, ← hrep 2] at hpl
  refine ⟨_, ?_, hpl⟩
  intro hc
  rw [hc, zero_smul] at hpl
  have hb_li : LinearIndependent ℂ ![(b₃ 0).1, (b₃ 1).1, (b₃ 2).1] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∑ k : Fin 3, g k • b₃ k = 0 := by
      apply Subtype.ext
      simpa [Fin.sum_univ_three] using hg
    exact Fintype.linearIndependent_iff.mp b₃.linearIndependent g hg'
  obtain ⟨ijk, hijk⟩ := plucker3_ne_zero_of_linIndep hb_li
  exact hijk (congrFun hpl ijk)

private lemma exists_pluckerOf_scale (p : OFl23)
    {u v w₁ w₂ w₃ : Fin 8 → ℂ}
    (hu : u ∈ p.1.1) (hv : v ∈ p.1.1) (hli2 : LinearIndependent ℂ ![u, v])
    (hw₁ : w₁ ∈ p.1.2) (hw₂ : w₂ ∈ p.1.2) (hw₃ : w₃ ∈ p.1.2)
    (hli3 : LinearIndependent ℂ ![w₁, w₂, w₃]) :
    ∃ c₁ c₂ : ℂ, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧
      pluckerOf p = Sum.elim (fun ij => c₁ * plucker2 u v ij)
        (fun ijk => c₂ * plucker3 w₁ w₂ w₃ ijk) := by
  obtain ⟨c₁, hc₁, hpl2⟩ := exists_plucker2_scale p.2.1 hu hv hli2
  obtain ⟨c₂, hc₂, hpl3⟩ := exists_plucker3_scale p.2.2.1 hw₁ hw₂ hw₃ hli3
  refine ⟨c₁, c₂, hc₁, hc₂, ?_⟩
  ext x
  cases x with
  | inl ij =>
    simpa [pluckerOf] using congrFun hpl2 ij
  | inr ijk =>
    simpa [pluckerOf] using congrFun hpl3 ijk

private lemma isOpen_pluckerBasic {P : MvPolynomial PluckerVar ℂ} {d₁ d₂ : ℕ}
    (hP : IsBihomogeneous d₁ d₂ P) :
    IsOpen { p : OFl23 | MvPolynomial.eval (pluckerOf p) P ≠ 0 } :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨P, d₁, d₂, hP, rfl⟩

private lemma isBihomogeneous_X_inl (ij : Fin 8 × Fin 8) :
    IsBihomogeneous 1 0 (MvPolynomial.X (Sum.inl ij)) := by
  intro c₁ c₂ x
  simp

private lemma isBihomogeneous_X_inr (ijk : Fin 8 × Fin 8 × Fin 8) :
    IsBihomogeneous 0 1 (MvPolynomial.X (Sum.inr ijk)) := by
  intro c₁ c₂ x
  simp

private lemma isOpen_plucker_inl (ij : Fin 8 × Fin 8) :
    IsOpen { p : OFl23 | pluckerOf p (Sum.inl ij) ≠ 0 } := by
  simpa using isOpen_pluckerBasic (isBihomogeneous_X_inl ij)

private lemma isOpen_plucker_inr (ijk : Fin 8 × Fin 8 × Fin 8) :
    IsOpen { p : OFl23 | pluckerOf p (Sum.inr ijk) ≠ 0 } := by
  simpa using isOpen_pluckerBasic (isBihomogeneous_X_inr ijk)

/-- Unified chart homeomorphism lemma: any bijection `φ : ZariskiAff d ≃ U` with polynomial
Plücker bases and rational Plücker inverse coordinates is a Zariski homeomorphism. -/
private lemma continuous_fiber_val : Continuous (fun p : parabolicSpringerFiber => p.1) :=
  continuous_subtype_val

private noncomputable def chartHomeomorph {S : Set parabolicSpringerFiber} {U : Set S} {d : ℕ}
    (φ : ZariskiAff d ≃ U)
    (Pu Pv Pw₁ Pw₂ Pw₃ : Fin 8 → MvPolynomial (Fin d) ℂ)
    (hbasis : ∀ a : ZariskiAff d,
      let u : Fin 8 → ℂ := fun i => MvPolynomial.eval a (Pu i)
      let v : Fin 8 → ℂ := fun i => MvPolynomial.eval a (Pv i)
      let w₁ : Fin 8 → ℂ := fun i => MvPolynomial.eval a (Pw₁ i)
      let w₂ : Fin 8 → ℂ := fun i => MvPolynomial.eval a (Pw₂ i)
      let w₃ : Fin 8 → ℂ := fun i => MvPolynomial.eval a (Pw₃ i)
      u ∈ (φ a).1.1.1.1.1 ∧ v ∈ (φ a).1.1.1.1.1 ∧ LinearIndependent ℂ ![u, v] ∧
      w₁ ∈ (φ a).1.1.1.1.2 ∧ w₂ ∈ (φ a).1.1.1.1.2 ∧ w₃ ∈ (φ a).1.1.1.1.2 ∧
      LinearIndependent ℂ ![w₁, w₂, w₃])
    (den₁ : Fin 8 × Fin 8) (den₂ : Fin 8 × Fin 8 × Fin 8)
    (isInl : Fin d → Bool) (num : Fin d → PluckerVar) (sgn : Fin d → ℂ)
    (hnum : ∀ k : Fin d,
      (isInl k = true → ∃ ij, num k = Sum.inl ij) ∧
      (isInl k = false → ∃ ijk, num k = Sum.inr ijk))
    (hsgn : ∀ k : Fin d, sgn k * sgn k = 1)
    (hrat : ∀ p : U,
      pluckerOf p.1.1.1 (Sum.inl den₁) ≠ 0 ∧
      pluckerOf p.1.1.1 (Sum.inr den₂) ≠ 0 ∧
      ∀ k : Fin d,
        pluckerOf p.1.1.1 (num k) =
          sgn k * (φ.symm p k) *
            pluckerOf p.1.1.1 (if isInl k then Sum.inl den₁ else Sum.inr den₂)) :
    ZariskiAff d ≃ₜ U where
  toEquiv := φ
  continuous_toFun := by
    let ι : U → OFl23 := fun p => p.1.1.1
    have hind : Topology.IsInducing ι :=
      Topology.IsInducing.subtypeVal.comp
        (Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal)
    rw [hind.continuous_iff]
    refine continuous_generateFrom_iff.mpr ?_
    rintro _ ⟨P, d₁, d₂, hP, rfl⟩
    let plPoly : PluckerVar → MvPolynomial (Fin d) ℂ :=
      Sum.elim
        (fun ij => Pu ij.1 * Pv ij.2 - Pu ij.2 * Pv ij.1)
        (fun ijk =>
          Pw₁ ijk.1 * (Pw₂ ijk.2.1 * Pw₃ ijk.2.2 - Pw₂ ijk.2.2 * Pw₃ ijk.2.1) -
          Pw₁ ijk.2.1 * (Pw₂ ijk.1 * Pw₃ ijk.2.2 - Pw₂ ijk.2.2 * Pw₃ ijk.1) +
          Pw₁ ijk.2.2 * (Pw₂ ijk.1 * Pw₃ ijk.2.1 - Pw₂ ijk.2.1 * Pw₃ ijk.1))
    let f : MvPolynomial (Fin d) ℂ := MvPolynomial.aeval plPoly P
    have heq : (ι ∘ φ) ⁻¹' { p : OFl23 | MvPolynomial.eval (pluckerOf p) P ≠ 0 } =
        { a : ZariskiAff d | MvPolynomial.eval a f ≠ 0 } := by
      ext a
      let a' : Fin d → ℂ := a
      change MvPolynomial.eval (pluckerOf (φ a).1.1.1) P ≠ 0 ↔ MvPolynomial.eval a' f ≠ 0
      obtain ⟨hu, hv, hli2, hw₁, hw₂, hw₃, hli3⟩ := hbasis a
      obtain ⟨c₁, c₂, hc₁, hc₂, hpl⟩ :=
        exists_pluckerOf_scale (φ a).1.1.1 hu hv hli2 hw₁ hw₂ hw₃ hli3
      let basePl : PluckerVar → ℂ :=
        Sum.elim
          (plucker2 (fun i => MvPolynomial.eval a' (Pu i)) (fun i => MvPolynomial.eval a' (Pv i)))
          (plucker3 (fun i => MvPolynomial.eval a' (Pw₁ i))
            (fun i => MvPolynomial.eval a' (Pw₂ i)) (fun i => MvPolynomial.eval a' (Pw₃ i)))
      have heval_Q : ∀ Q : MvPolynomial PluckerVar ℂ,
          MvPolynomial.eval a' (MvPolynomial.aeval plPoly Q) = MvPolynomial.eval basePl Q := by
        intro Q
        induction Q using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p v hp =>
          simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]
          congr 1
          cases v with
          | inl ij => simp [plPoly, basePl, plucker2]
          | inr ijk => simp [plPoly, basePl, plucker3]
      have hpl' : pluckerOf (φ a).1.1.1 =
          Sum.elim (fun ij => c₁ * basePl (Sum.inl ij)) (fun ijk => c₂ * basePl (Sum.inr ijk)) := hpl
      rw [hpl', hP c₁ c₂ basePl, ← heval_Q P]
      have hc : c₁ ^ d₁ * c₂ ^ d₂ ≠ 0 := mul_ne_zero (pow_ne_zero d₁ hc₁) (pow_ne_zero d₂ hc₂)
      exact mul_ne_zero_iff_left hc
    change IsOpen ((ι ∘ φ) ⁻¹' { p : OFl23 | MvPolynomial.eval (pluckerOf p) P ≠ 0 })
    rw [heq]
    exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨f, rfl⟩
  continuous_invFun := by
    refine continuous_generateFrom_iff.mpr ?_
    rintro _ ⟨f, rfl⟩
    let S₁ : Finset (Fin d) := Finset.univ.filter (fun k => isInl k = true)
    let S₂ : Finset (Fin d) := Finset.univ.filter (fun k => isInl k = false)
    let N : ℕ := f.support.sup (fun m => ∑ k : Fin d, m k)
    let P : MvPolynomial PluckerVar ℂ :=
      ∑ m ∈ f.support,
        MvPolynomial.C (f.coeff m) *
          (MvPolynomial.X (Sum.inl den₁)) ^ (N - ∑ k ∈ S₁, m k) *
          (MvPolynomial.X (Sum.inr den₂)) ^ (N - ∑ k ∈ S₂, m k) *
          ∏ k : Fin d, (MvPolynomial.C (sgn k) * MvPolynomial.X (num k)) ^ (m k)
    have hP_bihom : IsBihomogeneous N N P := by
      intro c₁ c₂ x
      simp only [P, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_le : ∑ k : Fin d, m k ≤ N := Finset.le_sup (f := fun m => ∑ k : Fin d, m k) hm
      have hpart : ∑ k ∈ S₁, m k + ∑ k ∈ S₂, m k = ∑ k : Fin d, m k := by
        rw [← Finset.sum_union]
        · refine Finset.sum_congr ?_ fun _ _ => rfl
          ext k; simp [S₁, S₂]
        · rw [Finset.disjoint_left]
          intro k hk₁ hk₂
          simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
          rw [hk₁] at hk₂
          exact Bool.noConfusion hk₂
      have hle1 : ∑ k ∈ S₁, m k ≤ N := by omega
      have hle2 : ∑ k ∈ S₂, m k ≤ N := by omega
      have hprod :
          ∏ k : Fin d,
            (sgn k *
              Sum.elim (fun ij => c₁ * x (Sum.inl ij)) (fun ijk => c₂ * x (Sum.inr ijk)) (num k)) ^
                m k =
          c₁ ^ (∑ k ∈ S₁, m k) * c₂ ^ (∑ k ∈ S₂, m k) *
            ∏ k : Fin d, (sgn k * x (num k)) ^ m k := by
        have hsplit :
            ∏ k : Fin d,
              (sgn k *
                Sum.elim (fun ij => c₁ * x (Sum.inl ij)) (fun ijk => c₂ * x (Sum.inr ijk))
                  (num k)) ^ m k =
            (∏ k : Fin d, (if isInl k = true then c₁ else c₂) ^ m k) *
              ∏ k : Fin d, (sgn k * x (num k)) ^ m k := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun k _ => ?_
          cases hbool : isInl k
          · obtain ⟨ijk, hijk⟩ := (hnum k).2 hbool
            simp only [hijk, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte]
            rw [← mul_pow]; congr 1; ring
          · obtain ⟨ij, hij⟩ := (hnum k).1 hbool
            simp only [hij, Sum.elim_inl, ↓reduceIte]
            rw [← mul_pow]; congr 1; ring
        rw [hsplit]
        congr 1
        have hunion : (Finset.univ : Finset (Fin d)) = S₁ ∪ S₂ := by
          ext k; simp [S₁, S₂]
        have hdisj : Disjoint S₁ S₂ := by
          rw [Finset.disjoint_left]
          intro k hk₁ hk₂
          simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
          rw [hk₁] at hk₂
          exact Bool.noConfusion hk₂
        rw [hunion, Finset.prod_union hdisj, ← Finset.prod_pow_eq_pow_sum,
          ← Finset.prod_pow_eq_pow_sum]
        congr 1
        · refine Finset.prod_congr rfl fun k hk => ?_
          simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          simp [hk]
        · refine Finset.prod_congr rfl fun k hk => ?_
          simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          simp [hk]
      simp only [map_mul, map_pow, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Sum.elim_inl, Sum.elim_inr]
      rw [hprod, mul_pow, mul_pow]
      have hpow1 : c₁ ^ (N - ∑ k ∈ S₁, m k) * c₁ ^ (∑ k ∈ S₁, m k) = c₁ ^ N := by
        rw [← pow_add, Nat.sub_add_cancel hle1]
      have hpow2 : c₂ ^ (N - ∑ k ∈ S₂, m k) * c₂ ^ (∑ k ∈ S₂, m k) = c₂ ^ N := by
        rw [← pow_add, Nat.sub_add_cancel hle2]
      calc f.coeff m * (c₁ ^ (N - ∑ k ∈ S₁, m k) * x (Sum.inl den₁) ^ (N - ∑ k ∈ S₁, m k)) *
              (c₂ ^ (N - ∑ k ∈ S₂, m k) * x (Sum.inr den₂) ^ (N - ∑ k ∈ S₂, m k)) *
              (c₁ ^ (∑ k ∈ S₁, m k) * c₂ ^ (∑ k ∈ S₂, m k) *
                ∏ k : Fin d, (sgn k * x (num k)) ^ m k)
          = (c₁ ^ (N - ∑ k ∈ S₁, m k) * c₁ ^ (∑ k ∈ S₁, m k)) *
              (c₂ ^ (N - ∑ k ∈ S₂, m k) * c₂ ^ (∑ k ∈ S₂, m k)) *
              (f.coeff m * x (Sum.inl den₁) ^ (N - ∑ k ∈ S₁, m k) *
                x (Sum.inr den₂) ^ (N - ∑ k ∈ S₂, m k) *
                ∏ k : Fin d, (sgn k * x (num k)) ^ m k) := by ring
        _ = c₁ ^ N * c₂ ^ N *
              (f.coeff m * x (Sum.inl den₁) ^ (N - ∑ k ∈ S₁, m k) *
                x (Sum.inr den₂) ^ (N - ∑ k ∈ S₂, m k) *
                ∏ k : Fin d, (sgn k * x (num k)) ^ m k) := by rw [hpow1, hpow2]
    have hpre : φ.symm ⁻¹' { a : ZariskiAff d | MvPolynomial.eval a f ≠ 0 } =
        { p : U | MvPolynomial.eval (pluckerOf p.1.1.1) P ≠ 0 } := by
      ext p
      change MvPolynomial.eval (φ.symm p) f ≠ 0 ↔ MvPolynomial.eval (pluckerOf p.1.1.1) P ≠ 0
      obtain ⟨hden1, hden2, hrat_k⟩ := hrat p
      have heval_P : MvPolynomial.eval (pluckerOf p.1.1.1) P =
          (pluckerOf p.1.1.1 (Sum.inl den₁)) ^ N * (pluckerOf p.1.1.1 (Sum.inr den₂)) ^ N *
            MvPolynomial.eval (φ.symm p : Fin d → ℂ) f := by
        let q : Fin d → ℂ := φ.symm p
        change MvPolynomial.eval (pluckerOf p.1.1.1) P =
          (pluckerOf p.1.1.1 (Sum.inl den₁)) ^ N * (pluckerOf p.1.1.1 (Sum.inr den₂)) ^ N *
            MvPolynomial.eval q f
        have hf_eq := MvPolynomial.eval_eq' q f
        rw [hf_eq]
        simp only [P, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm_le : ∑ k : Fin d, m k ≤ N := Finset.le_sup (f := fun m => ∑ k : Fin d, m k) hm
        have hpart : ∑ k ∈ S₁, m k + ∑ k ∈ S₂, m k = ∑ k : Fin d, m k := by
          rw [← Finset.sum_union]
          · refine Finset.sum_congr ?_ fun _ _ => rfl
            ext k; simp [S₁, S₂]
          · rw [Finset.disjoint_left]
            intro k hk₁ hk₂
            simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
            rw [hk₁] at hk₂
            exact Bool.noConfusion hk₂
        have hle1 : ∑ k ∈ S₁, m k ≤ N := by omega
        have hle2 : ∑ k ∈ S₂, m k ≤ N := by omega
        simp only [map_mul, map_pow, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X]
        have hprod :
            ∏ k : Fin d, (sgn k * pluckerOf p.1.1.1 (num k)) ^ m k =
            (pluckerOf p.1.1.1 (Sum.inl den₁)) ^ (∑ k ∈ S₁, m k) *
              (pluckerOf p.1.1.1 (Sum.inr den₂)) ^ (∑ k ∈ S₂, m k) *
              ∏ k : Fin d, (φ.symm p k) ^ m k := by
          have hstep :
              ∏ k : Fin d, (sgn k * pluckerOf p.1.1.1 (num k)) ^ m k =
              (∏ k : Fin d,
                (pluckerOf p.1.1.1 (if isInl k then Sum.inl den₁ else Sum.inr den₂)) ^ m k) *
                ∏ k : Fin d, (φ.symm p k) ^ m k := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun k _ => ?_
            rw [hrat_k k, ← mul_pow]
            congr 1
            have hs := hsgn k
            calc sgn k * (sgn k * φ.symm p k *
                    pluckerOf p.1.1.1 (if isInl k = true then Sum.inl den₁ else Sum.inr den₂))
                = (sgn k * sgn k) * (pluckerOf p.1.1.1
                    (if isInl k = true then Sum.inl den₁ else Sum.inr den₂) * φ.symm p k) := by ring
              _ = pluckerOf p.1.1.1 (if isInl k = true then Sum.inl den₁ else Sum.inr den₂) *
                    φ.symm p k := by rw [hs, one_mul]
          rw [hstep]
          congr 1
          have hunion : (Finset.univ : Finset (Fin d)) = S₁ ∪ S₂ := by
            ext k; simp [S₁, S₂]
          have hdisj : Disjoint S₁ S₂ := by
            rw [Finset.disjoint_left]
            intro k hk₁ hk₂
            simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
            rw [hk₁] at hk₂
            exact Bool.noConfusion hk₂
          rw [hunion, Finset.prod_union hdisj, ← Finset.prod_pow_eq_pow_sum,
            ← Finset.prod_pow_eq_pow_sum]
          congr 1
          · refine Finset.prod_congr rfl fun k hk => ?_
            simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hk
            simp [hk]
          · refine Finset.prod_congr rfl fun k hk => ?_
            simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hk
            simp [hk]
        rw [hprod]
        have hpow1 : (pluckerOf p.1.1.1 (Sum.inl den₁)) ^ (N - ∑ k ∈ S₁, m k) *
            (pluckerOf p.1.1.1 (Sum.inl den₁)) ^ (∑ k ∈ S₁, m k) =
            (pluckerOf p.1.1.1 (Sum.inl den₁)) ^ N := by
          rw [← pow_add, Nat.sub_add_cancel hle1]
        have hpow2 : (pluckerOf p.1.1.1 (Sum.inr den₂)) ^ (N - ∑ k ∈ S₂, m k) *
            (pluckerOf p.1.1.1 (Sum.inr den₂)) ^ (∑ k ∈ S₂, m k) =
            (pluckerOf p.1.1.1 (Sum.inr den₂)) ^ N := by
          rw [← pow_add, Nat.sub_add_cancel hle2]

        calc f.coeff m * (pluckerOf p.1.1.1 (Sum.inl den₁)) ^ (N - ∑ k ∈ S₁, m k) *
                (pluckerOf p.1.1.1 (Sum.inr den₂)) ^ (N - ∑ k ∈ S₂, m k) *
                ((pluckerOf p.1.1.1 (Sum.inl den₁)) ^ (∑ k ∈ S₁, m k) *
                  (pluckerOf p.1.1.1 (Sum.inr den₂)) ^ (∑ k ∈ S₂, m k) *
                  ∏ k : Fin d, (φ.symm p k) ^ m k)
            = ((pluckerOf p.1.1.1 (Sum.inl den₁)) ^ (N - ∑ k ∈ S₁, m k) *
                (pluckerOf p.1.1.1 (Sum.inl den₁)) ^ (∑ k ∈ S₁, m k)) *
                ((pluckerOf p.1.1.1 (Sum.inr den₂)) ^ (N - ∑ k ∈ S₂, m k) *
                  (pluckerOf p.1.1.1 (Sum.inr den₂)) ^ (∑ k ∈ S₂, m k)) *
                (f.coeff m * ∏ k : Fin d, (φ.symm p k) ^ m k) := by ring
          _ = (pluckerOf p.1.1.1 (Sum.inl den₁)) ^ N * (pluckerOf p.1.1.1 (Sum.inr den₂)) ^ N *
                (f.coeff m * ∏ k : Fin d, (φ.symm p k) ^ m k) := by rw [hpow1, hpow2]
      rw [heval_P]
      have hden : (pluckerOf p.1.1.1 (Sum.inl den₁)) ^ N * (pluckerOf p.1.1.1 (Sum.inr den₂)) ^ N ≠ 0 :=
        mul_ne_zero (pow_ne_zero N hden1) (pow_ne_zero N hden2)
      exact (mul_ne_zero_iff_left hden).symm
    change IsOpen (φ.symm ⁻¹' { a : ZariskiAff d | MvPolynomial.eval a f ≠ 0 })
    rw [hpre]
    have hopen : IsOpen { p : OFl23 | MvPolynomial.eval (pluckerOf p) P ≠ 0 } :=
      isOpen_pluckerBasic hP_bihom
    exact hopen.preimage ((continuous_fiber_val.comp continuous_subtype_val).comp
      continuous_subtype_val)

end PluckerCharts

section ComponentY2Geometry

private lemma finrank_span_pair {u v : Fin 8 → ℂ} (hli : LinearIndependent ℂ ![u, v]) :
    Module.finrank ℂ (Submodule.span ℂ ({u, v} : Set (Fin 8 → ℂ))) = 2 := by
  have hrange : Submodule.span ℂ ({u, v} : Set (Fin 8 → ℂ)) =
      Submodule.span ℂ (Set.range ![u, v]) := by
    congr 1; ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  rw [hrange, finrank_span_eq_card hli, Fintype.card_fin]

private lemma finrank_span_triple {u v w : Fin 8 → ℂ} (hli : LinearIndependent ℂ ![u, v, w]) :
    Module.finrank ℂ (Submodule.span ℂ ({u, v, w} : Set (Fin 8 → ℂ))) = 3 := by
  have hrange : Submodule.span ℂ ({u, v, w} : Set (Fin 8 → ℂ)) =
      Submodule.span ℂ (Set.range ![u, v, w]) := by
    congr 1; ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  rw [hrange, finrank_span_eq_card hli, Fintype.card_fin]

private lemma E026_nilradical {F₂ : Submodule ℂ (Fin 8 → ℂ)}
    (hdim : Module.finrank ℂ F₂ = 2) (hle : F₂ ≤ E026) :
    InNilradical ⟨(F₂, E026), hdim, finrank_E026, hle, fun _ hu _ hv => E026_isotropic hu hv⟩
      spaltensteinX := by
  refine ⟨isSo8_spaltensteinX, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨h1, h3, h4, h5, h7⟩ := (mem_E026_iff v).mp (hle hv)
    rw [spaltensteinX_mulVec]
    ext i; fin_cases i <;> simp [h1, h3, h4, h5, h7]
  · intro v hv
    obtain ⟨h1, h3, h4, h5, h7⟩ := (mem_E026_iff v).mp hv
    have hx : spaltensteinX.mulVec v = 0 := by
      rw [spaltensteinX_mulVec]
      ext i; fin_cases i <;> simp [h1, h3, h4, h5, h7]
    rw [hx]
    exact F₂.zero_mem
  · intro v hv
    have h7 : v 7 = 0 := by
      have h := hv (Pi.single 0 1) (Submodule.subset_span (by simp))
      rw [symForm_single_left] at h; exact h
    have h5 : v 5 = 0 := by
      have h := hv (Pi.single 2 1) (Submodule.subset_span (by simp))
      rw [symForm_single_left] at h; exact h
    have h1 : v 1 = 0 := by
      have h := hv (Pi.single 6 1) (Submodule.subset_span (by simp))
      rw [symForm_single_left] at h; exact h
    rw [spaltensteinX_mulVec, mem_E026_iff]
    simp [h1, h5, h7]

private def mkY2 (u v : Fin 8 → ℂ) (hu : u ∈ E026) (hv : v ∈ E026)
    (hli : LinearIndependent ℂ ![u, v]) : componentY2 :=
  let F₂ := Submodule.span ℂ ({u, v} : Set (Fin 8 → ℂ))
  have hle : F₂ ≤ E026 := Submodule.span_le.mpr (by rintro x (rfl | rfl); exacts [hu, hv])
  let p : OFl23 :=
    ⟨(F₂, E026), finrank_span_pair hli, finrank_E026, hle, fun _ h₁ _ h₂ => E026_isotropic h₁ h₂⟩
  ⟨⟨p, (mem_fiber_iff p).mpr (E026_nilradical (finrank_span_pair hli) hle)⟩, rfl⟩

private lemma linIndep_E026_basis :
    LinearIndependent ℂ
      ![(Pi.single (0 : Fin 8) (1 : ℂ) : Fin 8 → ℂ), Pi.single 2 1, Pi.single 6 1] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  fin_cases i
  · have h := congrFun hg 0; simpa [Fin.sum_univ_three] using h
  · have h := congrFun hg 2; simpa [Fin.sum_univ_three] using h
  · have h := congrFun hg 6; simpa [Fin.sum_univ_three] using h

private lemma pluckerOf_Y2_scale (p : componentY2) :
    ∃ c₂ : ℂ, c₂ ≠ 0 ∧
      ∀ ijk, pluckerOf p.1.1 (Sum.inr ijk) =
        c₂ * plucker3 (Pi.single 0 1) (Pi.single 2 1) (Pi.single 6 1) ijk := by
  have hF3 : p.1.1.1.2 = E026 := p.2
  have h0 : Pi.single (0 : Fin 8) (1 : ℂ) ∈ p.1.1.1.2 := hF3 ▸ Submodule.subset_span (by simp)
  have h2 : Pi.single (2 : Fin 8) (1 : ℂ) ∈ p.1.1.1.2 := hF3 ▸ Submodule.subset_span (by simp)
  have h6 : Pi.single (6 : Fin 8) (1 : ℂ) ∈ p.1.1.1.2 := hF3 ▸ Submodule.subset_span (by simp)
  obtain ⟨c₂, hc₂, hpl⟩ := exists_plucker3_scale p.1.1.2.2.1 h0 h2 h6 linIndep_E026_basis
  refine ⟨c₂, hc₂, fun ijk => ?_⟩
  simpa [pluckerOf] using congrFun hpl ijk

/-- Cyclic triple `(i₀, i₁, i₂)` indexing the 3 standard affine charts on `Y₂ ≅ ℙ²`. -/
private def y2Idx : Fin 3 → Fin 8 × Fin 8 × Fin 8
  | 0 => (0, 2, 6)
  | 1 => (2, 6, 0)
  | 2 => (6, 0, 2)

private def UY (idx : Fin 3) : Set componentY2 :=
  let (_, i₁, i₂) := y2Idx idx
  { p : componentY2 | pluckerOf p.1.1 (Sum.inl (i₁, i₂)) ≠ 0 }

private lemma isOpen_UY (idx : Fin 3) : IsOpen (UY idx) := by
  dsimp only [UY]
  exact (isOpen_plucker_inl _).preimage
    (continuous_fiber_val.comp continuous_subtype_val)

private noncomputable def chartY (idx : Fin 3) : ZariskiAff 2 ≃ₜ UY idx := by
  set i₀ := (y2Idx idx).1
  set i₁ := (y2Idx idx).2.1
  set i₂ := (y2Idx idx).2.2
  have hdistinct : i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂ := by
    fin_cases idx <;> decide
  have hmemE : ∀ j ∈ ({i₀, i₁, i₂} : Finset (Fin 8)), Pi.single j (1 : ℂ) ∈ E026 := by
    intro j hj
    fin_cases idx
    · simp only [i₀, i₁, i₂, y2Idx, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> exact Submodule.subset_span (by simp)
    · simp only [i₀, i₁, i₂, y2Idx, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> exact Submodule.subset_span (by simp)
    · simp only [i₀, i₁, i₂, y2Idx, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> exact Submodule.subset_span (by simp)
  have hi₀E : Pi.single i₀ (1 : ℂ) ∈ E026 := hmemE i₀ (by simp)
  have hi₁E : Pi.single i₁ (1 : ℂ) ∈ E026 := hmemE i₁ (by simp)
  have hi₂E : Pi.single i₂ (1 : ℂ) ∈ E026 := hmemE i₂ (by simp)
  have hE_eq : ∀ v ∈ E026, v = v i₀ • Pi.single i₀ 1 + v i₁ • Pi.single i₁ 1 + v i₂ • Pi.single i₂ 1 := by
    intro v hv
    obtain ⟨h1, h3, h4, h5, h7⟩ := (mem_E026_iff v).mp hv
    fin_cases idx <;> (ext k; fin_cases k <;> simp [i₀, i₁, i₂, y2Idx, h1, h3, h4, h5, h7])
  let uOf : ZariskiAff 2 → Fin 8 → ℂ := fun a =>
    (-a 0) • Pi.single i₀ 1 + Pi.single i₁ 1
  let vOf : ZariskiAff 2 → Fin 8 → ℂ := fun a =>
    (-a 1) • Pi.single i₀ 1 + Pi.single i₂ 1
  have hli : ∀ a : ZariskiAff 2, LinearIndependent ℂ ![uOf a, vOf a] := by
    intro a
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    fin_cases k
    · have h := congrFun hg i₁
      simp [Fin.sum_univ_two, uOf, vOf, hdistinct.1.symm, hdistinct.2.2.symm] at h
      exact h
    · have h := congrFun hg i₂
      simp [Fin.sum_univ_two, uOf, vOf, hdistinct.2.1.symm, hdistinct.2.2] at h
      exact h
  have huE : ∀ a, uOf a ∈ E026 := fun a => Submodule.add_mem _ (Submodule.smul_mem _ _ hi₀E) hi₁E
  have hvE : ∀ a, vOf a ∈ E026 := fun a => Submodule.add_mem _ (Submodule.smul_mem _ _ hi₀E) hi₂E
  have hpl_uv : ∀ a : ZariskiAff 2,
      plucker2 (uOf a) (vOf a) (i₁, i₂) = 1 ∧
      plucker2 (uOf a) (vOf a) (i₂, i₀) = a 0 ∧
      plucker2 (uOf a) (vOf a) (i₀, i₁) = a 1 := by
    intro a
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [plucker2, uOf, vOf, hdistinct.1, hdistinct.1.symm,
        hdistinct.2.1, hdistinct.2.1.symm, hdistinct.2.2, hdistinct.2.2.symm]
  let toU : ZariskiAff 2 → UY idx := fun a =>
    ⟨mkY2 (uOf a) (vOf a) (huE a) (hvE a) (hli a), by
      change pluckerOf (mkY2 (uOf a) (vOf a) (huE a) (hvE a) (hli a)).1.1 (Sum.inl (i₁, i₂)) ≠ 0
      obtain ⟨c₁, hc₁, hpl⟩ := exists_plucker2_scale
        (mkY2 (uOf a) (vOf a) (huE a) (hvE a) (hli a)).1.1.2.1
        (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)) (hli a)
      have h1 : pluckerOf (mkY2 (uOf a) (vOf a) (huE a) (hvE a) (hli a)).1.1 (Sum.inl (i₁, i₂)) =
          c₁ * plucker2 (uOf a) (vOf a) (i₁, i₂) := by
        simpa [pluckerOf] using congrFun hpl (i₁, i₂)
      rw [h1, (hpl_uv a).1, mul_one]
      exact hc₁⟩
  let invU : UY idx → ZariskiAff 2 := fun p =>
    ![pluckerOf p.1.1.1 (Sum.inl (i₂, i₀)) / pluckerOf p.1.1.1 (Sum.inl (i₁, i₂)),
      pluckerOf p.1.1.1 (Sum.inl (i₀, i₁)) / pluckerOf p.1.1.1 (Sum.inl (i₁, i₂))]
  let φ : ZariskiAff 2 ≃ UY idx :=
    { toFun := toU
      invFun := invU
      left_inv := fun a => by
        obtain ⟨c₁, hc₁, hpl⟩ := exists_plucker2_scale
          (toU a).1.1.1.2.1 (Submodule.subset_span (by simp))
          (Submodule.subset_span (by simp)) (hli a)
        have hpl' : ∀ ij, pluckerOf (toU a).1.1.1 (Sum.inl ij) = c₁ * plucker2 (uOf a) (vOf a) ij :=
          fun ij => by simpa [pluckerOf] using congrFun hpl ij
        funext k
        fin_cases k
        · change pluckerOf (toU a).1.1.1 (Sum.inl (i₂, i₀)) /
            pluckerOf (toU a).1.1.1 (Sum.inl (i₁, i₂)) = a 0
          rw [hpl', hpl', (hpl_uv a).1, (hpl_uv a).2.1]
          field_simp [hc₁]
        · change pluckerOf (toU a).1.1.1 (Sum.inl (i₀, i₁)) /
            pluckerOf (toU a).1.1.1 (Sum.inl (i₁, i₂)) = a 1
          rw [hpl', hpl', (hpl_uv a).1, (hpl_uv a).2.2]
          field_simp [hc₁]
      right_inv := fun p => by
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
        refine Prod.ext ?_ p.1.2.symm
        -- Show span{uOf (invU p), vOf (invU p)} = p.1.1.1.1.1
        let b₂ := Module.finBasisOfFinrankEq ℂ p.1.1.1.1.1 p.1.1.1.2.1
        set x := (b₂ 0).1
        set y := (b₂ 1).1
        have hdet : x i₁ * y i₂ - x i₂ * y i₁ ≠ 0 := p.2
        have hF2_le : p.1.1.1.1.1 ≤ E026 := fiber_F2_le_E026 p.1.1
        have hsub : Submodule.span ℂ ({uOf (invU p), vOf (invU p)} : Set (Fin 8 → ℂ)) ≤ p.1.1.1.1.1 := by
          refine Submodule.span_le.mpr ?_
          rintro z (rfl | rfl)
          · have hz : uOf (invU p) =
                ((y i₂) / (x i₁ * y i₂ - x i₂ * y i₁)) • x +
                ((-x i₂) / (x i₁ * y i₂ - x i₂ * y i₁)) • y := by
              have hxE := hE_eq x (hF2_le (b₂ 0).2)
              have hyE := hE_eq y (hF2_le (b₂ 1).2)
              ext j
              have hval : (invU p) 0 = (x i₂ * y i₀ - x i₀ * y i₂) / (x i₁ * y i₂ - x i₂ * y i₁) := rfl
              simp only [uOf, hval, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              by_cases hj0 : j = i₀
              · subst hj0
                simp only [Pi.single_eq_same, Pi.single_eq_of_ne hdistinct.1, mul_one, add_zero]
                rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← neg_div]
                congr 1; ring
              · by_cases hj1 : j = i₁
                · subst hj1
                  simp only [Pi.single_eq_same, Pi.single_eq_of_ne hdistinct.1.symm, mul_zero,
                    zero_add]
                  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet]; ring
                · by_cases hj2 : j = i₂
                  · subst hj2
                    simp only [Pi.single_eq_of_ne hdistinct.2.1.symm,
                      Pi.single_eq_of_ne hdistinct.2.2.symm, mul_zero, add_zero]
                    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet]; ring
                  · have hxj : x j = 0 := by
                      have h := congrFun hxE j
                      simpa [Pi.single_eq_of_ne hj0, Pi.single_eq_of_ne hj1, Pi.single_eq_of_ne hj2] using h
                    have hyj : y j = 0 := by
                      have h := congrFun hyE j
                      simpa [Pi.single_eq_of_ne hj0, Pi.single_eq_of_ne hj1, Pi.single_eq_of_ne hj2] using h
                    simp [hxj, hyj, Pi.single_eq_of_ne hj0, Pi.single_eq_of_ne hj1]
            rw [hz]
            exact Submodule.add_mem _ (Submodule.smul_mem _ _ (b₂ 0).2) (Submodule.smul_mem _ _ (b₂ 1).2)
          · have hz : vOf (invU p) =
                ((-y i₁) / (x i₁ * y i₂ - x i₂ * y i₁)) • x +
                ((x i₁) / (x i₁ * y i₂ - x i₂ * y i₁)) • y := by
              have hxE := hE_eq x (hF2_le (b₂ 0).2)
              have hyE := hE_eq y (hF2_le (b₂ 1).2)
              ext j
              have hval : (invU p) 1 = (x i₀ * y i₁ - x i₁ * y i₀) / (x i₁ * y i₂ - x i₂ * y i₁) := rfl
              simp only [vOf, hval, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              by_cases hj0 : j = i₀
              · subst hj0
                simp only [Pi.single_eq_same, Pi.single_eq_of_ne hdistinct.2.1, mul_one, add_zero]
                rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← neg_div]
                congr 1; ring
              · by_cases hj1 : j = i₁
                · subst hj1
                  simp only [Pi.single_eq_of_ne hdistinct.1.symm,
                    Pi.single_eq_of_ne hdistinct.2.2, mul_zero, add_zero]
                  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet]; ring
                · by_cases hj2 : j = i₂
                  · subst hj2
                    simp only [Pi.single_eq_same, Pi.single_eq_of_ne hdistinct.2.1.symm, mul_zero,
                      zero_add]
                    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet]; ring
                  · have hxj : x j = 0 := by
                      have h := congrFun hxE j
                      simpa [Pi.single_eq_of_ne hj0, Pi.single_eq_of_ne hj1, Pi.single_eq_of_ne hj2] using h
                    have hyj : y j = 0 := by
                      have h := congrFun hyE j
                      simpa [Pi.single_eq_of_ne hj0, Pi.single_eq_of_ne hj1, Pi.single_eq_of_ne hj2] using h
                    simp [hxj, hyj, Pi.single_eq_of_ne hj0, Pi.single_eq_of_ne hj2]
            rw [hz]
            exact Submodule.add_mem _ (Submodule.smul_mem _ _ (b₂ 0).2) (Submodule.smul_mem _ _ (b₂ 1).2)
        exact Submodule.eq_of_le_of_finrank_eq hsub
          (by change Module.finrank ℂ (Submodule.span ℂ ({uOf (invU p), vOf (invU p)} : Set (Fin 8 → ℂ))) = _
              rw [finrank_span_pair (hli (invU p)), p.1.1.1.2.1]) }
  refine chartHomeomorph φ
    (fun j => (if j = i₀ then -MvPolynomial.X 0 else 0) + (if j = i₁ then 1 else 0))
    (fun j => (if j = i₀ then -MvPolynomial.X 1 else 0) + (if j = i₂ then 1 else 0))
    (fun j => if j = 0 then 1 else 0)
    (fun j => if j = 2 then 1 else 0)
    (fun j => if j = 6 then 1 else 0)
    ?_ (i₁, i₂) (0, 2, 6)
    (fun _ => true)
    (fun k => match k with | 0 => Sum.inl (i₂, i₀) | 1 => Sum.inl (i₀, i₁))
    (fun _ => 1)
    (fun k => by fin_cases k <;> simp)
    (fun _ => by ring)
    ?_
  · intro a
    let a' : Fin 2 → ℂ := a
    have hu_eq : (fun j => MvPolynomial.eval a'
        ((if j = i₀ then -MvPolynomial.X 0 else 0) + (if j = i₁ then 1 else 0))) = uOf a := by
      ext j; simp only [uOf, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add]
      by_cases hj0 : j = i₀
      · subst hj0
        simp only [↓reduceIte, hdistinct.1, map_neg, MvPolynomial.eval_X, map_zero, add_zero,
          Pi.single_eq_same, mul_one, Pi.single_eq_of_ne hdistinct.1]
        rfl
      · by_cases hj1 : j = i₁
        · subst hj1
          simp only [↓reduceIte, hdistinct.1.symm, map_zero, map_one, zero_add,
            Pi.single_eq_same, Pi.single_eq_of_ne hdistinct.1.symm, mul_zero]
        · simp [hj0, hj1]
    have hv_eq : (fun j => MvPolynomial.eval a'
        ((if j = i₀ then -MvPolynomial.X 1 else 0) + (if j = i₂ then 1 else 0))) = vOf a := by
      ext j; simp only [vOf, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add]
      by_cases hj0 : j = i₀
      · subst hj0
        simp only [↓reduceIte, hdistinct.2.1, map_neg, MvPolynomial.eval_X, map_zero, add_zero,
          Pi.single_eq_same, mul_one, Pi.single_eq_of_ne hdistinct.2.1]
        rfl
      · by_cases hj2 : j = i₂
        · subst hj2
          simp only [↓reduceIte, hdistinct.2.1.symm, map_zero, map_one, zero_add,
            Pi.single_eq_same, Pi.single_eq_of_ne hdistinct.2.1.symm, mul_zero]
        · simp [hj0, hj2]
    have hw1_eq : (fun j : Fin 8 => MvPolynomial.eval a (if j = 0 then (1 : MvPolynomial (Fin 2) ℂ) else 0)) =
        Pi.single 0 1 := by ext j; by_cases h : j = 0 <;> simp [h]
    have hw2_eq : (fun j : Fin 8 => MvPolynomial.eval a (if j = 2 then (1 : MvPolynomial (Fin 2) ℂ) else 0)) =
        Pi.single 2 1 := by ext j; by_cases h : j = 2 <;> simp [h]
    have hw3_eq : (fun j : Fin 8 => MvPolynomial.eval a (if j = 6 then (1 : MvPolynomial (Fin 2) ℂ) else 0)) =
        Pi.single 6 1 := by ext j; by_cases h : j = 6 <;> simp [h]
    rw [hu_eq, hv_eq, hw1_eq, hw2_eq, hw3_eq]
    refine ⟨Submodule.subset_span (by simp), Submodule.subset_span (by simp), hli a,
      Submodule.subset_span (by simp), Submodule.subset_span (by simp),
      Submodule.subset_span (by simp), linIndep_E026_basis⟩
  · intro p
    refine ⟨p.2, ?_, ?_⟩
    · obtain ⟨c₂, hc₂, hpl⟩ := pluckerOf_Y2_scale p.1
      rw [hpl (0, 2, 6)]
      simp [plucker3, hc₂]
    · intro k
      have hden : pluckerOf p.1.1.1 (Sum.inl (i₁, i₂)) ≠ 0 := p.2
      fin_cases k
      · change pluckerOf p.1.1.1 (Sum.inl (i₂, i₀)) =
          1 * (pluckerOf p.1.1.1 (Sum.inl (i₂, i₀)) / pluckerOf p.1.1.1 (Sum.inl (i₁, i₂))) *
            pluckerOf p.1.1.1 (Sum.inl (i₁, i₂))
        field_simp [hden]
      · change pluckerOf p.1.1.1 (Sum.inl (i₀, i₁)) =
          1 * (pluckerOf p.1.1.1 (Sum.inl (i₀, i₁)) / pluckerOf p.1.1.1 (Sum.inl (i₁, i₂))) *
            pluckerOf p.1.1.1 (Sum.inl (i₁, i₂))
        field_simp [hden]

private lemma cover_UY (p : componentY2) : ∃ idx : Fin 3, p ∈ UY idx := by
  by_contra h
  push Not at h
  have h0 : pluckerOf p.1.1 (Sum.inl (2, 6)) = 0 := not_not.mp (h 0)
  have h1 : pluckerOf p.1.1 (Sum.inl (6, 0)) = 0 := not_not.mp (h 1)
  have h2 : pluckerOf p.1.1 (Sum.inl (0, 2)) = 0 := not_not.mp (h 2)
  let b₂ := Module.finBasisOfFinrankEq ℂ p.1.1.1.1 p.1.1.2.1
  have hb_li : LinearIndependent ℂ ![(b₂ 0).1, (b₂ 1).1] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∑ k : Fin 2, g k • b₂ k = 0 := by
      apply Subtype.ext; simpa [Fin.sum_univ_two] using hg
    exact Fintype.linearIndependent_iff.mp b₂.linearIndependent g hg'
  obtain ⟨⟨i, j⟩, hij⟩ := plucker2_ne_zero_of_linIndep hb_li
  have huE := (mem_E026_iff (b₂ 0).1).mp (fiber_F2_le_E026 p.1 (b₂ 0).2)
  have hvE := (mem_E026_iff (b₂ 1).1).mp (fiber_F2_le_E026 p.1 (b₂ 1).2)
  have h0' : (b₂ 0).1 2 * (b₂ 1).1 6 - (b₂ 0).1 6 * (b₂ 1).1 2 = 0 := h0
  have h1' : (b₂ 0).1 6 * (b₂ 1).1 0 - (b₂ 0).1 0 * (b₂ 1).1 6 = 0 := h1
  have h2' : (b₂ 0).1 0 * (b₂ 1).1 2 - (b₂ 0).1 2 * (b₂ 1).1 0 = 0 := h2
  apply hij
  simp only [plucker2]
  fin_cases i <;> fin_cases j <;>
    simp [huE.1, huE.2.1, huE.2.2.1, huE.2.2.2.1, huE.2.2.2.2,
      hvE.1, hvE.2.1, hvE.2.2.1, hvE.2.2.2.1, hvE.2.2.2.2] <;>
    first | exact h0' | exact h1' | exact h2' |
      linear_combination -h0' | linear_combination -h1' | linear_combination -h2'

private lemma componentY2_irred_and_dim :
    IsIrreducible componentY2 ∧ topologicalKrullDim componentY2 = 2 := by
  have hirr_U : ∀ idx : Fin 3, IsIrreducible (UY idx) := fun idx => by
    have := irreducibleSpace_zariskiAff 2
    have h1 := IsIrreducible.image (IrreducibleSpace.isIrreducible_univ (X := ZariskiAff 2))
      (Subtype.val ∘ chartY idx)
      (continuous_subtype_val.comp (chartY idx).continuous).continuousOn
    have himg : (Subtype.val ∘ chartY idx) '' Set.univ = UY idx := by
      ext x
      simp only [Set.mem_image, Set.mem_univ, true_and, Function.comp_apply]
      constructor
      · rintro ⟨a, rfl⟩; exact (chartY idx a).2
      · intro hx; exact ⟨(chartY idx).symm ⟨x, hx⟩, by simp⟩
    rwa [himg] at h1
  let u0 : Fin 8 → ℂ := (-1 : ℂ) • Pi.single 0 1 + Pi.single 2 1
  let v0 : Fin 8 → ℂ := (-1 : ℂ) • Pi.single 0 1 + Pi.single 6 1
  have hu0E : u0 ∈ E026 :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.subset_span (by simp))
  have hv0E : v0 ∈ E026 :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.subset_span (by simp))
  have hli0 : LinearIndependent ℂ ![u0, v0] := by
    rw [Fintype.linearIndependent_iff]; intro g hg k
    fin_cases k
    · have h := congrFun hg 2; simpa [Fin.sum_univ_two, u0, v0] using h
    · have h := congrFun hg 6; simpa [Fin.sum_univ_two, u0, v0] using h
  let pY0 : componentY2 := mkY2 u0 v0 hu0E hv0E hli0
  have hpY0 : ∀ idx : Fin 3, pY0 ∈ UY idx := by
    have hu0_mem : u0 ∈ pY0.1.1.1.1 := Submodule.subset_span (by simp)
    have hv0_mem : v0 ∈ pY0.1.1.1.1 := Submodule.subset_span (by simp)
    obtain ⟨c₁, hc₁, hpl⟩ := exists_plucker2_scale pY0.1.1.2.1 hu0_mem hv0_mem hli0
    intro idx
    change pluckerOf pY0.1.1 (Sum.inl ((y2Idx idx).2.1, (y2Idx idx).2.2)) ≠ 0
    have h1 : pluckerOf pY0.1.1 (Sum.inl ((y2Idx idx).2.1, (y2Idx idx).2.2)) =
        c₁ * plucker2 u0 v0 ((y2Idx idx).2.1, (y2Idx idx).2.2) := by
      simpa [pluckerOf] using congrFun hpl ((y2Idx idx).2.1, (y2Idx idx).2.2)
    rw [h1]
    fin_cases idx <;> simp [y2Idx, plucker2, u0, v0, hc₁]
  have hirrSpace : IrreducibleSpace componentY2 :=
    irreducibleSpace_of_open_cover_common_point UY isOpen_UY hirr_U cover_UY pY0 hpY0
  have hirr_set : IsIrreducible componentY2 := by
    have h := IsIrreducible.image (IrreducibleSpace.isIrreducible_univ (X := componentY2))
      Subtype.val continuous_subtype_val.continuousOn
    simpa [Subtype.range_coe_subtype] using h
  have hle : topologicalKrullDim componentY2 ≤ 2 := by
    refine topologicalKrullDim_le_of_open_cover UY isOpen_UY cover_UY fun idx => ?_
    rw [← (chartY idx).isHomeomorph.topologicalKrullDim_eq, topologicalKrullDim_zariskiAff 2]
    exact le_rfl
  have hge : (2 : WithBot ℕ∞) ≤ topologicalKrullDim componentY2 := by
    rw [show (2 : WithBot ℕ∞) = ((2 : ℕ) : WithBot ℕ∞) from rfl,
      ← topologicalKrullDim_zariskiAff 2, (chartY 0).isHomeomorph.topologicalKrullDim_eq]
    exact topologicalKrullDim_subspace_le componentY2 (UY 0)
  exact ⟨hirr_set, le_antisymm hle hge⟩

end ComponentY2Geometry

section ComponentX3Geometry

private lemma x3_nilradical {F₂ F₃ : Submodule ℂ (Fin 8 → ℂ)}
    (hdim2 : Module.finrank ℂ F₂ = 2) (hdim3 : Module.finrank ℂ F₃ = 3)
    (hle : F₂ ≤ F₃) (hiso : ∀ u ∈ F₃, ∀ v ∈ F₃, symForm u v = 0)
    (hF2_E : F₂ ≤ E026) (he2 : Pi.single (2 : Fin 8) (1 : ℂ) ∈ F₂)
    {j₀ j₆ : Fin 8} {t : ℂ}
    (hswap : (j₀ = 0 ∧ j₆ = 6) ∨ (j₀ = 6 ∧ j₆ = 0))
    (hv_mem : Pi.single j₀ (1 : ℂ) + t • Pi.single j₆ 1 ∈ F₂) :
    InNilradical ⟨(F₂, F₃), hdim2, hdim3, hle, hiso⟩ spaltensteinX := by
  have hx_ortho : ∀ v ∈ ortho F₂, spaltensteinX.mulVec v ∈ F₂ := by
    intro v hv
    have hv5 : v 5 = 0 := by
      have h := hv (Pi.single 2 1) he2
      rw [symForm_single_left] at h; exact h
    have hv_eq : symForm (Pi.single j₀ (1 : ℂ) + t • Pi.single j₆ 1) v = 0 :=
      hv _ hv_mem
    rw [symForm_add_left, symForm_smul_left, symForm_single_left, symForm_single_left] at hv_eq
    rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hv7 : v 7 = -t * v 1 := by
        have h : v 7 + t * v 1 = 0 := hv_eq
        linear_combination h
      have hxv : spaltensteinX.mulVec v =
          v 1 • (Pi.single (0 : Fin 8) 1 + t • Pi.single 6 1) +
          (v 3 + v 4) • Pi.single 2 1 := by
        rw [spaltensteinX_mulVec]
        ext i; fin_cases i <;> (simp [hv5, hv7]; try ring)
      rw [hxv]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hv_mem) (Submodule.smul_mem _ _ he2)
    · have hv1 : v 1 = -t * v 7 := by
        have h : v 1 + t * v 7 = 0 := hv_eq
        linear_combination h
      have hxv : spaltensteinX.mulVec v =
          (-v 7) • (Pi.single (6 : Fin 8) 1 + t • Pi.single 0 1) +
          (v 3 + v 4) • Pi.single 2 1 := by
        rw [spaltensteinX_mulVec]
        ext i; fin_cases i <;> (simp [hv5, hv1]; try ring)
      rw [hxv]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hv_mem) (Submodule.smul_mem _ _ he2)
  refine ⟨isSo8_spaltensteinX, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨h1, h3, h4, h5, h7⟩ := (mem_E026_iff v).mp (hF2_E hv)
    rw [spaltensteinX_mulVec]
    ext i; fin_cases i <;> simp [h1, h3, h4, h5, h7]
  · intro v hv
    exact hx_ortho v (fun u hu => hiso u (hle hu) v hv)
  · intro v hv
    exact hle (hx_ortho v (ortho_anti hle hv))

/-- Coordinate indices `(j₀, j₆, j₁, j₇)` for the two `ℙ¹` hemispheres of `X₃`. -/
private def x3Hemi : Bool → Fin 8 × Fin 8 × Fin 8 × Fin 8
  | false => (0, 6, 1, 7)
  | true => (6, 0, 7, 1)

/-- The 4 affine charts on `Q² ≅ ℙ¹ × ℙ¹` inside each hemisphere of `X₃`. -/
private def x3QuadVec (swap06 : Bool) (idx : Fin 4) (t r s : ℂ) : Fin 8 → ℂ :=
  let (_, j₆, j₁, j₇) := x3Hemi swap06
  let w₀ : Fin 8 → ℂ := Pi.single j₆ 1
  let w₁ : Fin 8 → ℂ := Pi.single j₁ 1 - t • Pi.single j₇ 1
  let w₂ : Fin 8 → ℂ := Pi.single 3 1
  let w₃ : Fin 8 → ℂ := Pi.single 4 1
  match idx with
  | 0 => w₀ + (-r * s) • w₁ + s • w₂ + r • w₃
  | 1 => s • w₀ + (-r) • w₁ + w₂ + (r * s) • w₃
  | 2 => r • w₀ + (-s) • w₁ + (r * s) • w₂ + w₃
  | 3 => (-r * s) • w₀ + w₁ + (-r) • w₂ + (-s) • w₃

private def x3Den2 (swap06 : Bool) (idx : Fin 4) : Fin 8 × Fin 8 × Fin 8 :=
  let (j₀, j₆, j₁, _) := x3Hemi swap06
  match idx with
  | 0 => (2, j₀, j₆)
  | 1 => (2, j₀, 3)
  | 2 => (2, j₀, 4)
  | 3 => (2, j₀, j₁)

private def UX (k : Bool × Fin 4) : Set componentX3 :=
  let (j₀, _, _, _) := x3Hemi k.1
  { p : componentX3 |
    pluckerOf p.1.1 (Sum.inl (2, j₀)) ≠ 0 ∧
    pluckerOf p.1.1 (Sum.inr (x3Den2 k.1 k.2)) ≠ 0 }

private lemma isOpen_UX (k : Bool × Fin 4) : IsOpen (UX k) := by
  refine IsOpen.inter ?_ ?_
  · exact (isOpen_plucker_inl _).preimage
      (continuous_fiber_val.comp continuous_subtype_val)
  · exact (isOpen_plucker_inr _).preimage
      (continuous_fiber_val.comp continuous_subtype_val)

private lemma x3QuadVec_iso (swap06 : Bool) (idx : Fin 4) (t r s : ℂ) :
    let (j₀, j₆, _, _) := x3Hemi swap06
    let u : Fin 8 → ℂ := Pi.single 2 1
    let v : Fin 8 → ℂ := Pi.single j₀ 1 + t • Pi.single j₆ 1
    let w : Fin 8 → ℂ := x3QuadVec swap06 idx t r s
    symForm u u = 0 ∧ symForm u v = 0 ∧ symForm u w = 0 ∧
    symForm v v = 0 ∧ symForm v w = 0 ∧ symForm w w = 0 := by
  cases swap06 <;> fin_cases idx <;>
    (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [x3Hemi, x3QuadVec, symForm, Fin.sum_univ_eight, Fin.rev] <;> ring)

private lemma x3QuadVec_linIndep (swap06 : Bool) (idx : Fin 4) (t r s : ℂ) :
    LinearIndependent ℂ
      ![(Pi.single (2 : Fin 8) (1 : ℂ) : Fin 8 → ℂ),
        Pi.single (x3Hemi swap06).1 1 + t • Pi.single (x3Hemi swap06).2.1 1,
        x3QuadVec swap06 idx t r s] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h2 : g 0 = 0 := by
    have h := congrFun hg 2
    cases swap06 <;> fin_cases idx <;> simpa [Fin.sum_univ_three, x3Hemi, x3QuadVec] using h
  have hj0 : g 1 = 0 := by
    cases swap06
    · have h := congrFun hg 0
      fin_cases idx <;> simpa [Fin.sum_univ_three, x3Hemi, x3QuadVec] using h
    · have h := congrFun hg 6
      fin_cases idx <;> simpa [Fin.sum_univ_three, x3Hemi, x3QuadVec] using h
  have h3 : g 2 = 0 := by
    cases swap06 <;> fin_cases idx
    · have h := congrFun hg 6; simpa [Fin.sum_univ_three, x3Hemi, x3QuadVec, h2, hj0] using h
    · have h := congrFun hg 3; simpa [Fin.sum_univ_three, x3Hemi, x3QuadVec, h2, hj0] using h
    · have h := congrFun hg 4; simpa [Fin.sum_univ_three, x3Hemi, x3QuadVec, h2, hj0] using h
    · have h := congrFun hg 1; simpa [Fin.sum_univ_three, x3Hemi, x3QuadVec, h2, hj0] using h
    · have h := congrFun hg 0; simpa [Fin.sum_univ_three, x3Hemi, x3QuadVec, h2, hj0] using h
    · have h := congrFun hg 3; simpa [Fin.sum_univ_three, x3Hemi, x3QuadVec, h2, hj0] using h
    · have h := congrFun hg 4; simpa [Fin.sum_univ_three, x3Hemi, x3QuadVec, h2, hj0] using h
    · have h := congrFun hg 7; simpa [Fin.sum_univ_three, x3Hemi, x3QuadVec, h2, hj0] using h
  intro i; fin_cases i <;> assumption

private lemma x3_pair_linIndep (swap06 : Bool) (t : ℂ) :
    LinearIndependent ℂ
      ![(Pi.single (2 : Fin 8) (1 : ℂ) : Fin 8 → ℂ),
        Pi.single (x3Hemi swap06).1 1 + t • Pi.single (x3Hemi swap06).2.1 1] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  fin_cases i
  · have h := congrFun hg 2
    cases swap06 <;> simpa [Fin.sum_univ_two, x3Hemi] using h
  · cases swap06
    · have h := congrFun hg 0; simpa [Fin.sum_univ_two, x3Hemi] using h
    · have h := congrFun hg 6; simpa [Fin.sum_univ_two, x3Hemi] using h

private lemma x3_span_iso (swap06 : Bool) (idx : Fin 4) (t r s : ℂ) :
    ∀ u ∈ Submodule.span ℂ
      ({(Pi.single (2 : Fin 8) (1 : ℂ) : Fin 8 → ℂ),
        Pi.single (x3Hemi swap06).1 1 + t • Pi.single (x3Hemi swap06).2.1 1,
        x3QuadVec swap06 idx t r s} : Set (Fin 8 → ℂ)),
    ∀ v ∈ Submodule.span ℂ
      ({(Pi.single (2 : Fin 8) (1 : ℂ) : Fin 8 → ℂ),
        Pi.single (x3Hemi swap06).1 1 + t • Pi.single (x3Hemi swap06).2.1 1,
        x3QuadVec swap06 idx t r s} : Set (Fin 8 → ℂ)),
    symForm u v = 0 := by
  intro u hu v hv
  obtain ⟨h11, h12, h13, h22, h23, h33⟩ := x3QuadVec_iso swap06 idx t r s
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · intro y hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact h11
      · exact h12
      · exact h13
      · rw [symForm_symm]; exact h12
      · exact h22
      · exact h23
      · rw [symForm_symm]; exact h13
      · rw [symForm_symm]; exact h23
      · exact h33
    · simp [symForm]
    · intro y₁ y₂ _ _ hy₁ hy₂; rw [symForm_add_right, hy₁, hy₂, add_zero]
    · intro c y _ hy; rw [symForm_smul_right, hy, mul_zero]
  · simp [symForm]
  · intro x₁ x₂ _ _ hx₁ hx₂; rw [symForm_add_left, hx₁, hx₂, add_zero]
  · intro c x _ hx; rw [symForm_smul_left, hx, mul_zero]

private def mkX3 (swap06 : Bool) (idx : Fin 4) (t r s : ℂ) : componentX3 :=
  let u : Fin 8 → ℂ := Pi.single 2 1
  let v : Fin 8 → ℂ := Pi.single (x3Hemi swap06).1 1 + t • Pi.single (x3Hemi swap06).2.1 1
  let w : Fin 8 → ℂ := x3QuadVec swap06 idx t r s
  let F₂ := Submodule.span ℂ ({u, v} : Set (Fin 8 → ℂ))
  let F₃ := Submodule.span ℂ ({u, v, w} : Set (Fin 8 → ℂ))
  have hdim2 : Module.finrank ℂ F₂ = 2 := finrank_span_pair (x3_pair_linIndep swap06 t)
  have hdim3 : Module.finrank ℂ F₃ = 3 := finrank_span_triple (x3QuadVec_linIndep swap06 idx t r s)
  have hle : F₂ ≤ F₃ := Submodule.span_mono (by intro x hx; rcases hx with rfl | rfl <;> simp)
  have hiso : ∀ a ∈ F₃, ∀ b ∈ F₃, symForm a b = 0 := x3_span_iso swap06 idx t r s
  have hF2_E : F₂ ≤ E026 := by
    refine Submodule.span_le.mpr ?_
    rintro x (rfl | rfl)
    · exact Submodule.subset_span (by simp [u])
    · cases swap06
      · exact Submodule.add_mem _ (Submodule.subset_span (by simp [x3Hemi]))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [x3Hemi])))
      · exact Submodule.add_mem _ (Submodule.subset_span (by simp [x3Hemi]))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [x3Hemi])))
  have hswap : ((x3Hemi swap06).1 = 0 ∧ (x3Hemi swap06).2.1 = 6) ∨
      ((x3Hemi swap06).1 = 6 ∧ (x3Hemi swap06).2.1 = 0) := by
    cases swap06 <;> simp [x3Hemi]
  let p : OFl23 := ⟨(F₂, F₃), hdim2, hdim3, hle, hiso⟩
  ⟨⟨p, (mem_fiber_iff p).mpr (x3_nilradical hdim2 hdim3 hle hiso
    hF2_E (Submodule.subset_span (by simp [u])) hswap (t := t) (Submodule.subset_span (by simp [v])))⟩,
    Submodule.subset_span (by simp [u])⟩

private def x3Num (swap06 : Bool) (idx : Fin 4) : Fin 3 → PluckerVar :=
  let (j₀, j₆, j₁, _) := x3Hemi swap06
  fun k => match k, idx with
  | 0, _ => Sum.inl (2, j₆)
  | 1, 0 => Sum.inr (2, j₀, 4)
  | 2, 0 => Sum.inr (2, j₀, 3)
  | 1, 1 => Sum.inr (2, j₀, j₁)
  | 2, 1 => Sum.inr (2, j₀, j₆)
  | 1, 2 => Sum.inr (2, j₀, j₆)
  | 2, 2 => Sum.inr (2, j₀, j₁)
  | 1, 3 => Sum.inr (2, j₀, 3)
  | 2, 3 => Sum.inr (2, j₀, 4)

private def x3Sgn (idx : Fin 4) : Fin 3 → ℂ :=
  fun k => match k, idx with
  | 0, _ => 1
  | 1, 0 => 1
  | 2, 0 => 1
  | 1, 1 => -1
  | 2, 1 => 1
  | 1, 2 => 1
  | 2, 2 => -1
  | 1, 3 => -1
  | 2, 3 => -1

private lemma x3_plucker_vals (swap06 : Bool) (idx : Fin 4) (t r s : ℂ) :
    let u : Fin 8 → ℂ := Pi.single 2 1
    let v : Fin 8 → ℂ := Pi.single (x3Hemi swap06).1 1 + t • Pi.single (x3Hemi swap06).2.1 1
    let w : Fin 8 → ℂ := x3QuadVec swap06 idx t r s
    plucker2 u v (2, (x3Hemi swap06).1) = 1 ∧
    plucker2 u v (2, (x3Hemi swap06).2.1) = t ∧
    plucker3 u v w (x3Den2 swap06 idx) = 1 ∧
    Sum.elim (plucker2 u v) (plucker3 u v w) (x3Num swap06 idx 1) = x3Sgn idx 1 * r ∧
    Sum.elim (plucker2 u v) (plucker3 u v w) (x3Num swap06 idx 2) = x3Sgn idx 2 * s := by
  cases swap06 <;> fin_cases idx <;>
    (refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [x3Hemi, x3QuadVec, x3Den2, x3Num, x3Sgn, plucker2, plucker3])

private noncomputable def x3QuadPoly (swap06 : Bool) (idx : Fin 4) : Fin 8 → MvPolynomial (Fin 3) ℂ :=
  let (_, j₆, j₁, j₇) := x3Hemi swap06
  let e : Fin 8 → Fin 8 → MvPolynomial (Fin 3) ℂ := fun m i => if i = m then 1 else 0
  let w₀ : Fin 8 → MvPolynomial (Fin 3) ℂ := e j₆
  let w₁ : Fin 8 → MvPolynomial (Fin 3) ℂ := fun i => e j₁ i - MvPolynomial.X 0 * e j₇ i
  let w₂ : Fin 8 → MvPolynomial (Fin 3) ℂ := e 3
  let w₃ : Fin 8 → MvPolynomial (Fin 3) ℂ := e 4
  let Xr : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 1
  let Xs : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 2
  fun i => match idx with
  | 0 => w₀ i + (-Xr * Xs) * w₁ i + Xs * w₂ i + Xr * w₃ i
  | 1 => Xs * w₀ i + (-Xr) * w₁ i + w₂ i + (Xr * Xs) * w₃ i
  | 2 => Xr * w₀ i + (-Xs) * w₁ i + (Xr * Xs) * w₂ i + w₃ i
  | 3 => (-Xr * Xs) * w₀ i + w₁ i + (-Xr) * w₂ i + (-Xs) * w₃ i

private lemma eval_x3QuadPoly (swap06 : Bool) (idx : Fin 4) (a : ZariskiAff 3) :
    (fun i => MvPolynomial.eval (a : Fin 3 → ℂ) (x3QuadPoly swap06 idx i)) =
      x3QuadVec swap06 idx (a 0) (a 1) (a 2) := by
  let a' : Fin 3 → ℂ := a
  change (fun i => MvPolynomial.eval a' (x3QuadPoly swap06 idx i)) =
    x3QuadVec swap06 idx (a' 0) (a' 1) (a' 2)
  ext i
  cases swap06 <;> fin_cases idx <;> fin_cases i <;>
    simp [x3QuadPoly, x3QuadVec, x3Hemi]

/-- Canonical explicit basis of any flag in `UX (swap06, idx)` recovered from Plücker ratios. -/
private lemma x3_recover_flag (swap06 : Bool) (idx : Fin 4) (p : UX (swap06, idx)) :
    let t : ℂ := pluckerOf p.1.1.1 (Sum.inl (2, (x3Hemi swap06).2.1)) /
      pluckerOf p.1.1.1 (Sum.inl (2, (x3Hemi swap06).1))
    let r : ℂ := x3Sgn idx 1 *
      (pluckerOf p.1.1.1 (x3Num swap06 idx 1) / pluckerOf p.1.1.1 (Sum.inr (x3Den2 swap06 idx)))
    let s : ℂ := x3Sgn idx 2 *
      (pluckerOf p.1.1.1 (x3Num swap06 idx 2) / pluckerOf p.1.1.1 (Sum.inr (x3Den2 swap06 idx)))
    (mkX3 swap06 idx t r s).1.1 = p.1.1.1 := by
  intro t r s
  set j₀ := (x3Hemi swap06).1
  set j₆ := (x3Hemi swap06).2.1
  have hden1 : pluckerOf p.1.1.1 (Sum.inl (2, j₀)) ≠ 0 := p.2.1
  have hden2 : pluckerOf p.1.1.1 (Sum.inr (x3Den2 swap06 idx)) ≠ 0 := p.2.2
  have he2 : Pi.single (2 : Fin 8) (1 : ℂ) ∈ p.1.1.1.1.1 := p.1.2
  have hF2_le : p.1.1.1.1.1 ≤ E026 := fiber_F2_le_E026 p.1.1
  -- Step 1: F₂ = span(e₂, e_{j₀} + t e_{j₆})
  have hv_mem : Pi.single j₀ (1 : ℂ) + t • Pi.single j₆ 1 ∈ p.1.1.1.1.1 := by
    let b₂ := Module.finBasisOfFinrankEq ℂ p.1.1.1.1.1 p.1.1.1.2.1
    set x := (b₂ 0).1
    set y := (b₂ 1).1
    have hxE := (mem_E026_iff x).mp (hF2_le (b₂ 0).2)
    have hyE := (mem_E026_iff y).mp (hF2_le (b₂ 1).2)
    have hdet : x 2 * y j₀ - x j₀ * y 2 ≠ 0 := hden1
    set d : ℂ := x 2 * y j₀ - x j₀ * y 2
    have hdt : d * t = x 2 * y j₆ - x j₆ * y 2 := by
      have ht_val : t = (x 2 * y j₆ - x j₆ * y 2) / d := rfl
      rw [ht_val, mul_div_cancel₀ _ hdet]
    have hmul : d • (Pi.single j₀ (1 : ℂ) + t • Pi.single j₆ 1) = (-y 2) • x + (x 2) • y := by
      cases swap06 <;>
        (dsimp only [d, j₀, j₆, x3Hemi] at hdt
         ext i; fin_cases i <;>
          simp [d, j₀, j₆, x3Hemi, hxE.1, hxE.2.1, hxE.2.2.1, hxE.2.2.2.1, hxE.2.2.2.2,
            hyE.1, hyE.2.1, hyE.2.2.1, hyE.2.2.2.1, hyE.2.2.2.2] <;>
          first | ring1 | linear_combination hdt)
    have hv_comb : Pi.single j₀ (1 : ℂ) + t • Pi.single j₆ 1 =
        d⁻¹ • ((-y 2) • x + (x 2) • y) := by
      rw [← hmul, smul_smul, inv_mul_cancel₀ hdet, one_smul]
    rw [hv_comb]
    exact Submodule.smul_mem _ _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (b₂ 0).2) (Submodule.smul_mem _ _ (b₂ 1).2))
  have hF2_eq : Submodule.span ℂ ({Pi.single (2 : Fin 8) (1 : ℂ),
      Pi.single j₀ 1 + t • Pi.single j₆ 1} : Set (Fin 8 → ℂ)) = p.1.1.1.1.1 := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro z (rfl | rfl); exacts [he2, hv_mem]
    · rw [finrank_span_pair (x3_pair_linIndep swap06 t), p.1.1.1.2.1]
  -- Step 2: Recover w ∈ F₃ complementary to F₂
  have hw_ex : ∃ a b c d : ℂ,
      let w : Fin 8 → ℂ :=
        a • Pi.single j₆ 1 +
        b • (Pi.single (x3Hemi swap06).2.2.1 1 - t • Pi.single (x3Hemi swap06).2.2.2 1) +
        c • Pi.single 3 1 + d • Pi.single 4 1
      w ∈ p.1.1.1.1.2 ∧ (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) ∧ a * b + c * d = 0 := by
    have hneq : p.1.1.1.1.1 ≠ p.1.1.1.1.2 := by
      intro h; have h1 := p.1.1.1.2.1; have h2 := p.1.1.1.2.2.1; rw [h] at h1; omega
    obtain ⟨z, hz3, hz2⟩ : ∃ z ∈ p.1.1.1.1.2, z ∉ p.1.1.1.1.1 := by
      by_contra hall; push Not at hall
      exact hneq (le_antisymm p.1.1.1.2.2.2.1 hall)
    let w : Fin 8 → ℂ := z - z 2 • Pi.single 2 1 - z j₀ • (Pi.single j₀ 1 + t • Pi.single j₆ 1)
    have hw3 : w ∈ p.1.1.1.1.2 :=
      Submodule.sub_mem _ (Submodule.sub_mem _ hz3
        (p.1.1.1.2.2.2.1 (Submodule.smul_mem _ _ he2)))
        (p.1.1.1.2.2.2.1 (Submodule.smul_mem _ _ hv_mem))
    have hw2 : w ∉ p.1.1.1.1.1 := by
      intro hw_in
      apply hz2
      have hz_eq : z = w + z 2 • Pi.single 2 1 + z j₀ • (Pi.single j₀ 1 + t • Pi.single j₆ 1) := by
        ext i; simp [w]; ring
      rw [hz_eq]
      exact Submodule.add_mem _ (Submodule.add_mem _ hw_in (Submodule.smul_mem _ _ he2))
        (Submodule.smul_mem _ _ hv_mem)
    have hw5 : w 5 = 0 := by
      have h := p.1.1.1.2.2.2.2 (Pi.single 2 1) (p.1.1.1.2.2.2.1 he2) w hw3
      rw [symForm_single_left] at h; exact h
    have hw_orth : symForm (Pi.single j₀ (1 : ℂ) + t • Pi.single j₆ 1) w = 0 :=
      p.1.1.1.2.2.2.2 _ (p.1.1.1.2.2.2.1 hv_mem) w hw3
    rw [symForm_add_left, symForm_smul_left, symForm_single_left, symForm_single_left] at hw_orth
    have hw_iso : symForm w w = 0 := p.1.1.1.2.2.2.2 w hw3 w hw3
    have hw_2 : w 2 = 0 := by
      cases swap06 <;> simp [w, j₀, j₆, x3Hemi]
    have hw_j0 : w j₀ = 0 := by
      cases swap06 <;> simp [w, j₀, j₆, x3Hemi]
    cases swap06
    · dsimp only [j₀, j₆, x3Hemi] at hw_j0 hw_orth ⊢
      change w 7 + t * w 1 = 0 at hw_orth
      refine ⟨w 6, w 1, w 3, w 4, ?_, ?_, ?_⟩
      · have hw_form : w 6 • Pi.single 6 1 + w 1 • (Pi.single 1 1 - t • Pi.single 7 1) +
            w 3 • Pi.single 3 1 + w 4 • Pi.single 4 1 = w := by
          have hw7 : w 7 = -t * w 1 := by linear_combination hw_orth
          ext i; fin_cases i <;> simp [hw_2, hw_j0, hw5, hw7]; ring
        rwa [hw_form]
      · by_contra hzero; push Not at hzero
        rcases hzero with ⟨h6, h1, h3, h4⟩
        have hw7 : w 7 = 0 := by linear_combination hw_orth - t * h1
        have hw0 : w = 0 := by
          ext i; fin_cases i <;> simp [hw_2, hw_j0, hw5, hw7, h6, h1, h3, h4]
        exact hw2 (hw0 ▸ p.1.1.1.1.1.zero_mem)
      · have hw7 : w 7 = -t * w 1 := by linear_combination hw_orth
        simp only [symForm, Fin.sum_univ_eight, Fin.rev] at hw_iso
        simp [hw_2, hw_j0, hw5, hw7] at hw_iso
        linear_combination (1 / 2 : ℂ) * hw_iso
    · dsimp only [j₀, j₆, x3Hemi] at hw_j0 hw_orth ⊢
      change w 1 + t * w 7 = 0 at hw_orth
      refine ⟨w 0, w 7, w 3, w 4, ?_, ?_, ?_⟩
      · have hw_form : w 0 • Pi.single 0 1 + w 7 • (Pi.single 7 1 - t • Pi.single 1 1) +
            w 3 • Pi.single 3 1 + w 4 • Pi.single 4 1 = w := by
          have hw1 : w 1 = -t * w 7 := by linear_combination hw_orth
          ext i; fin_cases i <;> simp [hw_2, hw_j0, hw5, hw1]; ring
        rwa [hw_form]
      · by_contra hzero; push Not at hzero
        rcases hzero with ⟨h0, h7, h3, h4⟩
        have hw1 : w 1 = 0 := by linear_combination hw_orth - t * h7
        have hw0 : w = 0 := by
          ext i; fin_cases i <;> simp [hw_2, hw_j0, hw5, hw1, h0, h7, h3, h4]
        exact hw2 (hw0 ▸ p.1.1.1.1.1.zero_mem)
      · have hw1 : w 1 = -t * w 7 := by linear_combination hw_orth
        simp only [symForm, Fin.sum_univ_eight, Fin.rev] at hw_iso
        simp [hw_2, hw_j0, hw5, hw1] at hw_iso
        linear_combination (1 / 2 : ℂ) * hw_iso
  obtain ⟨a, b, c, d, hw_mem, hne, hquad⟩ := hw_ex
  set j₁ := (x3Hemi swap06).2.2.1
  set j₇ := (x3Hemi swap06).2.2.2
  let w : Fin 8 → ℂ :=
    a • Pi.single j₆ 1 + b • (Pi.single j₁ 1 - t • Pi.single j₇ 1) +
    c • Pi.single 3 1 + d • Pi.single 4 1
  have hli3 : LinearIndependent ℂ ![Pi.single (2 : Fin 8) (1 : ℂ),
      Pi.single j₀ 1 + t • Pi.single j₆ 1, w] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg0 : g 0 = 0 := by
      have h := congrFun hg 2; cases swap06 <;> simpa [Fin.sum_univ_three, w, j₀, j₆, j₁, j₇, x3Hemi] using h
    have hg1 : g 1 = 0 := by
      cases swap06
      · have h := congrFun hg 0; simpa [Fin.sum_univ_three, w, j₀, j₆, j₁, j₇, x3Hemi] using h
      · have h := congrFun hg 6; simpa [Fin.sum_univ_three, w, j₀, j₆, j₁, j₇, x3Hemi] using h
    have hg2 : g 2 = 0 := by
      rcases hne with ha | hb | hc | hd
      · have h := congrFun hg j₆
        cases swap06 <;> (simp [Fin.sum_univ_three, w, j₀, j₆, j₁, j₇, x3Hemi, hg0, hg1] at h; exact h.resolve_right ha)
      · have h := congrFun hg j₁
        cases swap06 <;> (simp [Fin.sum_univ_three, w, j₀, j₆, j₁, j₇, x3Hemi, hg0, hg1] at h; exact h.resolve_right hb)
      · have h := congrFun hg 3
        cases swap06 <;> (simp [Fin.sum_univ_three, w, j₀, j₆, j₁, j₇, x3Hemi, hg0, hg1] at h; exact h.resolve_right hc)
      · have h := congrFun hg 4
        cases swap06 <;> (simp [Fin.sum_univ_three, w, j₀, j₆, j₁, j₇, x3Hemi, hg0, hg1] at h; exact h.resolve_right hd)
    intro i; fin_cases i <;> assumption
  obtain ⟨c₂, hc₂, hpl3⟩ := exists_plucker3_scale p.1.1.1.2.2.1
    (p.1.1.1.2.2.2.1 he2) (p.1.1.1.2.2.2.1 hv_mem) hw_mem hli3
  have hpl3' : ∀ ijk, pluckerOf p.1.1.1 (Sum.inr ijk) =
      c₂ * plucker3 (Pi.single 2 1) (Pi.single j₀ 1 + t • Pi.single j₆ 1) w ijk :=
    fun ijk => by simpa [pluckerOf] using congrFun hpl3 ijk
  have hF3_eq : Submodule.span ℂ ({Pi.single (2 : Fin 8) (1 : ℂ),
      Pi.single j₀ 1 + t • Pi.single j₆ 1, x3QuadVec swap06 idx t r s} : Set (Fin 8 → ℂ)) =
      p.1.1.1.1.2 := by
    refine Submodule.eq_of_le_of_finrank_eq ?_
      (by rw [finrank_span_triple (x3QuadVec_linIndep swap06 idx t r s), p.1.1.1.2.2.1])
    refine Submodule.span_le.mpr ?_
    rintro z (rfl | rfl | rfl)
    · exact p.1.1.1.2.2.2.1 he2
    · exact p.1.1.1.2.2.2.1 hv_mem
    · -- Express x3QuadVec as a scalar multiple of w
      have hscale : ∃ lam : ℂ, x3QuadVec swap06 idx t r s = lam • w := by
        cases swap06 <;> fin_cases idx
        · have ha : a ≠ 0 := by
            rw [hpl3'] at hden2; simp [x3Den2, j₀, j₆, j₁, j₇, x3Hemi, plucker3, w] at hden2
            exact hden2.2
          refine ⟨a⁻¹, ?_⟩
          have hr_eq : r = d / a := by
            simp [r, x3Sgn, x3Num, x3Den2, hpl3', j₀, j₆, j₁, j₇, x3Hemi, plucker3, w]
            field_simp [hc₂, ha]
          have hs_eq : s = c / a := by
            simp [s, x3Sgn, x3Num, x3Den2, hpl3', j₀, j₆, j₁, j₇, x3Hemi, plucker3, w]
            field_simp [hc₂, ha]
          rw [hr_eq, hs_eq]
          ext i; fin_cases i <;>
            simp [x3QuadVec, j₆, j₁, j₇, x3Hemi, w] <;>
            first | ring1 | (field_simp [ha] <;> first | ring1 | linear_combination -hquad | linear_combination t * hquad)
        · have hc : c ≠ 0 := by
            rw [hpl3'] at hden2; simp [x3Den2, j₀, j₆, j₁, j₇, x3Hemi, plucker3, w] at hden2
            exact hden2.2
          refine ⟨c⁻¹, ?_⟩
          have hr_eq : r = -b / c := by
            simp [r, x3Sgn, x3Num, x3Den2, hpl3', j₀, j₆, j₁, j₇, x3Hemi, plucker3, w]
            field_simp [hc₂, hc]
          have hs_eq : s = a / c := by
            simp [s, x3Sgn, x3Num, x3Den2, hpl3', j₀, j₆, j₁, j₇, x3Hemi, plucker3, w]
            field_simp [hc₂, hc]
          rw [hr_eq, hs_eq]
          ext i; fin_cases i <;>
            simp [x3QuadVec, j₆, j₁, j₇, x3Hemi, w] <;>
            first | ring1 | (field_simp [hc] <;> first | ring1 | linear_combination -hquad)
        · have hd : d ≠ 0 := by
            rw [hpl3'] at hden2; simp [x3Den2, j₀, j₆, j₁, j₇, x3Hemi, plucker3, w] at hden2
            exact hden2.2
          refine ⟨d⁻¹, ?_⟩
          have hr_eq : r = a / d := by
            simp [r, x3Sgn, x3Num, x3Den2, hpl3', j₀, j₆, j₁, j₇, x3Hemi, plucker3, w]
            field_simp [hc₂, hd]
          have hs_eq : s = -b / d := by
            simp [s, x3Sgn, x3Num, x3Den2, hpl3', j₀, j₆, j₁, j₇, x3Hemi, plucker3, w]
            field_simp [hc₂, hd]
          rw [hr_eq, hs_eq]
          ext i; fin_cases i <;>
            simp [x3QuadVec, j₆, j₁, j₇, x3Hemi, w] <;>
            first | ring1 | (field_simp [hd] <;> first | ring1 | linear_combination -hquad)
        · have hb : b ≠ 0 := by
            rw [hpl3'] at hden2; simp [x3Den2, j₀, j₆, j₁, j₇, x3Hemi, plucker3, w] at hden2
            exact hden2.2
          refine ⟨b⁻¹, ?_⟩
          have hr_eq : r = -c / b := by
            simp [r, x3Sgn, x3Num, x3Den2, hpl3', j₀, j₆, j₁, j₇, x3Hemi, plucker3, w]
            field_simp [hc₂, hb]
          have hs_eq : s = -d / b := by
            simp [s, x3Sgn, x3Num, x3Den2, hpl3', j₀, j₆, j₁, j₇, x3Hemi, plucker3, w]
            field_simp [hc₂, hb]
          rw [hr_eq, hs_eq]
          ext i; fin_cases i <;>
            simp [x3QuadVec, j₆, j₁, j₇, x3Hemi, w] <;>
            first | ring1 | (field_simp [hb] <;> first | ring1 | linear_combination -hquad)
        · have ha : a ≠ 0 := by
            rw [hpl3'] at hden2; simp [x3Den2, j₀, j₆, j₁, j₇, x3Hemi, plucker3, w] at hden2
            exact hden2.2
          refine ⟨a⁻¹, ?_⟩
          have hr_eq : r = d / a := by
            simp [r, x3Sgn, x3Num, x3Den2, hpl3', j₀, j₆, j₁, j₇, x3Hemi, plucker3, w]
            field_simp [hc₂, ha]
          have hs_eq : s = c / a := by
            simp [s, x3Sgn, x3Num, x3Den2, hpl3', j₀, j₆, j₁, j₇, x3Hemi, plucker3, w]
            field_simp [hc₂, ha]
          rw [hr_eq, hs_eq]
          ext i; fin_cases i <;>
            simp [x3QuadVec, j₆, j₁, j₇, x3Hemi, w] <;>
            first | ring1 | (field_simp [ha] <;> first | ring1 | linear_combination -hquad | linear_combination t * hquad)
        · have hc : c ≠ 0 := by
            rw [hpl3'] at hden2; simp [x3Den2, j₀, j₆, j₁, j₇, x3Hemi, plucker3, w] at hden2
            exact hden2.2
          refine ⟨c⁻¹, ?_⟩
          have hr_eq : r = -b / c := by
            simp [r, x3Sgn, x3Num, x3Den2, hpl3', j₀, j₆, j₁, j₇, x3Hemi, plucker3, w]
            field_simp [hc₂, hc]
          have hs_eq : s = a / c := by
            simp [s, x3Sgn, x3Num, x3Den2, hpl3', j₀, j₆, j₁, j₇, x3Hemi, plucker3, w]
            field_simp [hc₂, hc]
          rw [hr_eq, hs_eq]
          ext i; fin_cases i <;>
            simp [x3QuadVec, j₆, j₁, j₇, x3Hemi, w] <;>
            first | ring1 | (field_simp [hc] <;> first | ring1 | linear_combination -hquad)
        · have hd : d ≠ 0 := by
            rw [hpl3'] at hden2; simp [x3Den2, j₀, j₆, j₁, j₇, x3Hemi, plucker3, w] at hden2
            exact hden2.2
          refine ⟨d⁻¹, ?_⟩
          have hr_eq : r = a / d := by
            simp [r, x3Sgn, x3Num, x3Den2, hpl3', j₀, j₆, j₁, j₇, x3Hemi, plucker3, w]
            field_simp [hc₂, hd]
          have hs_eq : s = -b / d := by
            simp [s, x3Sgn, x3Num, x3Den2, hpl3', j₀, j₆, j₁, j₇, x3Hemi, plucker3, w]
            field_simp [hc₂, hd]
          rw [hr_eq, hs_eq]
          ext i; fin_cases i <;>
            simp [x3QuadVec, j₆, j₁, j₇, x3Hemi, w] <;>
            first | ring1 | (field_simp [hd] <;> first | ring1 | linear_combination -hquad)
        · have hb : b ≠ 0 := by
            rw [hpl3'] at hden2; simp [x3Den2, j₀, j₆, j₁, j₇, x3Hemi, plucker3, w] at hden2
            exact hden2.2
          refine ⟨b⁻¹, ?_⟩
          have hr_eq : r = -c / b := by
            simp [r, x3Sgn, x3Num, x3Den2, hpl3', j₀, j₆, j₁, j₇, x3Hemi, plucker3, w]
            field_simp [hc₂, hb]
          have hs_eq : s = -d / b := by
            simp [s, x3Sgn, x3Num, x3Den2, hpl3', j₀, j₆, j₁, j₇, x3Hemi, plucker3, w]
            field_simp [hc₂, hb]
          rw [hr_eq, hs_eq]
          ext i; fin_cases i <;>
            simp [x3QuadVec, j₆, j₁, j₇, x3Hemi, w] <;>
            first | ring1 | (field_simp [hb] <;> first | ring1 | linear_combination -hquad)
      obtain ⟨lam, hlam⟩ := hscale
      rw [hlam]
      exact Submodule.smul_mem _ _ hw_mem
  exact Subtype.ext (Prod.ext hF2_eq hF3_eq)

private noncomputable def chartX (k : Bool × Fin 4) : ZariskiAff 3 ≃ₜ UX k := by
  rcases k with ⟨swap06, idx⟩
  have hs1 : x3Sgn idx 1 * x3Sgn idx 1 = 1 := by fin_cases idx <;> norm_num [x3Sgn]
  have hs2 : x3Sgn idx 2 * x3Sgn idx 2 = 1 := by fin_cases idx <;> norm_num [x3Sgn]
  set j₀ := (x3Hemi swap06).1
  set j₆ := (x3Hemi swap06).2.1
  let toU : ZariskiAff 3 → UX (swap06, idx) := fun a =>
    ⟨mkX3 swap06 idx (a 0) (a 1) (a 2), by
      obtain ⟨h1, _, h3, _, _⟩ := x3_plucker_vals swap06 idx (a 0) (a 1) (a 2)
      obtain ⟨c₁, c₂, hc₁, hc₂, hpl⟩ := exists_pluckerOf_scale
        (mkX3 swap06 idx (a 0) (a 1) (a 2)).1.1
        (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
        (x3_pair_linIndep swap06 (a 0))
        (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
        (Submodule.subset_span (by simp))
        (x3QuadVec_linIndep swap06 idx (a 0) (a 1) (a 2))
      refine ⟨?_, ?_⟩
      · change pluckerOf (mkX3 swap06 idx (a 0) (a 1) (a 2)).1.1
          (Sum.inl (2, (x3Hemi swap06).1)) ≠ 0
        rw [hpl]; simp only [Sum.elim_inl, h1, mul_one]; exact hc₁
      · rw [hpl]; simp only [Sum.elim_inr, h3, mul_one]; exact hc₂⟩
  let invU : UX (swap06, idx) → ZariskiAff 3 := fun p =>
    ![pluckerOf p.1.1.1 (Sum.inl (2, j₆)) / pluckerOf p.1.1.1 (Sum.inl (2, j₀)),
      x3Sgn idx 1 * (pluckerOf p.1.1.1 (x3Num swap06 idx 1) /
        pluckerOf p.1.1.1 (Sum.inr (x3Den2 swap06 idx))),
      x3Sgn idx 2 * (pluckerOf p.1.1.1 (x3Num swap06 idx 2) /
        pluckerOf p.1.1.1 (Sum.inr (x3Den2 swap06 idx)))]
  let φ : ZariskiAff 3 ≃ UX (swap06, idx) :=
    { toFun := toU
      invFun := invU
      left_inv := fun a => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := x3_plucker_vals swap06 idx (a 0) (a 1) (a 2)
        obtain ⟨c₁, c₂, hc₁, hc₂, hpl⟩ := exists_pluckerOf_scale
          (toU a).1.1.1
          (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
          (x3_pair_linIndep swap06 (a 0))
          (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
          (Submodule.subset_span (by simp))
          (x3QuadVec_linIndep swap06 idx (a 0) (a 1) (a 2))
        funext m
        fin_cases m
        · change pluckerOf (toU a).1.1.1 (Sum.inl (2, j₆)) /
            pluckerOf (toU a).1.1.1 (Sum.inl (2, j₀)) = a 0
          rw [hpl]; simp only [Sum.elim_inl, j₀, j₆, h1, h2]
          field_simp [hc₁]
        · have hs : x3Sgn idx 1 ^ 2 = 1 := by fin_cases idx <;> norm_num [x3Sgn]
          have hnum1 : pluckerOf (toU a).1.1.1 (x3Num swap06 idx 1) =
              c₂ * (x3Sgn idx 1 * a 1) := by
            rw [hpl]
            cases swap06 <;> fin_cases idx <;>
              simp only [x3Num, Sum.elim_inr] at h4 ⊢ <;> rw [h4]
          change x3Sgn idx 1 * (pluckerOf (toU a).1.1.1 (x3Num swap06 idx 1) /
            pluckerOf (toU a).1.1.1 (Sum.inr (x3Den2 swap06 idx))) = a 1
          rw [hnum1, hpl]; simp only [Sum.elim_inr, h3]
          field_simp [hc₂]
          rw [hs, one_mul]
        · have hs : x3Sgn idx 2 ^ 2 = 1 := by fin_cases idx <;> norm_num [x3Sgn]
          have hnum2 : pluckerOf (toU a).1.1.1 (x3Num swap06 idx 2) =
              c₂ * (x3Sgn idx 2 * a 2) := by
            rw [hpl]
            cases swap06 <;> fin_cases idx <;>
              simp only [x3Num, Sum.elim_inr] at h5 ⊢ <;> rw [h5]
          change x3Sgn idx 2 * (pluckerOf (toU a).1.1.1 (x3Num swap06 idx 2) /
            pluckerOf (toU a).1.1.1 (Sum.inr (x3Den2 swap06 idx))) = a 2
          rw [hnum2, hpl]; simp only [Sum.elim_inr, h3]
          field_simp [hc₂]
          rw [hs, one_mul]
      right_inv := fun p => by
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
        exact x3_recover_flag swap06 idx p }
  refine chartHomeomorph φ
    (fun i => if i = 2 then 1 else 0)
    (fun i => (if i = j₀ then 1 else 0) + MvPolynomial.X 0 * (if i = j₆ then 1 else 0))
    (fun i => if i = 2 then 1 else 0)
    (fun i => (if i = j₀ then 1 else 0) + MvPolynomial.X 0 * (if i = j₆ then 1 else 0))
    (x3QuadPoly swap06 idx)
    ?_ (2, j₀) (x3Den2 swap06 idx)
    (fun m => match m with | 0 => true | 1 => false | 2 => false)
    (x3Num swap06 idx)
    (x3Sgn idx)
    (fun m => by cases swap06 <;> fin_cases idx <;> fin_cases m <;> simp [x3Num])
    (fun m => by fin_cases idx <;> fin_cases m <;> norm_num [x3Sgn])
    ?_
  · intro a
    have hu_eq : (fun i : Fin 8 => MvPolynomial.eval a (if i = 2 then (1 : MvPolynomial (Fin 3) ℂ) else 0)) =
        Pi.single 2 1 := by ext i; by_cases h : i = 2 <;> simp [h]
    have hv_eq : (fun i : Fin 8 => MvPolynomial.eval (a : Fin 3 → ℂ)
        ((if i = j₀ then 1 else 0) + MvPolynomial.X 0 * (if i = j₆ then 1 else 0))) =
        Pi.single j₀ 1 + a 0 • Pi.single j₆ 1 := by
      let a' : Fin 3 → ℂ := a
      change (fun i : Fin 8 => MvPolynomial.eval a'
        ((if i = j₀ then 1 else 0) + MvPolynomial.X 0 * (if i = j₆ then 1 else 0))) =
        Pi.single j₀ 1 + a' 0 • Pi.single j₆ 1
      ext i; cases swap06 <;> fin_cases i <;> simp [j₀, j₆, x3Hemi]
    rw [hu_eq, hv_eq, eval_x3QuadPoly]
    exact ⟨Submodule.subset_span (by simp),
      Submodule.subset_span (by simp [j₀, j₆]),
      x3_pair_linIndep swap06 (a 0),
      Submodule.subset_span (by simp),
      Submodule.subset_span (by simp [j₀, j₆]),
      Submodule.subset_span (by simp),
      x3QuadVec_linIndep swap06 idx (a 0) (a 1) (a 2)⟩
  · intro p
    refine ⟨p.2.1, p.2.2, fun m => ?_⟩
    have hden1 : pluckerOf p.1.1.1 (Sum.inl (2, j₀)) ≠ 0 := p.2.1
    have hden2 : pluckerOf p.1.1.1 (Sum.inr (x3Den2 swap06 idx)) ≠ 0 := p.2.2
    have hφ : φ.symm p m = invU p m := rfl
    rw [hφ]
    clear hφ φ
    fin_cases m
    · change pluckerOf p.1.1.1 (Sum.inl (2, j₆)) =
        1 * (pluckerOf p.1.1.1 (Sum.inl (2, j₆)) / pluckerOf p.1.1.1 (Sum.inl (2, j₀))) *
          pluckerOf p.1.1.1 (Sum.inl (2, j₀))
      rw [one_mul, div_mul_cancel₀ _ hden1]
    · change pluckerOf p.1.1.1 (x3Num swap06 idx 1) =
        x3Sgn idx 1 * (x3Sgn idx 1 * (pluckerOf p.1.1.1 (x3Num swap06 idx 1) /
          pluckerOf p.1.1.1 (Sum.inr (x3Den2 swap06 idx)))) *
          pluckerOf p.1.1.1 (Sum.inr (x3Den2 swap06 idx))
      rw [← mul_assoc, hs1, one_mul, div_mul_cancel₀ _ hden2]
    · change pluckerOf p.1.1.1 (x3Num swap06 idx 2) =
        x3Sgn idx 2 * (x3Sgn idx 2 * (pluckerOf p.1.1.1 (x3Num swap06 idx 2) /
          pluckerOf p.1.1.1 (Sum.inr (x3Den2 swap06 idx)))) *
          pluckerOf p.1.1.1 (Sum.inr (x3Den2 swap06 idx))
      rw [← mul_assoc, hs2, one_mul, div_mul_cancel₀ _ hden2]

private lemma cover_UX (p : componentX3) : ∃ k : Bool × Fin 4, p ∈ UX k := by
  have he2 : Pi.single (2 : Fin 8) (1 : ℂ) ∈ p.1.1.1.1 := p.2
  have hF2_le : p.1.1.1.1 ≤ E026 := fiber_F2_le_E026 p.1
  -- First find swap06 such that pluckerOf p (inl (2, j₀)) ≠ 0
  have hhemi : ∃ swap06 : Bool,
      pluckerOf p.1.1 (Sum.inl (2, (x3Hemi swap06).1)) ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : pluckerOf p.1.1 (Sum.inl (2, 0)) = 0 := h false
    have h6 : pluckerOf p.1.1 (Sum.inl (2, 6)) = 0 := h true
    let b₂ := Module.finBasisOfFinrankEq ℂ p.1.1.1.1 p.1.1.2.1
    have hne : (b₂ 0).1 2 * (b₂ 1).1 0 - (b₂ 0).1 0 * (b₂ 1).1 2 = 0 := h0
    have hne6 : (b₂ 0).1 2 * (b₂ 1).1 6 - (b₂ 0).1 6 * (b₂ 1).1 2 = 0 := h6
    -- Since e₂ ∈ F₂, take a vector v ∈ F₂ not in span(e₂)
    have hex : ∃ v ∈ p.1.1.1.1, v 0 ≠ 0 ∨ v 6 ≠ 0 := by
      by_contra hall; push Not at hall
      have hle1 : p.1.1.1.1 ≤ Submodule.span ℂ ({Pi.single (2 : Fin 8) (1 : ℂ)} : Set (Fin 8 → ℂ)) := by
        intro v hv
        obtain ⟨h1, h3, h4, h5, h7⟩ := (mem_E026_iff v).mp (hF2_le hv)
        obtain ⟨h0v, h6v⟩ := hall v hv
        have hveq : v = v 2 • Pi.single 2 1 := by
          ext i; fin_cases i <;> simp [h0v, h1, h3, h4, h5, h6v, h7]
        rw [hveq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      have hdim := Submodule.finrank_mono hle1
      have hdim1 : Module.finrank ℂ (Submodule.span ℂ ({Pi.single (2 : Fin 8) (1 : ℂ)} : Set (Fin 8 → ℂ))) ≤ 1 :=
        le_of_eq (finrank_span_singleton (by intro h; have h2 := congrFun h 2; simp at h2))
      have := p.1.1.2.1; omega
    obtain ⟨v, hv, hvne⟩ := hex
    have hli : LinearIndependent ℂ ![Pi.single (2 : Fin 8) (1 : ℂ), v] := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hg1 : g 1 = 0 := by
        rcases hvne with h0v | h6v
        · have h := congrFun hg 0; simp [Fin.sum_univ_two] at h; exact h.resolve_right h0v
        · have h := congrFun hg 6; simp [Fin.sum_univ_two] at h; exact h.resolve_right h6v
      have hg0 : g 0 = 0 := by
        have h := congrFun hg 2; simpa [Fin.sum_univ_two, hg1] using h
      intro i; fin_cases i <;> assumption
    obtain ⟨c₁, hc₁, hpl⟩ := exists_plucker2_scale p.1.1.2.1 he2 hv hli
    rcases hvne with h0v | h6v
    · have := congrFun hpl (2, 0)
      change pluckerOf p.1.1 (Sum.inl (2, 0)) = c₁ * plucker2 (Pi.single 2 1) v (2, 0) at this
      rw [h0] at this; simp [plucker2] at this
      exact this.elim hc₁ h0v
    · have := congrFun hpl (2, 6)
      change pluckerOf p.1.1 (Sum.inl (2, 6)) = c₁ * plucker2 (Pi.single 2 1) v (2, 6) at this
      rw [h6] at this; simp [plucker2] at this
      exact this.elim hc₁ h6v
  obtain ⟨swap06, hden1⟩ := hhemi
  set j₀ := (x3Hemi swap06).1
  set j₆ := (x3Hemi swap06).2.1
  set j₁ := (x3Hemi swap06).2.2.1
  set j₇ := (x3Hemi swap06).2.2.2
  -- Now find idx : Fin 4 such that pluckerOf p (inr (x3Den2 swap06 idx)) ≠ 0
  let t : ℂ := pluckerOf p.1.1 (Sum.inl (2, j₆)) / pluckerOf p.1.1 (Sum.inl (2, j₀))
  have hv_mem : Pi.single j₀ (1 : ℂ) + t • Pi.single j₆ 1 ∈ p.1.1.1.1 := by
    let b₂ := Module.finBasisOfFinrankEq ℂ p.1.1.1.1 p.1.1.2.1
    set x := (b₂ 0).1
    set y := (b₂ 1).1
    have hxE := (mem_E026_iff x).mp (hF2_le (b₂ 0).2)
    have hyE := (mem_E026_iff y).mp (hF2_le (b₂ 1).2)
    have hdet : x 2 * y j₀ - x j₀ * y 2 ≠ 0 := hden1
    set d : ℂ := x 2 * y j₀ - x j₀ * y 2
    have hdt : d * t = x 2 * y j₆ - x j₆ * y 2 := by
      have ht_val : t = (x 2 * y j₆ - x j₆ * y 2) / d := rfl
      rw [ht_val, mul_div_cancel₀ _ hdet]
    have hmul : d • (Pi.single j₀ (1 : ℂ) + t • Pi.single j₆ 1) = (-y 2) • x + (x 2) • y := by
      cases swap06 <;>
        (dsimp only [d, j₀, j₆, x3Hemi] at hdt
         ext i; fin_cases i <;>
          simp [d, j₀, j₆, x3Hemi, hxE.1, hxE.2.1, hxE.2.2.1, hxE.2.2.2.1, hxE.2.2.2.2,
            hyE.1, hyE.2.1, hyE.2.2.1, hyE.2.2.2.1, hyE.2.2.2.2] <;>
          first | ring1 | linear_combination hdt)
    have hv_comb : Pi.single j₀ (1 : ℂ) + t • Pi.single j₆ 1 =
        d⁻¹ • ((-y 2) • x + (x 2) • y) := by
      rw [← hmul, smul_smul, inv_mul_cancel₀ hdet, one_smul]
    rw [hv_comb]
    exact Submodule.smul_mem _ _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (b₂ 0).2) (Submodule.smul_mem _ _ (b₂ 1).2))
  have hneq : p.1.1.1.1 ≠ p.1.1.1.2 := by
    intro h; have h1 := p.1.1.2.1; have h2 := p.1.1.2.2.1; rw [h] at h1; omega
  obtain ⟨z, hz3, hz2⟩ : ∃ z ∈ p.1.1.1.2, z ∉ p.1.1.1.1 := by
    by_contra hall; push Not at hall
    exact hneq (le_antisymm p.1.1.2.2.2.1 hall)
  let w : Fin 8 → ℂ := z - z 2 • Pi.single 2 1 - z j₀ • (Pi.single j₀ 1 + t • Pi.single j₆ 1)
  have hw3 : w ∈ p.1.1.1.2 :=
    Submodule.sub_mem _ (Submodule.sub_mem _ hz3
      (p.1.1.2.2.2.1 (Submodule.smul_mem _ _ he2)))
      (p.1.1.2.2.2.1 (Submodule.smul_mem _ _ hv_mem))
  have hw2 : w ∉ p.1.1.1.1 := by
    intro hw_in; apply hz2
    have hz_eq : z = w + z 2 • Pi.single 2 1 + z j₀ • (Pi.single j₀ 1 + t • Pi.single j₆ 1) := by
      ext i; simp [w]; ring
    rw [hz_eq]
    exact Submodule.add_mem _ (Submodule.add_mem _ hw_in (Submodule.smul_mem _ _ he2))
      (Submodule.smul_mem _ _ hv_mem)
  have hw5 : w 5 = 0 := by
    have h := p.1.1.2.2.2.2 (Pi.single 2 1) (p.1.1.2.2.2.1 he2) w hw3
    rw [symForm_single_left] at h; exact h
  have hw_orth : symForm (Pi.single j₀ (1 : ℂ) + t • Pi.single j₆ 1) w = 0 :=
    p.1.1.2.2.2.2 _ (p.1.1.2.2.2.1 hv_mem) w hw3
  rw [symForm_add_left, symForm_smul_left, symForm_single_left, symForm_single_left] at hw_orth
  have hw_2 : w 2 = 0 := by cases swap06 <;> simp [w, j₀, j₆, x3Hemi]
  have hw_j0 : w j₀ = 0 := by cases swap06 <;> simp [w, j₀, j₆, x3Hemi]
  have hne4 : w j₆ ≠ 0 ∨ w 3 ≠ 0 ∨ w 4 ≠ 0 ∨ w j₁ ≠ 0 := by
    by_contra hall; push Not at hall
    rcases hall with ⟨hj6, h3, h4, hj1⟩
    have hw_j7 : w j₇ = 0 := by
      cases swap06
      · dsimp only [j₀, j₆, j₁, j₇, x3Hemi] at hw_orth hj1 ⊢
        change w 7 + t * w 1 = 0 at hw_orth
        linear_combination hw_orth - t * hj1
      · dsimp only [j₀, j₆, j₁, j₇, x3Hemi] at hw_orth hj1 ⊢
        change w 1 + t * w 7 = 0 at hw_orth
        linear_combination hw_orth - t * hj1
    have hw0 : w = 0 := by
      cases swap06 <;> (ext i; fin_cases i <;> simp [j₀, j₆, j₁, j₇, x3Hemi] at hw_2 hw_j0 hw5 hw_j7 hj6 h3 h4 hj1 ⊢ <;> assumption)
    exact hw2 (hw0 ▸ p.1.1.1.1.zero_mem)
  have hli3 : LinearIndependent ℂ ![Pi.single (2 : Fin 8) (1 : ℂ),
      Pi.single j₀ 1 + t • Pi.single j₆ 1, w] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hg0 : g 0 = 0 := by
      have h := congrFun hg 2; cases swap06 <;> simpa [Fin.sum_univ_three, hw_2, j₀, j₆, x3Hemi] using h
    have hg1 : g 1 = 0 := by
      have h := congrFun hg j₀
      cases swap06 <;> (dsimp only [j₀, j₆, x3Hemi] at hw_j0 h; simpa [Fin.sum_univ_three, hw_j0] using h)
    have hg2 : g 2 = 0 := by
      rcases hne4 with h6 | h3 | h4 | h1
      · have h := congrFun hg j₆
        cases swap06 <;> (simp [Fin.sum_univ_three, j₀, j₆, x3Hemi, hg0, hg1] at h; exact h.resolve_right h6)
      · have h := congrFun hg 3
        cases swap06 <;> (simp [Fin.sum_univ_three, j₀, j₆, x3Hemi, hg0, hg1] at h; exact h.resolve_right h3)
      · have h := congrFun hg 4
        cases swap06 <;> (simp [Fin.sum_univ_three, j₀, j₆, x3Hemi, hg0, hg1] at h; exact h.resolve_right h4)
      · have h := congrFun hg j₁
        cases swap06 <;> (simp [Fin.sum_univ_three, j₀, j₆, j₁, x3Hemi, hg0, hg1] at h; exact h.resolve_right h1)
    intro i; fin_cases i <;> assumption
  obtain ⟨c₂, hc₂, hpl3⟩ := exists_plucker3_scale p.1.1.2.2.1
    (p.1.1.2.2.2.1 he2) (p.1.1.2.2.2.1 hv_mem) hw3 hli3
  have hpl3' : ∀ ijk, pluckerOf p.1.1 (Sum.inr ijk) =
      c₂ * plucker3 (Pi.single 2 1) (Pi.single j₀ 1 + t • Pi.single j₆ 1) w ijk :=
    fun ijk => by simpa [pluckerOf] using congrFun hpl3 ijk
  rcases hne4 with h6 | h3 | h4 | h1
  · refine ⟨(swap06, 0), hden1, ?_⟩
    rw [hpl3']
    cases swap06
    · dsimp only [j₀, j₆, x3Hemi] at hw_j0 h6 ⊢
      simp [x3Den2, x3Hemi, plucker3, hw_2, hw_j0, hc₂, h6]
    · dsimp only [j₀, j₆, x3Hemi] at hw_j0 h6 ⊢
      simp [x3Den2, x3Hemi, plucker3, hw_2, hw_j0, hc₂, h6]
  · refine ⟨(swap06, 1), hden1, ?_⟩
    rw [hpl3']
    cases swap06
    · dsimp only [j₀, j₆, x3Hemi] at hw_j0 ⊢
      simp [x3Den2, x3Hemi, plucker3, hw_2, hw_j0, hc₂, h3]
    · dsimp only [j₀, j₆, x3Hemi] at hw_j0 ⊢
      simp [x3Den2, x3Hemi, plucker3, hw_2, hw_j0, hc₂, h3]
  · refine ⟨(swap06, 2), hden1, ?_⟩
    rw [hpl3']
    cases swap06
    · dsimp only [j₀, j₆, x3Hemi] at hw_j0 ⊢
      simp [x3Den2, x3Hemi, plucker3, hw_2, hw_j0, hc₂, h4]
    · dsimp only [j₀, j₆, x3Hemi] at hw_j0 ⊢
      simp [x3Den2, x3Hemi, plucker3, hw_2, hw_j0, hc₂, h4]
  · refine ⟨(swap06, 3), hden1, ?_⟩
    rw [hpl3']
    cases swap06
    · dsimp only [j₀, j₆, j₁, x3Hemi] at hw_j0 h1 ⊢
      simp [x3Den2, x3Hemi, plucker3, hw_2, hw_j0, hc₂, h1]
    · dsimp only [j₀, j₆, j₁, x3Hemi] at hw_j0 h1 ⊢
      simp [x3Den2, x3Hemi, plucker3, hw_2, hw_j0, hc₂, h1]

private lemma componentX3_irred_and_dim :
    IsIrreducible componentX3 ∧ topologicalKrullDim componentX3 = 3 := by
  have hirr_U : ∀ k : Bool × Fin 4, IsIrreducible (UX k) := fun k => by
    have := irreducibleSpace_zariskiAff 3
    have h1 := IsIrreducible.image (IrreducibleSpace.isIrreducible_univ (X := ZariskiAff 3))
      (Subtype.val ∘ chartX k)
      (continuous_subtype_val.comp (chartX k).continuous).continuousOn
    have himg : (Subtype.val ∘ chartX k) '' Set.univ = UX k := by
      ext x
      simp only [Set.mem_image, Set.mem_univ, true_and, Function.comp_apply]
      constructor
      · rintro ⟨a, rfl⟩; exact (chartX k a).2
      · intro hx; exact ⟨(chartX k).symm ⟨x, hx⟩, by simp⟩
    rwa [himg] at h1
  let pX0 : componentX3 := mkX3 false 0 1 1 1
  have hpX0 : ∀ k : Bool × Fin 4, pX0 ∈ UX k := by
    obtain ⟨c₁, c₂, hc₁, hc₂, hpl⟩ := exists_pluckerOf_scale pX0.1.1
      (Submodule.subset_span (by simp))
      (Submodule.subset_span (by simp))
      (x3_pair_linIndep false 1)
      (Submodule.subset_span (by simp))
      (Submodule.subset_span (by simp))
      (Submodule.subset_span (by simp))
      (x3QuadVec_linIndep false 0 1 1 1)
    rintro ⟨swap06, idx⟩
    change pluckerOf pX0.1.1 (Sum.inl (2, (x3Hemi swap06).1)) ≠ 0 ∧
      pluckerOf pX0.1.1 (Sum.inr (x3Den2 swap06 idx)) ≠ 0
    rw [hpl]
    cases swap06 <;> fin_cases idx <;>
      simp [x3Hemi, x3Den2, x3QuadVec, plucker2, plucker3, hc₁, hc₂]
  have hirrSpace : IrreducibleSpace componentX3 :=
    irreducibleSpace_of_open_cover_common_point UX isOpen_UX hirr_U cover_UX pX0 hpX0
  have hirr_set : IsIrreducible componentX3 := by
    have h := IsIrreducible.image (IrreducibleSpace.isIrreducible_univ (X := componentX3))
      Subtype.val continuous_subtype_val.continuousOn
    simpa [Subtype.range_coe_subtype] using h
  have hle : topologicalKrullDim componentX3 ≤ 3 := by
    refine topologicalKrullDim_le_of_open_cover UX isOpen_UX cover_UX fun k => ?_
    rw [← (chartX k).isHomeomorph.topologicalKrullDim_eq, topologicalKrullDim_zariskiAff 3]
    exact le_rfl
  have hge : (3 : WithBot ℕ∞) ≤ topologicalKrullDim componentX3 := by
    rw [show (3 : WithBot ℕ∞) = ((3 : ℕ) : WithBot ℕ∞) from rfl,
      ← topologicalKrullDim_zariskiAff 3, (chartX (false, 0)).isHomeomorph.topologicalKrullDim_eq]
    exact topologicalKrullDim_subspace_le componentX3 (UX (false, 0))
  exact ⟨hirr_set, le_antisymm hle hge⟩

end ComponentX3Geometry

section ClosednessAndComponents

private lemma isClosed_componentX3 : IsClosed componentX3 := by
  have heq : componentX3 =
      ⋂ (i : Fin 8) (j : Fin 8) (_ : i ≠ 2) (_ : j ≠ 2),
        { p : parabolicSpringerFiber | pluckerOf p.1 (Sum.inl (i, j)) = 0 } := by
    ext p
    simp only [Set.mem_iInter]
    constructor
    · intro he2 i j hi hj
      let b₂ := Module.finBasisOfFinrankEq ℂ p.1.1.1 p.1.2.1
      have hne : ∃ v ∈ p.1.1.1, LinearIndependent ℂ ![Pi.single (2 : Fin 8) (1 : ℂ), v] := by
        have hnot : ¬ p.1.1.1 ≤ Submodule.span ℂ ({Pi.single (2 : Fin 8) (1 : ℂ)} : Set (Fin 8 → ℂ)) := by
          intro hle
          have h1 := Submodule.finrank_mono hle
          have h2 : Module.finrank ℂ (Submodule.span ℂ ({Pi.single (2 : Fin 8) (1 : ℂ)} : Set (Fin 8 → ℂ))) ≤ 1 :=
            le_of_eq (finrank_span_singleton (by intro h; have h2 := congrFun h 2; simp at h2))
          have := p.1.2.1; omega
        rw [SetLike.not_le_iff_exists] at hnot
        obtain ⟨v, hv, hvnot⟩ := hnot
        refine ⟨v, hv, ?_⟩
        rw [Fintype.linearIndependent_iff]; intro g hg
        have hg1 : g 1 = 0 := by
          by_contra h1
          apply hvnot
          have hveq : v = (-(g 0 / g 1)) • Pi.single 2 1 := by
            ext k
            have hk := congrFun hg k
            simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
              Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
            simp only [Pi.smul_apply, smul_eq_mul]
            field_simp [h1]
            linear_combination hk
          rw [hveq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
        have hg0 : g 0 = 0 := by
          have h := congrFun hg 2; simpa [Fin.sum_univ_two, hg1] using h
        intro k; fin_cases k <;> assumption
      obtain ⟨v, hv, hli⟩ := hne
      obtain ⟨c₁, _, hpl⟩ := exists_plucker2_scale p.1.2.1 he2 hv hli
      have h1 : pluckerOf p.1 (Sum.inl (i, j)) = c₁ * plucker2 (Pi.single 2 1) v (i, j) := by
        simpa [pluckerOf] using congrFun hpl (i, j)
      change pluckerOf p.1 (Sum.inl (i, j)) = 0
      rw [h1]
      simp [plucker2, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj]
    · intro hzero
      -- Since p ∈ P_x, F₂ ≤ E026. If e₂ ∉ F₂ then p_{0,6} ≠ 0, contradicting hzero 0 6.
      by_contra he2
      have hF2_le : p.1.1.1 ≤ E026 := fiber_F2_le_E026 p
      have h06 : pluckerOf p.1 (Sum.inl (0, 6)) = 0 := hzero 0 6 (by decide) (by decide)
      let b₂ := Module.finBasisOfFinrankEq ℂ p.1.1.1 p.1.2.1
      set u := (b₂ 0).1
      set v := (b₂ 1).1
      have huE := (mem_E026_iff u).mp (hF2_le (b₂ 0).2)
      have hvE := (mem_E026_iff v).mp (hF2_le (b₂ 1).2)
      have hdet : u 0 * v 6 - u 6 * v 0 = 0 := h06
      -- Find a nonzero linear combination of u, v killing coords 0 and 6
      have hex : ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ a * u 0 + b * v 0 = 0 ∧ a * u 6 + b * v 6 = 0 := by
        by_cases hu0 : u 0 = 0
        · by_cases hv0 : v 0 = 0
          · by_cases hu6 : u 6 = 0
            · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hu0], by simp [hu6]⟩
            · exact ⟨-v 6, u 6, Or.inr hu6, by simp [hu0, hv0], by ring⟩
          · exact ⟨v 0, -u 0, Or.inl hv0, by ring, by linear_combination -hdet⟩
        · exact ⟨v 0, -u 0, Or.inr (neg_ne_zero.mpr hu0), by ring, by linear_combination -hdet⟩
      obtain ⟨a, b, hab, h0, h6⟩ := hex
      let w : Fin 8 → ℂ := a • u + b • v
      have hw_mem : w ∈ p.1.1.1 :=
        Submodule.add_mem _ (Submodule.smul_mem _ _ (b₂ 0).2) (Submodule.smul_mem _ _ (b₂ 1).2)
      have hw_eq : w = w 2 • Pi.single (2 : Fin 8) (1 : ℂ) := by
        ext i; fin_cases i <;>
          simp [w, h0, h6, huE.1, huE.2.1, huE.2.2.1, huE.2.2.2.1, huE.2.2.2.2,
            hvE.1, hvE.2.1, hvE.2.2.1, hvE.2.2.2.1, hvE.2.2.2.2]
      have hw2 : w 2 ≠ 0 := by
        intro hw2z
        have hw0 : w = 0 := by rw [hw_eq, hw2z, zero_smul]
        have hsum : a • b₂ 0 + b • b₂ 1 = 0 := Subtype.ext hw0
        have hsum' : ∑ k : Fin 2, (![a, b] k) • b₂ k = 0 := by simpa [Fin.sum_univ_two] using hsum
        have hz := Fintype.linearIndependent_iff.mp b₂.linearIndependent ![a, b] hsum'
        exact hab.elim (fun ha => ha (hz 0)) (fun hb => hb (hz 1))
      apply he2
      have hsmul : (w 2)⁻¹ • w = Pi.single (2 : Fin 8) (1 : ℂ) := by
        calc (w 2)⁻¹ • w
            = (w 2)⁻¹ • (w 2 • Pi.single 2 1) := by rw [← hw_eq]
          _ = ((w 2)⁻¹ * w 2) • Pi.single 2 1 := smul_smul _ _ _
          _ = Pi.single 2 1 := by rw [inv_mul_cancel₀ hw2, one_smul]
      change Pi.single (2 : Fin 8) (1 : ℂ) ∈ p.1.1.1
      rw [← hsmul]
      exact Submodule.smul_mem _ _ hw_mem
  rw [heq]
  refine isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  rw [← isOpen_compl_iff]
  exact (isOpen_plucker_inl (i, j)).preimage continuous_fiber_val

private lemma isClosed_componentY2 : IsClosed componentY2 := by
  let S026 : Finset (Fin 8) := {0, 2, 6}
  have heq : componentY2 =
      ⋂ (i : Fin 8) (j : Fin 8) (k : Fin 8) (_ : ¬ (i ∈ S026 ∧ j ∈ S026 ∧ k ∈ S026)),
        { p : parabolicSpringerFiber | pluckerOf p.1 (Sum.inr (i, j, k)) = 0 } := by
    ext p
    simp only [Set.mem_iInter]
    constructor
    · intro hF3 i j k hnot
      change p.1.1.2 = E026 at hF3
      obtain ⟨c₂, _, hpl⟩ := pluckerOf_Y2_scale ⟨p, hF3⟩
      change pluckerOf p.1 (Sum.inr (i, j, k)) = 0
      rw [hpl (i, j, k)]
      have hS : ∀ m : Fin 8, m ∉ S026 →
          (Pi.single (0 : Fin 8) (1 : ℂ) : Fin 8 → ℂ) m = 0 ∧
          (Pi.single (2 : Fin 8) (1 : ℂ) : Fin 8 → ℂ) m = 0 ∧
          (Pi.single (6 : Fin 8) (1 : ℂ) : Fin 8 → ℂ) m = 0 := fun m hm => by
        fin_cases m <;> simp [S026] at hm ⊢
      have h0 : plucker3 (Pi.single 0 1) (Pi.single 2 1) (Pi.single 6 1) (i, j, k) = 0 := by
        simp only [plucker3]
        by_cases hi : i ∈ S026
        · by_cases hj : j ∈ S026
          · have hk : k ∉ S026 := fun hk => hnot ⟨hi, hj, hk⟩
            obtain ⟨h0k, h2k, h6k⟩ := hS k hk
            rw [h0k, h2k, h6k]; ring
          · obtain ⟨h0j, h2j, h6j⟩ := hS j hj
            rw [h0j, h2j, h6j]; ring
        · obtain ⟨h0i, h2i, h6i⟩ := hS i hi
          rw [h0i, h2i, h6i]; ring
      rw [h0, mul_zero]
    · intro hzero
      let b₃ := Module.finBasisOfFinrankEq ℂ p.1.1.2 p.1.2.2.1
      have hb_li : LinearIndependent ℂ ![(b₃ 0).1, (b₃ 1).1, (b₃ 2).1] := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        have hg' : ∑ m : Fin 3, g m • b₃ m = 0 := by
          apply Subtype.ext; simpa [Fin.sum_univ_three] using hg
        exact Fintype.linearIndependent_iff.mp b₃.linearIndependent g hg'
      obtain ⟨⟨i₀, j₀, k₀⟩, hijk₀⟩ := plucker3_ne_zero_of_linIndep hb_li
      have hin : i₀ ∈ S026 ∧ j₀ ∈ S026 ∧ k₀ ∈ S026 := by
        by_contra hnot
        exact hijk₀ (hzero i₀ j₀ k₀ hnot)
      have h026_ne : pluckerOf p.1 (Sum.inr (0, 2, 6)) ≠ 0 := by
        intro h026
        apply hijk₀
        have h026' : plucker3 (b₃ 0).1 (b₃ 1).1 (b₃ 2).1 (0, 2, 6) = 0 := h026
        simp only [plucker3] at h026' ⊢
        rcases hin with ⟨hi₀, hj₀, hk₀⟩
        simp only [S026, Finset.mem_insert, Finset.mem_singleton] at hi₀ hj₀ hk₀
        rcases hi₀ with rfl | rfl | rfl <;> rcases hj₀ with rfl | rfl | rfl <;>
          rcases hk₀ with rfl | rfl | rfl <;>
          first | ring1 | (linear_combination h026') | (linear_combination -h026')
      have hF3_le : p.1.1.2 ≤ E026 := by
        intro v hv
        have hcoord : ∀ m : Fin 8, m ∉ S026 → v m = 0 := by
          intro m hm
          have h1 : plucker3 (b₃ 0).1 (b₃ 1).1 (b₃ 2).1 (m, 2, 6) = 0 :=
            hzero m 2 6 (fun h => hm h.1)
          have h2 : plucker3 (b₃ 0).1 (b₃ 1).1 (b₃ 2).1 (0, m, 6) = 0 :=
            hzero 0 m 6 (fun h => hm h.2.1)
          have h3 : plucker3 (b₃ 0).1 (b₃ 1).1 (b₃ 2).1 (0, 2, m) = 0 :=
            hzero 0 2 m (fun h => hm h.2.2)
          set u0 := (b₃ 0).1; set u1 := (b₃ 1).1; set u2 := (b₃ 2).1
          have hdet : plucker3 u0 u1 u2 (0, 2, 6) ≠ 0 := h026_ne
          have hbm : u0 m = 0 ∧ u1 m = 0 ∧ u2 m = 0 := by
            have hc0 : plucker3 u0 u1 u2 (0, 2, 6) * u0 m = 0 := by
              simp only [plucker3] at h1 h2 h3 ⊢
              linear_combination u0 0 * h1 + u0 2 * h2 + u0 6 * h3
            have hc1 : plucker3 u0 u1 u2 (0, 2, 6) * u1 m = 0 := by
              simp only [plucker3] at h1 h2 h3 ⊢
              linear_combination u1 0 * h1 + u1 2 * h2 + u1 6 * h3
            have hc2 : plucker3 u0 u1 u2 (0, 2, 6) * u2 m = 0 := by
              simp only [plucker3] at h1 h2 h3 ⊢
              linear_combination u2 0 * h1 + u2 2 * h2 + u2 6 * h3
            exact ⟨(mul_eq_zero.mp hc0).resolve_left hdet,
              (mul_eq_zero.mp hc1).resolve_left hdet,
              (mul_eq_zero.mp hc2).resolve_left hdet⟩
          have hrep := (b₃.sum_repr ⟨v, hv⟩).symm
          have hval := congrFun (congrArg Subtype.val hrep) m
          simp only [Fin.sum_univ_three, Submodule.coe_add, Submodule.coe_smul,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hval
          rw [hval]
          change (b₃.repr ⟨v, hv⟩) 0 * u0 m + (b₃.repr ⟨v, hv⟩) 1 * u1 m +
            (b₃.repr ⟨v, hv⟩) 2 * u2 m = 0
          rw [hbm.1, hbm.2.1, hbm.2.2]
          ring
        exact (mem_E026_iff v).mpr
          ⟨hcoord 1 (by decide), hcoord 3 (by decide), hcoord 4 (by decide),
            hcoord 5 (by decide), hcoord 7 (by decide)⟩
      change p.1.1.2 = E026
      exact Submodule.eq_of_le_of_finrank_eq hF3_le (by rw [p.1.2.2.1, finrank_E026])
  rw [heq]
  refine isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_iInter fun k => isClosed_iInter fun _ => ?_
  rw [← isOpen_compl_iff]
  exact (isOpen_plucker_inr (i, j, k)).preimage continuous_fiber_val

private lemma componentX3_inter_componentY2_nonempty :
    (componentX3 ∩ componentY2).Nonempty := by
  let p := mkX3 false 0 0 0 0
  refine ⟨p.1, p.2, ?_⟩
  change p.1.1.1.2 = E026
  have hle : p.1.1.1.2 ≤ E026 := by
    refine Submodule.span_le.mpr ?_
    rintro v (rfl | rfl | rfl)
    · exact Submodule.subset_span (by simp)
    · simp only [x3Hemi, zero_smul, add_zero]
      exact Submodule.subset_span (by simp)
    · simp only [x3QuadVec, x3Hemi, neg_zero, zero_mul, zero_smul, add_zero]
      exact Submodule.subset_span (by simp)
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [p.1.1.2.2.1, finrank_E026])

private lemma componentX3_not_subset_Y2 : ¬ componentX3 ⊆ componentY2 := by
  intro hsub
  let p := mkX3 false 0 1 1 1
  have hpY : p.1.1.1.2 = E026 := hsub p.2
  have hw : x3QuadVec false 0 1 1 1 ∈ E026 :=
    hpY ▸ Submodule.subset_span (by simp)
  have h3 : x3QuadVec false 0 1 1 1 3 = 0 := ((mem_E026_iff _).mp hw).2.1
  simp [x3QuadVec, x3Hemi] at h3

private lemma componentY2_not_subset_X3 : ¬ componentY2 ⊆ componentX3 := by
  intro hsub
  have hli : LinearIndependent ℂ ![(Pi.single (0 : Fin 8) (1 : ℂ) : Fin 8 → ℂ), Pi.single 6 1] := by
    rw [Fintype.linearIndependent_iff]; intro g hg k
    fin_cases k
    · have h := congrFun hg 0; simpa [Fin.sum_univ_two] using h
    · have h := congrFun hg 6; simpa [Fin.sum_univ_two] using h
  let p := mkY2 (Pi.single 0 1) (Pi.single 6 1)
    (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)) hli
  have hpX : Pi.single (2 : Fin 8) (1 : ℂ) ∈ p.1.1.1.1 := hsub p.2
  have hmem : Pi.single (2 : Fin 8) (1 : ℂ) ∈
      Submodule.span ℂ ({Pi.single (0 : Fin 8) (1 : ℂ), Pi.single 6 1} : Set (Fin 8 → ℂ)) := hpX
  rw [Submodule.mem_span_pair] at hmem
  obtain ⟨a, b, hab⟩ := hmem
  have h2 := congrFun hab 2
  simp at h2

private lemma connectedSpace_fiber : ConnectedSpace parabolicSpringerFiber := by
  have irred_preconn : ∀ {s : Set parabolicSpringerFiber}, IsIrreducible s → IsPreconnected s :=
    fun hs _ _ hu hv _ hsu hsv => hs.2 _ _ hu hv hsu hsv
  have hpre : IsPreconnected (Set.univ : Set parabolicSpringerFiber) := by
    rw [← fiber_union]
    exact (irred_preconn componentX3_irred_and_dim.1).union'
      componentX3_inter_componentY2_nonempty
      (irred_preconn componentY2_irred_and_dim.1)
  have hne : Nonempty parabolicSpringerFiber :=
    let ⟨p, _⟩ := componentX3_inter_componentY2_nonempty; ⟨p⟩
  exact { toPreconnectedSpace := ⟨hpre⟩, toNonempty := hne }

private lemma irreducibleComponents_fiber :
    irreducibleComponents parabolicSpringerFiber = {componentX3, componentY2} := by
  have hirrX : IsIrreducible componentX3 := componentX3_irred_and_dim.1
  have hirrY : IsIrreducible componentY2 := componentY2_irred_and_dim.1
  have hcov : ∀ s : Set parabolicSpringerFiber, s ⊆ componentX3 ∪ componentY2 := fun _ =>
    fiber_union ▸ Set.subset_univ _
  ext s
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hs, hmax⟩
    rcases isIrreducible_subset_union_closed hs isClosed_componentX3 isClosed_componentY2
        (hcov s) with hX | hY
    · exact Or.inl (le_antisymm hX (hmax hirrX hX))
    · exact Or.inr (le_antisymm hY (hmax hirrY hY))
  · rintro (rfl | rfl)
    · refine ⟨hirrX, fun t ht hXt => ?_⟩
      rcases isIrreducible_subset_union_closed ht isClosed_componentX3 isClosed_componentY2
          (hcov t) with hX | hY
      · exact hX
      · exact absurd (hXt.trans hY) componentX3_not_subset_Y2
    · refine ⟨hirrY, fun t ht hYt => ?_⟩
      rcases isIrreducible_subset_union_closed ht isClosed_componentX3 isClosed_componentY2
          (hcov t) with hX | hY
      · exact absurd (hYt.trans hX) componentY2_not_subset_X3
      · exact hY

end ClosednessAndComponents

end OMA.S_mo_457879

open OMA.S_mo_457879 in
theorem OMA.solution : type_of% @OMA.S_mo_457879.main := by
  refine ⟨⟨curveY 1, curveY_mem_richardson one_ne_zero⟩,
    springerMap_bijective_over_richardson,
    ⟨isSo8_spaltensteinX, spaltensteinX_cube, spaltensteinX_rank, spaltensteinX_sq_rank⟩,
    ⟨curveY,
      fun i j => ⟨spaltensteinX i j, spaltensteinZ i j, fun t => by simp [curveY, mul_comm]⟩,
      by simp [curveY],
      fun t ht => curveY_mem_richardson ht⟩,
    connectedSpace_fiber,
    irreducibleComponents_fiber,
    componentX3_irred_and_dim.2,
    componentY2_irred_and_dim.2⟩
