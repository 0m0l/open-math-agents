-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2408_10728_R1

open MvPolynomial TensorProduct OMA.S_arxiv_2408_10728

namespace OMA.Proof_arxiv_2408_10728_R1_H1

noncomputable section

/-! ### Section 1: Group actions, Maschke averaging, and general-n boundary cases -/

private lemma permBnd_one {n : ℕ} : permBnd (1 : Equiv.Perm (Fin n)) = id := by
  funext S
  apply Subtype.ext
  ext x
  simp [permBnd]
  rfl

private lemma permBnd_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permBnd (σ * τ) = permBnd σ ∘ permBnd τ := by
  funext S
  apply Subtype.ext
  simp [permBnd, Finset.map_map]
  rfl

private def permBndEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) : Bnd n ≃ Bnd n where
  toFun := permBnd σ
  invFun := permBnd σ⁻¹
  left_inv S := by
    change (permBnd σ⁻¹ ∘ permBnd σ) S = S
    rw [← permBnd_mul, inv_mul_cancel, permBnd_one]
    rfl
  right_inv S := by
    change (permBnd σ ∘ permBnd σ⁻¹) S = S
    rw [← permBnd_mul, mul_inv_cancel, permBnd_one]
    rfl

private lemma act_mk {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : MvPolynomial (Bnd n) ℚ) :
    act σ (Ideal.Quotient.mk (keelIdeal n) p) =
      Ideal.Quotient.mk (keelIdeal n) (rename (permBnd σ) p) := rfl

private lemma act_one {n : ℕ} : act (n := n) 1 = AlgHom.id ℚ (KeelRing n) := by
  apply Ideal.Quotient.algHom_ext
  ext S
  change act 1 (Ideal.Quotient.mk (keelIdeal n) (X S)) =
    Ideal.Quotient.mk (keelIdeal n) (X S)
  rw [act_mk, permBnd_one, rename_id]
  rfl

private lemma act_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    act (σ * τ) = (act σ).comp (act τ) := by
  apply Ideal.Quotient.algHom_ext
  ext S
  change act (σ * τ) (Ideal.Quotient.mk (keelIdeal n) (X S)) =
    act σ (act τ (Ideal.Quotient.mk (keelIdeal n) (X S)))
  rw [act_mk, act_mk, act_mk, rename_rename, permBnd_mul]

private lemma actH_one {n : ℕ} (k : ℕ) : actH (n := n) 1 k = LinearMap.id := by
  ext ⟨x, hx⟩
  change act 1 x = x
  rw [act_one]
  rfl

private lemma actH_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (k : ℕ) :
    actH (σ * τ) k = (actH σ k).comp (actH τ k) := by
  ext ⟨x, hx⟩
  change act (σ * τ) x = act σ (act τ x)
  rw [act_mul]
  rfl

/-- Maschke averaging over a finite group `G`: any surjective `G`-equivariant `ℚ`-linear map
admits an injective `G`-equivariant `ℚ`-linear right inverse. -/
private lemma exists_equivariant_rightInverse
    {G : Type*} [Group G] [Fintype G]
    {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (ρV : G → (V →ₗ[ℚ] V)) (ρW : G → (W →ₗ[ℚ] W))
    (hVmul : ∀ g h, ρV (g * h) = ρV g ∘ₗ ρV h)
    (hW1 : ρW 1 = LinearMap.id) (hWmul : ∀ g h, ρW (g * h) = ρW g ∘ₗ ρW h)
    (μ : V →ₗ[ℚ] W) (hsurj : Function.Surjective μ)
    (heq : ∀ g, μ ∘ₗ ρV g = ρW g ∘ₗ μ) :
    ∃ s : W →ₗ[ℚ] V, Function.Injective s ∧ ∀ g, s ∘ₗ ρW g = ρV g ∘ₗ s := by
  let B := Module.Basis.ofVectorSpace ℚ W
  let s0 : W →ₗ[ℚ] V := B.constr ℚ (fun b => (hsurj (B b)).choose)
  have hs0 : μ ∘ₗ s0 = LinearMap.id := by
    apply B.ext
    intro b
    simp [s0, (hsurj (B b)).choose_spec]
  let s : W →ₗ[ℚ] V := (Fintype.card G : ℚ)⁻¹ • ∑ g : G, ρV g ∘ₗ s0 ∘ₗ ρW g⁻¹
  have hcard : (Fintype.card G : ℚ) ≠ 0 := by
    have : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt this)
  have hμs : μ ∘ₗ s = LinearMap.id := by
    ext w
    simp only [LinearMap.comp_apply, LinearMap.id_apply, s, LinearMap.smul_apply,
      LinearMap.sum_apply, map_smul, map_sum]
    have hterm : ∀ g : G, μ (ρV g (s0 (ρW g⁻¹ w))) = w := by
      intro g
      have h1 : μ (ρV g (s0 (ρW g⁻¹ w))) = ρW g (μ (s0 (ρW g⁻¹ w))) :=
        LinearMap.congr_fun (heq g) _
      have h2 : μ (s0 (ρW g⁻¹ w)) = ρW g⁻¹ w := LinearMap.congr_fun hs0 _
      have h3 : ρW g (ρW g⁻¹ w) = w := by
        rw [← LinearMap.comp_apply, ← hWmul, mul_inv_cancel, hW1, LinearMap.id_apply]
      rw [h1, h2, h3]
    simp only [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℚ,
      smul_smul, inv_mul_cancel₀ hcard, one_smul]
  refine ⟨s, ?_, ?_⟩
  · intro x y hxy
    have hx := LinearMap.congr_fun hμs x
    have hy := LinearMap.congr_fun hμs y
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
    rw [← hx, ← hy, hxy]
  · intro h
    ext w
    simp only [LinearMap.comp_apply, s, LinearMap.smul_apply, LinearMap.sum_apply,
      map_smul, map_sum]
    congr 1
    have hrew : ∀ g : G,
        ρV h (ρV g (s0 (ρW g⁻¹ w))) = ρV (h * g) (s0 (ρW (h * g)⁻¹ (ρW h w))) := by
      intro g
      have h1 : ρV h (ρV g (s0 (ρW g⁻¹ w))) = ρV (h * g) (s0 (ρW g⁻¹ w)) := by
        rw [hVmul, LinearMap.comp_apply]
      have h2 : ρW (h * g)⁻¹ (ρW h w) = ρW g⁻¹ w := by
        rw [← LinearMap.comp_apply, ← hWmul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      rw [h1, h2]
    simp_rw [hrew]
    exact (Equiv.sum_comp (Equiv.mulLeft h) (fun g => ρV g (s0 (ρW g⁻¹ (ρW h w))))).symm

private lemma mul_mem_H {n j k : ℕ} {x y : KeelRing n}
    (hx : x ∈ H n j) (hy : y ∈ H n k) : x * y ∈ H n (j + k) := by
  rcases hx with ⟨p, hp, rfl⟩
  rcases hy with ⟨q, hq, rfl⟩
  exact ⟨p * q, hp.mul hq, map_mul (Ideal.Quotient.mkₐ ℚ (keelIdeal n)) p q⟩

private def mulH (n j k : ℕ) : H n j ⊗[ℚ] H n k →ₗ[ℚ] H n (j + k) :=
  TensorProduct.lift <| LinearMap.mk₂ ℚ
    (fun x y => ⟨x.1 * y.1, mul_mem_H x.2 y.2⟩)
    (fun x₁ x₂ y => by apply Subtype.ext; simp [add_mul])
    (fun c x y => by apply Subtype.ext; simp [smul_mul_assoc])
    (fun x y₁ y₂ => by apply Subtype.ext; simp [mul_add])
    (fun c x y => by apply Subtype.ext; simp [mul_smul_comm])

private lemma mulH_tmul (n j k : ℕ) (x : H n j) (y : H n k) :
    mulH n j k (x ⊗ₜ[ℚ] y) = ⟨x.1 * y.1, mul_mem_H x.2 y.2⟩ := rfl

private lemma mulH_equivariant (n j k : ℕ) (σ : Equiv.Perm (Fin n)) :
    mulH n j k ∘ₗ TensorProduct.map (actH σ j) (actH σ k) =
      actH σ (j + k) ∘ₗ mulH n j k := by
  apply TensorProduct.ext'
  intro x y
  apply Subtype.ext
  change act σ x.1 * act σ y.1 = act σ (x.1 * y.1)
  exact (map_mul (act σ) x.1 y.1).symm

private lemma mulH_surjective (n j k : ℕ) : Function.Surjective (mulH n j k) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  rintro ⟨z, ⟨p, hp, rfl⟩⟩ _
  have hmul : homogeneousSubmodule (Bnd n) ℚ (j + k) =
      homogeneousSubmodule (Bnd n) ℚ j * homogeneousSubmodule (Bnd n) ℚ k := by
    rw [← homogeneousSubmodule_one_pow, pow_add, homogeneousSubmodule_one_pow,
      homogeneousSubmodule_one_pow]
  have hmem : ∀ q ∈ homogeneousSubmodule (Bnd n) ℚ j * homogeneousSubmodule (Bnd n) ℚ k,
      ∃ hq : q ∈ homogeneousSubmodule (Bnd n) ℚ (j + k),
        (⟨Ideal.Quotient.mkₐ ℚ (keelIdeal n) q, ⟨q, hq, rfl⟩⟩ : H n (j + k)) ∈
          LinearMap.range (mulH n j k) := by
    intro q hq
    refine Submodule.mul_induction_on hq ?_ ?_
    · intro a ha b hb
      refine ⟨ha.mul hb, ⟨⟨Ideal.Quotient.mkₐ ℚ (keelIdeal n) a, ⟨a, ha, rfl⟩⟩ ⊗ₜ[ℚ]
        ⟨Ideal.Quotient.mkₐ ℚ (keelIdeal n) b, ⟨b, hb, rfl⟩⟩, ?_⟩⟩
      apply Subtype.ext
      change Ideal.Quotient.mkₐ ℚ (keelIdeal n) a * Ideal.Quotient.mkₐ ℚ (keelIdeal n) b =
        Ideal.Quotient.mkₐ ℚ (keelIdeal n) (a * b)
      exact (map_mul _ a b).symm
    · intro a b ⟨ha, hra⟩ ⟨hb, hrb⟩
      refine ⟨(homogeneousSubmodule (Bnd n) ℚ (j + k)).add_mem ha hb, ?_⟩
      have hadd : (⟨Ideal.Quotient.mkₐ ℚ (keelIdeal n) (a + b),
          ⟨a + b, (homogeneousSubmodule (Bnd n) ℚ (j + k)).add_mem ha hb, rfl⟩⟩ : H n (j + k)) =
          ⟨Ideal.Quotient.mkₐ ℚ (keelIdeal n) a, ⟨a, ha, rfl⟩⟩ +
          ⟨Ideal.Quotient.mkₐ ℚ (keelIdeal n) b, ⟨b, hb, rfl⟩⟩ := by
        apply Subtype.ext
        exact map_add (Ideal.Quotient.mkₐ ℚ (keelIdeal n)) a b
      rw [hadd]
      exact Submodule.add_mem _ hra hrb
  obtain ⟨_, hrange⟩ := hmem p (hmul ▸ hp)
  exact hrange

private lemma mem_H_zero_iff (n : ℕ) (x : KeelRing n) :
    x ∈ H n 0 ↔ ∃ c : ℚ, x = c • (1 : KeelRing n) := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [SetLike.mem_coe, homogeneousSubmodule_zero, Submodule.mem_one] at hp
    rcases hp with ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    rw [AlgHom.toLinearMap_apply, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  · rintro ⟨c, rfl⟩
    refine ⟨C c, isHomogeneous_C (Bnd n) c, ?_⟩
    rw [AlgHom.toLinearMap_apply, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one]

private def mulH0 (n l : ℕ) : H n 0 ⊗[ℚ] H n l →ₗ[ℚ] H n l :=
  TensorProduct.lift <| LinearMap.mk₂ ℚ
    (fun x y => ⟨x.1 * y.1, by
      have h := mul_mem_H x.2 y.2
      rwa [zero_add] at h⟩)
    (fun x₁ x₂ y => by apply Subtype.ext; simp [add_mul])
    (fun c x y => by apply Subtype.ext; simp [smul_mul_assoc])
    (fun x y₁ y₂ => by apply Subtype.ext; simp [mul_add])
    (fun c x y => by apply Subtype.ext; simp [mul_smul_comm])

private lemma mulH0_equivariant (n l : ℕ) (σ : Equiv.Perm (Fin n)) :
    mulH0 n l ∘ₗ TensorProduct.map (actH σ 0) (actH σ l) =
      actH σ l ∘ₗ mulH0 n l := by
  apply TensorProduct.ext'
  intro x y
  apply Subtype.ext
  change act σ x.1 * act σ y.1 = act σ (x.1 * y.1)
  exact (map_mul (act σ) x.1 y.1).symm

private lemma mulH0_injective (n l : ℕ) : Function.Injective (mulH0 n l) := by
  by_cases h1 : (1 : KeelRing n) = 0
  · have hsub : Subsingleton (H n 0) := by
      refine ⟨fun x y => ?_⟩
      apply Subtype.ext
      rcases (mem_H_zero_iff n x.1).mp x.2 with ⟨c, hc⟩
      rcases (mem_H_zero_iff n y.1).mp y.2 with ⟨d, hd⟩
      simp [hc, hd, h1]
    have : Subsingleton (H n 0) := hsub
    have : Subsingleton (H n 0 ⊗[ℚ] H n l) := inferInstance
    exact Function.injective_of_subsingleton _
  · let e0fun : ℚ →ₗ[ℚ] H n 0 :=
      { toFun := fun c => ⟨c • (1 : KeelRing n), (mem_H_zero_iff n _).mpr ⟨c, rfl⟩⟩
        map_add' := fun c d => by apply Subtype.ext; simp [add_smul]
        map_smul' := fun c d => by apply Subtype.ext; simp [mul_smul] }
    have he0_bij : Function.Bijective e0fun := by
      constructor
      · intro c d hcd
        have hval : c • (1 : KeelRing n) = d • (1 : KeelRing n) := congrArg Subtype.val hcd
        have hsub : (c - d) • (1 : KeelRing n) = 0 := by rw [sub_smul, hval, sub_self]
        by_contra hne
        have hcd0 : c - d ≠ 0 := sub_ne_zero.mpr hne
        have : (1 : KeelRing n) = 0 := by
          calc (1 : KeelRing n) = (c - d)⁻¹ • ((c - d) • (1 : KeelRing n)) := by
                rw [smul_smul, inv_mul_cancel₀ hcd0, one_smul]
            _ = 0 := by rw [hsub, smul_zero]
        exact h1 this
      · rintro ⟨x, hx⟩
        rcases (mem_H_zero_iff n x).mp hx with ⟨c, rfl⟩
        exact ⟨c, rfl⟩
    let e0 : ℚ ≃ₗ[ℚ] H n 0 := LinearEquiv.ofBijective e0fun he0_bij
    let e : ℚ ⊗[ℚ] H n l ≃ₗ[ℚ] H n 0 ⊗[ℚ] H n l :=
      TensorProduct.congr e0 (LinearEquiv.refl ℚ (H n l))
    have hcomp : mulH0 n l ∘ₗ e.toLinearMap = (TensorProduct.lid ℚ (H n l)).toLinearMap := by
      apply TensorProduct.ext'
      intro c y
      apply Subtype.ext
      change (c • (1 : KeelRing n)) * y.1 = c • y.1
      rw [smul_mul_assoc, one_mul]
    intro x y hxy
    obtain ⟨x', rfl⟩ := e.surjective x
    obtain ⟨y', rfl⟩ := e.surjective y
    have hxy' : (TensorProduct.lid ℚ (H n l)) x' = (TensorProduct.lid ℚ (H n l)) y' := by
      have hx' := LinearMap.congr_fun hcomp x'
      have hy' := LinearMap.congr_fun hcomp y'
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hx' hy'
      rw [← hx', ← hy', hxy]
    rw [(TensorProduct.lid ℚ (H n l)).injective hxy']

private lemma case_i_eq_j (n i k : ℕ) :
    ∃ f : H n i ⊗[ℚ] H n k →ₗ[ℚ] H n i ⊗[ℚ] H n k,
      Function.Injective f ∧
      ∀ σ : Equiv.Perm (Fin n),
        f ∘ₗ TensorProduct.map (actH σ i) (actH σ k) =
          TensorProduct.map (actH σ i) (actH σ k) ∘ₗ f :=
  ⟨LinearMap.id, Function.injective_id, fun _ => rfl⟩

private lemma case_i_eq_zero (n j k : ℕ) :
    ∃ f : H n 0 ⊗[ℚ] H n (j + k) →ₗ[ℚ] H n j ⊗[ℚ] H n k,
      Function.Injective f ∧
      ∀ σ : Equiv.Perm (Fin n),
        f ∘ₗ TensorProduct.map (actH σ 0) (actH σ (j + k)) =
          TensorProduct.map (actH σ j) (actH σ k) ∘ₗ f := by
  obtain ⟨s, hs_inj, hs_eq⟩ := exists_equivariant_rightInverse
    (G := Equiv.Perm (Fin n))
    (V := H n j ⊗[ℚ] H n k) (W := H n (j + k))
    (fun σ => TensorProduct.map (actH σ j) (actH σ k))
    (fun σ => actH σ (j + k))
    (fun σ τ => by rw [actH_mul, actH_mul, TensorProduct.map_comp])
    (actH_one (j + k))
    (fun σ τ => actH_mul σ τ (j + k))
    (mulH n j k)
    (mulH_surjective n j k)
    (mulH_equivariant n j k)
  refine ⟨s ∘ₗ mulH0 n (j + k), hs_inj.comp (mulH0_injective n (j + k)), fun σ => ?_⟩
  rw [LinearMap.comp_assoc, mulH0_equivariant, ← LinearMap.comp_assoc, hs_eq σ,
    LinearMap.comp_assoc]

/-! ### Section 2: Bitmask combinatorics and intersection numbers for `n = 6` -/

private def bitsToNat (b0 b1 b2 b3 b4 b5 : Bool) : ℕ :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
  (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)

private def maskOf (S : Finset (Fin 6)) : ℕ :=
  bitsToNat (decide ((0 : Fin 6) ∈ S)) (decide ((1 : Fin 6) ∈ S))
    (decide ((2 : Fin 6) ∈ S)) (decide ((3 : Fin 6) ∈ S))
    (decide ((4 : Fin 6) ∈ S)) (decide ((5 : Fin 6) ∈ S))

private def pop6 (m : ℕ) : ℕ :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) +
  ((m >>> 3) &&& 1) + ((m >>> 4) &&& 1) + ((m >>> 5) &&& 1)

private def isBndMask (m : ℕ) : Bool :=
  let c := pop6 m
  c == 2 || c == 3 || c == 4

private def canonMask (m : ℕ) : ℕ :=
  let c := pop6 m
  if c == 4 then 63 - m
  else if c == 3 && (m &&& 1 == 0) then 63 - m
  else m

private def crossMask (a b : ℕ) : Bool :=
  (a &&& b != 0) && (a &&& (63 - b) != 0) && (b &&& (63 - a) != 0) && ((a ||| b) != 63)

private def int3Mask (a b c : ℕ) : ℤ :=
  let x := canonMask a
  let y := canonMask b
  let z := canonMask c
  if crossMask x y || crossMask x z || crossMask y z then 0
  else if x == y && y == z then (if pop6 x == 2 then 1 else 2)
  else if x == y then (if pop6 x == 3 then -1 else if pop6 z == 2 then -1 else 0)
  else if x == z then (if pop6 x == 3 then -1 else if pop6 y == 2 then -1 else 0)
  else if y == z then (if pop6 y == 3 then -1 else if pop6 x == 2 then -1 else 0)
  else 1

private def pairωMask (a b : ℕ) : ℤ :=
  let x := canonMask a
  let y := canonMask b
  if crossMask x y then 0
  else if x == y then (if pop6 x == 2 then -10 else -8)
  else if pop6 x == 2 && pop6 y == 2 then 2
  else 4

private def setOfMask (m : ℕ) : Finset (Fin 6) :=
  Finset.univ.filter (fun i : Fin 6 => m.testBit i.val)

private lemma bitsToNat_lt :
    ∀ b0 b1 b2 b3 b4 b5 : Bool, bitsToNat b0 b1 b2 b3 b4 b5 < 64 := by
  decide

private lemma maskOf_lt (S : Finset (Fin 6)) : maskOf S < 64 :=
  bitsToNat_lt _ _ _ _ _ _

private lemma testBit_bitsToNat :
    ∀ (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6),
      (bitsToNat b0 b1 b2 b3 b4 b5).testBit i.val =
        match i with
        | ⟨0, _⟩ => b0
        | ⟨1, _⟩ => b1
        | ⟨2, _⟩ => b2
        | ⟨3, _⟩ => b3
        | ⟨4, _⟩ => b4
        | ⟨5, _⟩ => b5 := by
  decide

private lemma testBit_maskOf (S : Finset (Fin 6)) (i : Fin 6) :
    (maskOf S).testBit i.val = decide (i ∈ S) := by
  rw [maskOf, testBit_bitsToNat]
  fin_cases i <;> rfl

private lemma testBit_maskOf_ge (S : Finset (Fin 6)) {k : ℕ} (hk : 6 ≤ k) :
    (maskOf S).testBit k = false := by
  apply Nat.testBit_lt_two_pow
  calc maskOf S < 64 := maskOf_lt S
    _ = 2 ^ 6 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk

private lemma setOfMask_maskOf (S : Finset (Fin 6)) : setOfMask (maskOf S) = S := by
  ext i
  simp [setOfMask, testBit_maskOf]

private lemma maskOf_injective : Function.Injective maskOf := by
  intro S T h
  have := congrArg setOfMask h
  rwa [setOfMask_maskOf, setOfMask_maskOf] at this

private lemma maskOf_setOfMask : ∀ m : Fin 64, maskOf (setOfMask m.val) = m.val := by
  decide

private lemma bitsToNat_compl :
    ∀ b0 b1 b2 b3 b4 b5 : Bool,
      bitsToNat (!b0) (!b1) (!b2) (!b3) (!b4) (!b5) = 63 - bitsToNat b0 b1 b2 b3 b4 b5 := by
  decide

private lemma maskOf_compl (S : Finset (Fin 6)) : maskOf Sᶜ = 63 - maskOf S := by
  simp only [maskOf, Finset.mem_compl, decide_not]
  exact bitsToNat_compl _ _ _ _ _ _

private lemma maskOf_inter (S T : Finset (Fin 6)) : maskOf (S ∩ T) = maskOf S &&& maskOf T := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  by_cases hk : k < 6
  · let i : Fin 6 := ⟨k, hk⟩
    change (maskOf (S ∩ T)).testBit i.val = ((maskOf S).testBit i.val && (maskOf T).testBit i.val)
    simp [testBit_maskOf]
  · rw [testBit_maskOf_ge _ (by omega), testBit_maskOf_ge _ (by omega),
      testBit_maskOf_ge _ (by omega)]
    rfl

private lemma maskOf_union (S T : Finset (Fin 6)) : maskOf (S ∪ T) = maskOf S ||| maskOf T := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or]
  by_cases hk : k < 6
  · let i : Fin 6 := ⟨k, hk⟩
    change (maskOf (S ∪ T)).testBit i.val = ((maskOf S).testBit i.val || (maskOf T).testBit i.val)
    simp [testBit_maskOf]
  · rw [testBit_maskOf_ge _ (by omega), testBit_maskOf_ge _ (by omega),
      testBit_maskOf_ge _ (by omega)]
    rfl

private lemma maskOf_sdiff (S T : Finset (Fin 6)) :
    maskOf (S \ T) = maskOf S &&& (63 - maskOf T) := by
  rw [Finset.sdiff_eq_inter_compl, maskOf_inter, maskOf_compl]

private lemma pop6_bitsToNat :
    ∀ b0 b1 b2 b3 b4 b5 : Bool,
      pop6 (bitsToNat b0 b1 b2 b3 b4 b5) =
        (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
        (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) := by
  decide

private lemma card_eq_pop6 (S : Finset (Fin 6)) : S.card = pop6 (maskOf S) := by
  rw [maskOf, pop6_bitsToNat]
  have hcard : S.card = ∑ i : Fin 6, if i ∈ S then 1 else 0 := by
    simp
  rw [hcard, Fin.sum_univ_six]
  simp only [decide_eq_true_eq]

private lemma pop6_pos_iff : ∀ m : Fin 64, (0 < pop6 m.val) ↔ m.val ≠ 0 := by
  decide

private lemma nonempty_iff_maskOf_ne_zero (S : Finset (Fin 6)) : S.Nonempty ↔ maskOf S ≠ 0 := by
  rw [← Finset.card_pos, card_eq_pop6]
  exact pop6_pos_iff ⟨maskOf S, maskOf_lt S⟩

private lemma isBndMask_maskOf (S : Bnd 6) : isBndMask (maskOf S.1) = true := by
  have hc := card_eq_pop6 S.1
  have h1 := S.2.1
  have h2 := S.2.2
  simp only [isBndMask, Bool.or_eq_true, beq_iff_eq]
  omega

private lemma card_setOfMask (m : Fin 64) : (setOfMask m.val).card = pop6 m.val := by
  rw [card_eq_pop6, maskOf_setOfMask]

private def maskBnd : Bnd 6 ≃ {m : Fin 64 // isBndMask m.val = true} where
  toFun S := ⟨⟨maskOf S.1, maskOf_lt S.1⟩, isBndMask_maskOf S⟩
  invFun m := ⟨setOfMask m.1.val, by
    have hc := card_setOfMask m.1
    have hm := m.2
    simp only [isBndMask, Bool.or_eq_true, beq_iff_eq] at hm
    omega⟩
  left_inv S := Subtype.ext (setOfMask_maskOf S.1)
  right_inv m := Subtype.ext (Fin.ext (maskOf_setOfMask m.1))

private def crosses (A B : Bnd 6) : Prop :=
  (A.1 ∩ B.1).Nonempty ∧ (A.1 \ B.1).Nonempty ∧ (B.1 \ A.1).Nonempty ∧ (A.1 ∪ B.1)ᶜ.Nonempty

private def sameDiv (A B : Bnd 6) : Prop :=
  A.1 = B.1 ∨ A.1 = B.1ᶜ

private lemma crosses_comm (A B : Bnd 6) : crosses A B ↔ crosses B A := by
  simp only [crosses, Finset.inter_comm, Finset.union_comm]
  tauto

private lemma crosses_compl_left (A B C : Bnd 6) (h : C.1 = A.1ᶜ) :
    crosses C B ↔ crosses A B := by
  unfold crosses
  rw [h]
  have h1 : A.1ᶜ ∩ B.1 = B.1 \ A.1 := by ext x; simp [and_comm]
  have h2 : A.1ᶜ \ B.1 = (A.1 ∪ B.1)ᶜ := by ext x; simp
  have h3 : B.1 \ A.1ᶜ = A.1 ∩ B.1 := by ext x; simp [and_comm]
  have h4 : (A.1ᶜ ∪ B.1)ᶜ = A.1 \ B.1 := by ext x; simp
  rw [h1, h2, h3, h4]
  tauto

private lemma crosses_compl_right (A B C : Bnd 6) (h : C.1 = B.1ᶜ) :
    crosses A C ↔ crosses A B := by
  rw [crosses_comm, crosses_compl_left B A C h, crosses_comm]

private lemma sameDiv_comm (A B : Bnd 6) : sameDiv A B ↔ sameDiv B A := by
  unfold sameDiv
  constructor <;> rintro (h | h)
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h, compl_compl])
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h, compl_compl])

private lemma sameDiv_trans {A B C : Bnd 6} (h1 : sameDiv A B) (h2 : sameDiv B C) :
    sameDiv A C := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Or.inl (h1.trans h2)
  · exact Or.inr (h1.trans h2)
  · exact Or.inr (by rw [h1, h2])
  · exact Or.inl (by rw [h1, h2, compl_compl])

private lemma sameDiv_card3 {A B : Bnd 6} (h : sameDiv A B) : A.1.card = 3 ↔ B.1.card = 3 := by
  rcases h with h | h
  · rw [h]
  · rw [h, Finset.card_compl, Fintype.card_fin]
    omega

private lemma crosses_iff_crossMask (A B : Bnd 6) :
    crosses A B ↔ crossMask (maskOf A.1) (maskOf B.1) = true := by
  unfold crosses crossMask
  rw [nonempty_iff_maskOf_ne_zero, nonempty_iff_maskOf_ne_zero,
    nonempty_iff_maskOf_ne_zero, nonempty_iff_maskOf_ne_zero,
    maskOf_inter, maskOf_sdiff, maskOf_sdiff, maskOf_compl, maskOf_union]
  have hlt : maskOf A.1 ||| maskOf B.1 < 64 := by
    rw [← maskOf_union]; exact maskOf_lt _
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  omega

private lemma canonMask_invol :
    ∀ m : Fin 64, isBndMask m.val = true → canonMask (63 - m.val) = canonMask m.val := by
  decide

private lemma canonMask_eq_or :
    ∀ m : Fin 64, isBndMask m.val = true → canonMask m.val = m.val ∨ canonMask m.val = 63 - m.val := by
  decide

private lemma canonMask_idem :
    ∀ m : Fin 64, isBndMask m.val = true → canonMask (canonMask m.val) = canonMask m.val := by
  decide

private lemma crossMask_canon :
    ∀ a b : Fin 64, isBndMask a.val = true → isBndMask b.val = true →
      crossMask (canonMask a.val) (canonMask b.val) = crossMask a.val b.val := by
  decide

private lemma pop6_canon_eq3 :
    ∀ m : Fin 64, isBndMask m.val = true → (pop6 (canonMask m.val) == 3) = (pop6 m.val == 3) := by
  decide

private lemma pop6_canon_eq2 :
    ∀ m : Fin 64, isBndMask m.val = true → (pop6 (canonMask m.val) == 2) = (pop6 m.val != 3) := by
  decide

private lemma sameDiv_iff_canonMask (A B : Bnd 6) :
    sameDiv A B ↔ canonMask (maskOf A.1) = canonMask (maskOf B.1) := by
  unfold sameDiv
  have ha : maskOf A.1 < 64 := maskOf_lt A.1
  have hb : maskOf B.1 < 64 := maskOf_lt B.1
  have hba : isBndMask (maskOf A.1) = true := isBndMask_maskOf A
  have hbb : isBndMask (maskOf B.1) = true := isBndMask_maskOf B
  constructor
  · rintro (h | h)
    · rw [h]
    · rw [h, maskOf_compl]
      exact canonMask_invol ⟨maskOf B.1, hb⟩ hbb
  · intro h
    have hoa := canonMask_eq_or ⟨maskOf A.1, ha⟩ hba
    have hob := canonMask_eq_or ⟨maskOf B.1, hb⟩ hbb
    simp only at hoa hob
    have hnum : maskOf A.1 = maskOf B.1 ∨ maskOf A.1 = 63 - maskOf B.1 := by
      rcases hoa with hoa | hoa <;> rcases hob with hob | hob <;> omega
    rcases hnum with hnum | hnum
    · exact Or.inl (maskOf_injective hnum)
    · exact Or.inr (maskOf_injective (by rw [hnum, maskOf_compl]))

private def int3 (A B C : Bnd 6) : ℤ :=
  int3Mask (maskOf A.1) (maskOf B.1) (maskOf C.1)

private lemma int3_eq_int3Mask (A B C : Bnd 6) :
    int3 A B C = int3Mask (maskOf A.1) (maskOf B.1) (maskOf C.1) := rfl

private lemma crossMask_comm (a b : ℕ) : crossMask a b = crossMask b a := by
  unfold crossMask
  rw [Nat.and_comm a b, Nat.or_comm a b]
  cases (b &&& a != 0) <;> cases (a &&& (63 - b) != 0) <;>
    cases (b &&& (63 - a) != 0) <;> cases (b ||| a != 63) <;> rfl

private lemma int3Mask_symm12 (a b c : ℕ) : int3Mask a b c = int3Mask b a c := by
  unfold int3Mask
  dsimp only
  generalize canonMask a = x
  generalize canonMask b = y
  generalize canonMask c = z
  rw [crossMask_comm y x]
  cases hxy : crossMask x y <;> cases hxz : crossMask x z <;> cases hyz : crossMask y z
  · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : x = y <;> by_cases h2 : y = z <;> by_cases h3 : x = z
    · subst h1 h2; simp
    · exact absurd (h1.trans h2) h3
    · subst h1; exact absurd h3 h2
    · subst h1; simp [h2]
    · subst h2; exact absurd h3 h1
    · subst h2; simp [h1, Ne.symm h1]
    · subst h3; simp [h1, Ne.symm h1]
    · simp [h1, Ne.symm h1, h2, h3]
  all_goals simp

private lemma int3Mask_symm23 (a b c : ℕ) : int3Mask a b c = int3Mask a c b := by
  unfold int3Mask
  dsimp only
  generalize canonMask a = x
  generalize canonMask b = y
  generalize canonMask c = z
  rw [crossMask_comm z y]
  cases hxy : crossMask x y <;> cases hxz : crossMask x z <;> cases hyz : crossMask y z
  · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : x = y <;> by_cases h2 : y = z <;> by_cases h3 : x = z
    · subst h1 h2; simp
    · exact absurd (h1.trans h2) h3
    · subst h1; exact absurd h3 h2
    · subst h1; simp [h2, Ne.symm h2]
    · subst h2; exact absurd h3 h1
    · subst h2; simp [h1]
    · subst h3; simp [h1, h2]
    · simp [h1, h2, Ne.symm h2, h3]
  all_goals simp

private lemma int3_symm12 (A B C : Bnd 6) : int3 A B C = int3 B A C :=
  int3Mask_symm12 _ _ _

private lemma int3_symm23 (A B C : Bnd 6) : int3 A B C = int3 A C B :=
  int3Mask_symm23 _ _ _

private lemma int3_compl (A B S T : Bnd 6) (h : T.1 = S.1ᶜ) : int3 A B S = int3 A B T := by
  unfold int3 int3Mask
  rw [h, maskOf_compl, canonMask_invol ⟨maskOf S.1, maskOf_lt S.1⟩ (isBndMask_maskOf S)]

private lemma int3_crossing (A S T : Bnd 6) (h : crosses S T) : int3 A S T = 0 := by
  have hc : crossMask (canonMask (maskOf S.1)) (canonMask (maskOf T.1)) = true := by
    rw [crossMask_canon ⟨_, maskOf_lt S.1⟩ ⟨_, maskOf_lt T.1⟩
      (isBndMask_maskOf S) (isBndMask_maskOf T)]
    exact (crosses_iff_crossMask S T).mp h
  unfold int3 int3Mask
  simp [hc]

private lemma crosses_perm (σ : Equiv.Perm (Fin 6)) (A B : Bnd 6) :
    crosses (permBnd σ A) (permBnd σ B) ↔ crosses A B := by
  unfold crosses permBnd
  dsimp only
  have hinter : (A.1.map σ.toEmbedding ∩ B.1.map σ.toEmbedding) = (A.1 ∩ B.1).map σ.toEmbedding := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
      exact ⟨a, ⟨ha, σ.injective hba ▸ hb⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩
  have hsdiff1 : (A.1.map σ.toEmbedding \ B.1.map σ.toEmbedding) = (A.1 \ B.1).map σ.toEmbedding := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hnb⟩
      exact ⟨a, ⟨ha, fun hb => hnb ⟨a, hb, rfl⟩⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hnb⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, fun ⟨b, hb, hba⟩ => hnb (σ.injective hba ▸ hb)⟩
  have hsdiff2 : (B.1.map σ.toEmbedding \ A.1.map σ.toEmbedding) = (B.1 \ A.1).map σ.toEmbedding := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hnb⟩
      exact ⟨a, ⟨ha, fun hb => hnb ⟨a, hb, rfl⟩⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hnb⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, fun ⟨b, hb, hba⟩ => hnb (σ.injective hba ▸ hb)⟩
  have hcompl : (A.1.map σ.toEmbedding ∪ B.1.map σ.toEmbedding)ᶜ = (A.1 ∪ B.1)ᶜ.map σ.toEmbedding := by
    ext x; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro hx
      refine ⟨σ⁻¹ x, ?_, σ.apply_symm_apply x⟩
      rintro (ha | hb)
      · exact hx (Or.inl ⟨σ⁻¹ x, ha, σ.apply_symm_apply x⟩)
      · exact hx (Or.inr ⟨σ⁻¹ x, hb, σ.apply_symm_apply x⟩)
    · rintro ⟨a, ha, rfl⟩ (⟨b, hb, hba⟩ | ⟨b, hb, hba⟩)
      · exact ha (Or.inl (σ.injective hba ▸ hb))
      · exact ha (Or.inr (σ.injective hba ▸ hb))
  rw [hinter, hsdiff1, hsdiff2, hcompl]
  simp [Finset.map_nonempty]

private lemma sameDiv_perm (σ : Equiv.Perm (Fin 6)) (A B : Bnd 6) :
    sameDiv (permBnd σ A) (permBnd σ B) ↔ sameDiv A B := by
  unfold sameDiv permBnd
  dsimp only
  have h1 : A.1.map σ.toEmbedding = B.1.map σ.toEmbedding ↔ A.1 = B.1 := by
    constructor
    · intro h; ext x
      have := Finset.ext_iff.mp h (σ x)
      simpa using this
    · intro h; rw [h]
  have h2 : A.1.map σ.toEmbedding = (B.1.map σ.toEmbedding)ᶜ ↔ A.1 = B.1ᶜ := by
    have hc : (B.1.map σ.toEmbedding)ᶜ = B.1ᶜ.map σ.toEmbedding := by
      ext x; simp only [Finset.mem_compl, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · intro hx; exact ⟨σ⁻¹ x, fun hb => hx ⟨σ⁻¹ x, hb, σ.apply_symm_apply x⟩, σ.apply_symm_apply x⟩
      · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩; exact ha (σ.injective hba ▸ hb)
    rw [hc]
    constructor
    · intro h; ext x
      have := Finset.ext_iff.mp h (σ x)
      simpa using this
    · intro h; rw [h]
  rw [h1, h2]

private lemma int3_perm (σ : Equiv.Perm (Fin 6)) (A B C : Bnd 6) :
    int3 (permBnd σ A) (permBnd σ B) (permBnd σ C) = int3 A B C := by
  have hcr : ∀ X Y : Bnd 6,
      crossMask (canonMask (maskOf (permBnd σ X).1)) (canonMask (maskOf (permBnd σ Y).1)) =
      crossMask (canonMask (maskOf X.1)) (canonMask (maskOf Y.1)) := by
    intro X Y
    rw [crossMask_canon ⟨_, maskOf_lt _⟩ ⟨_, maskOf_lt _⟩ (isBndMask_maskOf _) (isBndMask_maskOf _),
      crossMask_canon ⟨_, maskOf_lt _⟩ ⟨_, maskOf_lt _⟩ (isBndMask_maskOf _) (isBndMask_maskOf _)]
    exact Bool.eq_iff_iff.mpr <|
      (crosses_iff_crossMask _ _).symm.trans <| (crosses_perm σ X Y).trans (crosses_iff_crossMask X Y)
  have hsd : ∀ X Y : Bnd 6,
      (canonMask (maskOf (permBnd σ X).1) == canonMask (maskOf (permBnd σ Y).1)) =
      (canonMask (maskOf X.1) == canonMask (maskOf Y.1)) := by
    intro X Y
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact (sameDiv_iff_canonMask _ _).symm.trans <|
      (sameDiv_perm σ X Y).trans (sameDiv_iff_canonMask X Y)
  have hp2 : ∀ X : Bnd 6,
      (pop6 (canonMask (maskOf (permBnd σ X).1)) == 2) = (pop6 (canonMask (maskOf X.1)) == 2) := by
    intro X
    rw [pop6_canon_eq2 ⟨_, maskOf_lt _⟩ (isBndMask_maskOf _),
      pop6_canon_eq2 ⟨_, maskOf_lt _⟩ (isBndMask_maskOf _),
      ← card_eq_pop6, ← card_eq_pop6]
    simp [permBnd]
  have hp3 : ∀ X : Bnd 6,
      (pop6 (canonMask (maskOf (permBnd σ X).1)) == 3) = (pop6 (canonMask (maskOf X.1)) == 3) := by
    intro X
    rw [pop6_canon_eq3 ⟨_, maskOf_lt _⟩ (isBndMask_maskOf _),
      pop6_canon_eq3 ⟨_, maskOf_lt _⟩ (isBndMask_maskOf _),
      ← card_eq_pop6, ← card_eq_pop6]
    simp [permBnd]
  unfold int3 int3Mask
  simp only [hcr, hsd, hp2, hp3]

private def canonMasks : List ℕ :=
  [3, 5, 6, 7, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 24, 25, 33, 34, 35, 36, 37, 40, 41, 48, 49]

private lemma canonMask_mem_canonMasks :
    ∀ m : Fin 64, isBndMask m.val = true → canonMask m.val ∈ canonMasks := by
  decide

private lemma int3Mask_keel0123_canon :
    ∀ a ∈ canonMasks, ∀ b ∈ canonMasks,
      int3Mask a b 3 + int3Mask a b 19 + int3Mask a b 35 + int3Mask a b 51 =
      int3Mask a b 5 + int3Mask a b 21 + int3Mask a b 37 + int3Mask a b 53 := by
  decide

private def mkBnd6 (S : Finset (Fin 6)) (h : 2 ≤ S.card ∧ S.card + 2 ≤ 6) : Bnd 6 := ⟨S, h⟩

private def s01 : Bnd 6 := mkBnd6 {0, 1} (by decide)
private def s02 : Bnd 6 := mkBnd6 {0, 2} (by decide)
private def s13 : Bnd 6 := mkBnd6 {1, 3} (by decide)
private def s23 : Bnd 6 := mkBnd6 {2, 3} (by decide)
private def s34 : Bnd 6 := mkBnd6 {3, 4} (by decide)
private def s45 : Bnd 6 := mkBnd6 {4, 5} (by decide)
private def s012 : Bnd 6 := mkBnd6 {0, 1, 2} (by decide)
private def s014 : Bnd 6 := mkBnd6 {0, 1, 4} (by decide)
private def s015 : Bnd 6 := mkBnd6 {0, 1, 5} (by decide)
private def s0145 : Bnd 6 := mkBnd6 {0, 1, 4, 5} (by decide)
private def s024 : Bnd 6 := mkBnd6 {0, 2, 4} (by decide)
private def s025 : Bnd 6 := mkBnd6 {0, 2, 5} (by decide)
private def s0245 : Bnd 6 := mkBnd6 {0, 2, 4, 5} (by decide)

private lemma filter_01_not_23 :
    (Finset.univ.filter fun S : Bnd 6 =>
      (0 : Fin 6) ∈ S.1 ∧ (1 : Fin 6) ∈ S.1 ∧ (2 : Fin 6) ∉ S.1 ∧ (3 : Fin 6) ∉ S.1) =
    {s01, s014, s015, s0145} := by
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    by_cases h4 : (4 : Fin 6) ∈ S.1 <;> by_cases h5 : (5 : Fin 6) ∈ S.1
    · right; right; right; apply Subtype.ext; ext x; fin_cases x <;> simp_all [s0145, mkBnd6]
    · right; left; apply Subtype.ext; ext x; fin_cases x <;> simp_all [s014, mkBnd6]
    · right; right; left; apply Subtype.ext; ext x; fin_cases x <;> simp_all [s015, mkBnd6]
    · left; apply Subtype.ext; ext x; fin_cases x <;> simp_all [s01, mkBnd6]
  · rintro (rfl | rfl | rfl | rfl) <;> decide

private lemma filter_02_not_13 :
    (Finset.univ.filter fun S : Bnd 6 =>
      (0 : Fin 6) ∈ S.1 ∧ (2 : Fin 6) ∈ S.1 ∧ (1 : Fin 6) ∉ S.1 ∧ (3 : Fin 6) ∉ S.1) =
    {s02, s024, s025, s0245} := by
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h0, h2, h1, h3⟩
    by_cases h4 : (4 : Fin 6) ∈ S.1 <;> by_cases h5 : (5 : Fin 6) ∈ S.1
    · right; right; right; apply Subtype.ext; ext x; fin_cases x <;> simp_all [s0245, mkBnd6]
    · right; left; apply Subtype.ext; ext x; fin_cases x <;> simp_all [s024, mkBnd6]
    · right; right; left; apply Subtype.ext; ext x; fin_cases x <;> simp_all [s025, mkBnd6]
    · left; apply Subtype.ext; ext x; fin_cases x <;> simp_all [s02, mkBnd6]
  · rintro (rfl | rfl | rfl | rfl) <;> decide

private lemma int3_keel0123 (A B : Bnd 6) :
    (∑ S : Bnd 6 with (0 : Fin 6) ∈ S.1 ∧ (1 : Fin 6) ∈ S.1 ∧ (2 : Fin 6) ∉ S.1 ∧ (3 : Fin 6) ∉ S.1,
      int3 A B S) =
    ∑ S : Bnd 6 with (0 : Fin 6) ∈ S.1 ∧ (2 : Fin 6) ∈ S.1 ∧ (1 : Fin 6) ∉ S.1 ∧ (3 : Fin 6) ∉ S.1,
      int3 A B S := by
  rw [filter_01_not_23, filter_02_not_13]
  have hd1 : s01 ∉ ({s014, s015, s0145} : Finset (Bnd 6)) := by decide
  have hd2 : s014 ∉ ({s015, s0145} : Finset (Bnd 6)) := by decide
  have hd3 : s015 ≠ s0145 := by decide
  have he1 : s02 ∉ ({s024, s025, s0245} : Finset (Bnd 6)) := by decide
  have he2 : s024 ∉ ({s025, s0245} : Finset (Bnd 6)) := by decide
  have he3 : s025 ≠ s0245 := by decide
  simp only [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_pair hd3,
    Finset.sum_insert he1, Finset.sum_insert he2, Finset.sum_pair he3, int3_eq_int3Mask]
  have hm01 : maskOf s01.1 = 3 := by decide
  have hm014 : maskOf s014.1 = 19 := by decide
  have hm015 : maskOf s015.1 = 35 := by decide
  have hm0145 : maskOf s0145.1 = 51 := by decide
  have hm02 : maskOf s02.1 = 5 := by decide
  have hm024 : maskOf s024.1 = 21 := by decide
  have hm025 : maskOf s025.1 = 37 := by decide
  have hm0245 : maskOf s0245.1 = 53 := by decide
  rw [hm01, hm014, hm015, hm0145, hm02, hm024, hm025, hm0245]
  have hca : canonMask (maskOf A.1) ∈ canonMasks :=
    canonMask_mem_canonMasks ⟨_, maskOf_lt A.1⟩ (isBndMask_maskOf A)
  have hcb : canonMask (maskOf B.1) ∈ canonMasks :=
    canonMask_mem_canonMasks ⟨_, maskOf_lt B.1⟩ (isBndMask_maskOf B)
  have hstep : ∀ c : ℕ, int3Mask (maskOf A.1) (maskOf B.1) c =
      int3Mask (canonMask (maskOf A.1)) (canonMask (maskOf B.1)) c := by
    intro c
    unfold int3Mask
    rw [canonMask_idem ⟨_, maskOf_lt A.1⟩ (isBndMask_maskOf A),
      canonMask_idem ⟨_, maskOf_lt B.1⟩ (isBndMask_maskOf B)]
  simp_rw [hstep]
  have hrel := int3Mask_keel0123_canon _ hca _ hcb
  omega

/-! ### Section 3: The intersection linear functional `int6 : KeelRing 6 →ₗ[ℚ] ℚ` -/

private lemma int3_eq_of_single_add_three {A B C A' B' C' : Bnd 6}
    (h : Finsupp.single A 1 + Finsupp.single B 1 + Finsupp.single C 1 =
         Finsupp.single A' 1 + Finsupp.single B' 1 + Finsupp.single C' 1) :
    int3 A B C = int3 A' B' C' := by
  have hA : A = A' ∨ A = B' ∨ A = C' := by
    have hval := Finsupp.ext_iff.mp h A
    simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte] at hval
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h1, h2, h3⟩
    simp [Ne.symm h1, Ne.symm h2, Ne.symm h3] at hval
  have hred : ∀ {X Y Z W : Bnd 6},
      Finsupp.single X 1 + Finsupp.single Y 1 = Finsupp.single Z 1 + Finsupp.single W 1 →
      ∀ U : Bnd 6, int3 U X Y = int3 U Z W := by
    intro X Y Z W hxy U
    have hX : X = Z ∨ X = W := by
      have hv := Finsupp.ext_iff.mp hxy X
      simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte] at hv
      by_contra hnot
      push Not at hnot
      simp [Ne.symm hnot.1, Ne.symm hnot.2] at hv
    rcases hX with rfl | rfl
    · have hYW : Finsupp.single Y 1 = Finsupp.single W 1 := add_left_cancel hxy
      have hY : Y = W := by
        have hv := Finsupp.ext_iff.mp hYW Y
        simp only [Finsupp.single_apply, ↓reduceIte] at hv
        by_contra hne; simp [Ne.symm hne] at hv
      rw [hY]
    · rw [add_comm (Finsupp.single Z 1) (Finsupp.single X 1)] at hxy
      have hYZ : Finsupp.single Y 1 = Finsupp.single Z 1 := add_left_cancel hxy
      have hY : Y = Z := by
        have hv := Finsupp.ext_iff.mp hYZ Y
        simp only [Finsupp.single_apply, ↓reduceIte] at hv
        by_contra hne; simp [Ne.symm hne] at hv
      rw [hY, int3_symm23]
  rcases hA with rfl | rfl | rfl
  · rw [add_assoc, add_assoc] at h
    exact hred (add_left_cancel h) A
  · rw [add_assoc, add_comm (Finsupp.single A' 1) (Finsupp.single A 1), add_assoc] at h
    rw [int3_symm12 A' A C']
    exact hred (add_left_cancel h) A
  · rw [add_assoc, add_comm (Finsupp.single A' 1 + Finsupp.single B' 1) (Finsupp.single A 1),
      ← add_assoc (Finsupp.single A 1), add_assoc (Finsupp.single A 1)] at h
    rw [int3_symm23 A' B' A, int3_symm12 A' A B']
    exact hred (add_left_cancel h) A

private def intMonom (d : Bnd 6 →₀ ℕ) : ℚ :=
  if h : ∃ A B C : Bnd 6, d = Finsupp.single A 1 + Finsupp.single B 1 + Finsupp.single C 1
  then (int3 h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose : ℚ)
  else 0

private lemma intMonom_three (A B C : Bnd 6) :
    intMonom (Finsupp.single A 1 + Finsupp.single B 1 + Finsupp.single C 1) = (int3 A B C : ℚ) := by
  have hex : ∃ A' B' C' : Bnd 6,
      Finsupp.single A 1 + Finsupp.single B 1 + Finsupp.single C 1 =
        Finsupp.single A' 1 + Finsupp.single B' 1 + Finsupp.single C' 1 :=
    ⟨A, B, C, rfl⟩
  unfold intMonom
  rw [dif_pos hex]
  exact congrArg (Int.cast (R := ℚ))
    (int3_eq_of_single_add_three hex.choose_spec.choose_spec.choose_spec).symm

private lemma intMonom_eq_zero_of_degree_ne_three (d : Bnd 6 →₀ ℕ) (hd : d.degree ≠ 3) :
    intMonom d = 0 := by
  unfold intMonom
  rw [dif_neg]
  rintro ⟨A, B, C, rfl⟩
  apply hd
  simp [Finsupp.degree_single]

private lemma intMonom_mapDomain (σ : Equiv.Perm (Fin 6)) (d : Bnd 6 →₀ ℕ) :
    intMonom (d.mapDomain (permBnd σ)) = intMonom d := by
  by_cases h : ∃ A B C : Bnd 6, d = Finsupp.single A 1 + Finsupp.single B 1 + Finsupp.single C 1
  · rcases h with ⟨A, B, C, rfl⟩
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add,
      Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
      intMonom_three, intMonom_three, int3_perm]
  · have h' : ¬ ∃ A B C : Bnd 6, d.mapDomain (permBnd σ) =
        Finsupp.single A 1 + Finsupp.single B 1 + Finsupp.single C 1 := by
      rintro ⟨A, B, C, heq⟩
      apply h
      refine ⟨permBnd σ⁻¹ A, permBnd σ⁻¹ B, permBnd σ⁻¹ C, ?_⟩
      have hback := congrArg (Finsupp.mapDomain (permBnd σ⁻¹)) heq
      rw [← Finsupp.mapDomain_comp, ← permBnd_mul, inv_mul_cancel, permBnd_one,
        Finsupp.mapDomain_id, Finsupp.mapDomain_add, Finsupp.mapDomain_add,
        Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single] at hback
      exact hback
    unfold intMonom
    rw [dif_neg h', dif_neg h]

private def intPoly : MvPolynomial (Bnd 6) ℚ →ₗ[ℚ] ℚ where
  toFun p := (AddMonoidAlgebra.coeff p).sum fun d c => c * intMonom d
  map_add' p q := by
    change (AddMonoidAlgebra.coeff p + AddMonoidAlgebra.coeff q).sum
      (fun d c => c * intMonom d) = _
    exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  map_smul' r p := by
    change (r • AddMonoidAlgebra.coeff p).sum (fun d c => c * intMonom d) =
      r * (AddMonoidAlgebra.coeff p).sum (fun d c => c * intMonom d)
    rw [Finsupp.sum_smul_index' (fun _ => zero_mul _)]
    simp only [smul_eq_mul, mul_assoc, ← Finsupp.mul_sum]

private lemma intPoly_monomial (d : Bnd 6 →₀ ℕ) (c : ℚ) :
    intPoly (monomial d c) = c * intMonom d := by
  change (Finsupp.single d c).sum (fun e r => r * intMonom e) = c * intMonom d
  rw [Finsupp.sum_single_index (zero_mul _)]

private lemma intPoly_X_mul_X_mul_X (A B C : Bnd 6) :
    intPoly (X A * X B * X C) = (int3 A B C : ℚ) := by
  have h1 : (X A * X B * X C : MvPolynomial (Bnd 6) ℚ) =
      monomial (Finsupp.single A 1 + Finsupp.single B 1 + Finsupp.single C 1) 1 := by
    simp [MvPolynomial.X, MvPolynomial.monomial_mul]
  rw [h1, intPoly_monomial, one_mul, intMonom_three]

private lemma intPoly_rename (σ : Equiv.Perm (Fin 6)) (p : MvPolynomial (Bnd 6) ℚ) :
    intPoly (rename (permBnd σ) p) = intPoly p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [MvPolynomial.rename_monomial, intPoly_monomial, intPoly_monomial, intMonom_mapDomain]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq]

private lemma exists_single_of_degree_one {d : Bnd 6 →₀ ℕ} (hd : d.degree = 1) :
    ∃ A : Bnd 6, d = Finsupp.single A 1 := by
  have hne : d ≠ 0 := by intro h; simp [h] at hd
  obtain ⟨A, hA⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hApos : 1 ≤ d A := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hA))
  refine ⟨A, ?_⟩
  ext B
  by_cases hBA : B = A
  · subst hBA
    have hle : d B ≤ d.degree := by
      rw [Finsupp.degree_apply]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hA
    simp only [Finsupp.single_eq_same]
    omega
  · rw [Finsupp.single_apply, if_neg (Ne.symm hBA)]
    by_contra hB0
    have hB : B ∈ d.support := Finsupp.mem_support_iff.mpr hB0
    have h2 : d A + d B ≤ d.degree := by
      rw [Finsupp.degree_apply]
      have hsub : {A, B} ⊆ d.support := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      calc d A + d B = ∑ x ∈ ({A, B} : Finset (Bnd 6)), d x := by
              rw [Finset.sum_pair (Ne.symm hBA)]
        _ ≤ ∑ x ∈ d.support, d x := Finset.sum_le_sum_of_subset hsub
    omega

private lemma exists_pair_of_degree_two {d : Bnd 6 →₀ ℕ} (hd : d.degree = 2) :
    ∃ A B : Bnd 6, d = Finsupp.single A 1 + Finsupp.single B 1 := by
  have hne : d ≠ 0 := by intro h; simp [h] at hd
  obtain ⟨A, hA⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hApos : 1 ≤ d A := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hA))
  let d' : Bnd 6 →₀ ℕ := d - Finsupp.single A 1
  have hadd : Finsupp.single A 1 + d' = d := by
    ext x
    by_cases hx : x = A
    · subst hx; simp [d']; omega
    · simp [d', Ne.symm hx]
  have hd' : d'.degree = 1 := by
    have hdeg := congrArg Finsupp.degree hadd
    rw [map_add, Finsupp.degree_single] at hdeg
    omega
  obtain ⟨B, hB⟩ := exists_single_of_degree_one hd'
  exact ⟨A, B, by rw [← hadd, hB]⟩

private lemma exists_perm_six (x0 x1 x2 x3 x4 x5 : Fin 6)
    (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h03 : x0 ≠ x3) (h04 : x0 ≠ x4) (h05 : x0 ≠ x5)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4) (h15 : x1 ≠ x5)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h25 : x2 ≠ x5)
    (h34 : x3 ≠ x4) (h35 : x3 ≠ x5) (h45 : x4 ≠ x5) :
    ∃ σ : Equiv.Perm (Fin 6),
      σ 0 = x0 ∧ σ 1 = x1 ∧ σ 2 = x2 ∧ σ 3 = x3 ∧ σ 4 = x4 ∧ σ 5 = x5 := by
  let f : Fin 6 → Fin 6 := ![x0, x1, x2, x3, x4, x5]
  have hf : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f]
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), ?_⟩
  simp [f]

private lemma exists_perm_four (i j k l : Fin 6)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ∃ σ : Equiv.Perm (Fin 6), σ 0 = i ∧ σ 1 = j ∧ σ 2 = k ∧ σ 3 = l := by
  let S : Finset (Fin 6) := {i, j, k, l}
  have hS : S.card = 4 := by
    simp [S, hij, hik, hil, hjk, hjl, hkl]
  have hSc : Sᶜ.card = 2 := by
    rw [Finset.card_compl, Fintype.card_fin, hS]
  obtain ⟨a, b, hab, hcomp⟩ := Finset.card_eq_two.mp hSc
  have ha : a ∉ S := by
    have : a ∈ Sᶜ := by rw [hcomp]; simp
    exact Finset.mem_compl.mp this
  have hb : b ∉ S := by
    have : b ∈ Sᶜ := by rw [hcomp]; simp
    exact Finset.mem_compl.mp this
  simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb
  obtain ⟨σ, h0, h1, h2, h3, _, _⟩ := exists_perm_six i j k l a b
    hij hik hil (Ne.symm ha.1) (Ne.symm hb.1)
    hjk hjl (Ne.symm ha.2.1) (Ne.symm hb.2.1)
    hkl (Ne.symm ha.2.2.1) (Ne.symm hb.2.2.1)
    (Ne.symm ha.2.2.2) (Ne.symm hb.2.2.2) hab
  exact ⟨σ, h0, h1, h2, h3⟩

private lemma intPoly_mul_keel0123 (p : MvPolynomial (Bnd 6) ℚ) :
    intPoly (p * ((∑ S : Bnd 6 with (0 : Fin 6) ∈ S.1 ∧ (1 : Fin 6) ∈ S.1 ∧
        (2 : Fin 6) ∉ S.1 ∧ (3 : Fin 6) ∉ S.1, X S) -
      (∑ S : Bnd 6 with (0 : Fin 6) ∈ S.1 ∧ (2 : Fin 6) ∈ S.1 ∧
        (1 : Fin 6) ∉ S.1 ∧ (3 : Fin 6) ∉ S.1, X S))) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [add_mul, map_add, hp, hq, add_zero]
  | monomial d c =>
    rw [mul_sub, map_sub, sub_eq_zero, Finset.mul_sum, Finset.mul_sum, map_sum, map_sum]
    by_cases hd : d.degree = 2
    · obtain ⟨A, B, rfl⟩ := exists_pair_of_degree_two hd
      have hterm : ∀ S : Bnd 6,
          intPoly (monomial (Finsupp.single A 1 + Finsupp.single B 1) c * X S) =
            c * (int3 A B S : ℚ) := by
        intro S
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, intPoly_monomial, intMonom_three]
      simp_rw [hterm, ← Finset.mul_sum, ← Int.cast_sum]
      rw [int3_keel0123 A B]
    · have hzero : ∀ S : Bnd 6, intPoly (monomial d c * X S) = 0 := by
        intro S
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, intPoly_monomial,
          intMonom_eq_zero_of_degree_ne_three]
        · ring
        · rw [map_add, Finsupp.degree_single]; omega
      simp [hzero]

private lemma intPoly_mul_rel_eq_zero (p : MvPolynomial (Bnd 6) ℚ)
    {r : MvPolynomial (Bnd 6) ℚ} (hr : r ∈ keelRels 6) :
    intPoly (p * r) = 0 := by
  rcases hr with (⟨S, T, hST, rfl⟩ | ⟨S, T, h1, h2, h3, h4, rfl⟩) |
    ⟨i, j, k, l, hij, hik, hil, hjk, hjl, hkl, rfl⟩
  · induction p using MvPolynomial.induction_on' with
    | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]
    | monomial d c =>
      rw [mul_sub, map_sub, sub_eq_zero]
      by_cases hd : d.degree = 2
      · obtain ⟨A, B, rfl⟩ := exists_pair_of_degree_two hd
        simp only [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, intPoly_monomial,
          intMonom_three, int3_compl A B S T hST]
      · simp only [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, intPoly_monomial]
        rw [intMonom_eq_zero_of_degree_ne_three, intMonom_eq_zero_of_degree_ne_three]
        · rw [map_add, Finsupp.degree_single]; omega
        · rw [map_add, Finsupp.degree_single]; omega
  · induction p using MvPolynomial.induction_on' with
    | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]
    | monomial d c =>
      by_cases hd : d.degree = 1
      · obtain ⟨A, rfl⟩ := exists_single_of_degree_one hd
        have hmul : monomial (Finsupp.single A 1) c * (X S * X T) =
            monomial (Finsupp.single A 1 + Finsupp.single S 1 + Finsupp.single T 1) c := by
          simp [MvPolynomial.X, MvPolynomial.monomial_mul, add_assoc]
        rw [hmul, intPoly_monomial, intMonom_three, int3_crossing A S T ⟨h1, h2, h3, h4⟩]
        simp
      · have hmul : monomial d c * (X S * X T) =
            monomial (d + Finsupp.single S 1 + Finsupp.single T 1) c := by
          simp [MvPolynomial.X, MvPolynomial.monomial_mul, add_assoc]
        rw [hmul, intPoly_monomial, intMonom_eq_zero_of_degree_ne_three]
        · ring
        · rw [map_add, map_add, Finsupp.degree_single, Finsupp.degree_single]; omega
  · obtain ⟨σ, h0, h1, h2, h3⟩ := exists_perm_four i j k l hij hik hil hjk hjl hkl
    have hsum_rename : ∀ (a b c d : Fin 6),
        rename (permBnd σ)
          (∑ S : Bnd 6 with a ∈ S.1 ∧ b ∈ S.1 ∧ c ∉ S.1 ∧ d ∉ S.1,
            (X S : MvPolynomial (Bnd 6) ℚ)) =
        ∑ S : Bnd 6 with σ a ∈ S.1 ∧ σ b ∈ S.1 ∧ σ c ∉ S.1 ∧ σ d ∉ S.1,
          (X S : MvPolynomial (Bnd 6) ℚ) := by
      intro a b c d
      rw [map_sum]
      refine Finset.sum_bij (fun S _ => permBnd σ S) ?_ ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, permBnd, Finset.mem_map,
          Equiv.coe_toEmbedding] at hS ⊢
        refine ⟨⟨a, hS.1, rfl⟩, ⟨b, hS.2.1, rfl⟩, ?_, ?_⟩
        · rintro ⟨x, hx, hxe⟩; exact hS.2.2.1 (σ.injective hxe ▸ hx)
        · rintro ⟨x, hx, hxe⟩; exact hS.2.2.2 (σ.injective hxe ▸ hx)
      · intro S₁ _ S₂ _ h; exact (permBndEquiv σ).injective h
      · intro T hT
        refine ⟨permBnd σ⁻¹ T, ?_, (permBndEquiv σ).apply_symm_apply T⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, permBnd, Finset.mem_map,
          Equiv.coe_toEmbedding] at hT ⊢
        refine ⟨⟨σ a, hT.1, σ.symm_apply_apply a⟩, ⟨σ b, hT.2.1, σ.symm_apply_apply b⟩, ?_, ?_⟩
        · rintro ⟨x, hx, hxe⟩
          have : x = σ c := by rw [← hxe]; simp
          exact hT.2.2.1 (this ▸ hx)
        · rintro ⟨x, hx, hxe⟩
          have : x = σ d := by rw [← hxe]; simp
          exact hT.2.2.2 (this ▸ hx)
      · intro S _; exact rename_X (permBnd σ) S
    have hrel_eq :
        ((∑ S : Bnd 6 with i ∈ S.1 ∧ j ∈ S.1 ∧ k ∉ S.1 ∧ l ∉ S.1,
            (X S : MvPolynomial (Bnd 6) ℚ)) -
         (∑ S : Bnd 6 with i ∈ S.1 ∧ k ∈ S.1 ∧ j ∉ S.1 ∧ l ∉ S.1,
            (X S : MvPolynomial (Bnd 6) ℚ))) =
        rename (permBnd σ)
          ((∑ S : Bnd 6 with (0 : Fin 6) ∈ S.1 ∧ (1 : Fin 6) ∈ S.1 ∧
              (2 : Fin 6) ∉ S.1 ∧ (3 : Fin 6) ∉ S.1, (X S : MvPolynomial (Bnd 6) ℚ)) -
           (∑ S : Bnd 6 with (0 : Fin 6) ∈ S.1 ∧ (2 : Fin 6) ∈ S.1 ∧
              (1 : Fin 6) ∉ S.1 ∧ (3 : Fin 6) ∉ S.1, (X S : MvPolynomial (Bnd 6) ℚ))) := by
      rw [map_sub, hsum_rename, hsum_rename, h0, h1, h2, h3]
    rw [hrel_eq]
    have hp_rew : p = rename (permBnd σ) (rename (permBnd σ⁻¹) p) := by
      rw [rename_rename, ← permBnd_mul, mul_inv_cancel, permBnd_one, rename_id]
      rfl
    conv_lhs => rw [hp_rew]
    rw [← map_mul, intPoly_rename]
    exact intPoly_mul_keel0123 _

private lemma intPoly_eq_zero_of_mem_keelIdeal {p : MvPolynomial (Bnd 6) ℚ}
    (hp : p ∈ keelIdeal 6) : intPoly p = 0 := by
  have hall : ∀ q : MvPolynomial (Bnd 6) ℚ, intPoly (q * p) = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨_, ⟨σ, rfl⟩, r, hr, rfl⟩ q
      have hq : q = rename (permBnd σ) (rename (permBnd σ⁻¹) q) := by
        rw [rename_rename, ← permBnd_mul, mul_inv_cancel, permBnd_one, rename_id]
        rfl
      conv_lhs => rw [hq]
      rw [← map_mul, intPoly_rename]
      exact intPoly_mul_rel_eq_zero _ hr
    · intro q; simp
    · intro x y _ _ hx hy q; rw [mul_add, map_add, hx q, hy q, add_zero]
    · intro a x _ hx q
      change intPoly (q * (a * x)) = 0
      rw [← mul_assoc]
      exact hx (q * a)
  simpa using hall 1

private def int6 : KeelRing 6 →ₗ[ℚ] ℚ where
  toFun x := Quotient.liftOn' x intPoly (by
    intro a b hab
    have hsub : a - b ∈ keelIdeal 6 := (Submodule.quotientRel_def (keelIdeal 6)).mp hab
    have h0 := intPoly_eq_zero_of_mem_keelIdeal hsub
    rw [map_sub] at h0
    linarith)
  map_add' x y := by
    refine Quotient.inductionOn₂' x y fun a b => ?_
    exact map_add intPoly a b
  map_smul' c x := by
    refine Quotient.inductionOn' x fun a => ?_
    have hsm : c • Ideal.Quotient.mk (keelIdeal 6) a =
        Ideal.Quotient.mk (keelIdeal 6) (c • a) :=
      (map_smul (Ideal.Quotient.mkₐ ℚ (keelIdeal 6)) c a).symm
    change Quotient.liftOn' (c • Ideal.Quotient.mk (keelIdeal 6) a) intPoly _ = c • intPoly a
    rw [hsm]
    exact map_smul intPoly c a

private lemma int6_mk (p : MvPolynomial (Bnd 6) ℚ) :
    int6 (Ideal.Quotient.mk (keelIdeal 6) p) = intPoly p := rfl

/-! ### Section 4: `KeelRing 6` relations, `H 6 1` spanning basis, and injectivity of `× ω` -/

private def D (S : Bnd 6) : KeelRing 6 := Ideal.Quotient.mk (keelIdeal 6) (X S)

private def ω : KeelRing 6 := ∑ S : Bnd 6, D S

private lemma D_mem_H1 (S : Bnd 6) : D S ∈ H 6 1 :=
  ⟨X S, isHomogeneous_X ℚ S, rfl⟩

private lemma ω_mem_H1 : ω ∈ H 6 1 :=
  Submodule.sum_mem _ fun S _ => D_mem_H1 S

private lemma act_D (σ : Equiv.Perm (Fin 6)) (S : Bnd 6) :
    act σ (D S) = D (permBnd σ S) := by
  change Ideal.Quotient.mk (keelIdeal 6) (rename (permBnd σ) (X S)) =
    Ideal.Quotient.mk (keelIdeal 6) (X (permBnd σ S))
  rw [rename_X]

private lemma act_ω (σ : Equiv.Perm (Fin 6)) : act σ ω = ω := by
  unfold ω
  rw [map_sum]
  simp_rw [act_D]
  exact Equiv.sum_comp (permBndEquiv σ) D

private def mulω (k : ℕ) : H 6 k →ₗ[ℚ] H 6 (k + 1) where
  toFun x := ⟨x.1 * ω, mul_mem_H x.2 ω_mem_H1⟩
  map_add' x y := by apply Subtype.ext; simp [add_mul]
  map_smul' c x := by apply Subtype.ext; simp [smul_mul_assoc]

private lemma mulω_equivariant (σ : Equiv.Perm (Fin 6)) (k : ℕ) :
    mulω k ∘ₗ actH σ k = actH σ (k + 1) ∘ₗ mulω k := by
  ext ⟨x, hx⟩
  change act σ x * ω = act σ (x * ω)
  rw [map_mul, act_ω]

private lemma mem_keelIdeal_of_mem_keelRels {p : MvPolynomial (Bnd 6) ℚ} (hp : p ∈ keelRels 6) :
    p ∈ keelIdeal 6 := by
  apply Ideal.subset_span
  refine Set.mem_iUnion.mpr ⟨1, p, hp, ?_⟩
  rw [permBnd_one, rename_id]
  rfl

private lemma D_compl {S T : Bnd 6} (h : T.1 = S.1ᶜ) : D S = D T := by
  have hmem : X S - X T ∈ keelIdeal 6 :=
    mem_keelIdeal_of_mem_keelRels (Or.inl (Or.inl ⟨S, T, h, rfl⟩))
  have h0 : D S - D T = 0 := by
    change Ideal.Quotient.mk (keelIdeal 6) (X S - X T) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  exact sub_eq_zero.mp h0

private def complBnd (S : Bnd 6) : Bnd 6 :=
  ⟨S.1ᶜ, by
    rw [Finset.card_compl, Fintype.card_fin]
    have := S.2
    omega⟩

private lemma D_complBnd (S : Bnd 6) : D S = D (complBnd S) :=
  D_compl rfl

private lemma D_eq_of_sameDiv {S T : Bnd 6} (h : sameDiv S T) : D S = D T := by
  rcases h with h | h
  · rw [Subtype.ext h]
  · exact (D_compl h).symm

private lemma D_mul_crossing {S T : Bnd 6} (h : crosses S T) : D S * D T = 0 := by
  have hmem : X S * X T ∈ keelIdeal 6 :=
    mem_keelIdeal_of_mem_keelRels (Or.inl (Or.inr ⟨S, T, h.1, h.2.1, h.2.2.1, h.2.2.2, rfl⟩))
  change Ideal.Quotient.mk (keelIdeal 6) (X S * X T) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem

private lemma D_lin_rel (i j k l : Fin 6)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    (∑ S : Bnd 6 with i ∈ S.1 ∧ j ∈ S.1 ∧ k ∉ S.1 ∧ l ∉ S.1, D S) =
    ∑ S : Bnd 6 with i ∈ S.1 ∧ k ∈ S.1 ∧ j ∉ S.1 ∧ l ∉ S.1, D S := by
  have hmem :
      (∑ S : Bnd 6 with i ∈ S.1 ∧ j ∈ S.1 ∧ k ∉ S.1 ∧ l ∉ S.1, X S) -
      (∑ S : Bnd 6 with i ∈ S.1 ∧ k ∈ S.1 ∧ j ∉ S.1 ∧ l ∉ S.1, X S) ∈ keelIdeal 6 :=
    mem_keelIdeal_of_mem_keelRels (Or.inr ⟨i, j, k, l, hij, hik, hil, hjk, hjl, hkl, rfl⟩)
  have h0 :
      (∑ S : Bnd 6 with i ∈ S.1 ∧ j ∈ S.1 ∧ k ∉ S.1 ∧ l ∉ S.1, D S) -
      (∑ S : Bnd 6 with i ∈ S.1 ∧ k ∈ S.1 ∧ j ∉ S.1 ∧ l ∉ S.1, D S) = 0 := by
    have hq := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    simpa only [map_sub, map_sum, D] using hq
  exact sub_eq_zero.mp h0

private lemma rel0123 :
    D s01 + D s014 + D s015 + D s23 = D s02 + D s024 + D s025 + D s13 := by
  have hrel := D_lin_rel 0 1 2 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rw [filter_01_not_23, filter_02_not_13] at hrel
  have hd1 : s01 ∉ ({s014, s015, s0145} : Finset (Bnd 6)) := by decide
  have hd2 : s014 ∉ ({s015, s0145} : Finset (Bnd 6)) := by decide
  have hd3 : s015 ≠ s0145 := by decide
  have he1 : s02 ∉ ({s024, s025, s0245} : Finset (Bnd 6)) := by decide
  have he2 : s024 ∉ ({s025, s0245} : Finset (Bnd 6)) := by decide
  have he3 : s025 ≠ s0245 := by decide
  simp only [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_pair hd3,
    Finset.sum_insert he1, Finset.sum_insert he2, Finset.sum_pair he3] at hrel
  have hc1 : D s0145 = D s23 := D_compl (by decide)
  have hc2 : D s0245 = D s13 := D_compl (by decide)
  rw [hc1, hc2] at hrel
  simpa [add_assoc] using hrel

private lemma int6_D_mul_D_mul_D (A B C : Bnd 6) :
    int6 (D A * D B * D C) = (int3 A B C : ℚ) := by
  change int6 (Ideal.Quotient.mk (keelIdeal 6) (X A * X B * X C)) = (int3 A B C : ℚ)
  rw [int6_mk, intPoly_X_mul_X_mul_X]

private lemma int6_ω_mul_D_mul_D (A B : Bnd 6) :
    int6 (ω * D A * D B) = (∑ S : Bnd 6, (int3 S A B : ℚ)) := by
  unfold ω
  rw [Finset.sum_mul, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  exact int6_D_mul_D_mul_D S A B

private def basisBnd (q : Fin 16) : Bnd 6 :=
  match q.val with
  | 0 => mkBnd6 {0, 5} (by decide)
  | 1 => mkBnd6 {1, 5} (by decide)
  | 2 => mkBnd6 {2, 5} (by decide)
  | 3 => mkBnd6 {3, 5} (by decide)
  | 4 => mkBnd6 {4, 5} (by decide)
  | 5 => mkBnd6 {0, 1, 5} (by decide)
  | 6 => mkBnd6 {0, 2, 5} (by decide)
  | 7 => mkBnd6 {0, 3, 5} (by decide)
  | 8 => mkBnd6 {0, 4, 5} (by decide)
  | 9 => mkBnd6 {1, 2, 5} (by decide)
  | 10 => mkBnd6 {1, 3, 5} (by decide)
  | 11 => mkBnd6 {1, 4, 5} (by decide)
  | 12 => mkBnd6 {2, 3, 5} (by decide)
  | 13 => mkBnd6 {2, 4, 5} (by decide)
  | 14 => mkBnd6 {3, 4, 5} (by decide)
  | _ => mkBnd6 {0, 1} (by decide)

private def basisMask (q : Fin 16) : ℕ :=
  match q.val with
  | 0 => 33 | 1 => 34 | 2 => 36 | 3 => 40 | 4 => 48
  | 5 => 35 | 6 => 37 | 7 => 41 | 8 => 49
  | 9 => 38 | 10 => 42 | 11 => 50
  | 12 => 44 | 13 => 52 | 14 => 56 | _ => 3

private lemma maskOf_basisBnd : ∀ q : Fin 16, maskOf (basisBnd q).1 = basisMask q := by
  decide

private def basisSpan : Submodule ℚ (KeelRing 6) :=
  Submodule.span ℚ (Set.range fun q : Fin 16 => D (basisBnd q))

private lemma D_basis_mem (q : Fin 16) : D (basisBnd q) ∈ basisSpan :=
  Submodule.subset_span ⟨q, rfl⟩

private lemma triple_or_five_in_basisMask :
    ∀ m : Fin 64, isBndMask m.val = true →
      (pop6 m.val = 3 ∨ (pop6 m.val = 2 ∧ m.val.testBit 5 = true) ∨
        (pop6 m.val = 4 ∧ m.val.testBit 5 = false)) →
      ∃ q : Fin 16, canonMask m.val = canonMask (basisMask q) := by
  decide

private lemma D_mem_basisSpan_of_triple_or_five (S : Bnd 6)
    (h : S.1.card = 3 ∨ (S.1.card = 2 ∧ (5 : Fin 6) ∈ S.1) ∨
      (S.1.card = 4 ∧ (5 : Fin 6) ∉ S.1)) :
    D S ∈ basisSpan := by
  have hm : pop6 (maskOf S.1) = 3 ∨
      (pop6 (maskOf S.1) = 2 ∧ (maskOf S.1).testBit 5 = true) ∨
      (pop6 (maskOf S.1) = 4 ∧ (maskOf S.1).testBit 5 = false) := by
    rw [← card_eq_pop6]
    have h5 : (maskOf S.1).testBit (5 : Fin 6).val = decide ((5 : Fin 6) ∈ S.1) :=
      testBit_maskOf S.1 5
    change _ ∨ (_ ∧ (maskOf S.1).testBit (5 : Fin 6).val = true) ∨
      (_ ∧ (maskOf S.1).testBit (5 : Fin 6).val = false)
    rw [h5]
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h1, decide_eq_true h2⟩)
    · exact Or.inr (Or.inr ⟨h1, decide_eq_false h2⟩)
  obtain ⟨q, hq⟩ := triple_or_five_in_basisMask ⟨maskOf S.1, maskOf_lt S.1⟩ (isBndMask_maskOf S) hm
  rw [← maskOf_basisBnd q] at hq
  have hsd : sameDiv S (basisBnd q) := (sameDiv_iff_canonMask S (basisBnd q)).mpr hq
  rw [D_eq_of_sameDiv hsd]
  exact D_basis_mem q

private lemma pair_hop_mem_basisSpan (a b c : Fin 6)
    (ha5 : a ≠ 5) (hb5 : b ≠ 5) (hc5 : c ≠ 5)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hab_mem : D (mkBnd6 {a, b} (by simp [hab])) ∈ basisSpan) :
    D (mkBnd6 {a, c} (by simp [hac])) ∈ basisSpan := by
  have hrel := D_lin_rel a b c 5 hab hac ha5 hbc hb5 hc5
  let sab : Bnd 6 := mkBnd6 {a, b} (by simp [hab])
  let sac : Bnd 6 := mkBnd6 {a, c} (by simp [hac])
  have hab_in : sab ∈ Finset.univ.filter
      (fun S : Bnd 6 => a ∈ S.1 ∧ b ∈ S.1 ∧ c ∉ S.1 ∧ (5 : Fin 6) ∉ S.1) := by
    simp [sab, mkBnd6, Ne.symm hac, Ne.symm hbc, Ne.symm ha5, Ne.symm hb5]
  have hac_in : sac ∈ Finset.univ.filter
      (fun S : Bnd 6 => a ∈ S.1 ∧ c ∈ S.1 ∧ b ∉ S.1 ∧ (5 : Fin 6) ∉ S.1) := by
    simp [sac, mkBnd6, Ne.symm hab, hbc, Ne.symm ha5, Ne.symm hc5]
  have hlhs_mem : (∑ S : Bnd 6 with a ∈ S.1 ∧ b ∈ S.1 ∧ c ∉ S.1 ∧ (5 : Fin 6) ∉ S.1, D S) ∈
      basisSpan := by
    refine Submodule.sum_mem _ fun S hS => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    by_cases hS2 : S.1.card = 2
    · have hSeq : S = sab := by
        apply Subtype.ext
        have hsub : ({a, b} : Finset (Fin 6)) ⊆ S.1 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl; exact hS.1; exact hS.2.1
        exact (Finset.eq_of_subset_of_card_le hsub (by simp [hab, hS2])).symm
      rw [hSeq]
      exact hab_mem
    · rcases (by have := S.2; omega : S.1.card = 3 ∨ S.1.card = 4) with h3 | h4
      · exact D_mem_basisSpan_of_triple_or_five S (Or.inl h3)
      · exact D_mem_basisSpan_of_triple_or_five S (Or.inr (Or.inr ⟨h4, hS.2.2.2⟩))
  rw [hrel, ← Finset.add_sum_erase _ _ hac_in] at hlhs_mem
  have hrest_mem :
      (∑ S ∈ (Finset.univ.filter fun S : Bnd 6 =>
          a ∈ S.1 ∧ c ∈ S.1 ∧ b ∉ S.1 ∧ (5 : Fin 6) ∉ S.1).erase sac, D S) ∈ basisSpan := by
    refine Submodule.sum_mem _ fun S hS => ?_
    rw [Finset.mem_erase, Finset.mem_filter] at hS
    rcases hS with ⟨hne, _, haS, hcS, hbS, h5S⟩
    have hSne2 : S.1.card ≠ 2 := by
      intro hS2
      apply hne
      apply Subtype.ext
      have hsub : ({a, c} : Finset (Fin 6)) ⊆ S.1 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl; exact haS; exact hcS
      exact (Finset.eq_of_subset_of_card_le hsub (by simp [hac, hS2])).symm
    rcases (by have := S.2; omega : S.1.card = 3 ∨ S.1.card = 4) with h3 | h4
    · exact D_mem_basisSpan_of_triple_or_five S (Or.inl h3)
    · exact D_mem_basisSpan_of_triple_or_five S (Or.inr (Or.inr ⟨h4, h5S⟩))
  have := Submodule.sub_mem _ hlhs_mem hrest_mem
  simpa using this

private lemma D_mem_basisSpan (S : Bnd 6) : D S ∈ basisSpan := by
  have hpair0 : ∀ (j : Fin 6) (hj0 : j ≠ 0), j ≠ 5 →
      D (mkBnd6 {0, j} (by simp [Ne.symm hj0])) ∈ basisSpan := by
    intro j hj0 hj5
    by_cases hj1 : j = 1
    · subst hj1
      exact D_basis_mem ⟨15, by decide⟩
    · exact pair_hop_mem_basisSpan 0 1 j (by decide) (by decide) hj5
        (by decide) (Ne.symm hj0) (Ne.symm hj1) (D_basis_mem ⟨15, by decide⟩)
  have hpair : ∀ (i j : Fin 6) (hij : i ≠ j), i ≠ 5 → j ≠ 5 →
      D (mkBnd6 {i, j} (by simp [hij])) ∈ basisSpan := by
    intro i j hij hi5 hj5
    by_cases hi0 : i = 0
    · subst hi0; exact hpair0 j (Ne.symm hij) hj5
    · by_cases hj0 : j = 0
      · subst hj0
        have heq : mkBnd6 {i, 0} (by simp [hij]) = mkBnd6 {0, i} (by simp [Ne.symm hi0]) := by
          apply Subtype.ext; exact Finset.pair_comm i 0
        rw [heq]
        exact hpair0 i hi0 hi5
      · have h0i : D (mkBnd6 {i, 0} (by simp [hi0])) ∈ basisSpan := by
          have heq : mkBnd6 {i, 0} (by simp [hi0]) = mkBnd6 {0, i} (by simp [Ne.symm hi0]) := by
            apply Subtype.ext; exact Finset.pair_comm i 0
          rw [heq]
          exact hpair0 i hi0 hi5
        exact pair_hop_mem_basisSpan i 0 j hi5 (by decide) hj5 hi0 hij (Ne.symm hj0) h0i
  by_cases hcard3 : S.1.card = 3
  · exact D_mem_basisSpan_of_triple_or_five S (Or.inl hcard3)
  · by_cases hcard2 : S.1.card = 2
    · by_cases h5 : (5 : Fin 6) ∈ S.1
      · exact D_mem_basisSpan_of_triple_or_five S (Or.inr (Or.inl ⟨hcard2, h5⟩))
      · obtain ⟨i, j, hij, hSij⟩ := Finset.card_eq_two.mp hcard2
        have hi5 : i ≠ 5 := fun h => h5 (by rw [hSij, ← h]; simp)
        have hj5 : j ≠ 5 := fun h => h5 (by rw [hSij, ← h]; simp)
        have hSeq : S = mkBnd6 {i, j} (by simp [hij]) := Subtype.ext hSij
        rw [hSeq]
        exact hpair i j hij hi5 hj5
    · have hcard4 : S.1.card = 4 := by have := S.2; omega
      rw [D_complBnd S]
      have hc2 : (complBnd S).1.card = 2 := by
        simp [complBnd, Finset.card_compl, Fintype.card_fin, hcard4]
      by_cases h5 : (5 : Fin 6) ∈ (complBnd S).1
      · exact D_mem_basisSpan_of_triple_or_five (complBnd S) (Or.inr (Or.inl ⟨hc2, h5⟩))
      · obtain ⟨i, j, hij, hSij⟩ := Finset.card_eq_two.mp hc2
        have hi5 : i ≠ 5 := fun h => h5 (by rw [hSij, ← h]; simp)
        have hj5 : j ≠ 5 := fun h => h5 (by rw [hSij, ← h]; simp)
        have hSeq : complBnd S = mkBnd6 {i, j} (by simp [hij]) := Subtype.ext hSij
        rw [hSeq]
        exact hpair i j hij hi5 hj5

private lemma H6_1_le_basisSpan : H 6 1 ≤ basisSpan := by
  rintro x ⟨p, hp, rfl⟩
  rw [homogeneousSubmodule_one_eq_span_X] at hp
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨S, rfl⟩
    exact D_mem_basisSpan S
  · simp
  · intro a b _ _ ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  · intro c a _ ha
    rw [map_smul]
    exact Submodule.smul_mem _ c ha

private lemma exists_basis_repr {x : KeelRing 6} (hx : x ∈ H 6 1) :
    ∃ c : Fin 16 → ℚ, x = ∑ q : Fin 16, c q • D (basisBnd q) := by
  have hx' : x ∈ basisSpan := H6_1_le_basisSpan hx
  rw [basisSpan, Submodule.mem_span_range_iff_exists_fun] at hx'
  rcases hx' with ⟨c, hc⟩
  exact ⟨c, hc.symm⟩

private def bndList : List (Fin 64) :=
  (List.finRange 64).filter (fun m => isBndMask m.val)

private lemma bndList_nodup : bndList.Nodup :=
  (List.nodup_finRange 64).filter _

private lemma bndList_toFinset :
    bndList.toFinset = Finset.univ.filter (fun m : Fin 64 => isBndMask m.val = true) := by
  ext m
  simp [bndList]

private lemma sum_bnd_int3 (A B : Bnd 6) :
    (∑ S : Bnd 6, int3 S A B) =
    (bndList.map fun m => int3Mask m.val (maskOf A.1) (maskOf B.1)).sum := by
  have h1 : (∑ S : Bnd 6, int3 S A B) =
      ∑ m : {m : Fin 64 // isBndMask m.val = true},
        int3Mask m.1.val (maskOf A.1) (maskOf B.1) := by
    refine Fintype.sum_equiv maskBnd _ _ fun S => ?_
    rw [int3_eq_int3Mask]
    rfl
  have h2 : (∑ m : {m : Fin 64 // isBndMask m.val = true},
      int3Mask m.1.val (maskOf A.1) (maskOf B.1)) =
      ∑ m ∈ Finset.univ.filter (fun m : Fin 64 => isBndMask m.val = true),
        int3Mask m.val (maskOf A.1) (maskOf B.1) := by
    refine (Finset.sum_subtype (Finset.univ.filter fun m : Fin 64 => isBndMask m.val = true)
      (fun _ => by simp) (fun m => int3Mask m.val (maskOf A.1) (maskOf B.1))).symm
  rw [h1, h2, ← bndList_toFinset, List.sum_toFinset _ bndList_nodup]

private lemma sum_bndList_basis :
    ∀ q r : Fin 16,
      (bndList.map fun m => int3Mask m.val (basisMask q) (basisMask r)).sum =
        pairωMask (basisMask q) (basisMask r) := by
  decide

private lemma int6_ω_basis (q r : Fin 16) :
    int6 (ω * D (basisBnd q) * D (basisBnd r)) =
      (pairωMask (basisMask q) (basisMask r) : ℚ) := by
  rw [int6_ω_mul_D_mul_D, ← Int.cast_sum, sum_bnd_int3, maskOf_basisBnd, maskOf_basisBnd,
    sum_bndList_basis]

private def M16inv (s q : Fin 16) : ℤ :=
  (match s.val with
  | 0 => #[-48, -8, 8, 8, 8, -20, -20, -20, -20, 0, 0, 0, 16, 16, 16, 16]
  | 1 => #[-8, -48, 8, 8, 8, -20, 0, 0, 0, -20, -20, -20, 16, 16, 16, 16]
  | 2 => #[8, 8, -28, 12, 12, 10, -10, 10, 10, -10, 10, 10, -6, -6, 14, 4]
  | 3 => #[8, 8, 12, -28, 12, 10, 10, -10, 10, 10, -10, 10, -6, 14, -6, 4]
  | 4 => #[8, 8, 12, 12, -28, 10, 10, 10, -10, 10, 10, -10, 14, -6, -6, 4]
  | 5 => #[-20, -20, 10, 10, 10, -35, -5, -5, -5, -5, -5, -5, 15, 15, 15, 10]
  | 6 => #[-20, 0, -10, 10, 10, -5, -35, -5, -5, -5, 5, 5, 5, 5, 15, 10]
  | 7 => #[-20, 0, 10, -10, 10, -5, -5, -35, -5, 5, -5, 5, 5, 15, 5, 10]
  | 8 => #[-20, 0, 10, 10, -10, -5, -5, -5, -35, 5, 5, -5, 15, 5, 5, 10]
  | 9 => #[0, -20, -10, 10, 10, -5, -5, 5, 5, -35, -5, -5, 5, 5, 15, 10]
  | 10 => #[0, -20, 10, -10, 10, -5, 5, -5, 5, -5, -35, -5, 5, 15, 5, 10]
  | 11 => #[0, -20, 10, 10, -10, -5, 5, 5, -5, -5, -5, -35, 15, 5, 5, 10]
  | 12 => #[16, 16, -6, -6, 14, 15, 5, 5, 15, 5, 5, 15, -27, 3, 3, -2]
  | 13 => #[16, 16, -6, 14, -6, 15, 5, 15, 5, 5, 15, 5, 3, -27, 3, -2]
  | 14 => #[16, 16, 14, -6, -6, 15, 15, 5, 5, 15, 5, 5, 3, 3, -27, -2]
  | _ => #[16, 16, 4, 4, 4, 10, 10, 10, 10, 10, 10, 10, -2, -2, -2, -12]
  ).getD q.val 0

private lemma M16inv_mul_pairωMask :
    ∀ s r : Fin 16,
      (∑ q : Fin 16, M16inv s q * pairωMask (basisMask r) (basisMask q)) =
        if s = r then 160 else 0 := by
  decide

private lemma mulω_one_injective : Function.Injective (mulω 1) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨x, hx⟩ h0
  apply Subtype.ext
  have hωx : ω * x = 0 := by
    have hval : x * ω = 0 := congrArg Subtype.val h0
    rwa [mul_comm]
  obtain ⟨c, rfl⟩ := exists_basis_repr hx
  have heq : ∀ q : Fin 16,
      ∑ r : Fin 16, c r * (pairωMask (basisMask r) (basisMask q) : ℚ) = 0 := by
    intro q
    have hq0 : int6 (ω * (∑ r : Fin 16, c r • D (basisBnd r)) * D (basisBnd q)) = 0 := by
      rw [hωx, zero_mul, map_zero]
    rw [Finset.mul_sum, Finset.sum_mul, map_sum] at hq0
    have hterm : ∀ r : Fin 16,
        int6 (ω * (c r • D (basisBnd r)) * D (basisBnd q)) =
          c r * (pairωMask (basisMask r) (basisMask q) : ℚ) := by
      intro r
      rw [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, int6_ω_basis]
    simp_rw [hterm] at hq0
    exact hq0
  have hc_all : ∀ s : Fin 16, c s = 0 := by
    intro s
    have hsum0 : ∑ q : Fin 16, (M16inv s q : ℚ) *
        (∑ r : Fin 16, c r * (pairωMask (basisMask r) (basisMask q) : ℚ)) = 0 := by
      simp [heq]
    have hswap :
        (∑ q : Fin 16, (M16inv s q : ℚ) *
          (∑ r : Fin 16, c r * (pairωMask (basisMask r) (basisMask q) : ℚ))) =
        ∑ r : Fin 16, c r *
          ((∑ q : Fin 16, M16inv s q * pairωMask (basisMask r) (basisMask q) : ℤ) : ℚ) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Int.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      push_cast
      ring
    rw [hswap] at hsum0
    have hdiag : ∀ r : Fin 16,
        ((∑ q : Fin 16, M16inv s q * pairωMask (basisMask r) (basisMask q) : ℤ) : ℚ) =
          if s = r then (160 : ℚ) else 0 := by
      intro r
      rw [M16inv_mul_pairωMask s r]
      split_ifs <;> norm_num
    simp_rw [hdiag] at hsum0
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hsum0
    linarith
  simp [hc_all]

/-! ### Section 5: Top cohomology `H 6 3` spanned by `pt` and surjectivity of `× ω` -/

private def pt : KeelRing 6 := D s01 * D s012 * D s45

private lemma act_rel0123 (σ : Equiv.Perm (Fin 6)) :
    D (permBnd σ s01) + D (permBnd σ s014) + D (permBnd σ s015) + D (permBnd σ s23) =
    D (permBnd σ s02) + D (permBnd σ s024) + D (permBnd σ s025) + D (permBnd σ s13) := by
  have h := congrArg (act σ) rel0123
  simpa only [map_add, act_D] using h

private lemma act_swap01_pt : act (Equiv.swap (0 : Fin 6) 1) pt = pt := by
  unfold pt
  rw [map_mul, map_mul, act_D, act_D, act_D]
  have h1 : permBnd (Equiv.swap (0 : Fin 6) 1) s01 = s01 := by decide
  have h2 : permBnd (Equiv.swap (0 : Fin 6) 1) s012 = s012 := by decide
  have h3 : permBnd (Equiv.swap (0 : Fin 6) 1) s45 = s45 := by decide
  rw [h1, h2, h3]

private lemma act_swap45_pt : act (Equiv.swap (4 : Fin 6) 5) pt = pt := by
  unfold pt
  rw [map_mul, map_mul, act_D, act_D, act_D]
  have h1 : permBnd (Equiv.swap (4 : Fin 6) 5) s01 = s01 := by decide
  have h2 : permBnd (Equiv.swap (4 : Fin 6) 5) s012 = s012 := by decide
  have h3 : permBnd (Equiv.swap (4 : Fin 6) 5) s45 = s45 := by decide
  rw [h1, h2, h3]

private lemma act_rev_pt : act (Fin.revPerm (n := 6)) pt = pt := by
  unfold pt
  rw [map_mul, map_mul, act_D, act_D, act_D]
  have h1 : permBnd (Fin.revPerm (n := 6)) s01 = s45 := by decide
  have h2 : (permBnd (Fin.revPerm (n := 6)) s012).1 = s012.1ᶜ := by decide
  have h3 : permBnd (Fin.revPerm (n := 6)) s45 = s01 := by decide
  rw [h1, ← D_compl h2, h3]
  ring

private lemma act_swap12_pt : act (Equiv.swap (1 : Fin 6) 2) pt = pt := by
  let τ := Equiv.swap (3 : Fin 6) 4
  have hrel := act_rel0123 τ
  have hmul := congrArg (· * (D s012 * D s45)) hrel
  have hc1 : permBnd τ s01 = s01 := by decide
  have hc2 : permBnd τ s02 = s02 := by decide
  have hx1 : crosses (permBnd τ s014) s012 := by
    rw [crosses_iff_crossMask]; decide
  have hx2 : crosses (permBnd τ s015) s45 := by
    rw [crosses_iff_crossMask]; decide
  have hx3 : crosses (permBnd τ s23) s45 := by
    rw [crosses_iff_crossMask]; decide
  have hx4 : crosses (permBnd τ s024) s012 := by
    rw [crosses_iff_crossMask]; decide
  have hx5 : crosses (permBnd τ s025) s45 := by
    rw [crosses_iff_crossMask]; decide
  have hx6 : crosses (permBnd τ s13) s45 := by
    rw [crosses_iff_crossMask]; decide
  have hz1 : D (permBnd τ s014) * (D s012 * D s45) = 0 := by
    rw [← mul_assoc, D_mul_crossing hx1, zero_mul]
  have hz2 : D (permBnd τ s015) * (D s012 * D s45) = 0 := by
    rw [mul_comm (D s012) (D s45), ← mul_assoc, D_mul_crossing hx2, zero_mul]
  have hz3 : D (permBnd τ s23) * (D s012 * D s45) = 0 := by
    rw [mul_comm (D s012) (D s45), ← mul_assoc, D_mul_crossing hx3, zero_mul]
  have hz4 : D (permBnd τ s024) * (D s012 * D s45) = 0 := by
    rw [← mul_assoc, D_mul_crossing hx4, zero_mul]
  have hz5 : D (permBnd τ s025) * (D s012 * D s45) = 0 := by
    rw [mul_comm (D s012) (D s45), ← mul_assoc, D_mul_crossing hx5, zero_mul]
  have hz6 : D (permBnd τ s13) * (D s012 * D s45) = 0 := by
    rw [mul_comm (D s012) (D s45), ← mul_assoc, D_mul_crossing hx6, zero_mul]
  simp only [add_mul, hz1, hz2, hz3, hz4, hz5, hz6, add_zero, hc1, hc2] at hmul
  unfold pt
  rw [map_mul, map_mul, act_D, act_D, act_D]
  have hs1 : permBnd (Equiv.swap (1 : Fin 6) 2) s01 = s02 := by decide
  have hs2 : permBnd (Equiv.swap (1 : Fin 6) 2) s012 = s012 := by decide
  have hs3 : permBnd (Equiv.swap (1 : Fin 6) 2) s45 = s45 := by decide
  rw [hs1, hs2, hs3, mul_assoc, mul_assoc]
  exact hmul.symm

private lemma act_swap23_pt : act (Equiv.swap (2 : Fin 6) 3) pt = pt := by
  obtain ⟨τ, hτ0, hτ1, hτ2, hτ3, hτ4, hτ5⟩ := exists_perm_six 0 2 3 4 1 5
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hrel := act_rel0123 τ
  have hmul := congrArg (· * (D s01 * D s45)) hrel
  have hτ_eq : ∀ S : Bnd 6, permBnd τ S =
      ⟨S.1.map (Equiv.ofBijective (![(0 : Fin 6), 2, 3, 4, 1, 5]) (by decide)).toEmbedding,
        by simpa using S.2⟩ := by
    intro S; apply Subtype.ext; ext x
    simp only [permBnd, Finset.mem_map, Equiv.coe_toEmbedding]
    have hfun : ∀ y : Fin 6, τ y = (![(0 : Fin 6), 2, 3, 4, 1, 5]) y := by
      intro y; fin_cases y <;> simp [hτ0, hτ1, hτ2, hτ3, hτ4, hτ5]
    simp [hfun]
  have hc1 : permBnd τ s014 = s012 := by
    rw [hτ_eq]; decide
  have hc2 : permBnd τ s024 = permBnd (Equiv.swap (2 : Fin 6) 3) s012 := by
    rw [hτ_eq]; decide
  have hx1 : crosses (permBnd τ s01) s01 := by
    rw [hτ_eq, crosses_iff_crossMask]; decide
  have hx2 : crosses (permBnd τ s015) s01 := by
    rw [hτ_eq, crosses_iff_crossMask]; decide
  have hx3 : crosses (permBnd τ s23) s45 := by
    rw [hτ_eq, crosses_iff_crossMask]; decide
  have hx4 : crosses (permBnd τ s02) s01 := by
    rw [hτ_eq, crosses_iff_crossMask]; decide
  have hx5 : crosses (permBnd τ s025) s01 := by
    rw [hτ_eq, crosses_iff_crossMask]; decide
  have hx6 : crosses (permBnd τ s13) s45 := by
    rw [hτ_eq, crosses_iff_crossMask]; decide
  have hz1 : D (permBnd τ s01) * (D s01 * D s45) = 0 := by
    rw [← mul_assoc, D_mul_crossing hx1, zero_mul]
  have hz2 : D (permBnd τ s015) * (D s01 * D s45) = 0 := by
    rw [← mul_assoc, D_mul_crossing hx2, zero_mul]
  have hz3 : D (permBnd τ s23) * (D s01 * D s45) = 0 := by
    rw [mul_comm (D s01) (D s45), ← mul_assoc, D_mul_crossing hx3, zero_mul]
  have hz4 : D (permBnd τ s02) * (D s01 * D s45) = 0 := by
    rw [← mul_assoc, D_mul_crossing hx4, zero_mul]
  have hz5 : D (permBnd τ s025) * (D s01 * D s45) = 0 := by
    rw [← mul_assoc, D_mul_crossing hx5, zero_mul]
  have hz6 : D (permBnd τ s13) * (D s01 * D s45) = 0 := by
    rw [mul_comm (D s01) (D s45), ← mul_assoc, D_mul_crossing hx6, zero_mul]
  simp only [add_mul, hz1, hz2, hz3, hz4, hz5, hz6, zero_add, add_zero, hc1, hc2] at hmul
  unfold pt
  rw [map_mul, map_mul, act_D, act_D, act_D]
  have hs1 : permBnd (Equiv.swap (2 : Fin 6) 3) s01 = s01 := by decide
  have hs3 : permBnd (Equiv.swap (2 : Fin 6) 3) s45 = s45 := by decide
  rw [hs1, hs3]
  calc D s01 * D (permBnd (Equiv.swap (2 : Fin 6) 3) s012) * D s45
      = D (permBnd (Equiv.swap (2 : Fin 6) 3) s012) * (D s01 * D s45) := by ring
    _ = D s012 * (D s01 * D s45) := hmul.symm
    _ = D s01 * D s012 * D s45 := by ring

private lemma act_swap34_pt : act (Equiv.swap (3 : Fin 6) 4) pt = pt := by
  have hconj : Equiv.swap (3 : Fin 6) 4 =
      Fin.revPerm * Equiv.swap (1 : Fin 6) 2 * Fin.revPerm := by
    decide
  rw [hconj, act_mul, act_mul]
  simp only [AlgHom.comp_apply, act_rev_pt, act_swap12_pt]

private lemma act_swap_adj_pt (i : Fin 5) :
    act (Equiv.swap (i.castSucc : Fin 6) i.succ) pt = pt := by
  fin_cases i
  · exact act_swap01_pt
  · exact act_swap12_pt
  · exact act_swap23_pt
  · exact act_swap34_pt
  · exact act_swap45_pt

private lemma act_swap_le_pt :
    ∀ k : ℕ, ∀ i j : Fin 6, i.val + k = j.val → act (Equiv.swap i j) pt = pt
  | 0, i, j, h => by
    have hij : i = j := Fin.ext (by omega)
    rw [hij, Equiv.swap_self]
    change act 1 pt = pt
    rw [act_one]; rfl
  | 1, i, j, h => by
    let i' : Fin 5 := ⟨i.val, by omega⟩
    have hi : i = i'.castSucc := Fin.ext rfl
    have hj : j = i'.succ := Fin.ext (by simp [i']; omega)
    rw [hi, hj]
    exact act_swap_adj_pt i'
  | k + 2, i, j, h => by
    let m : Fin 6 := ⟨i.val + 1, by omega⟩
    have him : i ≠ m := fun heq => by have := congrArg Fin.val heq; simp [m] at this
    have hmj : m ≠ j := fun heq => by have := congrArg Fin.val heq; simp [m] at this; omega
    have hij : i ≠ j := fun heq => by have := congrArg Fin.val heq; omega
    have hconj : Equiv.swap i j = Equiv.swap i m * Equiv.swap m j * Equiv.swap i m := by
      ext x
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      split_ifs <;> simp_all
    rw [hconj, act_mul, act_mul]
    simp only [AlgHom.comp_apply]
    have h1 := act_swap_le_pt 1 i m (by simp [m])
    have h2 := act_swap_le_pt (k + 1) m j (by simp [m]; omega)
    rw [h1, h2, h1]

private lemma act_pt (σ : Equiv.Perm (Fin 6)) : act σ pt = pt := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => rw [act_one]; rfl
  | swap_mul f x y hxy ih =>
    rw [act_mul, AlgHom.comp_apply, ih]
    rcases le_total x.val y.val with h | h
    · exact act_swap_le_pt (y.val - x.val) x y (by omega)
    · rw [Equiv.swap_comm]
      exact act_swap_le_pt (x.val - y.val) y x (by omega)

private lemma D_snowflake : D s01 * D s23 * D s45 = pt := by
  let τ := Equiv.swap (3 : Fin 6) 4
  have hrel := act_rel0123 τ
  have hmul := congrArg (· * (D s23 * D s45)) hrel
  have hc1 : permBnd τ s01 = s01 := by decide
  have hx1 : crosses (permBnd τ s014) s23 := by rw [crosses_iff_crossMask]; decide
  have hx2 : crosses (permBnd τ s015) s45 := by rw [crosses_iff_crossMask]; decide
  have hx3 : crosses (permBnd τ s23) s45 := by rw [crosses_iff_crossMask]; decide
  have hx4 : crosses (permBnd τ s02) s23 := by rw [crosses_iff_crossMask]; decide
  have hx5 : crosses (permBnd τ s025) s45 := by rw [crosses_iff_crossMask]; decide
  have hx6 : crosses (permBnd τ s13) s45 := by rw [crosses_iff_crossMask]; decide
  have hz1 : D (permBnd τ s014) * (D s23 * D s45) = 0 := by
    rw [← mul_assoc, D_mul_crossing hx1, zero_mul]
  have hz2 : D (permBnd τ s015) * (D s23 * D s45) = 0 := by
    rw [mul_comm (D s23) (D s45), ← mul_assoc, D_mul_crossing hx2, zero_mul]
  have hz3 : D (permBnd τ s23) * (D s23 * D s45) = 0 := by
    rw [mul_comm (D s23) (D s45), ← mul_assoc, D_mul_crossing hx3, zero_mul]
  have hz4 : D (permBnd τ s02) * (D s23 * D s45) = 0 := by
    rw [← mul_assoc, D_mul_crossing hx4, zero_mul]
  have hz5 : D (permBnd τ s025) * (D s23 * D s45) = 0 := by
    rw [mul_comm (D s23) (D s45), ← mul_assoc, D_mul_crossing hx5, zero_mul]
  have hz6 : D (permBnd τ s13) * (D s23 * D s45) = 0 := by
    rw [mul_comm (D s23) (D s45), ← mul_assoc, D_mul_crossing hx6, zero_mul]
  simp only [add_mul, hz1, hz2, hz3, hz4, hz5, hz6, zero_add, add_zero, hc1] at hmul
  rw [mul_assoc, hmul]
  let ρ : Equiv.Perm (Fin 6) :=
    Equiv.ofBijective (![(2 : Fin 6), 3, 0, 1, 4, 5]) (by decide)
  have hρ := act_pt ρ
  unfold pt at hρ
  rw [map_mul, map_mul, act_D, act_D, act_D] at hρ
  have h1 : permBnd ρ s01 = s23 := by decide
  have h2 : permBnd ρ s012 = permBnd τ s024 := by decide
  have h3 : permBnd ρ s45 = s45 := by decide
  rw [h1, h2, h3] at hρ
  calc D (permBnd τ s024) * (D s23 * D s45)
      = D s23 * D (permBnd τ s024) * D s45 := by ring
    _ = pt := hρ

private lemma D_s01_self :
    D s01 * (D s01 + D s014 + D s015 + D s23) = 0 := by
  have h := congrArg (D s01 * ·) rel0123
  have hx1 : crosses s01 s02 := by rw [crosses_iff_crossMask]; decide
  have hx2 : crosses s01 s024 := by rw [crosses_iff_crossMask]; decide
  have hx3 : crosses s01 s025 := by rw [crosses_iff_crossMask]; decide
  have hx4 : crosses s01 s13 := by rw [crosses_iff_crossMask]; decide
  have hrhs : D s01 * (D s02 + D s024 + D s025 + D s13) = 0 := by
    simp only [mul_add, D_mul_crossing hx1, D_mul_crossing hx2,
      D_mul_crossing hx3, D_mul_crossing hx4, add_zero]
  exact h.trans hrhs

private lemma D_sq2_mul3 : D s01 * D s01 * D s012 = 0 := by
  have h := congrArg (· * D s012) D_s01_self
  have hx1 : crosses s014 s012 := by rw [crosses_iff_crossMask]; decide
  have hx2 : crosses s015 s012 := by rw [crosses_iff_crossMask]; decide
  have hx3 : crosses s23 s012 := by rw [crosses_iff_crossMask]; decide
  have hz1 : D s01 * D s014 * D s012 = 0 := by rw [mul_assoc, D_mul_crossing hx1, mul_zero]
  have hz2 : D s01 * D s015 * D s012 = 0 := by rw [mul_assoc, D_mul_crossing hx2, mul_zero]
  have hz3 : D s01 * D s23 * D s012 = 0 := by rw [mul_assoc, D_mul_crossing hx3, mul_zero]
  simp only [mul_add, add_mul, zero_mul, hz1, hz2, hz3, add_zero] at h
  exact h

private lemma D_sq2_mul2 : D s01 * D s01 * D s45 = -pt := by
  have h := congrArg (· * D s45) D_s01_self
  have hx1 : crosses s014 s45 := by rw [crosses_iff_crossMask]; decide
  have hx2 : crosses s015 s45 := by rw [crosses_iff_crossMask]; decide
  have hz1 : D s01 * D s014 * D s45 = 0 := by rw [mul_assoc, D_mul_crossing hx1, mul_zero]
  have hz2 : D s01 * D s015 * D s45 = 0 := by rw [mul_assoc, D_mul_crossing hx2, mul_zero]
  simp only [mul_add, add_mul, zero_mul, hz1, hz2, add_zero, D_snowflake] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma D_s012_self :
    D s012 * (D s01 + D s012 + D s015 + D s34) = 0 := by
  let τ := Equiv.swap (2 : Fin 6) 4
  have hrel := act_rel0123 τ
  have h := congrArg (D s012 * ·) hrel
  have hc1 : permBnd τ s01 = s01 := by decide
  have hc2 : permBnd τ s014 = s012 := by decide
  have hc3 : permBnd τ s015 = s015 := by decide
  have hc4 : permBnd τ s23 = s34 := by decide
  have hx1 : crosses s012 (permBnd τ s02) := by rw [crosses_iff_crossMask]; decide
  have hx2 : crosses s012 (permBnd τ s024) := by rw [crosses_iff_crossMask]; decide
  have hx3 : crosses s012 (permBnd τ s025) := by rw [crosses_iff_crossMask]; decide
  have hx4 : crosses s012 (permBnd τ s13) := by rw [crosses_iff_crossMask]; decide
  rw [hc1, hc2, hc3, hc4] at h
  have hrhs : D s012 * (D (permBnd τ s02) + D (permBnd τ s024) + D (permBnd τ s025) +
      D (permBnd τ s13)) = 0 := by
    simp only [mul_add, D_mul_crossing hx1, D_mul_crossing hx2,
      D_mul_crossing hx3, D_mul_crossing hx4, add_zero]
  exact h.trans hrhs

private lemma D_sq3_mul2 : D s012 * D s012 * D s01 = -pt := by
  have h := congrArg (act (Equiv.swap (1 : Fin 6) 2)) D_s012_self
  simp only [map_mul, map_add, map_zero, act_D] at h
  have hc1 : permBnd (Equiv.swap (1 : Fin 6) 2) s012 = s012 := by decide
  have hc2 : permBnd (Equiv.swap (1 : Fin 6) 2) s01 = s02 := by decide
  have hc3 : permBnd (Equiv.swap (1 : Fin 6) 2) s015 = s025 := by decide
  have hc4 : permBnd (Equiv.swap (1 : Fin 6) 2) s34 = s34 := by decide
  rw [hc1, hc2, hc3, hc4] at h
  have hmul := congrArg (· * D s01) h
  have hx1 : crosses s02 s01 := by rw [crosses_iff_crossMask]; decide
  have hx2 : crosses s025 s01 := by rw [crosses_iff_crossMask]; decide
  have hz1 : D s012 * D s02 * D s01 = 0 := by rw [mul_assoc, D_mul_crossing hx1, mul_zero]
  have hz2 : D s012 * D s025 * D s01 = 0 := by rw [mul_assoc, D_mul_crossing hx2, mul_zero]
  have hpt : D s012 * D s34 * D s01 = pt := by
    have hρ := act_pt (Equiv.swap (3 : Fin 6) 5)
    unfold pt at hρ
    rw [map_mul, map_mul, act_D, act_D, act_D] at hρ
    have ha1 : permBnd (Equiv.swap (3 : Fin 6) 5) s01 = s01 := by decide
    have ha2 : permBnd (Equiv.swap (3 : Fin 6) 5) s012 = s012 := by decide
    have ha3 : permBnd (Equiv.swap (3 : Fin 6) 5) s45 = s34 := by decide
    rw [ha1, ha2, ha3] at hρ
    calc D s012 * D s34 * D s01 = D s01 * D s012 * D s34 := by ring
      _ = pt := hρ
  simp only [mul_add, add_mul, zero_mul, hz1, hz2, zero_add, add_zero, hpt] at hmul
  exact eq_neg_of_add_eq_zero_left hmul

private lemma D_cube2 : D s01 * D s01 * D s01 = pt := by
  have h := congrArg (· * D s01) D_s01_self
  have h1 : D s01 * D s014 * D s01 = 0 := by
    have hσ := congrArg (act (Equiv.swap (2 : Fin 6) 4)) D_sq2_mul3
    simp only [map_mul, map_zero, act_D] at hσ
    have ha1 : permBnd (Equiv.swap (2 : Fin 6) 4) s01 = s01 := by decide
    have ha2 : permBnd (Equiv.swap (2 : Fin 6) 4) s012 = s014 := by decide
    rw [ha1, ha2] at hσ
    calc D s01 * D s014 * D s01 = D s01 * D s01 * D s014 := by ring
      _ = 0 := hσ
  have h2 : D s01 * D s015 * D s01 = 0 := by
    have hσ := congrArg (act (Equiv.swap (2 : Fin 6) 5)) D_sq2_mul3
    simp only [map_mul, map_zero, act_D] at hσ
    have ha1 : permBnd (Equiv.swap (2 : Fin 6) 5) s01 = s01 := by decide
    have ha2 : permBnd (Equiv.swap (2 : Fin 6) 5) s012 = s015 := by decide
    rw [ha1, ha2] at hσ
    calc D s01 * D s015 * D s01 = D s01 * D s01 * D s015 := by ring
      _ = 0 := hσ
  have h3 : D s01 * D s23 * D s01 = -pt := by
    let ρ : Equiv.Perm (Fin 6) := Equiv.swap (2 : Fin 6) 4 * Equiv.swap (3 : Fin 6) 5
    have hσ := congrArg (act ρ) D_sq2_mul2
    simp only [map_mul, map_neg, act_D, act_pt] at hσ
    have ha1 : permBnd ρ s01 = s01 := by decide
    have ha2 : permBnd ρ s45 = s23 := by decide
    rw [ha1, ha2] at hσ
    calc D s01 * D s23 * D s01 = D s01 * D s01 * D s23 := by ring
      _ = -pt := hσ
  simp only [mul_add, add_mul, zero_mul, h1, h2, h3, add_zero] at h
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h)

private lemma D_cube3 : D s012 * D s012 * D s012 = (2 : ℚ) • pt := by
  have h := congrArg (· * D s012) D_s012_self
  have hx : crosses s015 s012 := by rw [crosses_iff_crossMask]; decide
  have hz : D s012 * D s015 * D s012 = 0 := by rw [mul_assoc, D_mul_crossing hx, mul_zero]
  have h1 : D s012 * D s01 * D s012 = -pt := by
    calc D s012 * D s01 * D s012 = D s012 * D s012 * D s01 := by ring
      _ = -pt := D_sq3_mul2
  have h2 : D s012 * D s34 * D s012 = -pt := by
    let ρ : Equiv.Perm (Fin 6) :=
      Equiv.ofBijective (![(3 : Fin 6), 4, 5, 0, 1, 2]) (by decide)
    have hσ := congrArg (act ρ) D_sq3_mul2
    simp only [map_mul, map_neg, act_D, act_pt] at hσ
    have ha1 : (permBnd ρ s012).1 = s012.1ᶜ := by decide
    have ha2 : permBnd ρ s01 = s34 := by decide
    rw [← D_compl ha1, ha2] at hσ
    calc D s012 * D s34 * D s012 = D s012 * D s012 * D s34 := by ring
      _ = -pt := hσ
  simp only [mul_add, add_mul, zero_mul, hz, h1, h2, add_zero] at h
  have hsum : D s012 * D s012 * D s012 = pt + pt := by
    calc D s012 * D s012 * D s012
        = (-pt + D s012 * D s012 * D s012 + -pt) + (pt + pt) := by ring
      _ = 0 + (pt + pt) := by rw [h]
      _ = pt + pt := zero_add _
  rw [hsum, show (2 : ℚ) = (1 : ℚ) + (1 : ℚ) by norm_num, add_smul, one_smul]

private lemma exists_perm_card2 (A : Bnd 6) (hA : A.1.card = 2) :
    ∃ σ : Equiv.Perm (Fin 6), permBnd σ s01 = A := by
  obtain ⟨x0, x1, h01, hAeq⟩ := Finset.card_eq_two.mp hA
  have hc : A.1ᶜ.card = 4 := by rw [Finset.card_compl, Fintype.card_fin, hA]
  obtain ⟨x2, hx2⟩ := Finset.card_pos.mp (by omega : 0 < A.1ᶜ.card)
  obtain ⟨x3, hx3⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx2]; omega : 0 < (A.1ᶜ.erase x2).card)
  obtain ⟨x4, hx4⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hx3, Finset.card_erase_of_mem hx2]; omega :
    0 < ((A.1ᶜ.erase x2).erase x3).card)
  obtain ⟨x5, hx5⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hx4, Finset.card_erase_of_mem hx3, Finset.card_erase_of_mem hx2]
    omega : 0 < (((A.1ᶜ.erase x2).erase x3).erase x4).card)
  simp only [Finset.mem_erase, Finset.mem_compl, hAeq, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hx2 hx3 hx4 hx5
  obtain ⟨σ, h0, h1, _, _, _, _⟩ := exists_perm_six x0 x1 x2 x3 x4 x5
    h01 (Ne.symm hx2.1) (Ne.symm hx3.2.1) (Ne.symm hx4.2.2.1) (Ne.symm hx5.2.2.2.1)
    (Ne.symm hx2.2) (Ne.symm hx3.2.2) (Ne.symm hx4.2.2.2) (Ne.symm hx5.2.2.2.2)
    (Ne.symm hx3.1) (Ne.symm hx4.2.1) (Ne.symm hx5.2.2.1)
    (Ne.symm hx4.1) (Ne.symm hx5.2.1) (Ne.symm hx5.1)
  refine ⟨σ, Subtype.ext ?_⟩
  ext y
  simp only [permBnd, s01, mkBnd6, Finset.mem_map, Equiv.coe_toEmbedding,
    Finset.mem_insert, Finset.mem_singleton, hAeq]
  constructor
  · rintro ⟨a, rfl | rfl, rfl⟩; exact Or.inl h0; exact Or.inr h1
  · rintro (rfl | rfl); exact ⟨0, Or.inl rfl, h0⟩; exact ⟨1, Or.inr rfl, h1⟩

private lemma exists_perm_card3 (A : Bnd 6) (hA : A.1.card = 3) :
    ∃ σ : Equiv.Perm (Fin 6), permBnd σ s012 = A := by
  obtain ⟨x0, x1, x2, h01, h02, h12, hAeq⟩ := Finset.card_eq_three.mp hA
  have hc : A.1ᶜ.card = 3 := by rw [Finset.card_compl, Fintype.card_fin, hA]
  obtain ⟨x3, x4, x5, h34, h35, h45, hceq⟩ := Finset.card_eq_three.mp hc
  have hmem : ∀ y, y ∈ A.1ᶜ → y ≠ x0 ∧ y ≠ x1 ∧ y ≠ x2 := by
    intro y hy
    have := Finset.mem_compl.mp hy
    rw [hAeq] at this
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact this
  have hx3 := hmem x3 (by rw [hceq]; simp)
  have hx4 := hmem x4 (by rw [hceq]; simp)
  have hx5 := hmem x5 (by rw [hceq]; simp)
  obtain ⟨σ, h0, h1, h2, _, _, _⟩ := exists_perm_six x0 x1 x2 x3 x4 x5
    h01 h02 (Ne.symm hx3.1) (Ne.symm hx4.1) (Ne.symm hx5.1)
    h12 (Ne.symm hx3.2.1) (Ne.symm hx4.2.1) (Ne.symm hx5.2.1)
    (Ne.symm hx3.2.2) (Ne.symm hx4.2.2) (Ne.symm hx5.2.2)
    h34 h35 h45
  refine ⟨σ, Subtype.ext ?_⟩
  ext y
  simp only [permBnd, s012, mkBnd6, Finset.mem_map, Equiv.coe_toEmbedding,
    Finset.mem_insert, Finset.mem_singleton, hAeq]
  constructor
  · rintro ⟨a, rfl | rfl | rfl, rfl⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, Or.inl rfl, h0⟩
    · exact ⟨1, Or.inr (Or.inl rfl), h1⟩
    · exact ⟨2, Or.inr (Or.inr rfl), h2⟩

private lemma exists_perm_disj22 (A B : Bnd 6) (hA : A.1.card = 2) (hB : B.1.card = 2)
    (hd : Disjoint A.1 B.1) :
    ∃ σ : Equiv.Perm (Fin 6), permBnd σ s01 = A ∧ permBnd σ s45 = B := by
  obtain ⟨x0, x1, h01, hAeq⟩ := Finset.card_eq_two.mp hA
  obtain ⟨x4, x5, h45, hBeq⟩ := Finset.card_eq_two.mp hB
  have hAB : (A.1 ∪ B.1).card = 4 := by rw [Finset.card_union_of_disjoint hd, hA, hB]
  have hc : (A.1 ∪ B.1)ᶜ.card = 2 := by rw [Finset.card_compl, Fintype.card_fin, hAB]
  obtain ⟨x2, x3, h23, hceq⟩ := Finset.card_eq_two.mp hc
  have hd_el : ∀ x ∈ A.1, ∀ y ∈ B.1, x ≠ y := fun x hx y hy hxy =>
    Finset.disjoint_left.mp hd hx (hxy ▸ hy)
  have hnc : ∀ z ∈ (A.1 ∪ B.1)ᶜ, z ∉ A.1 ∧ z ∉ B.1 := fun z hz => by
    simpa [not_or] using Finset.mem_compl.mp hz
  have hx2 := hnc x2 (by rw [hceq]; simp)
  have hx3 := hnc x3 (by rw [hceq]; simp)
  rw [hAeq, hBeq] at hx2 hx3
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx2 hx3
  have h04 : x0 ≠ x4 := hd_el x0 (by rw [hAeq]; simp) x4 (by rw [hBeq]; simp)
  have h05 : x0 ≠ x5 := hd_el x0 (by rw [hAeq]; simp) x5 (by rw [hBeq]; simp)
  have h14 : x1 ≠ x4 := hd_el x1 (by rw [hAeq]; simp) x4 (by rw [hBeq]; simp)
  have h15 : x1 ≠ x5 := hd_el x1 (by rw [hAeq]; simp) x5 (by rw [hBeq]; simp)
  obtain ⟨σ, h0, h1, _, _, h4, h5⟩ := exists_perm_six x0 x1 x2 x3 x4 x5
    h01 (Ne.symm hx2.1.1) (Ne.symm hx3.1.1) h04 h05
    (Ne.symm hx2.1.2) (Ne.symm hx3.1.2) h14 h15
    h23 hx2.2.1 hx2.2.2 hx3.2.1 hx3.2.2 h45
  refine ⟨σ, Subtype.ext ?_, Subtype.ext ?_⟩
  · ext y; simp only [permBnd, s01, mkBnd6, Finset.mem_map, Equiv.coe_toEmbedding,
      Finset.mem_insert, Finset.mem_singleton, hAeq]
    constructor
    · rintro ⟨a, rfl | rfl, rfl⟩; exact Or.inl h0; exact Or.inr h1
    · rintro (rfl | rfl); exact ⟨0, Or.inl rfl, h0⟩; exact ⟨1, Or.inr rfl, h1⟩
  · ext y; simp only [permBnd, s45, mkBnd6, Finset.mem_map, Equiv.coe_toEmbedding,
      Finset.mem_insert, Finset.mem_singleton, hBeq]
    constructor
    · rintro ⟨a, rfl | rfl, rfl⟩; exact Or.inl h4; exact Or.inr h5
    · rintro (rfl | rfl); exact ⟨4, Or.inl rfl, h4⟩; exact ⟨5, Or.inr rfl, h5⟩

private lemma exists_perm_nest23 (A B : Bnd 6) (hA : A.1.card = 2) (hB : B.1.card = 3)
    (hAB : A.1 ⊆ B.1) :
    ∃ σ : Equiv.Perm (Fin 6), permBnd σ s01 = A ∧ permBnd σ s012 = B := by
  obtain ⟨x0, x1, h01, hAeq⟩ := Finset.card_eq_two.mp hA
  have hdiff : (B.1 \ A.1).card = 1 := by rw [Finset.card_sdiff_of_subset hAB, hB, hA]
  obtain ⟨x2, hx2eq⟩ := Finset.card_eq_one.mp hdiff
  have hBeq : B.1 = {x0, x1, x2} := by
    rw [← Finset.union_sdiff_of_subset hAB, hx2eq, hAeq]
    ext y; simp
  have hx2not : x2 ∉ A.1 := by
    have : x2 ∈ B.1 \ A.1 := by rw [hx2eq]; simp
    exact (Finset.mem_sdiff.mp this).2
  rw [hAeq] at hx2not
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx2not
  have hc : B.1ᶜ.card = 3 := by rw [Finset.card_compl, Fintype.card_fin, hB]
  obtain ⟨x3, x4, x5, h34, h35, h45, hceq⟩ := Finset.card_eq_three.mp hc
  have hnc : ∀ y ∈ B.1ᶜ, y ≠ x0 ∧ y ≠ x1 ∧ y ≠ x2 := fun y hy => by
    have := Finset.mem_compl.mp hy; rw [hBeq] at this
    simpa [not_or] using this
  have hx3 := hnc x3 (by rw [hceq]; simp)
  have hx4 := hnc x4 (by rw [hceq]; simp)
  have hx5 := hnc x5 (by rw [hceq]; simp)
  obtain ⟨σ, h0, h1, h2, _, _, _⟩ := exists_perm_six x0 x1 x2 x3 x4 x5
    h01 (Ne.symm hx2not.1) (Ne.symm hx3.1) (Ne.symm hx4.1) (Ne.symm hx5.1)
    (Ne.symm hx2not.2) (Ne.symm hx3.2.1) (Ne.symm hx4.2.1) (Ne.symm hx5.2.1)
    (Ne.symm hx3.2.2) (Ne.symm hx4.2.2) (Ne.symm hx5.2.2) h34 h35 h45
  refine ⟨σ, Subtype.ext ?_, Subtype.ext ?_⟩
  · ext y; simp only [permBnd, s01, mkBnd6, Finset.mem_map, Equiv.coe_toEmbedding,
      Finset.mem_insert, Finset.mem_singleton, hAeq]
    constructor
    · rintro ⟨a, rfl | rfl, rfl⟩; exact Or.inl h0; exact Or.inr h1
    · rintro (rfl | rfl); exact ⟨0, Or.inl rfl, h0⟩; exact ⟨1, Or.inr rfl, h1⟩
  · ext y; simp only [permBnd, s012, mkBnd6, Finset.mem_map, Equiv.coe_toEmbedding,
      Finset.mem_insert, Finset.mem_singleton, hBeq]
    constructor
    · rintro ⟨a, rfl | rfl | rfl, rfl⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, Or.inl rfl, h0⟩
      · exact ⟨1, Or.inr (Or.inl rfl), h1⟩
      · exact ⟨2, Or.inr (Or.inr rfl), h2⟩

private lemma exists_perm_disj222 (A B C : Bnd 6)
    (hA : A.1.card = 2) (hB : B.1.card = 2) (hC : C.1.card = 2)
    (hAB : Disjoint A.1 B.1) (hAC : Disjoint A.1 C.1) (hBC : Disjoint B.1 C.1) :
    ∃ σ : Equiv.Perm (Fin 6), permBnd σ s01 = A ∧ permBnd σ s23 = B ∧ permBnd σ s45 = C := by
  obtain ⟨x0, x1, h01, hAeq⟩ := Finset.card_eq_two.mp hA
  obtain ⟨x2, x3, h23, hBeq⟩ := Finset.card_eq_two.mp hB
  obtain ⟨x4, x5, h45, hCeq⟩ := Finset.card_eq_two.mp hC
  have hd : ∀ {S T : Finset (Fin 6)}, Disjoint S T → ∀ x ∈ S, ∀ y ∈ T, x ≠ y :=
    fun h x hx y hy hxy => Finset.disjoint_left.mp h hx (hxy ▸ hy)
  obtain ⟨σ, h0, h1, h2, h3, h4, h5⟩ := exists_perm_six x0 x1 x2 x3 x4 x5
    h01
    (hd hAB x0 (by rw [hAeq]; simp) x2 (by rw [hBeq]; simp))
    (hd hAB x0 (by rw [hAeq]; simp) x3 (by rw [hBeq]; simp))
    (hd hAC x0 (by rw [hAeq]; simp) x4 (by rw [hCeq]; simp))
    (hd hAC x0 (by rw [hAeq]; simp) x5 (by rw [hCeq]; simp))
    (hd hAB x1 (by rw [hAeq]; simp) x2 (by rw [hBeq]; simp))
    (hd hAB x1 (by rw [hAeq]; simp) x3 (by rw [hBeq]; simp))
    (hd hAC x1 (by rw [hAeq]; simp) x4 (by rw [hCeq]; simp))
    (hd hAC x1 (by rw [hAeq]; simp) x5 (by rw [hCeq]; simp))
    h23
    (hd hBC x2 (by rw [hBeq]; simp) x4 (by rw [hCeq]; simp))
    (hd hBC x2 (by rw [hBeq]; simp) x5 (by rw [hCeq]; simp))
    (hd hBC x3 (by rw [hBeq]; simp) x4 (by rw [hCeq]; simp))
    (hd hBC x3 (by rw [hBeq]; simp) x5 (by rw [hCeq]; simp))
    h45
  refine ⟨σ, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
  · ext y; simp only [permBnd, s01, mkBnd6, Finset.mem_map, Equiv.coe_toEmbedding,
      Finset.mem_insert, Finset.mem_singleton, hAeq]
    constructor
    · rintro ⟨a, rfl | rfl, rfl⟩; exact Or.inl h0; exact Or.inr h1
    · rintro (rfl | rfl); exact ⟨0, Or.inl rfl, h0⟩; exact ⟨1, Or.inr rfl, h1⟩
  · ext y; simp only [permBnd, s23, mkBnd6, Finset.mem_map, Equiv.coe_toEmbedding,
      Finset.mem_insert, Finset.mem_singleton, hBeq]
    constructor
    · rintro ⟨a, rfl | rfl, rfl⟩; exact Or.inl h2; exact Or.inr h3
    · rintro (rfl | rfl); exact ⟨2, Or.inl rfl, h2⟩; exact ⟨3, Or.inr rfl, h3⟩
  · ext y; simp only [permBnd, s45, mkBnd6, Finset.mem_map, Equiv.coe_toEmbedding,
      Finset.mem_insert, Finset.mem_singleton, hCeq]
    constructor
    · rintro ⟨a, rfl | rfl, rfl⟩; exact Or.inl h4; exact Or.inr h5
    · rintro (rfl | rfl); exact ⟨4, Or.inl rfl, h4⟩; exact ⟨5, Or.inr rfl, h5⟩

private lemma exists_perm_cat232 (A B C : Bnd 6)
    (hA : A.1.card = 2) (hB : B.1.card = 3) (hC : C.1.card = 2)
    (hAB : A.1 ⊆ B.1) (hCB : Disjoint C.1 B.1) :
    ∃ σ : Equiv.Perm (Fin 6), permBnd σ s01 = A ∧ permBnd σ s012 = B ∧ permBnd σ s45 = C := by
  obtain ⟨x0, x1, h01, hAeq⟩ := Finset.card_eq_two.mp hA
  have hdiffB : (B.1 \ A.1).card = 1 := by rw [Finset.card_sdiff_of_subset hAB, hB, hA]
  obtain ⟨x2, hx2eq⟩ := Finset.card_eq_one.mp hdiffB
  have hBeq : B.1 = {x0, x1, x2} := by
    rw [← Finset.union_sdiff_of_subset hAB, hx2eq, hAeq]; ext y; simp
  have hx2not : x2 ∉ A.1 := (Finset.mem_sdiff.mp (by rw [hx2eq]; simp)).2
  rw [hAeq] at hx2not
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx2not
  obtain ⟨x4, x5, h45, hCeq⟩ := Finset.card_eq_two.mp hC
  have hCBc : C.1 ⊆ B.1ᶜ := Finset.subset_compl_iff_disjoint_right.mpr hCB
  have hdiffBc : (B.1ᶜ \ C.1).card = 1 := by
    rw [Finset.card_sdiff_of_subset hCBc, Finset.card_compl, Fintype.card_fin, hB, hC]
  obtain ⟨x3, hx3eq⟩ := Finset.card_eq_one.mp hdiffBc
  have hx3in : x3 ∈ B.1ᶜ \ C.1 := by rw [hx3eq]; simp
  have hx3notB : x3 ∉ B.1 := Finset.mem_compl.mp (Finset.mem_sdiff.mp hx3in).1
  have hx3notC : x3 ∉ C.1 := (Finset.mem_sdiff.mp hx3in).2
  rw [hBeq] at hx3notB
  rw [hCeq] at hx3notC
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx3notB hx3notC
  have hd : ∀ x ∈ B.1, ∀ y ∈ C.1, x ≠ y := fun x hx y hy hxy =>
    Finset.disjoint_right.mp hCB hx (hxy ▸ hy)
  obtain ⟨σ, h0, h1, h2, _, h4, h5⟩ := exists_perm_six x0 x1 x2 x3 x4 x5
    h01 (Ne.symm hx2not.1) (Ne.symm hx3notB.1)
    (hd x0 (by rw [hBeq]; simp) x4 (by rw [hCeq]; simp))
    (hd x0 (by rw [hBeq]; simp) x5 (by rw [hCeq]; simp))
    (Ne.symm hx2not.2) (Ne.symm hx3notB.2.1)
    (hd x1 (by rw [hBeq]; simp) x4 (by rw [hCeq]; simp))
    (hd x1 (by rw [hBeq]; simp) x5 (by rw [hCeq]; simp))
    (Ne.symm hx3notB.2.2)
    (hd x2 (by rw [hBeq]; simp) x4 (by rw [hCeq]; simp))
    (hd x2 (by rw [hBeq]; simp) x5 (by rw [hCeq]; simp))
    hx3notC.1 hx3notC.2 h45
  refine ⟨σ, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
  · ext y; simp only [permBnd, s01, mkBnd6, Finset.mem_map, Equiv.coe_toEmbedding,
      Finset.mem_insert, Finset.mem_singleton, hAeq]
    constructor
    · rintro ⟨a, rfl | rfl, rfl⟩; exact Or.inl h0; exact Or.inr h1
    · rintro (rfl | rfl); exact ⟨0, Or.inl rfl, h0⟩; exact ⟨1, Or.inr rfl, h1⟩
  · ext y; simp only [permBnd, s012, mkBnd6, Finset.mem_map, Equiv.coe_toEmbedding,
      Finset.mem_insert, Finset.mem_singleton, hBeq]
    constructor
    · rintro ⟨a, rfl | rfl | rfl, rfl⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, Or.inl rfl, h0⟩
      · exact ⟨1, Or.inr (Or.inl rfl), h1⟩
      · exact ⟨2, Or.inr (Or.inr rfl), h2⟩
  · ext y; simp only [permBnd, s45, mkBnd6, Finset.mem_map, Equiv.coe_toEmbedding,
      Finset.mem_insert, Finset.mem_singleton, hCeq]
    constructor
    · rintro ⟨a, rfl | rfl, rfl⟩; exact Or.inl h4; exact Or.inr h5
    · rintro (rfl | rfl); exact ⟨4, Or.inl rfl, h4⟩; exact ⟨5, Or.inr rfl, h5⟩

private lemma noncross_22_disj {A B : Bnd 6} (hA : A.1.card = 2) (hB : B.1.card = 2)
    (hne : ¬sameDiv A B) (hnc : ¬crosses A B) : Disjoint A.1 B.1 := by
  rw [Finset.disjoint_iff_inter_eq_empty]
  by_contra hne_int
  have h1 : (A.1 ∩ B.1).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne_int
  have h2 : (A.1 \ B.1).Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at he
    exact hne (Or.inl (Finset.eq_of_subset_of_card_le he (by omega)))
  have h3 : (B.1 \ A.1).Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at he
    exact hne (Or.inl (Finset.eq_of_subset_of_card_le he (by omega)).symm)
  have h4 : (A.1 ∪ B.1)ᶜ.Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]
    have hu : (A.1 ∪ B.1).card ≤ A.1.card + B.1.card := Finset.card_union_le _ _
    omega
  exact hnc ⟨h1, h2, h3, h4⟩

private lemma noncross_33_sameDiv {A B : Bnd 6} (hA : A.1.card = 3) (hB : B.1.card = 3)
    (hnc : ¬crosses A B) : sameDiv A B := by
  by_contra hne
  have hne_eq : A.1 ≠ B.1 := fun h => hne (Or.inl h)
  have hne_c : A.1 ≠ B.1ᶜ := fun h => hne (Or.inr h)
  have h1 : (A.1 ∩ B.1).Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at he
    have hsub : A.1 ⊆ B.1ᶜ := Finset.subset_compl_iff_disjoint_right.mpr he
    have hc : B.1ᶜ.card = 3 := by rw [Finset.card_compl, Fintype.card_fin, hB]
    exact hne_c (Finset.eq_of_subset_of_card_le hsub (by omega))
  have h2 : (A.1 \ B.1).Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at he
    exact hne_eq (Finset.eq_of_subset_of_card_le he (by omega))
  have h3 : (B.1 \ A.1).Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at he
    exact hne_eq (Finset.eq_of_subset_of_card_le he (by omega)).symm
  have h4 : (A.1 ∪ B.1)ᶜ.Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]
    have hi : 1 ≤ (A.1 ∩ B.1).card := Finset.card_pos.mpr h1
    have hu := Finset.card_union_add_card_inter A.1 B.1
    omega
  exact hnc ⟨h1, h2, h3, h4⟩

private lemma noncross_23_sub_or_disj {A B : Bnd 6} (hA : A.1.card = 2) (hB : B.1.card = 3)
    (hnc : ¬crosses A B) : A.1 ⊆ B.1 ∨ Disjoint A.1 B.1 := by
  by_cases hsub : A.1 ⊆ B.1
  · exact Or.inl hsub
  · right
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne_int
    have h1 : (A.1 ∩ B.1).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne_int
    have h2 : (A.1 \ B.1).Nonempty := Finset.sdiff_nonempty.mpr hsub
    have h3 : (B.1 \ A.1).Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at he
      have := Finset.card_le_card he; omega
    have h4 : (A.1 ∪ B.1)ᶜ.Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]
      have hi : 1 ≤ (A.1 ∩ B.1).card := Finset.card_pos.mpr h1
      have hu := Finset.card_union_add_card_inter A.1 B.1
      omega
    exact hnc ⟨h1, h2, h3, h4⟩

private lemma D_mul_D_mul_D_eq_c_pt (S1 S2 S3 : Bnd 6) :
    ∃ c : ℚ, D S1 * D S2 * D S3 = c • pt := by
  -- Reduce every S_i to card 2 or 3 via complement
  suffices hmain : ∀ A B C : Bnd 6,
      (A.1.card = 2 ∨ A.1.card = 3) → (B.1.card = 2 ∨ B.1.card = 3) →
      (C.1.card = 2 ∨ C.1.card = 3) → ∃ c : ℚ, D A * D B * D C = c • pt by
    have hred : ∀ S : Bnd 6, ∃ S' : Bnd 6, D S = D S' ∧ (S'.1.card = 2 ∨ S'.1.card = 3) := by
      intro S
      by_cases h4 : S.1.card = 4
      · refine ⟨complBnd S, D_complBnd S, Or.inl ?_⟩
        simp [complBnd, Finset.card_compl, Fintype.card_fin, h4]
      · refine ⟨S, rfl, ?_⟩; have := S.2; omega
    obtain ⟨A, hA, hAc⟩ := hred S1
    obtain ⟨B, hB, hBc⟩ := hred S2
    obtain ⟨C, hC, hCc⟩ := hred S3
    rw [hA, hB, hC]
    exact hmain A B C hAc hBc hCc
  -- Helper for 2 equal + 1 distinct
  have htwo : ∀ X Y : Bnd 6, (X.1.card = 2 ∨ X.1.card = 3) → (Y.1.card = 2 ∨ Y.1.card = 3) →
      ¬sameDiv X Y → ¬crosses X Y → ∃ c : ℚ, D X * D X * D Y = c • pt := by
    intro X Y hX hY hne hnc
    rcases hX with hX2 | hX3 <;> rcases hY with hY2 | hY3
    · have hd := noncross_22_disj hX2 hY2 hne hnc
      obtain ⟨σ, h1, h2⟩ := exists_perm_disj22 X Y hX2 hY2 hd
      refine ⟨-1, ?_⟩
      have hact := congrArg (act σ) D_sq2_mul2
      simp only [map_mul, map_neg, act_D, act_pt, h1, h2] at hact
      simpa using hact
    · rcases noncross_23_sub_or_disj hX2 hY3 hnc with hsub | hd
      · obtain ⟨σ, h1, h2⟩ := exists_perm_nest23 X Y hX2 hY3 hsub
        refine ⟨0, ?_⟩
        have hact := congrArg (act σ) D_sq2_mul3
        simp only [map_mul, map_zero, act_D, h1, h2] at hact
        simpa using hact
      · have hsub : X.1 ⊆ (complBnd Y).1 := Finset.subset_compl_iff_disjoint_right.mpr hd
        have hYc : (complBnd Y).1.card = 3 := by
          simp [complBnd, Finset.card_compl, Fintype.card_fin, hY3]
        obtain ⟨σ, h1, h2⟩ := exists_perm_nest23 X (complBnd Y) hX2 hYc hsub
        refine ⟨0, ?_⟩
        have hact := congrArg (act σ) D_sq2_mul3
        simp only [map_mul, map_zero, act_D, h1, h2, ← D_complBnd] at hact
        simpa using hact
    · rcases noncross_23_sub_or_disj hY2 hX3 ((crosses_comm X Y).not.mp hnc) with hsub | hd
      · obtain ⟨σ, h1, h2⟩ := exists_perm_nest23 Y X hY2 hX3 hsub
        refine ⟨-1, ?_⟩
        have hact := congrArg (act σ) D_sq3_mul2
        simp only [map_mul, map_neg, act_D, act_pt, h1, h2] at hact
        simpa using hact
      · have hsub : Y.1 ⊆ (complBnd X).1 := Finset.subset_compl_iff_disjoint_right.mpr hd
        have hXc : (complBnd X).1.card = 3 := by
          simp [complBnd, Finset.card_compl, Fintype.card_fin, hX3]
        obtain ⟨σ, h1, h2⟩ := exists_perm_nest23 Y (complBnd X) hY2 hXc hsub
        refine ⟨-1, ?_⟩
        have hact := congrArg (act σ) D_sq3_mul2
        simp only [map_mul, map_neg, act_D, act_pt, h1, h2, ← D_complBnd] at hact
        simpa using hact
    · exact absurd (noncross_33_sameDiv hX3 hY3 hnc) hne
  -- Helper for 3 distinct with one of card 3 and two of card 2
  have hcat : ∀ A B C : Bnd 6, A.1.card = 2 → B.1.card = 3 → C.1.card = 2 →
      ¬sameDiv A C → ¬crosses A B → ¬crosses B C → ¬crosses A C →
      ∃ c : ℚ, D A * D B * D C = c • pt := by
    intro A B C hA2 hB3 hC2 hneAC hncAB hncBC hncAC
    have hdAC : Disjoint A.1 C.1 := noncross_22_disj hA2 hC2 hneAC hncAC
    rcases noncross_23_sub_or_disj hA2 hB3 hncAB with hAB | hdAB
    · rcases noncross_23_sub_or_disj hC2 hB3 ((crosses_comm B C).not.mp hncBC) with hCB | hdCB
      · exfalso
        have hu : (A.1 ∪ C.1).card ≤ B.1.card := Finset.card_le_card (Finset.union_subset hAB hCB)
        rw [Finset.card_union_of_disjoint hdAC, hA2, hC2, hB3] at hu
        omega
      · obtain ⟨σ, h1, h2, h3⟩ := exists_perm_cat232 A B C hA2 hB3 hC2 hAB hdCB
        refine ⟨1, ?_⟩
        have hact := act_pt σ
        conv_lhs at hact => unfold pt
        rw [map_mul, map_mul, act_D, act_D, act_D, h1, h2, h3] at hact
        simpa using hact
    · rcases noncross_23_sub_or_disj hC2 hB3 ((crosses_comm B C).not.mp hncBC) with hCB | hdCB
      · obtain ⟨σ, h1, h2, h3⟩ := exists_perm_cat232 C B A hC2 hB3 hA2 hCB hdAB
        refine ⟨1, ?_⟩
        have hact := act_pt σ
        conv_lhs at hact => unfold pt
        rw [map_mul, map_mul, act_D, act_D, act_D, h1, h2, h3] at hact
        rw [one_smul, ← hact]
        ring
      · exfalso
        have hsubA : A.1 ⊆ B.1ᶜ := Finset.subset_compl_iff_disjoint_right.mpr hdAB
        have hsubC : C.1 ⊆ B.1ᶜ := Finset.subset_compl_iff_disjoint_right.mpr hdCB
        have hu : (A.1 ∪ C.1).card ≤ B.1ᶜ.card := Finset.card_le_card (Finset.union_subset hsubA hsubC)
        rw [Finset.card_union_of_disjoint hdAC, Finset.card_compl, Fintype.card_fin,
          hA2, hC2, hB3] at hu
        omega
  -- Main proof for A, B, C of card 2 or 3
  intro A B C hA hB hC
  by_cases hcrAB : crosses A B
  · exact ⟨0, by rw [D_mul_crossing hcrAB, zero_mul, zero_smul]⟩
  by_cases hcrAC : crosses A C
  · exact ⟨0, by rw [mul_comm (D A) (D B), mul_assoc, D_mul_crossing hcrAC, mul_zero, zero_smul]⟩
  by_cases hcrBC : crosses B C
  · exact ⟨0, by rw [mul_assoc, D_mul_crossing hcrBC, mul_zero, zero_smul]⟩
  by_cases hAB : sameDiv A B
  · rw [← D_eq_of_sameDiv hAB]
    by_cases hAC : sameDiv A C
    · rw [← D_eq_of_sameDiv hAC]
      rcases hA with hA2 | hA3
      · obtain ⟨σ, hσ⟩ := exists_perm_card2 A hA2
        refine ⟨1, ?_⟩
        have hact := congrArg (act σ) D_cube2
        simp only [map_mul, act_D, act_pt, hσ] at hact
        simpa using hact
      · obtain ⟨σ, hσ⟩ := exists_perm_card3 A hA3
        refine ⟨2, ?_⟩
        have hact := congrArg (act σ) D_cube3
        simp only [map_mul, map_smul, act_D, act_pt, hσ] at hact
        exact hact
    · exact htwo A C hA hC hAC hcrAC
  · by_cases hAC : sameDiv A C
    · rw [← D_eq_of_sameDiv hAC]
      obtain ⟨c, hc⟩ := htwo A B hA hB hAB hcrAB
      exact ⟨c, by rw [← hc]; ring⟩
    · by_cases hBC : sameDiv B C
      · rw [← D_eq_of_sameDiv hBC]
        obtain ⟨c, hc⟩ := htwo B A hB hA ((sameDiv_comm A B).not.mp hAB)
          ((crosses_comm A B).not.mp hcrAB)
        exact ⟨c, by rw [← hc]; ring⟩
      · rcases hA with hA2 | hA3 <;> rcases hB with hB2 | hB3 <;> rcases hC with hC2 | hC3
        · have hdAB := noncross_22_disj hA2 hB2 hAB hcrAB
          have hdAC := noncross_22_disj hA2 hC2 hAC hcrAC
          have hdBC := noncross_22_disj hB2 hC2 hBC hcrBC
          obtain ⟨σ, h1, h2, h3⟩ := exists_perm_disj222 A B C hA2 hB2 hC2 hdAB hdAC hdBC
          refine ⟨1, ?_⟩
          have hact := congrArg (act σ) D_snowflake
          simp only [map_mul, act_D, act_pt, h1, h2, h3] at hact
          simpa using hact
        · obtain ⟨c, hc⟩ := hcat A C B hA2 hC3 hB2 hAB hcrAC
            ((crosses_comm B C).not.mp hcrBC) hcrAB
          exact ⟨c, by rw [← hc]; ring⟩
        · exact hcat A B C hA2 hB3 hC2 hAC hcrAB hcrBC hcrAC
        · exact absurd (noncross_33_sameDiv hB3 hC3 hcrBC) hBC
        · obtain ⟨c, hc⟩ := hcat B A C hB2 hA3 hC2 hBC
            ((crosses_comm A B).not.mp hcrAB) hcrAC hcrBC
          exact ⟨c, by rw [← hc]; ring⟩
        · exact absurd (noncross_33_sameDiv hA3 hC3 hcrAC) hAC
        · exact absurd (noncross_33_sameDiv hA3 hB3 hcrAB) hAB
        · exact absurd (noncross_33_sameDiv hA3 hB3 hcrAB) hAB

private lemma int6_pt : int6 pt = 1 := by
  unfold pt
  rw [int6_D_mul_D_mul_D, int3_eq_int3Mask]
  decide

private lemma D_mul_D_mul_D (S1 S2 S3 : Bnd 6) :
    D S1 * D S2 * D S3 = (int3 S1 S2 S3 : ℚ) • pt := by
  obtain ⟨c, hc⟩ := D_mul_D_mul_D_eq_c_pt S1 S2 S3
  have hint := congrArg int6 hc
  rw [int6_D_mul_D_mul_D, map_smul, int6_pt, smul_eq_mul, mul_one] at hint
  rw [hc, hint]

private lemma ω_mul_s01_s012 : ω * (D s01 * D s012) = (4 : ℚ) • pt := by
  unfold ω
  rw [Finset.sum_mul]
  have hterm : ∀ S : Bnd 6, D S * (D s01 * D s012) = (int3 S s01 s012 : ℚ) • pt := by
    intro S
    rw [← mul_assoc, D_mul_D_mul_D]
  simp_rw [hterm, ← Finset.sum_smul, ← Int.cast_sum, sum_bnd_int3]
  have hm01 : maskOf s01.1 = 3 := by decide
  have hm012 : maskOf s012.1 = 7 := by decide
  rw [hm01, hm012]
  have h4 : (bndList.map fun m => int3Mask m.val 3 7).sum = 4 := by decide
  rw [h4]
  norm_num

private lemma mulω_two_surjective : Function.Surjective (mulω 2) := by
  have hspan : ∀ p ∈ homogeneousSubmodule (Bnd 6) ℚ 3,
      Ideal.Quotient.mk (keelIdeal 6) p ∈ Submodule.span ℚ ({pt} : Set (KeelRing 6)) := by
    intro p hp
    have h3 : homogeneousSubmodule (Bnd 6) ℚ 3 =
        (homogeneousSubmodule (Bnd 6) ℚ 1 * homogeneousSubmodule (Bnd 6) ℚ 1) *
          homogeneousSubmodule (Bnd 6) ℚ 1 := by
      rw [← homogeneousSubmodule_one_pow (σ := Bnd 6) ℚ 3, pow_succ, pow_two]
    rw [h3] at hp
    refine Submodule.mul_induction_on hp ?_ ?_
    · intro a ha b hb
      refine Submodule.mul_induction_on ha ?_ ?_
      · intro a1 ha1 a2 ha2
        rw [homogeneousSubmodule_one_eq_span_X] at ha1 ha2 hb
        refine Submodule.span_induction ?_ ?_ ?_ ?_ ha1
        · rintro _ ⟨S1, rfl⟩
          refine Submodule.span_induction ?_ ?_ ?_ ?_ ha2
          · rintro _ ⟨S2, rfl⟩
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
            · rintro _ ⟨S3, rfl⟩
              have hmk : Ideal.Quotient.mk (keelIdeal 6) (X S1 * X S2 * X S3) =
                  D S1 * D S2 * D S3 := rfl
              rw [hmk, D_mul_D_mul_D]
              exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton pt))
            · simp
            · intro x y _ _ hx hy; rw [mul_add, map_add]; exact Submodule.add_mem _ hx hy
            · intro c x _ hx
              rw [mul_smul_comm]
              change (Ideal.Quotient.mkₐ ℚ (keelIdeal 6)) (c • (X S1 * X S2 * x)) ∈ _
              rw [map_smul]; exact Submodule.smul_mem _ c hx
          · simp
          · intro x y _ _ hx hy; rw [mul_add, add_mul, map_add]; exact Submodule.add_mem _ hx hy
          · intro c x _ hx
            rw [mul_smul_comm, smul_mul_assoc]
            change (Ideal.Quotient.mkₐ ℚ (keelIdeal 6)) (c • (X S1 * x * b)) ∈ _
            rw [map_smul]; exact Submodule.smul_mem _ c hx
        · simp
        · intro x y _ _ hx hy; rw [add_mul, add_mul, map_add]; exact Submodule.add_mem _ hx hy
        · intro c x _ hx
          rw [smul_mul_assoc, smul_mul_assoc]
          change (Ideal.Quotient.mkₐ ℚ (keelIdeal 6)) (c • (x * a2 * b)) ∈ _
          rw [map_smul]; exact Submodule.smul_mem _ c hx
      · intro x y hx hy; rw [add_mul, map_add]; exact Submodule.add_mem _ hx hy
    · intro x y hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  rintro ⟨z, ⟨p, hp, rfl⟩⟩
  have hz : Ideal.Quotient.mk (keelIdeal 6) p ∈ Submodule.span ℚ ({pt} : Set (KeelRing 6)) :=
    hspan p hp
  rw [Submodule.mem_span_singleton] at hz
  rcases hz with ⟨c, hc⟩
  refine ⟨⟨(c / 4) • (D s01 * D s012),
    Submodule.smul_mem _ _ (mul_mem_H (D_mem_H1 s01) (D_mem_H1 s012))⟩, Subtype.ext ?_⟩
  change ((c / 4) • (D s01 * D s012)) * ω = Ideal.Quotient.mk (keelIdeal 6) p
  rw [← hc, smul_mul_assoc, mul_comm (D s01 * D s012) ω, ω_mul_s01_s012, smul_smul]
  congr 1
  ring

/-! ### Section 6: Combining Hard Lefschetz and Maschke for `n = 6` -/

private lemma case_n6 :
    ∃ f : H 6 1 ⊗[ℚ] H 6 3 →ₗ[ℚ] H 6 2 ⊗[ℚ] H 6 2,
      Function.Injective f ∧
      ∀ σ : Equiv.Perm (Fin 6),
        f ∘ₗ TensorProduct.map (actH σ 1) (actH σ 3) =
          TensorProduct.map (actH σ 2) (actH σ 2) ∘ₗ f := by
  obtain ⟨s2, hs2_inj, hs2_eq⟩ := exists_equivariant_rightInverse
    (G := Equiv.Perm (Fin 6))
    (V := H 6 2) (W := H 6 3)
    (fun σ => actH σ 2)
    (fun σ => actH σ 3)
    (fun σ τ => actH_mul σ τ 2)
    (actH_one 3)
    (fun σ τ => actH_mul σ τ 3)
    (mulω 2)
    mulω_two_surjective
    (fun σ => mulω_equivariant σ 2)
  obtain ⟨r1, hr1⟩ := (mulω 1).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr mulω_one_injective)
  obtain ⟨r2, hr2⟩ := s2.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hs2_inj)
  refine ⟨TensorProduct.map (mulω 1) s2, ?_, ?_⟩
  · have hleft : TensorProduct.map r1 r2 ∘ₗ TensorProduct.map (mulω 1) s2 = LinearMap.id := by
      rw [← TensorProduct.map_comp, hr1, hr2, TensorProduct.map_id]
    intro x y hxy
    have hx := LinearMap.congr_fun hleft x
    have hy := LinearMap.congr_fun hleft y
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
    rw [← hx, ← hy, hxy]
  · intro σ
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, mulω_equivariant σ 1, hs2_eq σ]

end

end OMA.Proof_arxiv_2408_10728_R1_H1

theorem OMA.solution : OMA.R_arxiv_2408_10728_R1.H1 := by
  intro n hn i j k l hij hjk hkl hsum hl hcase
  open OMA.Proof_arxiv_2408_10728_R1_H1 in
  rcases hcase with rfl | rfl | rfl
  · have hlk : l = j + k := by omega
    subst hlk
    exact case_i_eq_zero n j k
  · have hlk : k = l := by omega
    subst hlk
    exact case_i_eq_j n i k
  · by_cases hi0 : i = 0
    · subst hi0
      have hlk : l = j + k := by omega
      subst hlk
      exact case_i_eq_zero 6 j k
    · by_cases hij' : i = j
      · subst hij'
        have hlk : k = l := by omega
        subst hlk
        exact case_i_eq_j 6 i k
      · have hi1 : i = 1 := by omega
        have hj2 : j = 2 := by omega
        have hk2 : k = 2 := by omega
        have hl3 : l = 3 := by omega
        subst hi1 hj2 hk2 hl3
        exact case_n6
