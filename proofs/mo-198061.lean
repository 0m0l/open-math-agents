import OMAStatements.S_mo_198061

/-!
# SL(3, Z) contains no subgroup isomorphic to F_2 x F_2

We prove `OMA.S_mo_198061.main`: there is no injective homomorphism from
`FreeGroup (Fin 2) × FreeGroup (Fin 2)` into `Matrix.SpecialLinearGroup (Fin 3) ℤ`.

Suppose such `f` existed, giving commuting injective representations `φ₁, φ₂` of `F₂` in
`End_ℂ(ℂ^3)`. Analyzing `φ₁`-invariant subspaces of `ℂ^3` yields a contradiction:
- If `φ₁` leaves a complete flag `0 < V₁ < V₂ < ℂ^3` invariant, then `φ₁` is solvable of
  derived length at most 3, contradicting injectivity on `F₂`.
- Otherwise, either `ℂ^3` is `φ₁`-irreducible (so `φ₂` acts by scalars via Schur's lemma),
  or `φ₁` has a `2`-dim irreducible invariant subspace `W` (every `φ₂(y)` preserves `W` by
  dimension counting and acts by scalars on `W` and `ℂ^3 / W`), or `φ₁` has a `1`-dim
  invariant subspace `L` with `ℂ^3 / L` irreducible (every `φ₂(y)` preserves `L` and acts
  by scalars on `L` and `ℂ^3 / L`). In each case `φ₂` has derived length at most 2,
  contradicting injectivity of `φ₂`.
-/

namespace OMA.P_mo_198061

private abbrev V := Fin 3 → ℂ

private def commG {G : Type*} [Group G] (u v : G) : G :=
  u * v * u⁻¹ * v⁻¹

private def d3 {G : Type*} [Group G] (a b : G) : G :=
  commG (commG (commG a b) (commG a b⁻¹)) (commG (commG a⁻¹ b) (commG a⁻¹ b⁻¹))

private lemma map_commG {G H : Type*} [Group G] [Group H] (ψ : G →* H) (u v : G) :
    ψ (commG u v) = commG (ψ u) (ψ v) := by
  simp [commG]

private lemma map_d3 {G H : Type*} [Group G] [Group H] (ψ : G →* H) (a b : G) :
    ψ (d3 a b) = d3 (ψ a) (ψ b) := by
  simp [d3, map_commG]

private def w₀ : FreeGroup (Fin 2) :=
  d3 (FreeGroup.of 0) (FreeGroup.of 1)

private def mkPerm5 (f g : Fin 5 → Fin 5)
    (h1 : ∀ i, f (g i) = i := by decide) (h2 : ∀ i, g (f i) = i := by decide) :
    Equiv.Perm (Fin 5) :=
  ⟨f, g, h2, h1⟩

private lemma w0_ne_one : w₀ ≠ 1 := by
  let s0 := mkPerm5 ![1, 2, 3, 4, 0] ![4, 0, 1, 2, 3]
  let s1 := mkPerm5 ![1, 2, 0, 3, 4] ![2, 0, 1, 3, 4]
  let c1 := mkPerm5 ![3, 0, 2, 1, 4] ![1, 3, 2, 0, 4]
  let c2 := mkPerm5 ![3, 1, 0, 2, 4] ![2, 1, 3, 0, 4]
  let c3 := mkPerm5 ![2, 1, 4, 3, 0] ![4, 1, 0, 3, 2]
  let c4 := mkPerm5 ![0, 2, 4, 3, 1] ![0, 4, 1, 3, 2]
  let d1 := mkPerm5 ![3, 2, 1, 0, 4] ![3, 2, 1, 0, 4]
  let d2 := mkPerm5 ![1, 0, 4, 3, 2] ![1, 0, 4, 3, 2]
  have hc1 : commG s0 s1 = c1 := by ext i; fin_cases i <;> decide
  have hc2 : commG s0 s1⁻¹ = c2 := by ext i; fin_cases i <;> decide
  have hc3 : commG s0⁻¹ s1 = c3 := by ext i; fin_cases i <;> decide
  have hc4 : commG s0⁻¹ s1⁻¹ = c4 := by ext i; fin_cases i <;> decide
  have hd1 : commG c1 c2 = d1 := by ext i; fin_cases i <;> decide
  have hd2 : commG c3 c4 = d2 := by ext i; fin_cases i <;> decide
  let hhom : FreeGroup (Fin 2) →* Equiv.Perm (Fin 5) :=
    FreeGroup.lift (fun i => if i = 0 then s0 else s1)
  have h0 : hhom (FreeGroup.of 0) = s0 := by simp [hhom]
  have h1 : hhom (FreeGroup.of 1) = s1 := by simp [hhom]
  have hval : hhom w₀ = commG d1 d2 := by
    dsimp [w₀]
    rw [map_d3]
    dsimp only [d3]
    rw [h0, h1, hc1, hc2, hc3, hc4, hd1, hd2]
  have hne : (commG d1 d2) 0 ≠ 0 := by decide
  intro h1
  apply hne
  have h0 := congrArg hhom h1
  rw [hval, map_one] at h0
  simp [h0]

private noncomputable def slToEnd :
    Matrix.SpecialLinearGroup (Fin 3) ℤ →* Module.End ℂ V where
  toFun A := Matrix.toLin' (A.1.map (Int.castRingHom ℂ))
  map_one' := by
    change Matrix.toLin' ((1 : Matrix (Fin 3) (Fin 3) ℤ).map (Int.castRingHom ℂ)) = 1
    have hmap : (1 : Matrix (Fin 3) (Fin 3) ℤ).map (Int.castRingHom ℂ) = 1 := by
      ext i j
      simp [Matrix.one_apply]
    rw [hmap, Matrix.toLin'_one]
    rfl
  map_mul' A B := by
    change Matrix.toLin' ((A.1 * B.1).map (Int.castRingHom ℂ)) =
      Matrix.toLin' (A.1.map (Int.castRingHom ℂ)) *
      Matrix.toLin' (B.1.map (Int.castRingHom ℂ))
    have hmap : (A.1 * B.1).map (Int.castRingHom ℂ) =
        A.1.map (Int.castRingHom ℂ) * B.1.map (Int.castRingHom ℂ) := by
      ext i j
      simp [Matrix.mul_apply]
    rw [hmap, Matrix.toLin'_mul]
    rfl

private lemma slToEnd_injective : Function.Injective slToEnd := by
  intro A B hAB
  have hlin : Matrix.toLin' (A.1.map (Int.castRingHom ℂ)) =
      Matrix.toLin' (B.1.map (Int.castRingHom ℂ)) := hAB
  have hmat := Matrix.toLin'.injective hlin
  ext i j
  have hij := congr_fun (congr_fun hmat i) j
  simpa using Int.cast_injective hij

private lemma linear_comm_of_fix_sub {E : Type*} [AddCommGroup E] [Module ℂ E]
    (W : Submodule ℂ E) (X Y : Module.End ℂ E)
    (hX1 : ∀ w ∈ W, X w = w) (hX2 : ∀ v, X v - v ∈ W)
    (hY1 : ∀ w ∈ W, Y w = w) (hY2 : ∀ v, Y v - v ∈ W) :
    X * Y = Y * X := by
  ext v
  have hXY : X (Y v) = X v + (Y v - v) := by
    have h1 : Y v = v + (Y v - v) := by abel
    conv_lhs => rw [h1, map_add, hX1 _ (hY2 v)]
  have hYX : Y (X v) = Y v + (X v - v) := by
    have h1 : X v = v + (X v - v) := by abel
    conv_lhs => rw [h1, map_add, hY1 _ (hX2 v)]
  change X (Y v) = Y (X v)
  rw [hXY, hYX]
  abel

private lemma end_finrank_one_scalar {E : Type*} [AddCommGroup E] [Module ℂ E]
    [Module.Finite ℂ E] (hdim : Module.finrank ℂ E = 1) (T : Module.End ℂ E) :
    ∃ α : ℂ, ∀ x : E, T x = α • x := by
  have : Nontrivial E := (Module.finrank_pos_iff (R := ℂ)).mp (by omega)
  obtain ⟨e, he0⟩ := exists_ne (0 : E)
  have hspan : Submodule.span ℂ {e} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton he0, hdim]
  have hmem : T e ∈ Submodule.span ℂ {e} := hspan ▸ Submodule.mem_top
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hmem
  refine ⟨α, fun x => ?_⟩
  have hx : x ∈ Submodule.span ℂ {e} := hspan ▸ Submodule.mem_top
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [map_smul, ← hα, smul_comm]

private lemma inv_of_hom {G E : Type*} [Group G] [AddCommGroup E] [Module ℂ E]
    (ψ : G →* Module.End ℂ E) (g : G) :
    ψ g * ψ g⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

private lemma inv_of_hom' {G E : Type*} [Group G] [AddCommGroup E] [Module ℂ E]
    (ψ : G →* Module.End ℂ E) (g : G) :
    ψ g⁻¹ * ψ g = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

private lemma sub_scalar_mul {E : Type*} [AddCommGroup E] [Module ℂ E]
    (W : Submodule ℂ E) (A B : Module.End ℂ E) (α β : ℂ)
    (hAW : ∀ w ∈ W, A w ∈ W)
    (hA : ∀ v, A v - α • v ∈ W) (hB : ∀ v, B v - β • v ∈ W) :
    ∀ v, (A * B) v - (α * β) • v ∈ W := by
  intro v
  have h1 : (A * B) v - (α * β) • v = A (B v - β • v) + β • (A v - α • v) := by
    change A (B v) - (α * β) • v = A (B v - β • v) + β • (A v - α • v)
    rw [map_sub, map_smul, smul_sub, smul_smul, mul_comm β α]
    abel
  rw [h1]
  exact W.add_mem (hAW _ (hB v)) (W.smul_mem β (hA v))

private lemma scalar_inv_eq {E : Type*} [AddCommGroup E] [Module ℂ E]
    (W : Submodule ℂ E) (hW_ne : W ≠ ⊤)
    (A B : Module.End ℂ E) (hAB : A * B = 1)
    (α β : ℂ) (hAW : ∀ w ∈ W, A w ∈ W)
    (hA : ∀ v, A v - α • v ∈ W) (hB : ∀ v, B v - β • v ∈ W) :
    α * β = 1 := by
  have h := sub_scalar_mul W A B α β hAW hA hB
  have hv0 : ∃ v₀ : E, v₀ ∉ W := by
    by_contra hall
    push Not at hall
    exact hW_ne (Submodule.eq_top_iff'.mpr hall)
  obtain ⟨v₀, hv₀⟩ := hv0
  have hmem := h v₀
  rw [hAB, Module.End.one_apply] at hmem
  have hsmul : (1 - α * β) • v₀ ∈ W := by
    simpa [sub_smul] using hmem
  by_contra hne
  have hne0 : (1 - α * β : ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hv0W : v₀ ∈ W := by
    have := W.smul_mem (1 - α * β)⁻¹ hsmul
    rwa [smul_smul, inv_mul_cancel₀ hne0, one_smul] at this
  exact hv₀ hv0W

private lemma fix_sub_of_scalars {E : Type*} [AddCommGroup E] [Module ℂ E]
    (ψ : FreeGroup (Fin 2) →* Module.End ℂ E)
    (W : Submodule ℂ E)
    (hscal_sub : ∀ g, ∃ α : ℂ, ∀ w ∈ W, ψ g w = α • w)
    (u v : FreeGroup (Fin 2)) :
    ∀ w ∈ W, ψ (commG u v) w = w := by
  obtain ⟨αu, hαu⟩ := hscal_sub u
  obtain ⟨αui, hαui⟩ := hscal_sub u⁻¹
  obtain ⟨αv, hαv⟩ := hscal_sub v
  obtain ⟨αvi, hαvi⟩ := hscal_sub v⁻¹
  intro w hw
  have hsu : αu • αui • w = w := by
    have h := congrArg (fun T : Module.End ℂ E => T w) (inv_of_hom ψ u)
    change ψ u (ψ u⁻¹ w) = w at h
    rw [hαui w hw, map_smul, hαu w hw] at h
    simpa only [smul_smul, mul_comm αu αui] using h
  have hsv : αv • αvi • w = w := by
    have h := congrArg (fun T : Module.End ℂ E => T w) (inv_of_hom ψ v)
    change ψ v (ψ v⁻¹ w) = w at h
    rw [hαvi w hw, map_smul, hαv w hw] at h
    simpa only [smul_smul, mul_comm αv αvi] using h
  unfold commG
  simp only [map_mul, Module.End.mul_apply]
  rw [hαvi w hw, map_smul, map_smul, hαui w hw, map_smul, map_smul,
    hαv w hw, map_smul, map_smul, hαu w hw]
  calc
    αvi • αui • αv • αu • w = αv • αvi • (αu • αui • w) := by
      simp only [smul_smul]; ring_nf
    _ = w := by rw [hsu, hsv]

private lemma fix_quot_of_scalars {E : Type*} [AddCommGroup E] [Module ℂ E]
    (ψ : FreeGroup (Fin 2) →* Module.End ℂ E)
    (W : Submodule ℂ E) (hW_ne_top : W ≠ ⊤)
    (hinv : ∀ g, ∀ w ∈ W, ψ g w ∈ W)
    (hscal_quot : ∀ g, ∃ γ : ℂ, ∀ v, ψ g v - γ • v ∈ W)
    (u v : FreeGroup (Fin 2)) :
    ∀ x, ψ (commG u v) x - x ∈ W := by
  obtain ⟨γu, hγu⟩ := hscal_quot u
  obtain ⟨γui, hγui⟩ := hscal_quot u⁻¹
  obtain ⟨γv, hγv⟩ := hscal_quot v
  obtain ⟨γvi, hγvi⟩ := hscal_quot v⁻¹
  have hu1 : γu * γui = 1 :=
    scalar_inv_eq W hW_ne_top (ψ u) (ψ u⁻¹) (inv_of_hom ψ u) γu γui (hinv u) hγu hγui
  have hv1 : γv * γvi = 1 :=
    scalar_inv_eq W hW_ne_top (ψ v) (ψ v⁻¹) (inv_of_hom ψ v) γv γvi (hinv v) hγv hγvi
  intro x
  have h12 := sub_scalar_mul W (ψ u) (ψ v) γu γv (hinv u) hγu hγv
  have h123 := sub_scalar_mul W (ψ u * ψ v) (ψ u⁻¹) (γu * γv) γui
    (fun w hw => hinv u _ (hinv v w hw)) h12 hγui
  have h1234 := sub_scalar_mul W (ψ u * ψ v * ψ u⁻¹) (ψ v⁻¹)
    (γu * γv * γui) γvi
    (fun w hw => hinv u _ (hinv v _ (hinv u⁻¹ w hw))) h123 hγvi
  have hmul : (γu * γv * γui) * γvi = 1 := by
    calc
      γu * γv * γui * γvi = (γu * γui) * (γv * γvi) := by ring
      _ = 1 * 1 := by rw [hu1, hv1]
      _ = 1 := one_mul 1
  simpa [commG, map_mul, hmul] using h1234 x

private lemma derived2_eq_one_of_scalars {E : Type*} [AddCommGroup E] [Module ℂ E]
    (ψ : FreeGroup (Fin 2) →* Module.End ℂ E)
    (W : Submodule ℂ E) (hW_ne_top : W ≠ ⊤)
    (hinv : ∀ g, ∀ w ∈ W, ψ g w ∈ W)
    (hscal_sub : ∀ g, ∃ α : ℂ, ∀ w ∈ W, ψ g w = α • w)
    (hscal_quot : ∀ g, ∃ γ : ℂ, ∀ v, ψ g v - γ • v ∈ W)
    (u1 v1 u2 v2 : FreeGroup (Fin 2)) :
    ψ (commG (commG u1 v1) (commG u2 v2)) = 1 := by
  have hcomm := linear_comm_of_fix_sub W (ψ (commG u1 v1)) (ψ (commG u2 v2))
    (fix_sub_of_scalars ψ W hscal_sub u1 v1)
    (fix_quot_of_scalars ψ W hW_ne_top hinv hscal_quot u1 v1)
    (fix_sub_of_scalars ψ W hscal_sub u2 v2)
    (fix_quot_of_scalars ψ W hW_ne_top hinv hscal_quot u2 v2)
  set g1 := commG u1 v1
  set g2 := commG u2 v2
  show ψ (g1 * g2 * g1⁻¹ * g2⁻¹) = 1
  simp only [map_mul]
  calc
    ψ g1 * ψ g2 * ψ g1⁻¹ * ψ g2⁻¹
      = ψ g2 * (ψ g1 * ψ g1⁻¹) * ψ g2⁻¹ := by rw [hcomm]; simp only [mul_assoc]
    _ = ψ g2 * ψ g2⁻¹ := by rw [inv_of_hom ψ g1, mul_one]
    _ = 1 := inv_of_hom ψ g2

private lemma w0_eq_one_of_derived2 {E : Type*} [AddCommGroup E] [Module ℂ E]
    (ψ : FreeGroup (Fin 2) →* Module.End ℂ E)
    (hder2 : ∀ u1 v1 u2 v2 : FreeGroup (Fin 2),
      ψ (commG (commG u1 v1) (commG u2 v2)) = 1) :
    ψ w₀ = 1 := by
  unfold w₀ d3
  set a : FreeGroup (Fin 2) := FreeGroup.of 0
  set b : FreeGroup (Fin 2) := FreeGroup.of 1
  set d1 := commG (commG a b) (commG a b⁻¹)
  set d2 := commG (commG a⁻¹ b) (commG a⁻¹ b⁻¹)
  have h1 : ψ d1 = 1 := hder2 a b a b⁻¹
  have h2 : ψ d2 = 1 := hder2 a⁻¹ b a⁻¹ b⁻¹
  have hi1 : ψ d1⁻¹ = 1 := by
    have hm := inv_of_hom ψ d1
    rwa [h1, one_mul] at hm
  have hi2 : ψ d2⁻¹ = 1 := by
    have hm := inv_of_hom ψ d2
    rwa [h2, one_mul] at hm
  change ψ (d1 * d2 * d1⁻¹ * d2⁻¹) = 1
  simp only [map_mul, h1, h2, hi1, hi2, mul_one]

private lemma w0_eq_one_of_flag
    (ψ : FreeGroup (Fin 2) →* Module.End ℂ V)
    (V1 V2 : Submodule ℂ V)
    (hV1_dim : Module.finrank ℂ V1 = 1)
    (hV2_dim : Module.finrank ℂ V2 = 2)
    (hV12 : V1 ≤ V2)
    (hV1_inv : ∀ g, ∀ w ∈ V1, ψ g w ∈ V1)
    (hV2_inv : ∀ g, ∀ w ∈ V2, ψ g w ∈ V2) :
    ψ w₀ = 1 := by
  have hV2_ne_top : V2 ≠ ⊤ := by
    intro htop
    have hfin : Module.finrank ℂ V2 = Module.finrank ℂ (⊤ : Submodule ℂ V) := by rw [htop]
    rw [hV2_dim, finrank_top, Module.finrank_fin_fun] at hfin
    omega
  have hV1_sub_dim : Module.finrank ℂ (V1.comap V2.subtype) = 1 := by
    let hiso : (V1.comap V2.subtype) ≃ₗ[ℂ] V1 :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun y => ⟨⟨y.1, hV12 y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [hiso.finrank_eq, hV1_dim]
  have hV1_ne_V2 : (V1.comap V2.subtype) ≠ ⊤ := by
    intro htop
    have hfin : Module.finrank ℂ (V1.comap V2.subtype) = Module.finrank ℂ (⊤ : Submodule ℂ V2) := by
      rw [htop]
    rw [hV1_sub_dim, finrank_top, hV2_dim] at hfin
    omega
  have hquot2_dim : Module.finrank ℂ (V ⧸ V2) = 1 := by
    have hadd := Submodule.finrank_quotient_add_finrank V2
    rw [hV2_dim, Module.finrank_fin_fun] at hadd
    omega
  have hquot12_dim : Module.finrank ℂ (V2 ⧸ V1.comap V2.subtype) = 1 := by
    have hadd := Submodule.finrank_quotient_add_finrank (V1.comap V2.subtype)
    rw [hV1_sub_dim, hV2_dim] at hadd
    omega
  let ψ2 : FreeGroup (Fin 2) →* Module.End ℂ V2 :=
    { toFun := fun g => (ψ g).restrict (hV2_inv g)
      map_one' := by ext y; simp
      map_mul' := fun _ _ => by ext y; simp }
  have hinv12 : ∀ g, ∀ w ∈ V1.comap V2.subtype, ψ2 g w ∈ V1.comap V2.subtype :=
    fun g w hw => hV1_inv g w.1 hw
  have hscal1 : ∀ g, ∃ α : ℂ, ∀ w ∈ V1.comap V2.subtype, ψ2 g w = α • w := by
    intro g
    let Tg : Module.End ℂ V1 := (ψ g).restrict (hV1_inv g)
    obtain ⟨α, hα⟩ := end_finrank_one_scalar hV1_dim Tg
    refine ⟨α, fun w hw => ?_⟩
    apply Subtype.ext
    simpa [ψ2, Tg] using congrArg Subtype.val (hα ⟨w.1, hw⟩)
  have hscal12 : ∀ g, ∃ γ : ℂ, ∀ y : V2, ψ2 g y - γ • y ∈ V1.comap V2.subtype := by
    intro g
    let Qg : Module.End ℂ (V2 ⧸ V1.comap V2.subtype) :=
      (V1.comap V2.subtype).mapQ (V1.comap V2.subtype) (ψ2 g) (hinv12 g)
    obtain ⟨γ, hγ⟩ := end_finrank_one_scalar hquot12_dim Qg
    refine ⟨γ, fun y => ?_⟩
    have hq := hγ ((V1.comap V2.subtype).mkQ y)
    change (V1.comap V2.subtype).mkQ (ψ2 g y) = γ • (V1.comap V2.subtype).mkQ y at hq
    rw [← map_smul, ← sub_eq_zero, ← map_sub] at hq
    exact (Submodule.Quotient.mk_eq_zero _).mp hq
  have hder2_V2 : ∀ (u1 v1 u2 v2 : FreeGroup (Fin 2)) (y : V2),
      ψ (commG (commG u1 v1) (commG u2 v2)) y = y := by
    intro u1 v1 u2 v2 y
    have heq := derived2_eq_one_of_scalars ψ2 (V1.comap V2.subtype) hV1_ne_V2
      hinv12 hscal1 hscal12 u1 v1 u2 v2
    have hy := congrArg (fun T : Module.End ℂ V2 => T y) heq
    exact congrArg Subtype.val hy
  have hscal2 : ∀ g, ∃ γ : ℂ, ∀ v : V, ψ g v - γ • v ∈ V2 := by
    intro g
    let Qg : Module.End ℂ (V ⧸ V2) := V2.mapQ V2 (ψ g) (hV2_inv g)
    obtain ⟨γ, hγ⟩ := end_finrank_one_scalar hquot2_dim Qg
    refine ⟨γ, fun v => ?_⟩
    have hq := hγ (V2.mkQ v)
    change V2.mkQ (ψ g v) = γ • V2.mkQ v at hq
    rw [← map_smul, ← sub_eq_zero, ← map_sub] at hq
    exact (Submodule.Quotient.mk_eq_zero _).mp hq
  set a : FreeGroup (Fin 2) := FreeGroup.of 0
  set b : FreeGroup (Fin 2) := FreeGroup.of 1
  set d1 := commG (commG a b) (commG a b⁻¹)
  set d2 := commG (commG a⁻¹ b) (commG a⁻¹ b⁻¹)
  have hcomm := linear_comm_of_fix_sub V2 (ψ d1) (ψ d2)
    (fun w hw => hder2_V2 _ _ _ _ ⟨w, hw⟩)
    (fix_quot_of_scalars ψ V2 hV2_ne_top hV2_inv hscal2 _ _)
    (fun w hw => hder2_V2 _ _ _ _ ⟨w, hw⟩)
    (fix_quot_of_scalars ψ V2 hV2_ne_top hV2_inv hscal2 _ _)
  change ψ (commG d1 d2) = 1
  unfold commG
  simp only [map_mul]
  calc
    ψ d1 * ψ d2 * ψ d1⁻¹ * ψ d2⁻¹
      = ψ d2 * (ψ d1 * ψ d1⁻¹) * ψ d2⁻¹ := by rw [hcomm]; simp only [mul_assoc]
    _ = ψ d2 * ψ d2⁻¹ := by rw [inv_of_hom ψ d1, mul_one]
    _ = 1 := inv_of_hom ψ d2

private def IsInv (ψ : FreeGroup (Fin 2) →* Module.End ℂ V) (W : Submodule ℂ V) : Prop :=
  ∀ x, ∀ w ∈ W, ψ x w ∈ W

private lemma isInv_map_of_commute
    (φ₁ : FreeGroup (Fin 2) →* Module.End ℂ V)
    (W : Submodule ℂ V) (hW : IsInv φ₁ W)
    (B : Module.End ℂ V) (hB : ∀ x, φ₁ x * B = B * φ₁ x) :
    IsInv φ₁ (W.map B) := by
  intro x y hy
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hy
  rw [← Module.End.mul_apply, hB x, Module.End.mul_apply]
  exact Submodule.mem_map_of_mem (hW x w hw)

private lemma finrank_map_of_hom
    (ψ : FreeGroup (Fin 2) →* Module.End ℂ V) (y : FreeGroup (Fin 2))
    (W : Submodule ℂ V) :
    Module.finrank ℂ (W.map (ψ y)) = Module.finrank ℂ W := by
  let e : W ≃ₗ[ℂ] W.map (ψ y) :=
    { toFun := fun w => ⟨ψ y w.1, Submodule.mem_map_of_mem w.2⟩
      invFun := fun z =>
        ⟨ψ y⁻¹ z.1, by
          obtain ⟨w, hw, hzw⟩ := Submodule.mem_map.mp z.2
          rw [← hzw, ← Module.End.mul_apply, inv_of_hom' ψ y, Module.End.one_apply]
          exact hw⟩
      left_inv := fun w => by
        apply Subtype.ext
        change (ψ y⁻¹ * ψ y) w.1 = w.1
        rw [inv_of_hom' ψ y, Module.End.one_apply]
      right_inv := fun z => by
        apply Subtype.ext
        change (ψ y * ψ y⁻¹) z.1 = z.1
        rw [inv_of_hom ψ y, Module.End.one_apply]
      map_add' := fun a b => by
        apply Subtype.ext
        simp
      map_smul' := fun c a => by
        apply Subtype.ext
        simp }
  exact e.symm.finrank_eq

private lemma nontrivial_of_ne_bot {E : Type*} [AddCommGroup E] [Module ℂ E]
    {W : Submodule ℂ E} (hW : W ≠ ⊥) : Nontrivial W := by
  rw [Submodule.ne_bot_iff] at hW
  obtain ⟨w, hw, hw0⟩ := hW
  exact ⟨⟨⟨w, hw⟩, 0, fun h => hw0 (congrArg Subtype.val h)⟩⟩

private lemma eigenspace_inv
    (φ₁ : FreeGroup (Fin 2) →* Module.End ℂ V)
    (W : Submodule ℂ V) (hW_ne : W ≠ ⊥) (hW_inv : IsInv φ₁ W)
    (B : Module.End ℂ V) (hB_comm : ∀ x, φ₁ x * B = B * φ₁ x)
    (hBW : ∀ w ∈ W, B w ∈ W) :
    ∃ (E : Submodule ℂ V) (μ : ℂ),
      E ≤ W ∧ E ≠ ⊥ ∧ IsInv φ₁ E ∧ ∀ w ∈ E, B w = μ • w := by
  have : Nontrivial W := nontrivial_of_ne_bot hW_ne
  let BW : Module.End ℂ W := B.restrict hBW
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue BW
  have hne : BW.eigenspace μ ≠ ⊥ := hμ
  let E : Submodule ℂ V := (BW.eigenspace μ).map W.subtype
  refine ⟨E, μ, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨w, _, rfl⟩ := Submodule.mem_map.mp hz
    exact w.2
  · rw [Submodule.ne_bot_iff] at hne ⊢
    obtain ⟨w, hw_mem, hw_ne⟩ := hne
    refine ⟨w.1, Submodule.mem_map_of_mem hw_mem, ?_⟩
    intro h0
    exact hw_ne (Subtype.ext h0)
  · intro x z hz
    obtain ⟨w, hw_mem, rfl⟩ := Submodule.mem_map.mp hz
    have heig : B w.1 = μ • w.1 :=
      congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hw_mem)
    have hxw : φ₁ x w.1 ∈ W := hW_inv x w.1 w.2
    refine Submodule.mem_map.mpr ⟨⟨φ₁ x w.1, hxw⟩, ?_, rfl⟩
    rw [Module.End.mem_eigenspace_iff]
    apply Subtype.ext
    change B (φ₁ x w.1) = μ • φ₁ x w.1
    rw [← Module.End.mul_apply, ← hB_comm x, Module.End.mul_apply, heig, map_smul]
  · intro z hz
    obtain ⟨w, hw_mem, rfl⟩ := Submodule.mem_map.mp hz
    exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hw_mem)

private lemma contradiction_of_commuting_free_reps
    (φ₁ φ₂ : FreeGroup (Fin 2) →* Module.End ℂ V)
    (hφ₁_inj : Function.Injective φ₁) (hφ₂_inj : Function.Injective φ₂)
    (hcomm : ∀ x y, φ₁ x * φ₂ y = φ₂ y * φ₁ x) :
    False := by
  by_cases h1 : ∃ V1 : Submodule ℂ V, IsInv φ₁ V1 ∧ Module.finrank ℂ V1 = 1
  · obtain ⟨V1, hV1_inv, hV1_dim⟩ := h1
    by_cases h12 : ∃ V2 : Submodule ℂ V, IsInv φ₁ V2 ∧ Module.finrank ℂ V2 = 2 ∧ V1 ≤ V2
    · obtain ⟨V2, hV2_inv, hV2_dim, hV1_le_V2⟩ := h12
      have hw1 : φ₁ w₀ = 1 := w0_eq_one_of_flag φ₁ V1 V2 hV1_dim hV2_dim hV1_le_V2 hV1_inv hV2_inv
      exact w0_ne_one (hφ₁_inj (hw1.trans (map_one φ₁).symm))
    · have hV1_inv2 : ∀ y, ∀ w ∈ V1, φ₂ y w ∈ V1 := by
        intro y
        have hmap_inv : IsInv φ₁ (V1.map (φ₂ y)) :=
          isInv_map_of_commute φ₁ V1 hV1_inv (φ₂ y) (fun x => hcomm x y)
        have hmap_dim : Module.finrank ℂ (V1.map (φ₂ y)) = 1 := by
          rw [finrank_map_of_hom φ₂ y V1, hV1_dim]
        by_contra hnot
        have hne : V1.map (φ₂ y) ≠ V1 := by
          intro heq
          apply hnot
          intro w hw
          rw [← heq]
          exact Submodule.mem_map_of_mem hw
        have hinf_lt : V1 ⊓ V1.map (φ₂ y) < V1 := by
          refine lt_of_le_of_ne inf_le_left ?_
          intro heq
          have hle : V1 ≤ V1.map (φ₂ y) := le_trans (le_of_eq heq.symm) inf_le_right
          exact hne (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
        have hinf_dim : Module.finrank ℂ ↥(V1 ⊓ V1.map (φ₂ y)) = 0 := by
          have := Submodule.finrank_lt_finrank_of_lt hinf_lt
          omega
        have hsup_dim : Module.finrank ℂ ↥(V1 ⊔ V1.map (φ₂ y)) = 2 := by
          have hadd := Submodule.finrank_sup_add_finrank_inf_eq V1 (V1.map (φ₂ y))
          omega
        have hsup_inv : IsInv φ₁ (V1 ⊔ V1.map (φ₂ y)) := by
          intro x z hz
          obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
          rw [map_add]
          exact Submodule.add_mem _
            (Submodule.mem_sup_left (hV1_inv x a ha))
            (Submodule.mem_sup_right (hmap_inv x b hb))
        exact h12 ⟨V1 ⊔ V1.map (φ₂ y), hsup_inv, hsup_dim, le_sup_left⟩
      have hV1_ne_top : V1 ≠ ⊤ := by
        intro htop
        have hfin : Module.finrank ℂ V1 = Module.finrank ℂ (⊤ : Submodule ℂ V) := by rw [htop]
        rw [hV1_dim, finrank_top, Module.finrank_fin_fun] at hfin
        omega
      have hscal_sub : ∀ y, ∃ α : ℂ, ∀ w ∈ V1, φ₂ y w = α • w := by
        intro y
        let Ty : Module.End ℂ V1 := (φ₂ y).restrict (hV1_inv2 y)
        obtain ⟨α, hα⟩ := end_finrank_one_scalar hV1_dim Ty
        refine ⟨α, fun w hw => ?_⟩
        exact congrArg Subtype.val (hα ⟨w, hw⟩)
      have hquot_dim : Module.finrank ℂ (V ⧸ V1) = 2 := by
        have hadd := Submodule.finrank_quotient_add_finrank V1
        rw [hV1_dim, Module.finrank_fin_fun] at hadd
        omega
      have hscal_quot : ∀ y, ∃ γ : ℂ, ∀ v : V, φ₂ y v - γ • v ∈ V1 := by
        intro y
        have hQ_nontriv : Nontrivial (V ⧸ V1) :=
          (Module.finrank_pos_iff (R := ℂ)).mp (by omega)
        let By : Module.End ℂ (V ⧸ V1) := V1.mapQ V1 (φ₂ y) (hV1_inv2 y)
        obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue By
        let Kbar : Submodule ℂ (V ⧸ V1) := By.eigenspace μ
        have hKbar_ne : Kbar ≠ ⊥ := hμ
        let K : Submodule ℂ V := Kbar.comap V1.mkQ
        have hV1_le_K : V1 ≤ K := fun w hw => by
          change V1.mkQ w ∈ Kbar
          have hz : V1.mkQ w = 0 := (Submodule.Quotient.mk_eq_zero V1).mpr hw
          rw [hz]
          exact Kbar.zero_mem
        have hK_gt : V1 < K := by
          refine lt_of_le_of_ne hV1_le_K ?_
          intro heq
          rw [Submodule.ne_bot_iff] at hKbar_ne
          obtain ⟨q, hq_mem, hq_ne⟩ := hKbar_ne
          obtain ⟨v, rfl⟩ := V1.mkQ_surjective q
          have hvK : v ∈ K := hq_mem
          rw [← heq] at hvK
          exact hq_ne ((Submodule.Quotient.mk_eq_zero V1).mpr hvK)
        have hK_inv : IsInv φ₁ K := by
          intro x v hv
          show V1.mkQ (φ₁ x v) ∈ Kbar
          rw [Module.End.mem_eigenspace_iff]
          have hv_eig : By (V1.mkQ v) = μ • V1.mkQ v := Module.End.mem_eigenspace_iff.mp hv
          let Ax : Module.End ℂ (V ⧸ V1) := V1.mapQ V1 (φ₁ x) (hV1_inv x)
          have hAxBy : Ax * By = By * Ax := by
            apply LinearMap.ext
            intro q
            obtain ⟨u, rfl⟩ := V1.mkQ_surjective q
            change V1.mkQ (φ₁ x (φ₂ y u)) = V1.mkQ (φ₂ y (φ₁ x u))
            rw [← Module.End.mul_apply, hcomm x y, Module.End.mul_apply]
          have h1 : By (V1.mkQ (φ₁ x v)) = (By * Ax) (V1.mkQ v) := rfl
          rw [h1, ← hAxBy, Module.End.mul_apply]
          change Ax (By (V1.mkQ v)) = μ • V1.mkQ (φ₁ x v)
          rw [hv_eig, map_smul]
          rfl
        have hK_dim_gt : 1 < Module.finrank ℂ K := by
          have := Submodule.finrank_lt_finrank_of_lt hK_gt
          omega
        have hK_dim_le : Module.finrank ℂ K ≤ 3 := by
          have := Submodule.finrank_le K
          rwa [Module.finrank_fin_fun] at this
        have hK_dim_ne2 : Module.finrank ℂ K ≠ 2 := fun h2 =>
          h12 ⟨K, hK_inv, h2, hV1_le_K⟩
        have hK_top : K = ⊤ := Submodule.eq_top_of_finrank_eq (by
          rw [Module.finrank_fin_fun]; omega)
        refine ⟨μ, fun v => ?_⟩
        have hv : v ∈ K := hK_top ▸ Submodule.mem_top
        have hq : By (V1.mkQ v) = μ • V1.mkQ v := Module.End.mem_eigenspace_iff.mp hv
        change V1.mkQ (φ₂ y v) = μ • V1.mkQ v at hq
        rw [← map_smul, ← sub_eq_zero, ← map_sub] at hq
        exact (Submodule.Quotient.mk_eq_zero _).mp hq
      have hw2 : φ₂ w₀ = 1 :=
        w0_eq_one_of_derived2 φ₂ (derived2_eq_one_of_scalars φ₂ V1 hV1_ne_top
          hV1_inv2 hscal_sub hscal_quot)
      exact w0_ne_one (hφ₂_inj (hw2.trans (map_one φ₂).symm))
  · by_cases h2 : ∃ W : Submodule ℂ V, IsInv φ₁ W ∧ Module.finrank ℂ W = 2
    · obtain ⟨W, hW_inv, hW_dim⟩ := h2
      have hW_inv2 : ∀ y, ∀ w ∈ W, φ₂ y w ∈ W := by
        intro y
        have hmap_inv : IsInv φ₁ (W.map (φ₂ y)) :=
          isInv_map_of_commute φ₁ W hW_inv (φ₂ y) (fun x => hcomm x y)
        have hmap_dim : Module.finrank ℂ (W.map (φ₂ y)) = 2 := by
          rw [finrank_map_of_hom φ₂ y W, hW_dim]
        have hinf_inv : IsInv φ₁ (W ⊓ W.map (φ₂ y)) :=
          fun x z hz => ⟨hW_inv x z hz.1, hmap_inv x z hz.2⟩
        have hsup_le : Module.finrank ℂ ↥(W ⊔ W.map (φ₂ y)) ≤ 3 := by
          have := Submodule.finrank_le (W ⊔ W.map (φ₂ y))
          rwa [Module.finrank_fin_fun] at this
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq W (W.map (φ₂ y))
        have hinf_ge1 : 1 ≤ Module.finrank ℂ ↥(W ⊓ W.map (φ₂ y)) := by omega
        have hinf_le2 : Module.finrank ℂ ↥(W ⊓ W.map (φ₂ y)) ≤ 2 := by
          have := Submodule.finrank_mono (inf_le_left : W ⊓ W.map (φ₂ y) ≤ W)
          omega
        have hinf_ne1 : Module.finrank ℂ ↥(W ⊓ W.map (φ₂ y)) ≠ 1 := fun heq1 =>
          h1 ⟨W ⊓ W.map (φ₂ y), hinf_inv, heq1⟩
        have hinf_eq2 : Module.finrank ℂ ↥(W ⊓ W.map (φ₂ y)) = 2 := by omega
        have hinf_eq_W : W ⊓ W.map (φ₂ y) = W :=
          Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
        have hle : W ≤ W.map (φ₂ y) := le_trans (le_of_eq hinf_eq_W.symm) inf_le_right
        have heq_map : W.map (φ₂ y) = W :=
          (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
        intro w hw
        rw [← heq_map]
        exact Submodule.mem_map_of_mem hw
      have hW_ne_bot : W ≠ ⊥ := by
        intro hbot
        have hfin : Module.finrank ℂ W = Module.finrank ℂ (⊥ : Submodule ℂ V) := by rw [hbot]
        rw [hW_dim, finrank_bot] at hfin
        omega
      have hW_ne_top : W ≠ ⊤ := by
        intro htop
        have hfin : Module.finrank ℂ W = Module.finrank ℂ (⊤ : Submodule ℂ V) := by rw [htop]
        rw [hW_dim, finrank_top, Module.finrank_fin_fun] at hfin
        omega
      have hscal_sub : ∀ y, ∃ α : ℂ, ∀ w ∈ W, φ₂ y w = α • w := by
        intro y
        obtain ⟨E, μ, hE_le, hE_ne, hE_inv, hE_scal⟩ :=
          eigenspace_inv φ₁ W hW_ne_bot hW_inv (φ₂ y) (fun x => hcomm x y) (hW_inv2 y)
        have : Nontrivial E := nontrivial_of_ne_bot hE_ne
        have hE_pos : 0 < Module.finrank ℂ E := Module.finrank_pos (R := ℂ)
        have hE_le2 : Module.finrank ℂ E ≤ 2 := by
          have := Submodule.finrank_mono hE_le
          omega
        have hE_ne1 : Module.finrank ℂ E ≠ 1 := fun heq1 => h1 ⟨E, hE_inv, heq1⟩
        have hE_eq_W : E = W := Submodule.eq_of_le_of_finrank_eq hE_le (by omega)
        refine ⟨μ, fun w hw => hE_scal w (hE_eq_W ▸ hw)⟩
      have hquot_dim : Module.finrank ℂ (V ⧸ W) = 1 := by
        have hadd := Submodule.finrank_quotient_add_finrank W
        rw [hW_dim, Module.finrank_fin_fun] at hadd
        omega
      have hscal_quot : ∀ y, ∃ γ : ℂ, ∀ v : V, φ₂ y v - γ • v ∈ W := by
        intro y
        let Qy : Module.End ℂ (V ⧸ W) := W.mapQ W (φ₂ y) (hW_inv2 y)
        obtain ⟨γ, hγ⟩ := end_finrank_one_scalar hquot_dim Qy
        refine ⟨γ, fun v => ?_⟩
        have hq := hγ (W.mkQ v)
        change W.mkQ (φ₂ y v) = γ • W.mkQ v at hq
        rw [← map_smul, ← sub_eq_zero, ← map_sub] at hq
        exact (Submodule.Quotient.mk_eq_zero _).mp hq
      have hw2 : φ₂ w₀ = 1 :=
        w0_eq_one_of_derived2 φ₂ (derived2_eq_one_of_scalars φ₂ W hW_ne_top
          hW_inv2 hscal_sub hscal_quot)
      exact w0_ne_one (hφ₂_inj (hw2.trans (map_one φ₂).symm))
    · have hscal_top : ∀ y, ∃ μ : ℂ, ∀ v : V, φ₂ y v = μ • v := by
        intro y
        obtain ⟨E, μ, _, hE_ne, hE_inv, hE_scal⟩ :=
          eigenspace_inv φ₁ ⊤ top_ne_bot (fun _ _ _ => Submodule.mem_top)
            (φ₂ y) (fun x => hcomm x y) (fun _ _ => Submodule.mem_top)
        have : Nontrivial E := nontrivial_of_ne_bot hE_ne
        have hE_pos : 0 < Module.finrank ℂ E := Module.finrank_pos (R := ℂ)
        have hE_le3 : Module.finrank ℂ E ≤ 3 := by
          have := Submodule.finrank_le E
          rwa [Module.finrank_fin_fun] at this
        have hE_ne1 : Module.finrank ℂ E ≠ 1 := fun heq1 => h1 ⟨E, hE_inv, heq1⟩
        have hE_ne2 : Module.finrank ℂ E ≠ 2 := fun heq2 => h2 ⟨E, hE_inv, heq2⟩
        have hE_top : E = ⊤ := Submodule.eq_top_of_finrank_eq (by
          rw [Module.finrank_fin_fun]; omega)
        exact ⟨μ, fun v => hE_scal v (hE_top ▸ Submodule.mem_top)⟩
      have hw2 : φ₂ w₀ = 1 := by
        refine w0_eq_one_of_derived2 φ₂ (derived2_eq_one_of_scalars φ₂ ⊥ bot_ne_top
          (fun _ w hw => by rw [Submodule.mem_bot] at hw; subst hw; simp)
          (fun _ => ⟨0, fun w hw => by rw [Submodule.mem_bot] at hw; subst hw; simp⟩)
          (fun y => by
            obtain ⟨μ, hμ⟩ := hscal_top y
            exact ⟨μ, fun v => by simp [hμ v]⟩))
      exact w0_ne_one (hφ₂_inj (hw2.trans (map_one φ₂).symm))

end OMA.P_mo_198061

/-- Proof of `OMA.S_mo_198061.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_198061.main := by
  rintro ⟨f, hf⟩
  let φ₁ : FreeGroup (Fin 2) →* Module.End ℂ OMA.P_mo_198061.V :=
    OMA.P_mo_198061.slToEnd.comp (f.comp (MonoidHom.inl (FreeGroup (Fin 2)) (FreeGroup (Fin 2))))
  let φ₂ : FreeGroup (Fin 2) →* Module.End ℂ OMA.P_mo_198061.V :=
    OMA.P_mo_198061.slToEnd.comp (f.comp (MonoidHom.inr (FreeGroup (Fin 2)) (FreeGroup (Fin 2))))
  have hφ₁ : Function.Injective φ₁ := fun x1 x2 hx => by
    have h := hf (OMA.P_mo_198061.slToEnd_injective hx)
    exact (Prod.ext_iff.mp h).1
  have hφ₂ : Function.Injective φ₂ := fun y1 y2 hy => by
    have h := hf (OMA.P_mo_198061.slToEnd_injective hy)
    exact (Prod.ext_iff.mp h).2
  have hcomm : ∀ x y, φ₁ x * φ₂ y = φ₂ y * φ₁ x := fun x y => by
    simp only [φ₁, φ₂, MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply]
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
    have hprod : (x, (1 : FreeGroup (Fin 2))) * (1, y) = (1, y) * (x, 1) := by
      ext <;> simp
    rw [hprod]
  exact OMA.P_mo_198061.contradiction_of_commuting_free_reps φ₁ φ₂ hφ₁ hφ₂ hcomm
