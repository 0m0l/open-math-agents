import OMAStatements.S_arxiv_2211_16129
import Mathlib

private abbrev restrictBilin {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : V →ₗ[K] V →ₗ[K] K) (W : Submodule K V) : W →ₗ[K] W →ₗ[K] K :=
  LinearMap.mk₂ K (fun x y : W => B x.1 y.1)
    (fun x₁ x₂ y => by simp)
    (fun c x y => by simp)
    (fun x y₁ y₂ => by simp)
    (fun c x y => by simp)


private lemma finrank_prod_sub {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K A] [FiniteDimensional K B]
    (q : Submodule K B) :
    Module.finrank K (A × q) = Module.finrank K A + Module.finrank K q := by
  let _ : Module.Free K q := Module.Free.of_divisionRing K q
  exact Module.finrank_prod

private lemma rank_nullity_domRestrict {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K A]
    (f : A →ₗ[K] B) (q : Submodule K A) :
    Module.finrank K (Submodule.map f q) +
      Module.finrank K ((LinearMap.ker f) ⊓ q : Submodule K A) =
      Module.finrank K q := by
  let g : q →ₗ[K] B := f.domRestrict q
  have h1 : Module.finrank K (LinearMap.range g) + Module.finrank K (LinearMap.ker g) =
      Module.finrank K q := LinearMap.finrank_range_add_finrank_ker g
  have hr : LinearMap.range g = Submodule.map f q := by
    ext y; simp [g, Submodule.mem_map]
  have hk : Module.finrank K (LinearMap.ker g) =
      Module.finrank K ((LinearMap.ker f ⊓ q : Submodule K A)) := by
    let e : LinearMap.ker g ≃ₗ[K] (LinearMap.ker f ⊓ q : Submodule K A) :=
      { toFun := fun x => ⟨x.1.1, ⟨x.2, x.1.2⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  rw [hr, hk] at h1
  exact h1

private lemma swap01 {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (σ : AlternatingMap K V K (Fin 3)) (a b c : V) : σ ![a, b, c] = -σ ![b, a, c] := by
  have h := σ.map_swap ![a, b, c] (i := 0) (j := 1) (by decide)
  have heq : ![a, b, c] ∘ Equiv.swap (0 : Fin 3) 1 = ![b, a, c] := by
    ext i; fin_cases i <;> rfl
  rw [heq] at h
  exact by rw [h, neg_neg]

private lemma swap12 {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (σ : AlternatingMap K V K (Fin 3)) (a b c : V) : σ ![a, b, c] = -σ ![a, c, b] := by
  have h := σ.map_swap ![a, b, c] (i := 1) (j := 2) (by decide)
  have heq : ![a, b, c] ∘ Equiv.swap (1 : Fin 3) 2 = ![a, c, b] := by
    ext i; fin_cases i <;> rfl
  rw [heq] at h
  exact by rw [h, neg_neg]

private lemma contract_self {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (σ : AlternatingMap K V K (Fin 3)) (e x : V) :
    OMA.S_arxiv_2211_16129.contract σ e x x = 0 :=
  σ.map_eq_zero_of_eq ![e, x, x] (i := 1) (j := 2) rfl (by decide)

private lemma finrank_range_descendForm {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    (B : V →ₗ[K] V →ₗ[K] K) (W L : Submodule K V)
    (hL : ∀ u ∈ L, ∀ w ∈ W, B u w = 0 ∧ B w u = 0) :
    Module.finrank K (LinearMap.range (OMA.S_arxiv_2211_16129.descendForm B W L hL)) =
      Module.finrank K (LinearMap.range (restrictBilin B W)) := by
  let L' := L.comap W.subtype
  let q : W →ₗ[K] (W ⧸ L') := Submodule.mkQ L'
  let res : ((W ⧸ L') →ₗ[K] K) →ₗ[K] (W →ₗ[K] K) :=
    { toFun := fun f => f.comp q
      map_add' := fun f g => by ext x; simp
      map_smul' := fun c f => by ext x; simp }
  have hres_inj : Function.Injective res := by
    intro f g hfg
    apply Submodule.linearMap_qext
    ext x
    have := LinearMap.congr_fun hfg x
    simpa [res, q] using this
  let emb : LinearMap.range (OMA.S_arxiv_2211_16129.descendForm B W L hL) →ₗ[K] (W →ₗ[K] K) :=
    res.comp (LinearMap.range (OMA.S_arxiv_2211_16129.descendForm B W L hL)).subtype
  have hfin := LinearEquiv.finrank_eq
    (LinearEquiv.ofInjective emb (hres_inj.comp Subtype.val_injective))
  have hrange_eq : LinearMap.range emb = LinearMap.range (restrictBilin B W) := by
    ext f
    constructor
    · rintro ⟨⟨_, ⟨z, rfl⟩⟩, rfl⟩
      rcases Submodule.mkQ_surjective L' z with ⟨x, rfl⟩
      refine ⟨x, ?_⟩
      ext y
      rfl
    · rintro ⟨x, rfl⟩
      refine ⟨⟨OMA.S_arxiv_2211_16129.descendForm B W L hL (q x), ⟨q x, rfl⟩⟩, ?_⟩
      ext y
      rfl
  rw [hfin, hrange_eq]

private lemma even_finrank_range_of_alt {K : Type*} [Field K] :
    ∀ (n : ℕ) (W : Type*) [AddCommGroup W] [Module K W] [FiniteDimensional K W],
      Module.finrank K W = n →
      ∀ (B : W →ₗ[K] W →ₗ[K] K), (∀ x : W, B x x = 0) →
        Even (Module.finrank K (LinearMap.range B)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W _ _ _ hn B hB
    have hskew : ∀ x y : W, B y x = -B x y := fun x y => by
      have h := hB (x + y)
      simp only [map_add, LinearMap.add_apply, hB, zero_add, add_zero] at h
      exact eq_neg_of_add_eq_zero_left h
    by_cases hzero : B = 0
    · rw [hzero, LinearMap.range_zero, finrank_bot]
      exact ⟨0, rfl⟩
    · have hex : ∃ x y : W, B x y ≠ 0 := by
        by_contra h
        push Not at h
        apply hzero
        ext x y
        exact h x y
      rcases hex with ⟨x, y0, hxy0⟩
      let y : W := (B x y0)⁻¹ • y0
      have hxy : B x y = 1 := by
        simp [y, map_smul, inv_mul_cancel₀ hxy0]
      have hyx : B y x = -1 := by
        rw [hskew, hxy]
      let T : Submodule K W := LinearMap.ker (B x) ⊓ LinearMap.ker (B y)
      have hxT : x ∉ T := by
        intro hx
        have h1 : B y x = 0 := hx.2
        rw [hyx] at h1
        exact neg_ne_zero.mpr one_ne_zero h1
      have hT_lt : Module.finrank K T < n := by
        rw [← hn]
        exact Submodule.finrank_lt (fun h => hxT (h ▸ Submodule.mem_top))
      let BT : T →ₗ[K] T →ₗ[K] K := restrictBilin B T
      have hBT_alt : ∀ u : T, BT u u = 0 := fun u => hB u.1
      have hBT_even : Even (Module.finrank K (LinearMap.range BT)) :=
        ih (Module.finrank K T) hT_lt T rfl BT hBT_alt
      let φ : W →ₗ[K] (K × K) × (T →ₗ[K] K) :=
        { toFun := fun v => ((B v y, B v x), (B v).comp T.subtype)
          map_add' := fun v₁ v₂ => by ext <;> simp
          map_smul' := fun c v => by ext <;> simp }
      have hdecomp : ∀ w : W, w - B w y • x + B w x • y ∈ T := by
        intro w
        refine ⟨?_, ?_⟩
        · change B x (w - B w y • x + B w x • y) = 0
          simp only [map_add, map_sub, map_smul, smul_eq_mul, hB x, hxy, mul_zero, sub_zero, mul_one]
          rw [hskew x w]
          ring
        · change B y (w - B w y • x + B w x • y) = 0
          simp only [map_add, map_sub, map_smul, smul_eq_mul, hB y, hyx, mul_neg, mul_one, mul_zero,
            add_zero, sub_neg_eq_add]
          rw [hskew y w]
          ring
      have hker_eq : LinearMap.ker φ = LinearMap.ker B := by
        ext v
        simp only [LinearMap.mem_ker]
        constructor
        · intro hv
          have hvy : B v y = 0 := by simpa [φ] using congrArg (fun p => p.1.1) hv
          have hvx : B v x = 0 := by simpa [φ] using congrArg (fun p => p.1.2) hv
          have hvT : ∀ t : T, B v t.1 = 0 := fun t => by
            simpa [φ] using LinearMap.congr_fun (congrArg Prod.snd hv) t
          ext w
          have ht := hdecomp w
          have h1 := hvT ⟨w - B w y • x + B w x • y, ht⟩
          simp only [map_add, map_sub, map_smul, smul_eq_mul, hvy, hvx, mul_zero, sub_zero,
            add_zero] at h1
          exact h1
        · intro hv
          ext <;> simp [φ, hv]
      have hrank_eq : Module.finrank K (LinearMap.range B) =
          Module.finrank K (LinearMap.range φ) := by
        have h1 := LinearMap.finrank_range_add_finrank_ker B
        have h2 := LinearMap.finrank_range_add_finrank_ker φ
        rw [hker_eq] at h2
        omega
      let ψ : LinearMap.range φ →ₗ[K] (K × K) × LinearMap.range BT :=
        { toFun := fun p =>
            (p.1.1, ⟨p.1.2, by
              rcases p.2 with ⟨v, hv⟩
              have hcomp : p.1.2 = (B v).comp T.subtype := congrArg Prod.snd hv.symm
              refine ⟨⟨v - B v y • x + B v x • y, hdecomp v⟩, ?_⟩
              ext u
              rw [hcomp]
              have hu1 : B x u.1 = 0 := u.2.1
              have hu2 : B y u.1 = 0 := u.2.2
              change B (v - B v y • x + B v x • y) u.1 = B v u.1
              simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
                LinearMap.smul_apply, smul_eq_mul, hu1, hu2, mul_zero, sub_zero, add_zero]⟩)
          map_add' := fun p₁ p₂ => by ext <;> rfl
          map_smul' := fun c p => by ext <;> rfl }
      have hψ_bij : Function.Bijective ψ := by
        constructor
        · rintro ⟨⟨⟨a₁, b₁⟩, f₁⟩, h₁⟩ ⟨⟨⟨a₂, b₂⟩, f₂⟩, h₂⟩ heq
          have ha : a₁ = a₂ := congrArg (fun p => p.1.1) heq
          have hb : b₁ = b₂ := congrArg (fun p => p.1.2) heq
          have hf : f₁ = f₂ := congrArg (fun p => p.2.1) heq
          apply Subtype.ext
          simp [ha, hb, hf]
        · rintro ⟨⟨a, b⟩, ⟨f, ⟨t, rfl⟩⟩⟩
          let v : W := a • x - b • y + t.1
          have htx : B t.1 x = 0 := by rw [hskew, show B x t.1 = 0 from t.2.1, neg_zero]
          have hty : B t.1 y = 0 := by rw [hskew, show B y t.1 = 0 from t.2.2, neg_zero]
          have hv : φ v = ((a, b), BT t) := by
            apply Prod.ext
            · apply Prod.ext
              · simp [φ, v, hxy, hB y, hty]
              · simp [φ, v, hB x, hyx, htx]
            · ext u
              have hu1 : B x u.1 = 0 := u.2.1
              have hu2 : B y u.1 = 0 := u.2.2
              simp [φ, v, BT, restrictBilin, hu1, hu2]
          refine ⟨⟨((a, b), BT t), ⟨v, hv⟩⟩, ?_⟩
          apply Prod.ext <;> rfl
      have hfin_ψ := LinearEquiv.finrank_eq (LinearEquiv.ofBijective ψ hψ_bij)
      rw [hrank_eq, hfin_ψ, finrank_prod_sub (LinearMap.range BT), Module.finrank_prod, Module.finrank_self]
      rcases hBT_even with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩

private lemma finrank_range_sub_le_add_two {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (B : V →ₗ[K] V →ₗ[K] K) (W : Submodule K V)
    (hW : Module.finrank K W + 1 = Module.finrank K V) :
    Module.finrank K (LinearMap.range B) ≤
      Module.finrank K (LinearMap.range (restrictBilin B W)) + 2 := by
  let BW : W →ₗ[K] W →ₗ[K] K := restrictBilin B W
  let B' : W →ₗ[K] V →ₗ[K] K := B.comp W.subtype
  let res : (V →ₗ[K] K) →ₗ[K] (W →ₗ[K] K) :=
    { toFun := fun f => f.comp W.subtype
      map_add' := fun f g => by ext x; simp
      map_smul' := fun c f => by ext x; simp }
  have hres_surj : Function.Surjective res := by
    intro g
    obtain ⟨U, hU⟩ := Submodule.exists_isCompl W
    let e : V ≃ₗ[K] W × U := (Submodule.prodEquivOfIsCompl W U hU).symm
    refine ⟨g.comp ((LinearMap.fst K W U).comp e.toLinearMap), ?_⟩
    ext w
    have hew : e w.1 = (w, 0) := by
      apply e.symm.injective
      simp [e]
    simp [res, hew]
  have hker_res : Module.finrank K (LinearMap.ker res) = 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker res
    rw [LinearMap.range_eq_top.mpr hres_surj, finrank_top,
      Subspace.dual_finrank_eq, Subspace.dual_finrank_eq] at h1
    omega
  have hstep1 : Module.finrank K (LinearMap.range B') ≤ Module.finrank K (LinearMap.range BW) + 1 := by
    have hres_rng : Module.finrank K (Submodule.map res (LinearMap.range B')) =
        Module.finrank K (LinearMap.range BW) := by
      have hmap : Submodule.map res (LinearMap.range B') = LinearMap.range BW := by
        ext g
        simp only [Submodule.mem_map, LinearMap.mem_range]
        constructor
        · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
          exact ⟨w, by ext y; rfl⟩
        · rintro ⟨w, rfl⟩
          exact ⟨B' w, ⟨w, rfl⟩, by ext y; rfl⟩
      rw [hmap]
    have h1 := rank_nullity_domRestrict res (LinearMap.range B')
    have hker_le : Module.finrank K ((LinearMap.ker res ⊓ LinearMap.range B' : Submodule K _)) ≤
        Module.finrank K (LinearMap.ker res) :=
      Submodule.finrank_mono inf_le_left
    rw [hres_rng] at h1
    omega
  have hstep2 : Module.finrank K (LinearMap.range B) ≤ Module.finrank K (LinearMap.range B') + 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker B
    have h2 := LinearMap.finrank_range_add_finrank_ker B'
    have hker_le : Module.finrank K (LinearMap.ker B') ≤ Module.finrank K (LinearMap.ker B) := by
      let emb : LinearMap.ker B' →ₗ[K] LinearMap.ker B :=
        { toFun := fun w => ⟨w.1.1, w.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hemb_inj : Function.Injective emb := fun a b h =>
        Subtype.ext (Subtype.ext (congrArg (fun x => x.1) h))
      exact LinearMap.finrank_le_finrank_of_injective hemb_inj
    omega
  dsimp only [BW] at hstep1
  omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_16129.main := by
  intro K _ V _ _ _ σ V₁ V₆ U₇ hdimV hdimV₁ hV₁₆ hdimV₆ hV₆₇ hdimU₇ hD hω huniq e heU₇ heV₆
  have h1 : Module.finrank K (LinearMap.range (OMA.S_arxiv_2211_16129.sigmaL σ e)) =
      Module.finrank K (LinearMap.range (OMA.S_arxiv_2211_16129.contract σ e)) := by
    unfold OMA.S_arxiv_2211_16129.sigmaL
    rw [finrank_range_descendForm]
    let B := OMA.S_arxiv_2211_16129.contract σ e
    let BT : (⊤ : Submodule K V) →ₗ[K] (⊤ : Submodule K V) →ₗ[K] K := restrictBilin B ⊤
    have h1 := LinearMap.finrank_range_add_finrank_ker B
    have h2 := LinearMap.finrank_range_add_finrank_ker BT
    have hker : Module.finrank K (LinearMap.ker BT) = Module.finrank K (LinearMap.ker B) := by
      let eqv : LinearMap.ker BT ≃ₗ[K] LinearMap.ker B :=
        { toFun := fun x => ⟨x.1.1, by
            ext y
            exact LinearMap.congr_fun x.2 ⟨y, Submodule.mem_top⟩⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun x => ⟨⟨x.1, Submodule.mem_top⟩, by
            ext y
            exact LinearMap.congr_fun x.2 y.1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact eqv.finrank_eq
    have htop : Module.finrank K (⊤ : Submodule K V) = Module.finrank K V := finrank_top K V
    dsimp only [BT, B] at h1 h2 hker
    omega
  rw [h1]
  unfold OMA.S_arxiv_2211_16129.sigmaPrime
  rw [finrank_range_descendForm]
  let W := OMA.S_arxiv_2211_16129.perpSubmodule σ V₁ U₇
  let B := OMA.S_arxiv_2211_16129.contract σ e
  let BW : W →ₗ[K] W →ₗ[K] K := restrictBilin B W
  have hv₁_ex : ∃ v₁ ∈ V₁, v₁ ≠ 0 := by
    by_contra h
    push Not at h
    have : V₁ = ⊥ := eq_bot_iff.mpr fun x hx => h x hx
    rw [this, finrank_bot] at hdimV₁
    omega
  rcases hv₁_ex with ⟨v₁, hv₁_mem, hv₁_ne⟩
  have hV₁_span : Submodule.span K {v₁} = V₁ := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₁_mem)
    · rw [finrank_span_singleton hv₁_ne, hdimV₁]
  have hU₇_sup : V₆ ⊔ Submodule.span K {e} = U₇ := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact sup_le hV₆₇ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr heU₇))
    · have hinf : V₆ ⊓ Submodule.span K {e} = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        rw [Submodule.mem_inf, Submodule.mem_span_singleton] at hx
        rcases hx.2 with ⟨c, rfl⟩
        by_cases hc : c = 0
        · simp [hc]
        · have : e ∈ V₆ := by
            have := V₆.smul_mem c⁻¹ hx.1
            simpa [inv_smul_smul₀ hc] using this
          exact (heV₆ this).elim
      have he_ne : e ≠ 0 := fun h => heV₆ (h ▸ V₆.zero_mem)
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq V₆ (Submodule.span K {e})
      rw [hinf, finrank_bot, add_zero, hdimV₆, finrank_span_singleton he_ne] at hmod
      omega
  let φ : V →ₗ[K] K := OMA.S_arxiv_2211_16129.contract σ v₁ e
  have hW_ker : W = LinearMap.ker φ := by
    ext x
    simp only [LinearMap.mem_ker]
    constructor
    · intro hx
      exact hx v₁ hv₁_mem e heU₇
    · intro hx u₁ hu₁ u hu
      rw [← hV₁_span, Submodule.mem_span_singleton] at hu₁
      rcases hu₁ with ⟨c, rfl⟩
      rw [← hU₇_sup, Submodule.mem_sup] at hu
      rcases hu with ⟨v₆, hv₆, a, ha, rfl⟩
      rw [Submodule.mem_span_singleton] at ha
      rcases ha with ⟨d, rfl⟩
      have hu0 : ∀ z : V, Function.update ![0, v₆ + d • e, x] 0 z = ![z, v₆ + d • e, x] := fun z => by
        ext i; fin_cases i <;> rfl
      have h1 := σ.map_update_smul ![0, v₆ + d • e, x] 0 c v₁
      rw [hu0, hu0] at h1
      have hu1 : ∀ z : V, Function.update ![v₁, 0, x] 1 z = ![v₁, z, x] := fun z => by
        ext i; fin_cases i <;> rfl
      have h2a := σ.map_update_add ![v₁, 0, x] 1 v₆ (d • e)
      rw [hu1, hu1, hu1] at h2a
      have h2s := σ.map_update_smul ![v₁, 0, x] 1 d e
      rw [hu1, hu1] at h2s
      have hx' : σ ![v₁, e, x] = 0 := hx
      rw [h1, h2a, h2s, hD v₁ hv₁_mem v₆ hv₆ x, hx', smul_zero, add_zero, smul_zero]
  have hφ_ex : ∃ y : V, σ ![v₁, e, y] ≠ 0 := by
    by_contra h
    push Not at h
    exact heV₆ (hω v₁ hv₁_mem hv₁_ne e h)
  have hφ_surj : Function.Surjective φ := by
    rcases hφ_ex with ⟨y, hy⟩
    intro c
    refine ⟨(c * (σ ![v₁, e, y])⁻¹) • y, ?_⟩
    change σ ![v₁, e, (c * (σ ![v₁, e, y])⁻¹) • y] = c
    have hu2 : ∀ z : V, Function.update ![v₁, e, 0] 2 z = ![v₁, e, z] := fun z => by
      ext i; fin_cases i <;> rfl
    have hs := σ.map_update_smul ![v₁, e, 0] 2 (c * (σ ![v₁, e, y])⁻¹) y
    rw [hu2, hu2] at hs
    rw [hs, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hy, mul_one]
  have hdimW : Module.finrank K W = 9 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self, ← hW_ker] at h1
    omega
  have heV₁ : e ∉ V₁ := fun h => heV₆ (hV₁₆ h)
  have hB_gt4 : 4 < Module.finrank K (LinearMap.range B) := huniq e heV₁
  have hB_even : Even (Module.finrank K (LinearMap.range B)) :=
    even_finrank_range_of_alt (Module.finrank K V) V rfl B (contract_self σ e)
  have hB_ge6 : 6 ≤ Module.finrank K (LinearMap.range B) := by
    rcases hB_even with ⟨k, hk⟩
    omega
  have hstep : Module.finrank K (LinearMap.range B) ≤
      Module.finrank K (LinearMap.range BW) + 2 :=
    finrank_range_sub_le_add_two B W (by omega)
  have hB_gt4' : 4 < Module.finrank K (LinearMap.range B) := hB_gt4
  have hB_ge6' : 6 ≤ Module.finrank K (LinearMap.range B) := hB_ge6
  have hstep' : Module.finrank K (LinearMap.range B) ≤ Module.finrank K (LinearMap.range BW) + 2 := hstep
  change Module.finrank K (LinearMap.range B) ≤ 6 ↔ Module.finrank K (LinearMap.range BW) = 4
  constructor
  · intro hB_le6
    have hB_eq6 : Module.finrank K (LinearMap.range B) = 6 := by dsimp only [B] at *; omega
    have hkerB : Module.finrank K (LinearMap.ker B) = 4 := by
      have h1 := LinearMap.finrank_range_add_finrank_ker B
      omega
    have hkerB_le_W : LinearMap.ker B ≤ W := by
      intro k hk
      rw [hW_ker]
      change σ ![v₁, e, k] = 0
      rw [swap01 σ v₁ e k, swap12 σ e v₁ k, neg_neg]
      exact LinearMap.congr_fun hk v₁
    have hv₁_W : v₁ ∈ W := by
      intro u₁ hu₁ u hu
      rw [swap12 σ u₁ u v₁, hD u₁ hu₁ v₁ (hV₁₆ hv₁_mem) u, neg_zero]
    have hv₁_kerBW : (⟨v₁, hv₁_W⟩ : W) ∈ LinearMap.ker BW := by
      ext w
      change σ ![e, v₁, w.1] = 0
      rw [swap01 σ e v₁ w.1, w.2 v₁ hv₁_mem e heU₇, neg_zero]
    have hv₁_not_kerB : v₁ ∉ LinearMap.ker B := by
      intro hv₁k
      rcases hφ_ex with ⟨y, hy⟩
      have h0 : σ ![e, v₁, y] = 0 := LinearMap.congr_fun hv₁k y
      rw [swap01 σ e v₁ y, neg_eq_zero] at h0
      exact hy h0
    let Ksub : Submodule K W := (LinearMap.ker B).comap W.subtype
    have hKsub_lt : Ksub < LinearMap.ker BW := by
      refine lt_of_le_of_ne ?_ ?_
      · intro k hk
        ext w
        exact LinearMap.congr_fun hk w.1
      · intro heq
        have : (⟨v₁, hv₁_W⟩ : W) ∈ Ksub := heq.symm ▸ hv₁_kerBW
        exact hv₁_not_kerB this
    have hKsub_dim : Module.finrank K Ksub = 4 := by
      let eqv : Ksub ≃ₗ[K] LinearMap.ker B :=
        { toFun := fun k => ⟨k.1.1, k.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun k => ⟨⟨k.1, hkerB_le_W k.2⟩, k.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [eqv.finrank_eq, hkerB]
    have hkerBW_ge5 : 5 ≤ Module.finrank K (LinearMap.ker BW) := by
      have hlt := Submodule.finrank_lt_finrank_of_lt hKsub_lt
      omega
    have hBW_le4 : Module.finrank K (LinearMap.range BW) ≤ 4 := by
      have h1 := LinearMap.finrank_range_add_finrank_ker BW
      omega
    have h1 : Module.finrank K (LinearMap.range (restrictBilin (OMA.S_arxiv_2211_16129.contract σ e) (OMA.S_arxiv_2211_16129.perpSubmodule σ V₁ U₇))) ≤ 4 := hBW_le4
    have h2 : Module.finrank K (LinearMap.range (OMA.S_arxiv_2211_16129.contract σ e)) ≤ Module.finrank K (LinearMap.range (restrictBilin (OMA.S_arxiv_2211_16129.contract σ e) (OMA.S_arxiv_2211_16129.perpSubmodule σ V₁ U₇))) + 2 := hstep
    omega
  · intro hBW_eq4
    have h2 : Module.finrank K (LinearMap.range (OMA.S_arxiv_2211_16129.contract σ e)) ≤ Module.finrank K (LinearMap.range (restrictBilin (OMA.S_arxiv_2211_16129.contract σ e) (OMA.S_arxiv_2211_16129.perpSubmodule σ V₁ U₇))) + 2 := hstep
    omega
