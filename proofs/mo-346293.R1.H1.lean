import OMAReductions.R_mo_346293_R1
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.Convex.Topology

-- Step mo-346293.R1.H1: exponential exact sequence of sheaves 0 → ℤ → 𝒪 → 𝒪ˣ → 1
-- Credit: @scipher888

open CategoryTheory TopologicalSpace Opposite Limits ZeroObject
open OMA.S_mo_346293
open scoped Manifold ContDiff

noncomputable section

namespace ExponentialSequenceH1

variable (d : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- Presheaf of constant `ℤ`-sections. -/
abbrev P₁ : TopCat.Presheaf AddCommGrpCat.{0} (TopCat.of X) :=
  (Functor.const _).obj (AddCommGrpCat.of ℤ)

/-- Presheaf of holomorphic functions `U → ℂ` as additive groups. -/
abbrev P₂ : TopCat.Presheaf AddCommGrpCat.{0} (TopCat.of X) :=
  (smoothSheafCommRing (𝓘(ℂ, Fin d → ℂ)) (𝓘(ℂ, ℂ)) X ℂ).obj ⋙
    (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat.{0})

/-- Presheaf of nonvanishing holomorphic functions (units of `𝒪(U)`, written additively). -/
abbrev P₃ : TopCat.Presheaf AddCommGrpCat.{0} (TopCat.of X) :=
  (smoothSheafCommRing (𝓘(ℂ, Fin d → ℂ)) (𝓘(ℂ, ℂ)) X ℂ).obj ⋙ unitsToAddCommGrp

/-- Constant `2πi n` map `ℤ → 𝒪(U)`. -/
def fApp (U : (Opens (TopCat.of X))ᵒᵖ) : (P₁ X).obj U ⟶ (P₂ d X).obj U :=
  AddCommGrpCat.ofHom
    { toFun := fun n =>
        ⟨fun _ => (n : ℂ) * (2 * Real.pi * Complex.I), contMDiff_const⟩
      map_zero' := Subtype.ext <| funext fun _ => by
        change ((0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) = 0
        simp
      map_add' := fun a b => Subtype.ext <| funext fun _ => by
        change (((a + b : ℤ) : ℂ)) * (2 * Real.pi * Complex.I) =
          (a : ℂ) * (2 * Real.pi * Complex.I) + (b : ℂ) * (2 * Real.pi * Complex.I)
        push_cast; ring }

/-- Presheaf morphism `fPre : P₁ ⟶ P₂`. -/
def fPre : P₁ X ⟶ P₂ d X where
  app := fApp d X
  naturality _ _ _ := by
    ext n
    exact Subtype.ext <| funext fun _ => rfl

/-- Exponential map `𝒪(U) → 𝒪(U)`. -/
def expSection {U : (Opens (TopCat.of X))ᵒᵖ}
    (h : C^∞⟮𝓘(ℂ, Fin d → ℂ), (unop U : Opens X); 𝓘(ℂ, ℂ), ℂ⟯) :
    C^∞⟮𝓘(ℂ, Fin d → ℂ), (unop U : Opens X); 𝓘(ℂ, ℂ), ℂ⟯ :=
  ⟨fun y => Complex.exp (h y), Complex.contDiff_exp.contMDiff.comp h.contMDiff⟩

/-- Unit `exp(h) ∈ 𝒪(U)ˣ`. -/
def expUnit {U : (Opens (TopCat.of X))ᵒᵖ}
    (h : C^∞⟮𝓘(ℂ, Fin d → ℂ), (unop U : Opens X); 𝓘(ℂ, ℂ), ℂ⟯) :
    (C^∞⟮𝓘(ℂ, Fin d → ℂ), (unop U : Opens X); 𝓘(ℂ, ℂ), ℂ⟯)ˣ where
  val := expSection d X h
  inv := expSection d X (-h)
  val_inv := Subtype.ext <| funext fun y => by
    change Complex.exp (h y) * Complex.exp (-(h y)) = 1
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  inv_val := Subtype.ext <| funext fun y => by
    change Complex.exp (-(h y)) * Complex.exp (h y) = 1
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

/-- Component map `gApp : P₂(U) → P₃(U)` sending `h ↦ exp(h)`. -/
def gApp (U : (Opens (TopCat.of X))ᵒᵖ) : (P₂ d X).obj U ⟶ (P₃ d X).obj U :=
  AddCommGrpCat.ofHom
    { toFun := fun h => Additive.ofMul (expUnit d X h)
      map_zero' := by
        apply Additive.toMul.injective
        apply Units.ext
        exact Subtype.ext <| funext fun _ => Complex.exp_zero
      map_add' := fun h₁ h₂ => by
        apply Additive.toMul.injective
        apply Units.ext
        exact Subtype.ext <| funext fun y => Complex.exp_add (h₁.1 y) (h₂.1 y) }

/-- Presheaf morphism `gPre : P₂ ⟶ P₃`. -/
def gPre : P₂ d X ⟶ P₃ d X where
  app := gApp d X
  naturality _ _ _ := by
    ext h
    apply Additive.toMul.injective
    apply Units.ext
    exact Subtype.ext <| funext fun _ => rfl

lemma fPre_comp_gPre : fPre d X ≫ gPre d X = 0 := by
  ext U n
  apply Additive.toMul.injective
  apply Units.ext
  exact Subtype.ext <| funext fun _ => Complex.exp_int_mul_two_pi_mul_I n

/-- The presheaf short complex `P₁ ⟶ P₂ ⟶ P₃`. -/
def preComplex : ShortComplex (TopCat.Presheaf AddCommGrpCat.{0} (TopCat.of X)) :=
  ShortComplex.mk (fPre d X) (gPre d X) (fPre_comp_gPre d X)

include d in
/-- Every open neighborhood of `x` in a manifold modeled on `Fin d → ℂ` contains a connected open
neighborhood of `x`. -/
lemma exists_connected_openNhds (x : X) (V : Opens X) (hxV : x ∈ V) :
    ∃ W : Opens X, x ∈ W ∧ W ≤ V ∧ IsConnected (W : Set X) := by
  let φ := chartAt (Fin d → ℂ) x
  have hx_src : x ∈ φ.source := mem_chart_source (Fin d → ℂ) x
  have hU_open : IsOpen (φ.source ∩ (V : Set X)) := φ.open_source.inter V.isOpen
  have hT_open : IsOpen (φ.target ∩ φ.symm ⁻¹' (φ.source ∩ (V : Set X))) :=
    φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hU_open
  have hx_T : φ x ∈ φ.target ∩ φ.symm ⁻¹' (φ.source ∩ (V : Set X)) := by
    refine ⟨φ.map_source hx_src, ?_⟩
    rw [Set.mem_preimage, φ.left_inv hx_src]
    exact ⟨hx_src, hxV⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hT_open (φ x) hx_T
  let Wset : Set X := φ.source ∩ φ ⁻¹' Metric.ball (φ x) r
  have hW_open : IsOpen Wset := φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
  let W : Opens X := ⟨Wset, hW_open⟩
  have hxW : x ∈ W := ⟨hx_src, Metric.mem_ball_self hr⟩
  have hW_le : W ≤ V := by
    intro y hy
    have hy_ball : φ y ∈ Metric.ball (φ x) r := hy.2
    have hy_T := hball hy_ball
    have hy_eq : φ.symm (φ y) = y := φ.left_inv hy.1
    have hy_mem : φ.symm (φ y) ∈ φ.source ∩ (V : Set X) := hy_T.2
    rw [hy_eq] at hy_mem
    exact hy_mem.2
  have hW_eq : (W : Set X) = φ.symm '' Metric.ball (φ x) r := by
    ext y
    constructor
    · intro hy
      refine ⟨φ y, hy.2, φ.left_inv hy.1⟩
    · rintro ⟨z, hz, rfl⟩
      have hz_T := hball hz
      refine ⟨hz_T.2.1, ?_⟩
      rw [Set.mem_preimage, φ.right_inv hz_T.1]
      exact hz
  have hball_conn : IsConnected (Metric.ball (φ x) r) :=
    (convex_ball (φ x) r).isConnected (Metric.nonempty_ball.mpr hr)
  have hball_sub_target : Metric.ball (φ x) r ⊆ φ.target := fun z hz => (hball hz).1
  have hW_conn : IsConnected (W : Set X) := by
    rw [hW_eq]
    exact hball_conn.image φ.symm (φ.continuousOn_symm.mono hball_sub_target)
  exact ⟨W, hxW, hW_le, hW_conn⟩

/-- Stalk-level injectivity of `fPre` at `x : X`. -/
lemma stalk_fPre_injective (x : X) :
    Function.Injective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map (fPre d X)) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨U, hxU, n, rfl⟩ := (P₁ X).exists_germ_eq t
  have hmap' : ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map (fPre d X))
      ((P₁ X).germ U x hxU n) = (P₂ d X).germ U x hxU ((fPre d X).app (op U) n) :=
    TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU (fPre d X) n
  have ht' : (P₂ d X).germ U x hxU ((fPre d X).app (op U) n) = (P₂ d X).germ U x hxU 0 :=
    (hmap'.symm.trans ht).trans (map_zero ((P₂ d X).germ U x hxU).hom).symm
  obtain ⟨W, hxW, _, _, heq⟩ := (P₂ d X).germ_eq x hxU hxU _ _ ht'
  have heval := congrArg (fun (s : (P₂ d X).obj (op W)) => s.1 ⟨x, hxW⟩) heq
  let nZ : ℤ := n
  change (nZ : ℂ) * (2 * Real.pi * Complex.I) = 0 at heval
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hn0 : (nZ : ℂ) = 0 := (mul_eq_zero.mp heval).resolve_right h2pi
  have hn : nZ = 0 := by exact_mod_cast hn0
  change (P₁ X).germ U x hxU nZ = 0
  rw [hn]
  exact map_zero ((P₁ X).germ U x hxU).hom

/-- Stalk-level exactness at `P₂` for every `x : X`. -/
lemma stalk_preComplex_exact (x : X) :
    ((preComplex d X).map (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x)).Exact := by
  rw [ShortComplex.ab_exact_iff]
  intro t ht
  obtain ⟨U, hxU, h, rfl⟩ := (P₂ d X).exists_germ_eq t
  have hmap : ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map (gPre d X))
      ((P₂ d X).germ U x hxU h) = (P₃ d X).germ U x hxU ((gPre d X).app (op U) h) :=
    TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU (gPre d X) h
  change ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map (gPre d X))
      ((P₂ d X).germ U x hxU h) = 0 at ht
  have ht' : (P₃ d X).germ U x hxU ((gPre d X).app (op U) h) = (P₃ d X).germ U x hxU 0 :=
    (hmap.symm.trans ht).trans (map_zero ((P₃ d X).germ U x hxU).hom).symm
  obtain ⟨V, hxV, iVU, _, heq⟩ := (P₃ d X).germ_eq x hxU hxU _ _ ht'
  obtain ⟨W, hxW, hWV, hWconn⟩ := exists_connected_openNhds d X x V hxV
  have hWU : W ≤ U := le_trans hWV (CategoryTheory.leOfHom iVU)
  -- Restrict h to W
  let hWsec : C^∞⟮𝓘(ℂ, Fin d → ℂ), (unop (op W) : Opens X); 𝓘(ℂ, ℂ), ℂ⟯ :=
    (P₂ d X).map (homOfLE hWU).op h
  have hexp : ∀ y : W, Complex.exp (hWsec.1 y) = 1 := by
    intro y
    have hval := congrArg (fun (u : (P₃ d X).obj (op V)) => (Additive.toMul u).val.1 ⟨y.1, hWV y.2⟩) heq
    exact hval
  have hex_int : ∀ y : W, ∃ k : ℤ, hWsec.1 y = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    intro y
    exact Complex.exp_eq_one_iff.mp (hexp y)
  obtain ⟨n₀, hn₀⟩ := hex_int ⟨x, hxW⟩
  -- Show hWsec(y) = n₀ * (2πi) for all y ∈ W via connectedness of W.
  let c₀ : ℂ := (n₀ : ℂ) * (2 * Real.pi * Complex.I)
  have hhW_cont : Continuous hWsec.1 := hWsec.contMDiff.continuous
  let S : Set W := {y : W | hWsec.1 y = c₀}
  have hS_closed : IsClosed S := isClosed_eq hhW_cont continuous_const
  have hS_open : IsOpen S := by
    have hSeq : S = {y : W | ‖hWsec.1 y - c₀‖ < Real.pi} := by
      ext y
      simp only [S, Set.mem_ofPred_eq]
      constructor
      · intro hy; rw [hy, sub_self, norm_zero]; exact Real.pi_pos
      · intro hlt
        obtain ⟨k, hk⟩ := hex_int y
        have hdiff : hWsec.1 y - c₀ = ((k - n₀ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          rw [hk]
          dsimp only [c₀]
          push_cast
          ring
        rw [hdiff, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real,
          Complex.norm_ofNat, Complex.norm_I, mul_one, Real.norm_of_nonneg Real.pi_pos.le] at hlt
        have hkn : k = n₀ := by
          by_contra hne
          have h1 : (1 : ℝ) ≤ |(k - n₀ : ℤ)| := by
            have hne' : k - n₀ ≠ 0 := sub_ne_zero.mpr hne
            have : (1 : ℤ) ≤ |k - n₀| := Int.one_le_abs hne'
            exact_mod_cast this
          have h1' : (1 : ℝ) ≤ |((k - n₀ : ℤ) : ℝ)| := by simpa [Int.cast_abs] using h1
          have hpi : 0 < Real.pi := Real.pi_pos
          nlinarith
        rw [hk, hkn]
    rw [hSeq]
    exact isOpen_lt (hhW_cont.sub continuous_const).norm continuous_const
  have hW_preconn : PreconnectedSpace W :=
    Subtype.preconnectedSpace hWconn.isPreconnected
  have hS_univ : S = Set.univ := by
    rcases isClopen_iff.mp ⟨hS_closed, hS_open⟩ with hemp | huniv
    · exfalso
      have hmem : (⟨x, hxW⟩ : W) ∈ S := hn₀
      rw [hemp] at hmem
      exact hmem
    · exact huniv
  -- Therefore on W, h|_W = fPre(W)(n₀)
  let n₀' : (P₁ X).obj (op W) := n₀
  refine ⟨(P₁ X).germ W x hxW n₀', ?_⟩
  have hfmap := TopCat.Presheaf.stalkFunctor_map_germ_apply W x hxW (fPre d X) n₀'
  change ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map (fPre d X))
      ((P₁ X).germ W x hxW n₀') = (P₂ d X).germ U x hxU h
  rw [hfmap]
  have hres : (P₂ d X).map (homOfLE hWU).op h = (fPre d X).app (op W) n₀' := by
    refine Subtype.ext <| funext fun y => ?_
    have hy : y ∈ S := by rw [hS_univ]; trivial
    exact hy
  rw [← hres]
  exact TopCat.Presheaf.germ_res_apply (P₂ d X) (homOfLE hWU) x hxW h

/-- Stalk-level surjectivity of `gPre` at `x : X`. -/
lemma stalk_gPre_surjective (x : X) :
    Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map (gPre d X)) := by
  intro t
  obtain ⟨U, hxU, u, rfl⟩ := (P₃ d X).exists_germ_eq t
  let f : C^∞⟮𝓘(ℂ, Fin d → ℂ), (unop (op U) : Opens X); 𝓘(ℂ, ℂ), ℂ⟯ := (Additive.toMul u).val
  let finv : C^∞⟮𝓘(ℂ, Fin d → ℂ), (unop (op U) : Opens X); 𝓘(ℂ, ℂ), ℂ⟯ := (Additive.toMul u).inv
  have hfx_ne : f ⟨x, hxU⟩ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun s => s.1 ⟨x, hxU⟩) (Additive.toMul u).val_inv
    change f ⟨x, hxU⟩ * finv ⟨x, hxU⟩ = 1 at h1
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  let c : ℂ := f ⟨x, hxU⟩
  have hf_cont : Continuous f := f.contMDiff.continuous
  -- Open neighborhood W ⊆ U of x where ‖f(y) / c - 1‖ < 1
  have hW_sub_open : IsOpen {y : U | ‖f y / c - 1‖ < 1} :=
    isOpen_lt ((hf_cont.div_const c).sub continuous_const).norm continuous_const
  let Wset : Set X := Subtype.val '' {y : U | ‖f y / c - 1‖ < 1}
  have hW_open : IsOpen Wset := U.isOpen.isOpenMap_subtype_val _ hW_sub_open
  let W : Opens X := ⟨Wset, hW_open⟩
  have hxW : x ∈ W := by
    refine ⟨⟨x, hxU⟩, ?_, rfl⟩
    simp [c, div_self hfx_ne]
  have hWU : W ≤ U := by
    rintro y ⟨⟨z, hzU⟩, -, rfl⟩
    exact hzU
  -- Restrict f to W and divide by constant c in the smooth function ring
  let fW : C^∞⟮𝓘(ℂ, Fin d → ℂ), (unop (op W) : Opens X); 𝓘(ℂ, ℂ), ℂ⟯ :=
    (P₂ d X).map (homOfLE hWU).op f
  let cInv : C^∞⟮𝓘(ℂ, Fin d → ℂ), (unop (op W) : Opens X); 𝓘(ℂ, ℂ), ℂ⟯ :=
    ⟨fun _ => c⁻¹, contMDiff_const⟩
  let qW : C^∞⟮𝓘(ℂ, Fin d → ℂ), (unop (op W) : Opens X); 𝓘(ℂ, ℂ), ℂ⟯ := fW * cInv
  have hqW_val : ∀ y : W, qW.1 y = f ⟨y.1, hWU y.2⟩ / c := by
    intro y
    change f ⟨y.1, hWU y.2⟩ * c⁻¹ = f ⟨y.1, hWU y.2⟩ / c
    rw [div_eq_mul_inv]
  have hslit : ∀ y : W, qW.1 y ∈ Complex.slitPlane := by
    intro y
    rw [hqW_val y]
    rcases y.2 with ⟨⟨z, hzU⟩, hzlt, hzy⟩
    have hlt : ‖f ⟨y.1, hWU y.2⟩ / c - 1‖ < 1 := by
      have hsub : (⟨y.1, hWU y.2⟩ : U) = ⟨z, hzU⟩ := Subtype.ext hzy.symm
      rw [hsub]; exact hzlt
    left
    have hre : |(f ⟨y.1, hWU y.2⟩ / c).re - 1| ≤ ‖f ⟨y.1, hWU y.2⟩ / c - 1‖ := by
      simpa using Complex.abs_re_le_norm (f ⟨y.1, hWU y.2⟩ / c - 1)
    have hlt' : |(f ⟨y.1, hWU y.2⟩ / c).re - 1| < 1 := lt_of_le_of_lt hre hlt
    linarith [(abs_lt.mp hlt').1]
  have hh_mdiff : ContMDiff (𝓘(ℂ, Fin d → ℂ)) (𝓘(ℂ, ℂ)) ∞
      (fun y : W => Complex.log (qW.1 y) + Complex.log c) := by
    intro y
    exact ((Complex.contDiffAt_log (hslit y)).contMDiffAt.comp y (qW.contMDiff y)).add contMDiffAt_const
  let h : (P₂ d X).obj (op W) := ⟨fun y => Complex.log (qW.1 y) + Complex.log c, hh_mdiff⟩
  refine ⟨(P₂ d X).germ W x hxW h, ?_⟩
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  have hres : (gPre d X).app (op W) h = (P₃ d X).map (homOfLE hWU).op u := by
    apply Additive.toMul.injective
    apply Units.ext
    refine Subtype.ext <| funext fun y => ?_
    change Complex.exp (Complex.log (qW.1 y) + Complex.log c) = f ⟨y.1, hWU y.2⟩
    have hne_div : qW.1 y ≠ 0 := Complex.slitPlane_ne_zero (hslit y)
    rw [Complex.exp_add, Complex.exp_log hne_div, Complex.exp_log hfx_ne, hqW_val y,
      div_mul_cancel₀ _ hfx_ne]
  rw [hres]
  exact TopCat.Presheaf.germ_res_apply (P₃ d X) (homOfLE hWU) x hxW u

/-- Short exactness of `preComplex` on every stalk `x : X`. -/
lemma stalk_preComplex_shortExact (x : X) :
    ((preComplex d X).map (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x)).ShortExact where
  exact := stalk_preComplex_exact d X x
  mono_f := (AddCommGrpCat.mono_iff_injective _).mpr (stalk_fPre_injective d X x)
  epi_g := (AddCommGrpCat.epi_iff_surjective _).mpr (stalk_gPre_surjective d X x)

/-- The sheafified exponential short complex `0 → ℤ → 𝒪 → 𝒪ˣ → 1`. -/
def expSheafComplex : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X)) :=
  let J := Opens.grothendieckTopology (TopCat.of X)
  let F := presheafToSheaf J AddCommGrpCat.{0}
  ShortComplex.mk (F.map (fPre d X)) (F.map (gPre d X)) (by
    have hcomp : F.map (fPre d X) ≫ F.map (gPre d X) = F.map (fPre d X ≫ gPre d X) :=
      (F.map_comp (fPre d X) (gPre d X)).symm
    change F.map (fPre d X) ≫ F.map (gPre d X) = 0
    rw [hcomp, fPre_comp_gPre]
    let adj := sheafificationAdjunction J AddCommGrpCat.{0}
    apply (adj.homEquiv (P₁ X) (F.obj (P₃ d X))).injective
    change CategoryTheory.toSheafify J (P₁ X) ≫ (F.map (0 : P₁ X ⟶ P₃ d X)).hom =
      CategoryTheory.toSheafify J (P₁ X) ≫ (0 : F.obj (P₁ X) ⟶ F.obj (P₃ d X)).hom
    rw [← CategoryTheory.toSheafify_naturality J (0 : P₁ X ⟶ P₃ d X)]
    simp)

/-- At each stalk `x`, sheafification induces an isomorphism from the presheaf stalk complex
to the sheaf stalk complex. -/
def stalkIsoSheafify (x : X) :
    (preComplex d X).map (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x) ≅
      (expSheafComplex d X).map
        (TopCat.Sheaf.forget AddCommGrpCat.{0} (TopCat.of X) ⋙
          TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x) :=
  let J := Opens.grothendieckTopology (TopCat.of X)
  let st := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x
  let i₁ : ((preComplex d X).map st).X₁ ≅
      ((expSheafComplex d X).map (TopCat.Sheaf.forget AddCommGrpCat.{0} (TopCat.of X) ⋙ st)).X₁ :=
    @asIso _ _ _ _ (st.map (CategoryTheory.toSheafify J (P₁ X)))
      (TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{0} (P₁ X))
  let i₂ : ((preComplex d X).map st).X₂ ≅
      ((expSheafComplex d X).map (TopCat.Sheaf.forget AddCommGrpCat.{0} (TopCat.of X) ⋙ st)).X₂ :=
    @asIso _ _ _ _ (st.map (CategoryTheory.toSheafify J (P₂ d X)))
      (TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{0} (P₂ d X))
  let i₃ : ((preComplex d X).map st).X₃ ≅
      ((expSheafComplex d X).map (TopCat.Sheaf.forget AddCommGrpCat.{0} (TopCat.of X) ⋙ st)).X₃ :=
    @asIso _ _ _ _ (st.map (CategoryTheory.toSheafify J (P₃ d X)))
      (TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{0} (P₃ d X))
  ShortComplex.isoMk i₁ i₂ i₃
    (by
      change st.map (CategoryTheory.toSheafify J (P₁ X)) ≫
          st.map ((presheafToSheaf J AddCommGrpCat.{0}).map (fPre d X)).hom =
        st.map (fPre d X) ≫ st.map (CategoryTheory.toSheafify J (P₂ d X))
      rw [← st.map_comp, ← st.map_comp]
      congr 1
      exact (CategoryTheory.toSheafify_naturality J (fPre d X)).symm)
    (by
      change st.map (CategoryTheory.toSheafify J (P₂ d X)) ≫
          st.map ((presheafToSheaf J AddCommGrpCat.{0}).map (gPre d X)).hom =
        st.map (gPre d X) ≫ st.map (CategoryTheory.toSheafify J (P₃ d X))
      rw [← st.map_comp, ← st.map_comp]
      congr 1
      exact (CategoryTheory.toSheafify_naturality J (gPre d X)).symm)

lemma expSheafComplex_shortExact : (expSheafComplex d X).ShortExact := by
  have hstalk : ∀ x : X,
      ((expSheafComplex d X).map
        (TopCat.Sheaf.forget AddCommGrpCat.{0} (TopCat.of X) ⋙
          TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x)).ShortExact :=
    fun x => (ShortComplex.shortExact_iff_of_iso (stalkIsoSheafify d X x)).mp
      (stalk_preComplex_shortExact d X x)
  have hex : (expSheafComplex d X).Exact :=
    (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact (expSheafComplex d X)).mpr
      fun x => (hstalk x).exact
  have hmono : Mono (expSheafComplex d X).f := by
    let T : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X)) :=
      ShortComplex.mk (0 : (0 : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X)) ⟶ (expSheafComplex d X).X₁)
        (expSheafComplex d X).f (by simp)
    refine (T.exact_iff_mono rfl).mp ?_
    rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
    intro x
    have hmx : Mono ((expSheafComplex d X).map
        (TopCat.Sheaf.forget AddCommGrpCat.{0} (TopCat.of X) ⋙
          TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x)).f := (hstalk x).mono_f
    exact ((T.map (TopCat.Sheaf.forget AddCommGrpCat.{0} (TopCat.of X) ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x)).exact_iff_mono (by
          change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
            ((TopCat.Sheaf.forget AddCommGrpCat.{0} (TopCat.of X)).map 0) = 0
          simp only [Functor.map_zero])).mpr hmx
  have hepi : Epi (expSheafComplex d X).g := by
    let T : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X)) :=
      ShortComplex.mk (expSheafComplex d X).g
        (0 : (expSheafComplex d X).X₃ ⟶ (0 : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X))) (by simp)
    refine (T.exact_iff_epi rfl).mp ?_
    rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
    intro x
    have hex' : Epi ((expSheafComplex d X).map
        (TopCat.Sheaf.forget AddCommGrpCat.{0} (TopCat.of X) ⋙
          TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x)).g := (hstalk x).epi_g
    exact ((T.map (TopCat.Sheaf.forget AddCommGrpCat.{0} (TopCat.of X) ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x)).exact_iff_epi (by
          change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
            ((TopCat.Sheaf.forget AddCommGrpCat.{0} (TopCat.of X)).map 0) = 0
          simp only [Functor.map_zero])).mpr hex'
  exact ShortComplex.ShortExact.mk hex

end ExponentialSequenceH1

theorem OMA.solution : OMA.R_mo_346293_R1.H1 := by
  intro d X _ _ _ _ _
  exact ⟨ExponentialSequenceH1.expSheafComplex d X,
    ExponentialSequenceH1.expSheafComplex_shortExact d X,
    ⟨Iso.refl _⟩, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩
