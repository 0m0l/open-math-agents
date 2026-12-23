import OMAStatements.S_mo_387230
import Mathlib

/-!
Proof of mo-387230.

Let `u i = (1, x i)` be the homogeneous vertex vectors and `G` the group of vertex
permutations realised projectively: `g u i = a i • u (σ i)` with `a i > 0`. Averaging the
weights over the finite group `G` (geometric mean, then an `N`-th root of a product of
commuting diagonal maps, taken as a Lagrange polynomial in that map) gives weights
`c i > 0` and, for every `σ ∈ G`, a linear map `H σ` with `H σ (c i • u i) = c (σ i) • u (σ i)`.
The functional `φ₀ = Σ_ρ fst ∘ H ρ` is positive on the vertices, the rescaled points
`p i = u i / φ₀ (u i)` are permuted by each `H σ`, and so is their centroid `z`.
In coordinates `(φ₀, projection of ker φ₀ along z)` every `σ ∈ G` acts linearly. Linear actions
are always projective, and projective actions are conjugated back to `G` by the new chart.
-/

namespace OMA.P_mo_387230

open OMA.S_mo_387230 Polynomial

theorem ext_equiv {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} (v : ι → E) (σ : Equiv.Perm ι) (L : E →ₗ[ℝ] E)
    (hL : ∀ i, L (v i) = v (σ i)) : ∃ h : E ≃ₗ[ℝ] E, ∀ i, h (v i) = v (σ i) := by
  set V0 := Submodule.span ℝ (Set.range v) with hV0
  have hmap : V0.map L = V0 := by
    rw [hV0, Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨x, ⟨i, rfl⟩, rfl⟩
      exact ⟨σ i, (hL i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨v (σ.symm i), ⟨σ.symm i, rfl⟩, by rw [hL, Equiv.apply_symm_apply]⟩
  have hle : ∀ x ∈ V0, L x ∈ V0 := fun x hx => hmap ▸ Submodule.mem_map_of_mem hx
  let L0 : V0 →ₗ[ℝ] V0 := L.restrict hle
  have hsurj : Function.Surjective L0 := by
    rintro ⟨y, hy⟩
    rw [← hmap] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨⟨x, hx⟩, rfl⟩
  have hinj : Function.Injective L0 := LinearMap.injective_iff_surjective.mpr hsurj
  let L0e : V0 ≃ₗ[ℝ] V0 := LinearEquiv.ofBijective L0 ⟨hinj, hsurj⟩
  obtain ⟨Q, hc⟩ := Submodule.exists_isCompl V0
  let PP := Submodule.prodEquivOfIsCompl V0 Q hc
  refine ⟨PP.symm.trans ((L0e.prodCongr (LinearEquiv.refl ℝ Q)).trans PP), fun i => ?_⟩
  have hvi : v i ∈ V0 := Submodule.subset_span ⟨i, rfl⟩
  have h1 : PP.symm (v i) = ((⟨v i, hvi⟩ : V0), 0) :=
    Submodule.prodEquivOfIsCompl_symm_apply_left V0 Q hc (⟨v i, hvi⟩ : V0)
  simp only [LinearEquiv.trans_apply, h1]
  simp [PP, L0e, L0]
  exact hL i

theorem alg (A P Q : ℝ) (N : ℕ) (hN : 0 < N) (hA : 0 < A) (hP : 0 < P) (hQ : 0 < Q) :
    (A ^ N * P / Q) ^ (-(1 / (N : ℝ))) * A = P ^ (-(1 / (N : ℝ))) / Q ^ (-(1 / (N : ℝ))) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Real.div_rpow (by positivity) hQ.le, Real.mul_rpow (by positivity) hP.le,
    ← Real.rpow_natCast, ← Real.rpow_mul hA.le]
  have : (N : ℝ) * (-(1 / (N : ℝ))) = -1 := by field_simp
  rw [this, Real.rpow_neg_one]
  have hA' : A ≠ 0 := hA.ne'
  field_simp

theorem weights {ι W : Type*} [Fintype ι] [AddCommGroup W] [Module ℝ W]
    (u : ι → W) (G : Subgroup (Equiv.Perm ι)) [Fintype G]
    (g : G → W ≃ₗ[ℝ] W) (a : G → ι → ℝ) (ha : ∀ ρ i, 0 < a ρ i)
    (hg : ∀ ρ i, g ρ (u i) = a ρ i • u ((ρ : Equiv.Perm ι) i)) :
    ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ ∀ σ : G, ∃ H : W →ₗ[ℝ] W,
      ∀ i, H (u i) = (c ((σ : Equiv.Perm ι) i) / c i) • u ((σ : Equiv.Perm ι) i) := by
  classical
  set N := Fintype.card G with hNdef
  have hN : 0 < N := Fintype.card_pos
  let Pi' : ι → ℝ := fun i => ∏ ρ : G, a ρ i
  have hPi : ∀ i, 0 < Pi' i := fun i => Finset.prod_pos (fun ρ _ => ha ρ i)
  let c : ι → ℝ := fun i => (Pi' i) ^ (-(1 / (N : ℝ)))
  refine ⟨c, fun i => Real.rpow_pos_of_pos (hPi i) _, fun σ => ?_⟩
  have hmul : ∀ (ρ τ : G) i, ((ρ * τ : G) : Equiv.Perm ι) i =
      (ρ : Equiv.Perm ι) ((τ : Equiv.Perm ι) i) := fun ρ τ i => rfl
  let lam : G → ι → ℝ := fun ρ i => a σ i * a ρ ((σ : Equiv.Perm ι) i) / a (ρ * σ) i
  let Eρ : G → Module.End ℝ W := fun ρ =>
    (g (ρ * σ)).symm.toLinearMap ∘ₗ (g ρ).toLinearMap ∘ₗ (g σ).toLinearMap
  have hE : ∀ ρ i, Eρ ρ (u i) = lam ρ i • u i := by
    intro ρ i
    have h1 : (g (ρ * σ)).symm (u ((ρ : Equiv.Perm ι) ((σ : Equiv.Perm ι) i))) =
        (a (ρ * σ) i)⁻¹ • u i := by
      rw [LinearEquiv.symm_apply_eq, map_smul, hg, hmul, smul_smul,
        inv_mul_cancel₀ (ha _ _).ne', one_smul]
    simp only [Eρ, LinearMap.comp_apply, LinearEquiv.coe_coe, hg, map_smul, h1, smul_smul, lam]
    congr 1
  have hlist : ∀ (L : List G) i, (L.map Eρ).prod (u i) = (L.map (fun ρ => lam ρ i)).prod • u i := by
    intro L i
    induction L with
    | nil => simp
    | cons ρ L ih =>
      simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, map_smul, hE, smul_smul]
      congr 1
      ring
  let D : Module.End ℝ W := ((Finset.univ : Finset G).toList.map Eρ).prod
  let Lam : ι → ℝ := fun i => ∏ ρ : G, lam ρ i
  have hD : ∀ i, D (u i) = Lam i • u i := by
    intro i
    rw [hlist, Finset.prod_map_toList]
  have hreidx : ∀ i, ∏ ρ : G, a (ρ * σ) i = Pi' i := by
    intro i
    exact Fintype.prod_equiv (Equiv.mulRight σ) _ _ (fun ρ => rfl)
  have hLam : ∀ i, Lam i = (a σ i) ^ N * Pi' ((σ : Equiv.Perm ι) i) / Pi' i := by
    intro i
    simp only [Lam, lam, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, hreidx]
    rfl
  let S : Finset ℝ := Finset.univ.image Lam
  let q : ℝ[X] := Lagrange.interpolate S id (fun t => t ^ (-(1 / (N : ℝ))))
  let R : Module.End ℝ W := aeval D q
  have hR : ∀ i, R (u i) = (Lam i) ^ (-(1 / (N : ℝ))) • u i := by
    intro i
    rw [Module.End.aeval_apply_of_mem_apply_eq_smul (hD i)]
    congr 1
    have := Lagrange.eval_interpolate_at_node (s := S) (v := id)
      (fun t => t ^ (-(1 / (N : ℝ)))) (Set.injOn_id _) (Finset.mem_image_of_mem Lam (Finset.mem_univ i))
    exact this
  refine ⟨(g σ).toLinearMap ∘ₗ R, fun i => ?_⟩
  simp only [LinearMap.comp_apply, hR, map_smul, LinearEquiv.coe_coe, hg, smul_smul]
  congr 1
  rw [hLam]
  exact alg _ _ _ N hN (ha _ _) (hPi _) (hPi _)

theorem lift_project {d : ℕ} (q : Homogeneous d) (hq : q.1 ≠ 0) :
    lift (project q) = q.1⁻¹ • q := by
  refine Prod.ext ?_ ?_
  · simp [lift, inv_mul_cancel₀ hq]
  · simp [lift, project]

theorem final {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → Space d)
    (G : Subgroup (Equiv.Perm ι)) [Fintype G]
    (hG : ∀ σ, σ ∈ G ↔ ProjectiveAction v σ)
    (c : ι → ℝ) (hc : ∀ i, 0 < c i) (H : G → Homogeneous d →ₗ[ℝ] Homogeneous d)
    (hH : ∀ ρ i, H ρ (lift (v i)) =
      (c ((ρ : Equiv.Perm ι) i) / c i) • lift (v ((ρ : Equiv.Perm ι) i))) :
    ∃ T : Homogeneous d ≃ₗ[ℝ] Homogeneous d, (∀ i, 0 < (T (lift (v i))).1) ∧
      ∀ σ, ProjectiveAction (fun i => project (T (lift (v i)))) σ ↔
        LinearAction (fun i => project (T (lift (v i)))) σ := by
  classical
  set u : ι → Homogeneous d := fun i => lift (v i) with hu
  have hu1 : ∀ i, (u i).1 = 1 := fun i => rfl
  let s : ι → ℝ := fun i => ∑ ρ : G, c ((ρ : Equiv.Perm ι) i)
  have hs : ∀ i, 0 < s i := fun i =>
    Finset.sum_pos (fun ρ _ => hc _) Finset.univ_nonempty
  have hsσ : ∀ (σ : G) i, s ((σ : Equiv.Perm ι) i) = s i := by
    intro σ i
    exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ (fun ρ => rfl)
  let φ0 : Homogeneous d →ₗ[ℝ] ℝ := ∑ ρ : G, (LinearMap.fst ℝ ℝ (Space d)) ∘ₗ H ρ
  have hφu : ∀ i, φ0 (u i) = s i / c i := by
    intro i
    simp only [φ0, LinearMap.sum_apply, LinearMap.comp_apply, hu, hH,
      LinearMap.fst_apply, Prod.smul_fst, smul_eq_mul, s, Finset.sum_div]
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    simp [lift]
  have hφpos : ∀ i, 0 < φ0 (u i) := fun i => by rw [hφu]; exact div_pos (hs i) (hc i)
  let p : ι → Homogeneous d := fun i => (φ0 (u i))⁻¹ • u i
  have hp1 : ∀ i, φ0 (p i) = 1 := fun i => by
    simp only [p, map_smul, smul_eq_mul]; exact inv_mul_cancel₀ (hφpos i).ne'
  have hHu : ∀ (ρ : G) i, H ρ (u i) = (c ((ρ : Equiv.Perm ι) i) / c i) • u ((ρ : Equiv.Perm ι) i) :=
    hH
  have hHp : ∀ (σ : G) i, H σ (p i) = p ((σ : Equiv.Perm ι) i) := by
    intro σ i
    simp only [p, map_smul, hHu, smul_smul, hφu, hsσ]
    congr 1
    have := hc i; have := hc ((σ : Equiv.Perm ι) i); have := hs i
    field_simp
  set n := Fintype.card ι with hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
  let z : Homogeneous d := (n : ℝ)⁻¹ • ∑ i, p i
  have hz1 : φ0 z = 1 := by
    simp only [z, map_smul, map_sum, hp1, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      nsmul_eq_mul, mul_one]
    rw [← hn]; exact inv_mul_cancel₀ hnpos.ne'
  have hHz : ∀ σ : G, H σ z = z := by
    intro σ
    simp only [z, map_smul, map_sum, hHp]
    congr 1
    exact Equiv.sum_comp (σ : Equiv.Perm ι) p
  let K := LinearMap.ker φ0
  let πK : Homogeneous d →ₗ[ℝ] K :=
    (LinearMap.id - φ0.smulRight z).codRestrict K (fun x => LinearMap.mem_ker.mpr (by
      simp [hz1]))
  have hπK : ∀ x, (πK x : Homogeneous d) = x - φ0 x • z := fun x => rfl
  have hrange : LinearMap.range φ0 = ⊤ := by
    refine LinearMap.range_eq_top.mpr (fun t => ⟨t • z, by simp [hz1]⟩)
  have hfinK : Module.finrank ℝ K = Module.finrank ℝ (Space d) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker φ0
    rw [hrange, finrank_top, Module.finrank_self, Module.finrank_prod, Module.finrank_self] at h1
    simp only [Module.finrank_fin_fun]
    change Module.finrank ℝ (LinearMap.ker φ0) = d
    simp only [Module.finrank_fin_fun] at h1
    omega
  let e : K ≃ₗ[ℝ] Space d := LinearEquiv.ofFinrankEq K (Space d) hfinK
  let Tl : Homogeneous d →ₗ[ℝ] Homogeneous d := LinearMap.prod φ0 (e.toLinearMap ∘ₗ πK)
  have hinj : Function.Injective Tl := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : φ0 x = 0 := congrArg Prod.fst hx
    have h2 : e (πK x) = 0 := congrArg Prod.snd hx
    have h3 : (πK x : Homogeneous d) = 0 := by
      rw [e.map_eq_zero_iff] at h2; rw [h2]; rfl
    rw [hπK, h1, zero_smul, sub_zero] at h3
    exact h3
  let T : Homogeneous d ≃ₗ[ℝ] Homogeneous d :=
    LinearEquiv.ofBijective Tl ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hT1 : ∀ x, (T x).1 = φ0 x := fun x => rfl
  have hT2 : ∀ x, (T x).2 = e (πK x) := fun x => rfl
  refine ⟨T, fun i => by rw [hT1]; exact hφpos i, fun σ => ?_⟩
  set w : ι → Space d := fun i => project (T (u i)) with hw
  have hTu : ∀ i, T (u i) = φ0 (u i) • lift (w i) := by
    intro i
    rw [hw]
    simp only
    rw [lift_project _ (by rw [hT1]; exact (hφpos i).ne'), smul_smul, hT1,
      mul_inv_cancel₀ (hφpos i).ne', one_smul]
  have hwe : ∀ i, w i = e (πK (p i)) := by
    intro i
    simp only [hw, project, hT1, hT2, p, map_smul]
  have hπz : πK z = 0 := by
    apply Subtype.ext; rw [hπK, hz1, one_smul, sub_self]; rfl
  constructor
  · intro hproj
    -- conjugate back to the original vertices
    have hσG : σ ∈ G := by
      rw [hG]
      obtain ⟨g, hg⟩ := hproj
      refine ⟨T.trans (g.trans T.symm), fun i => ?_⟩
      obtain ⟨a, ha, hga⟩ := hg i
      refine ⟨φ0 (u i) * a * (φ0 (u (σ i)))⁻¹,
        by have := hφpos i; have := hφpos (σ i); positivity, ?_⟩
      simp only [LinearEquiv.trans_apply]
      change T.symm (g (T (u i))) = _ • u (σ i)
      have hl : lift (w (σ i)) = (φ0 (u (σ i)))⁻¹ • T (u (σ i)) := by
        rw [hTu, smul_smul, inv_mul_cancel₀ (hφpos _).ne', one_smul]
      rw [hTu, map_smul]
      have hga' : g (lift (w i)) = a • lift (w (σ i)) := hga
      rw [hga', hl, smul_smul, smul_smul, map_smul, LinearEquiv.symm_apply_apply]
    let σG : G := ⟨σ, hσG⟩
    let L : Space d →ₗ[ℝ] Space d :=
      e.toLinearMap ∘ₗ πK ∘ₗ H σG ∘ₗ K.subtype ∘ₗ e.symm.toLinearMap
    have hL : ∀ i, L (w i) = w (σ i) := by
      intro i
      rw [hwe, hwe]
      simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
        Submodule.subtype_apply]
      congr 1
      apply Subtype.ext
      have e1 : (πK (p i) : Homogeneous d) = p i - z := by rw [hπK, hp1, one_smul]
      have e2 : H σG (p i - z) = p (σ i) - z := by rw [map_sub, hHp, hHz]
      have e3 : φ0 (p (σ i) - z) = 0 := by rw [map_sub, hp1, hz1, sub_self]
      rw [hπK, e1, e2, e3, zero_smul, sub_zero, hπK, hp1, one_smul]
    obtain ⟨h, hh⟩ := ext_equiv w σ L hL
    exact ⟨h, hh⟩
  · rintro ⟨h, hh⟩
    refine ⟨(LinearEquiv.refl ℝ ℝ).prodCongr h, fun i => ⟨1, one_pos, ?_⟩⟩
    simp [lift, hh]

end OMA.P_mo_387230

open OMA.S_mo_387230 OMA.P_mo_387230 in
theorem OMA.solution : type_of% @OMA.S_mo_387230.main := by
  intro d P ⟨s, hPs⟩
  classical
  have hsub : P.extremePoints ℝ ⊆ (s : Set (Space d)) := by
    rw [hPs]; exact extremePoints_convexHull_subset
  have hfin : (P.extremePoints ℝ).Finite := (s.finite_toSet).subset hsub
  have hhull : convexHull ℝ (P.extremePoints ℝ) = P := by
    have hcomp : IsCompact P := by rw [hPs]; exact s.finite_toSet.isCompact_convexHull ℝ
    have hconv : Convex ℝ P := by rw [hPs]; exact convex_convexHull ℝ _
    have := closure_convexHull_extremePoints hcomp hconv
    rwa [(hfin.isClosed_convexHull ℝ).closure_eq] at this
  haveI : Fintype (P.extremePoints ℝ) := hfin.fintype
  -- positivity on P from positivity at the extreme points
  have hpos_all : ∀ T : Homogeneous d ≃ₗ[ℝ] Homogeneous d,
      (∀ x : P.extremePoints ℝ, 0 < (T (lift x.val)).1) → ∀ x ∈ P, 0 < (T (lift x)).1 := by
    intro T hT x hx
    rw [← hhull] at hx
    refine convexHull_min (t := {y : Space d | 0 < (T (lift y)).1}) ?_ ?_ hx
    · intro y hy; exact hT ⟨y, hy⟩
    · intro y hy z hz a b ha hb hab
      have hl : lift (a • y + b • z) = a • lift y + b • lift z := by
        refine Prod.ext ?_ ?_
        · simp [lift, hab]
        · simp [lift]
      simp only [Set.mem_setOf_eq] at hy hz ⊢
      rw [hl, map_add, map_smul, map_smul, Prod.fst_add, Prod.smul_fst, Prod.smul_fst,
        smul_eq_mul, smul_eq_mul]
      rcases ha.lt_or_eq with ha' | ha'
      · nlinarith
      · subst ha'
        have hb1 : b = 1 := by linarith
        subst hb1
        simpa using hz
  by_cases hne : Nonempty (P.extremePoints ℝ)
  · let v : P.extremePoints ℝ → Space d := fun x => x.val
    let G : Subgroup (Equiv.Perm (P.extremePoints ℝ)) :=
      { carrier := {σ | ProjectiveAction v σ}
        mul_mem' := by
          rintro σ τ ⟨g1, h1⟩ ⟨g2, h2⟩
          refine ⟨g2.trans g1, fun i => ?_⟩
          obtain ⟨a2, ha2, e2⟩ := h2 i
          obtain ⟨a1, ha1, e1⟩ := h1 (τ i)
          refine ⟨a2 * a1, mul_pos ha2 ha1, ?_⟩
          simp only [LinearEquiv.trans_apply, e2, map_smul, e1, smul_smul, Equiv.Perm.mul_apply]
        one_mem' := ⟨LinearEquiv.refl ℝ _, fun i => ⟨1, one_pos, by simp⟩⟩
        inv_mem' := by
          rintro σ ⟨g, hg⟩
          refine ⟨g.symm, fun i => ?_⟩
          obtain ⟨a, ha, e⟩ := hg (σ⁻¹ i)
          refine ⟨a⁻¹, inv_pos.mpr ha, ?_⟩
          rw [LinearEquiv.symm_apply_eq, map_smul, e, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
          simp }
    haveI : Fintype G := Fintype.ofFinite G
    have hpa : ∀ ρ : G, ∃ g : Homogeneous d ≃ₗ[ℝ] Homogeneous d,
        ∀ i, ∃ a : ℝ, 0 < a ∧ g (lift (v i)) = a • lift (v ((ρ : Equiv.Perm _) i)) :=
      fun ρ => ρ.2
    choose g hg using hpa
    choose a ha hga using hg
    obtain ⟨c, hc, hH⟩ := weights (fun i => lift (v i)) G g a ha hga
    choose H hH' using hH
    obtain ⟨T, hT1, hT2⟩ := final v G (fun σ => Iff.rfl) c hc H hH'
    exact ⟨T, hpos_all T hT1, hT2⟩
  · rw [not_nonempty_iff] at hne
    refine ⟨LinearEquiv.refl ℝ _, ?_, ?_⟩
    · intro x hx
      rw [← hhull] at hx
      have : P.extremePoints ℝ = ∅ := Set.eq_empty_of_isEmpty _
      rw [this, convexHull_empty] at hx
      exact absurd hx (Set.notMem_empty x)
    · intro σ
      exact ⟨fun _ => ⟨LinearEquiv.refl ℝ _, fun i => isEmptyElim i⟩,
        fun _ => ⟨LinearEquiv.refl ℝ _, fun i => isEmptyElim i⟩⟩
