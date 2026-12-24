import OMAReductions.R_opg_jones_conjecture_R1_H1_R1
import Mathlib

/-!
Proof of `OMA.R_opg_jones_conjecture_R1_H1_R1.H1` (Jones' Conjecture for planar graphs
with cycle packing number `1`, showing `feedbackVertexNumber G ≤ 2`).

We prove the stronger result that every finite graph having a `DisjointDrawing` in `ℂ`
(in particular every planar graph) with no two vertex-disjoint cycles has a feedback vertex
set of size at most `2` (Lovász/Dirac, 1965).

1. Part A establishes non-planarity of `K_5` and `K_{3,3}` (`not_disjointDrawing_K5` and
   `not_disjointDrawing_K33`) via 1D continuous angle lifts, the Hanani-Tutte / Van Kampen
   mod-2 crossing parity theorem (`hanani_tutte_cr2_eq_zero`), an algebraic mod-2 triangle
   winding identity giving vertex-move invariance (`cr2_invariant`), and explicit integer
   general-position witnesses.
2. Part B proves `fvs_le_two_of_disjointDrawing` by strong induction on `|V|`: peeling
   vertices of degree at most `1`, suppressing vertices of degree `2` (preserving
   `DisjointDrawing` via `DisjointDrawing.ofSubdivision`), showing `6 ≤ |V|` via `K_5`
   non-planarity when `δ(G) ≥ 3` and `fvs(G) ≥ 3`, bounding minimum cycle length `L ≤ 4`,
   and ruling out both `L = 4` (`case_cycle_four`) and `L = 3` (`case_cycle_three`) via
   `K_{3,3}` subdivisions and disjoint cycle constructions.
-/

namespace JonesH1

section PartA

open SimpleGraph OMA.S_opg_jones_conjecture Complex

/-- A drawing of `G` in `ℂ` where vertex-disjoint edges have disjoint continuous arcs. -/
structure DisjointDrawing {V : Type*} (G : SimpleGraph V) where
  pos : V → ℂ
  arc : ∀ u v : V, G.Adj u v → Path (pos u) (pos v)
  disjoint_arcs : ∀ u₁ v₁ u₂ v₂ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
    u₁ ≠ u₂ → u₁ ≠ v₂ → v₁ ≠ u₂ → v₁ ≠ v₂ →
    ∀ s t : unitInterval, arc u₁ v₁ h₁ s ≠ arc u₂ v₂ h₂ t

private def pairToC (p : ℝ × ℝ) : ℂ := ⟨p.1, p.2⟩

private lemma pairToC_injective : Function.Injective pairToC := by
  intro a b h
  ext
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

private lemma continuous_pairToC : Continuous pairToC := by
  have heq : pairToC = fun p => (p.1 : ℂ) + (p.2 : ℂ) * I := by
    funext p; apply Complex.ext <;> simp [pairToC]
  rw [heq]
  exact (Complex.continuous_ofReal.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)

/-- Every planar graph (in the topological sense of `IsPlanar`) has a `DisjointDrawing`. -/
lemma disjointDrawing_of_isPlanar {V : Type} {G : SimpleGraph V} (hP : IsPlanar G) :
    Nonempty (DisjointDrawing G) := by
  classical
  rcases hP with ⟨pos, arc, hpos_inj, _, hends, havoid_v, havoid_e⟩
  have hmem_ends : ∀ u v (h : G.Adj u v),
      let e : G.edgeSet := ⟨s(u, v), h⟩
      (arc e 0 = pos u ∧ arc e 1 = pos v) ∨ (arc e 0 = pos v ∧ arc e 1 = pos u) := by
    intro u v h
    have he := hends ⟨s(u, v), h⟩
    simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at he
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩
  let mkArc : ∀ u v : V, G.Adj u v → Path (pairToC (pos u)) (pairToC (pos v)) := fun u v h =>
    let e : G.edgeSet := ⟨s(u, v), h⟩
    if h0 : arc e 0 = pos u then
      have h1 : arc e 1 = pos v := by
        rcases hmem_ends u v h with ⟨_, hb⟩ | ⟨ha, _⟩
        · exact hb
        · exact absurd (hpos_inj (h0.symm.trans ha)) (G.ne_of_adj h)
      { toFun := fun t => pairToC (arc e t)
        continuous_toFun := continuous_pairToC.comp (arc e).continuous
        source' := by simp [h0]
        target' := by simp [h1] }
    else
      have h01 : arc e 0 = pos v ∧ arc e 1 = pos u := by
        rcases hmem_ends u v h with ⟨ha, _⟩ | hab
        · exact absurd ha h0
        · exact hab
      { toFun := fun t => pairToC (arc e (unitInterval.symm t))
        continuous_toFun := continuous_pairToC.comp ((arc e).continuous.comp unitInterval.continuous_symm)
        source' := by simp [h01.2]
        target' := by simp [h01.1] }
  have hmkArc_mem : ∀ u v (h : G.Adj u v) (t : unitInterval),
      ∃ s : unitInterval, mkArc u v h t = pairToC (arc ⟨s(u, v), h⟩ s) := by
    intro u v h t
    dsimp only [mkArc]
    split_ifs
    · exact ⟨t, rfl⟩
    · exact ⟨unitInterval.symm t, rfl⟩
  refine ⟨⟨fun v => pairToC (pos v), mkArc, ?_⟩⟩
  intro u₁ v₁ u₂ v₂ h₁ h₂ hu₁₂ hu₁v₂ hv₁u₂ hv₁₂ s t heq
  obtain ⟨s', hs'⟩ := hmkArc_mem u₁ v₁ h₁ s
  obtain ⟨t', ht'⟩ := hmkArc_mem u₂ v₂ h₂ t
  rw [hs', ht'] at heq
  have hpeq : arc ⟨s(u₁, v₁), h₁⟩ s' = arc ⟨s(u₂, v₂), h₂⟩ t' := pairToC_injective heq
  have hed_ne : (⟨s(u₁, v₁), h₁⟩ : G.edgeSet) ≠ ⟨s(u₂, v₂), h₂⟩ := by
    intro heq'
    have hs2 : s(u₁, v₁) = s(u₂, v₂) := congrArg Subtype.val heq'
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hs2
    rcases hs2 with ⟨ha, _⟩ | ⟨ha, _⟩
    · exact hu₁₂ ha
    · exact hu₁v₂ ha
  have hend_of_bdry : ∀ u v (h : G.Adj u v) (r : unitInterval),
      (r : ℝ) ∉ Set.Ioo (0 : ℝ) 1 →
      arc ⟨s(u, v), h⟩ r = pos u ∨ arc ⟨s(u, v), h⟩ r = pos v := by
    intro u v h r hr
    have hr0 : (0 : ℝ) ≤ r := r.2.1
    have hr1 : (r : ℝ) ≤ 1 := r.2.2
    have hcases : r = 0 ∨ r = 1 := by
      rcases eq_or_lt_of_le hr0 with h0 | h0
      · left; exact Subtype.ext h0.symm
      · rcases eq_or_lt_of_le hr1 with h1 | h1
        · right; exact Subtype.ext h1
        · exact absurd ⟨h0, h1⟩ hr
    rcases hcases with rfl | rfl
    · rcases hmem_ends u v h with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact Or.inl ha
      · exact Or.inr ha
    · rcases hmem_ends u v h with ⟨_, hb⟩ | ⟨_, hb⟩
      · exact Or.inr hb
      · exact Or.inl hb
  by_cases hs_int : (s' : ℝ) ∈ Set.Ioo (0 : ℝ) 1
  · by_cases ht_int : (t' : ℝ) ∈ Set.Ioo (0 : ℝ) 1
    · exact havoid_e _ _ hed_ne s' t' hs_int ht_int hpeq
    · rcases hend_of_bdry u₂ v₂ h₂ t' ht_int with h2 | h2
      · exact havoid_v _ s' hs_int u₂ (hpeq.trans h2)
      · exact havoid_v _ s' hs_int v₂ (hpeq.trans h2)
  · by_cases ht_int : (t' : ℝ) ∈ Set.Ioo (0 : ℝ) 1
    · rcases hend_of_bdry u₁ v₁ h₁ s' hs_int with h1 | h1
      · exact havoid_v _ t' ht_int u₁ (hpeq.symm.trans h1)
      · exact havoid_v _ t' ht_int v₁ (hpeq.symm.trans h1)
    · rcases hend_of_bdry u₁ v₁ h₁ s' hs_int with h1 | h1 <;>
        rcases hend_of_bdry u₂ v₂ h₂ t' ht_int with h2 | h2
      · exact hu₁₂ (hpos_inj (h1.symm.trans (hpeq.trans h2)))
      · exact hu₁v₂ (hpos_inj (h1.symm.trans (hpeq.trans h2)))
      · exact hv₁u₂ (hpos_inj (h1.symm.trans (hpeq.trans h2)))
      · exact hv₁₂ (hpos_inj (h1.symm.trans (hpeq.trans h2)))

-- ### Section 1: 1D Angle Lift and Square Lemma

private lemma eq_of_exp_mul_I_eq_of_abs_sub_lt {a b : ℝ}
    (heq : Complex.exp (a * I) = Complex.exp (b * I)) (habs : |a - b| < 2 * Real.pi) :
    a = b := by
  rw [Complex.exp_eq_exp_iff_exists_int] at heq
  rcases heq with ⟨k, hk⟩
  have him := congrArg Complex.im hk
  simp only [ofReal_re, add_im, mul_im, intCast_re, intCast_im, re_ofNat, im_ofNat,
    ofReal_im, mul_re, zero_mul, sub_zero, add_zero, I_re, I_im, mul_one, mul_zero] at him
  have hsub : a - b = (k : ℝ) * (2 * Real.pi) := by linarith
  rw [hsub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at habs
  have hk1 : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
  have hk0 : k = 0 := by
    rw [← Int.cast_abs] at hk1
    have hlt : |k| < 1 := by exact_mod_cast hk1
    rcases abs_lt.mp hlt with ⟨h1, h2⟩
    omega
  subst hk0
  simp at hsub
  linarith

private lemma exp_arg_mul_I_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp (Complex.arg z * I) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, ofReal_one, one_mul] at h
  exact h

private lemma re_div_pos_of_norm_sub_lt_one {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hdist : ‖z - w‖ < 1) : 0 < (z / w).re := by
  have hsq : ‖z - w‖ ^ 2 < 1 := by nlinarith [norm_nonneg (z - w)]
  have hnorm_sq : ∀ x : ℂ, ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := fun x => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hzsq : z.re ^ 2 + z.im ^ 2 = 1 := by rw [← hnorm_sq, hz]; norm_num
  have hwsq : w.re ^ 2 + w.im ^ 2 = 1 := by rw [← hnorm_sq, hw]; norm_num
  have hsubsq : (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 < 1 := by
    have h1 := hnorm_sq (z - w)
    simp only [sub_re, sub_im] at h1
    linarith
  have hre : (z / w).re = z.re * w.re + z.im * w.im := by
    rw [Complex.div_re, Complex.normSq_apply]
    have hns : w.re * w.re + w.im * w.im = 1 := by nlinarith
    rw [hns, div_one, div_one]
  rw [hre]
  nlinarith

private lemma abs_arg_lt_pi_div_two_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    |Complex.arg z| < Real.pi / 2 := by
  have hmem := Complex.arg_mem_Ioc z
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hcos : Real.cos (Complex.arg z) = z.re / ‖z‖ := Complex.cos_arg hz0
  have hcos_pos : 0 < Real.cos (Complex.arg z) := by
    rw [hcos]
    exact div_pos hz (norm_pos_iff.mpr hz0)
  rw [abs_lt]
  constructor
  · by_contra hle
    push Not at hle
    have hcos_np : Real.cos (Complex.arg z) ≤ 0 := by
      rw [← Real.cos_neg]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [hmem.1])
    linarith
  · by_contra hle
    push Not at hle
    have hcos_np : Real.cos (Complex.arg z) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hle (by linarith [hmem.2])
    linarith

private lemma unit_exists_lift (u : C(unitInterval, ℂ)) (hu : ∀ t, ‖u t‖ = 1) :
    ∃ f : C(unitInterval, ℝ), ∀ t, Complex.exp (f t * I) = u t := by
  have huc : UniformContinuous u := CompactSpace.uniformContinuous_of_continuous u.continuous
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδpos, hδ⟩ := huc 1 zero_lt_one
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    have : (0 : ℝ) < 1 / δ := by positivity
    linarith
  have hNreal : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hstep : 1 / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hNreal]
    have : 1 < (N : ℝ) * δ := by
      have h1 := (div_lt_iff₀ hδpos).mp hN
      linarith
    linarith
  have hind : ∀ k : ℕ, k ≤ N →
      ∃ f : ℝ → ℝ, Continuous f ∧
        ∀ t : unitInterval, (t : ℝ) ≤ (k : ℝ) / (N : ℝ) → Complex.exp (f t * I) = u t := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => Complex.arg (u 0), continuous_const, fun t ht => ?_⟩
      have ht0 : t = 0 := Subtype.ext (le_antisymm (by simpa using ht) t.2.1)
      subst ht0
      exact exp_arg_mul_I_of_norm_eq_one (hu 0)
    | succ k ih =>
      intro hkN
      obtain ⟨fk, hfk_cont, hfk_lift⟩ := ih (Nat.le_of_succ_le hkN)
      let a : ℝ := (k : ℝ) / (N : ℝ)
      let b : ℝ := ((k + 1 : ℕ) : ℝ) / (N : ℝ)
      have ha0 : 0 ≤ a := by positivity
      have hb1 : b ≤ 1 := by
        dsimp only [b]
        rw [div_le_one hNreal]
        exact_mod_cast hkN
      have hab : a ≤ b := by
        dsimp only [a, b]
        apply div_le_div_of_nonneg_right _ hNreal.le
        exact_mod_cast Nat.le_succ k
      have ha1 : a ≤ 1 := hab.trans hb1
      let ta : unitInterval := ⟨a, ha0, ha1⟩
      let clamp : ℝ → unitInterval := fun x =>
        ⟨max a (min b x),
          le_trans ha0 (le_max_left _ _),
          max_le ha1 (le_trans (min_le_left _ _) hb1)⟩
      have hclamp_cont : Continuous clamp := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_const.max (continuous_const.min continuous_id)
      have hclamp_dist : ∀ x : ℝ, dist (clamp x) ta < δ := by
        intro x
        rw [Subtype.dist_eq, Real.dist_eq]
        have h1 : a ≤ (clamp x : ℝ) := le_max_left _ _
        have h2 : (clamp x : ℝ) ≤ b := max_le hab (min_le_left _ _)
        have hdiff : b - a = 1 / (N : ℝ) := by
          dsimp only [a, b]
          push_cast
          ring
        rw [abs_of_nonneg (sub_nonneg.mpr h1)]
        linarith
      have hre_pos : ∀ x : ℝ, 0 < (u (clamp x) / u ta).re := fun x =>
        re_div_pos_of_norm_sub_lt_one (hu _) (hu _) (by
          have h := hδ (hclamp_dist x)
          simpa [dist_eq_norm] using h)
      let g : ℝ → ℝ := fun x => fk a + Complex.arg (u (clamp x) / u ta)
      have hg_cont : Continuous g := by
        refine continuous_const.add ?_
        rw [continuous_iff_continuousAt]
        intro x
        have harg : ContinuousAt Complex.arg (u (clamp x) / u ta) :=
          Complex.continuousAt_arg (Or.inl (hre_pos x))
        have hdiv : ContinuousAt (fun y => u (clamp y) / u ta) x :=
          (u.continuous.comp hclamp_cont).continuousAt.div continuousAt_const (by
            intro h0; have := hu ta; simp [h0] at this)
        exact ContinuousAt.comp (g := Complex.arg) (f := fun y => u (clamp y) / u ta) harg hdiv
      let fnext : ℝ → ℝ := fun x => if x ≤ a then fk x else g x
      have hfnext_cont : Continuous fnext := by
        refine Continuous.if_le hfk_cont hg_cont continuous_id continuous_const ?_
        intro x hx
        have hcl : clamp x = ta := by
          apply Subtype.ext
          dsimp only [clamp, ta]
          rw [hx, min_eq_right hab, max_self]
        dsimp only [g]
        rw [hcl, hx, div_self (by intro h0; have := hu ta; simp [h0] at this),
          Complex.arg_one, add_zero]
      refine ⟨fnext, hfnext_cont, fun t ht => ?_⟩
      dsimp only [fnext]
      split_ifs with hta
      · exact hfk_lift t hta
      · push Not at hta
        have hcl : clamp (t : ℝ) = t := by
          apply Subtype.ext
          dsimp only [clamp]
          rw [min_eq_right ht, max_eq_right hta.le]
        dsimp only [g]
        rw [hcl, ofReal_add, add_mul, Complex.exp_add]
        have hfk_a : Complex.exp (fk a * I) = u ta := hfk_lift ta le_rfl
        have hnorm_div : ‖u t / u ta‖ = 1 := by
          rw [norm_div, hu t, hu ta, div_one]
        rw [hfk_a, exp_arg_mul_I_of_norm_eq_one hnorm_div]
        have hne : u ta ≠ 0 := by intro h0; have := hu ta; simp [h0] at this
        exact mul_div_cancel₀ _ hne
  obtain ⟨f, hf_cont, hf_lift⟩ := hind N le_rfl
  refine ⟨⟨fun t => f t, hf_cont.comp continuous_subtype_val⟩, fun t => ?_⟩
  apply hf_lift t
  rw [div_self hNreal.ne']
  exact t.2.2

private lemma lift_diff_unique {u : unitInterval → ℂ} {f g : C(unitInterval, ℝ)}
    (hf : ∀ t, Complex.exp (f t * I) = u t) (hg : ∀ t, Complex.exp (g t * I) = u t) :
    f 1 - f 0 = g 1 - g 0 := by
  have hlc : IsLocallyConstant (fun t : unitInterval => f t - g t) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t₀
    have hcont : ContinuousAt (fun t : unitInterval => f t - g t) t₀ :=
      (f.continuous.sub g.continuous).continuousAt
    have hmem : Set.Ioo ((f t₀ - g t₀) - 2 * Real.pi) ((f t₀ - g t₀) + 2 * Real.pi) ∈
        nhds (f t₀ - g t₀) :=
      Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    filter_upwards [hcont.preimage_mem_nhds hmem] with t ht
    have habs : |(f t - g t) - (f t₀ - g t₀)| < 2 * Real.pi := by
      rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
    have hexp1 : Complex.exp (((f t - g t : ℝ) : ℂ) * I) = 1 := by
      rw [ofReal_sub, sub_mul, Complex.exp_sub, hf t, hg t, div_self]
      intro h0
      have := Complex.exp_ne_zero (f t * I)
      exact this ((hf t).trans h0)
    have hexp2 : Complex.exp (((f t₀ - g t₀ : ℝ) : ℂ) * I) = 1 := by
      rw [ofReal_sub, sub_mul, Complex.exp_sub, hf t₀, hg t₀, div_self]
      intro h0
      have := Complex.exp_ne_zero (f t₀ * I)
      exact this ((hf t₀).trans h0)
    exact eq_of_exp_mul_I_eq_of_abs_sub_lt (hexp1.trans hexp2.symm) habs
  have heq : f 1 - g 1 = f 0 - g 0 := hlc.apply_eq_of_isPreconnected isPreconnected_univ
    (Set.mem_univ 1) (Set.mem_univ 0)
  linarith

private noncomputable def unitAngleChange (u : C(unitInterval, ℂ)) (hu : ∀ t, ‖u t‖ = 1) : ℝ :=
  let f := Classical.choose (unit_exists_lift u hu)
  f 1 - f 0

private lemma unitAngleChange_eq_of_lift {u : C(unitInterval, ℂ)} (hu : ∀ t, ‖u t‖ = 1)
    {f : C(unitInterval, ℝ)} (hf : ∀ t, Complex.exp (f t * I) = u t) :
    unitAngleChange u hu = f 1 - f 0 :=
  lift_diff_unique (Classical.choose_spec (unit_exists_lift u hu)) hf

private lemma unitAngleChange_neg {u : C(unitInterval, ℂ)} (hu : ∀ t, ‖u t‖ = 1)
    (hnu : ∀ t, ‖(-u) t‖ = 1) :
    unitAngleChange (-u) hnu = unitAngleChange u hu := by
  obtain ⟨f, hf⟩ := unit_exists_lift u hu
  let f' : C(unitInterval, ℝ) := ⟨fun t => f t + Real.pi, f.continuous.add continuous_const⟩
  have hf' : ∀ t, Complex.exp (f' t * I) = (-u) t := fun t => by
    change Complex.exp (((f t + Real.pi : ℝ) : ℂ) * I) = -(u t)
    rw [ofReal_add, add_mul, Complex.exp_add, hf t, Complex.exp_pi_mul_I]
    ring
  rw [unitAngleChange_eq_of_lift hnu hf', unitAngleChange_eq_of_lift hu hf]
  dsimp only [f', ContinuousMap.coe_mk]
  ring

private noncomputable def normalizeCurve (γ : C(unitInterval, ℂ)) (hγ : ∀ t, γ t ≠ 0) :
    C(unitInterval, ℂ) :=
  ⟨fun t => γ t / (‖γ t‖ : ℂ),
    γ.continuous.div (Complex.continuous_ofReal.comp (continuous_norm.comp γ.continuous))
      (fun t => by simp [hγ t])⟩

private lemma norm_normalizeCurve (γ : C(unitInterval, ℂ)) (hγ : ∀ t, γ t ≠ 0) (t : unitInterval) :
    ‖normalizeCurve γ hγ t‖ = 1 := by
  dsimp only [normalizeCurve, ContinuousMap.coe_mk]
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr (hγ t))]

/-- Net angle change along a continuous nonvanishing curve `γ : [0, 1] → ℂ \ {0}`. -/
noncomputable def angleChange (γ : C(unitInterval, ℂ)) (hγ : ∀ t, γ t ≠ 0) : ℝ :=
  unitAngleChange (normalizeCurve γ hγ) (norm_normalizeCurve γ hγ)

lemma angleChange_eq_of_lift {γ : C(unitInterval, ℂ)} (hγ : ∀ t, γ t ≠ 0)
    {f : C(unitInterval, ℝ)} (hf : ∀ t, Complex.exp (f t * I) = γ t / (‖γ t‖ : ℂ)) :
    angleChange γ hγ = f 1 - f 0 :=
  unitAngleChange_eq_of_lift (norm_normalizeCurve γ hγ) hf

lemma exp_angleChange_mul_I {γ : C(unitInterval, ℂ)} (hγ : ∀ t, γ t ≠ 0) :
    Complex.exp (angleChange γ hγ * I) =
      (γ 1 / (‖γ 1‖ : ℂ)) / (γ 0 / (‖γ 0‖ : ℂ)) := by
  obtain ⟨f, hf⟩ := unit_exists_lift (normalizeCurve γ hγ) (norm_normalizeCurve γ hγ)
  rw [angleChange_eq_of_lift hγ hf, ofReal_sub, sub_mul, Complex.exp_sub, hf 1, hf 0]
  rfl

lemma angleChange_neg {γ : C(unitInterval, ℂ)} (hγ : ∀ t, γ t ≠ 0)
    (hnγ : ∀ t, (-γ) t ≠ 0) :
    angleChange (-γ) hnγ = angleChange γ hγ := by
  have heq : normalizeCurve (-γ) hnγ = -(normalizeCurve γ hγ) := by
    ext t
    change -(γ t) / (‖-(γ t)‖ : ℂ) = -(γ t / (‖γ t‖ : ℂ))
    rw [norm_neg, neg_div]
  unfold angleChange
  have hnu : ∀ t, ‖(-(normalizeCurve γ hγ)) t‖ = 1 := fun t => by
    change ‖-(normalizeCurve γ hγ t)‖ = 1
    rw [norm_neg]
    exact norm_normalizeCurve γ hγ t
  have h1 : unitAngleChange (normalizeCurve (-γ) hnγ) (norm_normalizeCurve (-γ) hnγ) =
      unitAngleChange (-(normalizeCurve γ hγ)) hnu := by
    congr 1
  exact h1.trans (unitAngleChange_neg (norm_normalizeCurve γ hγ) hnu)

/-- The Square Lemma: for any nonvanishing continuous map on `[0, 1] × [0, 1]`,
the signed sum of `angleChange` around the boundary of the square is `0`. -/
lemma angleChange_square (H : C(unitInterval × unitInterval, ℂ)) (hH : ∀ p, H p ≠ 0) :
    let bot : C(unitInterval, ℂ) := ⟨fun s => H (s, 0), H.continuous.comp (continuous_id.prodMk continuous_const)⟩
    let top : C(unitInterval, ℂ) := ⟨fun s => H (s, 1), H.continuous.comp (continuous_id.prodMk continuous_const)⟩
    let right : C(unitInterval, ℂ) := ⟨fun t => H (1, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
    let left : C(unitInterval, ℂ) := ⟨fun t => H (0, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
    angleChange bot (fun s => hH (s, 0)) + angleChange right (fun t => hH (1, t)) -
      angleChange top (fun s => hH (s, 1)) - angleChange left (fun t => hH (0, t)) = 0 := by
  intro bot top right left
  let U : C(unitInterval × unitInterval, ℂ) :=
    ⟨fun p => H p / (‖H p‖ : ℂ),
      H.continuous.div (Complex.continuous_ofReal.comp (continuous_norm.comp H.continuous))
        (fun p => by simp [hH p])⟩
  have hUnorm : ∀ p, ‖U p‖ = 1 := fun p => by
    dsimp only [U, ContinuousMap.coe_mk]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (hH p))]
  let hSlice : unitInterval → C(unitInterval, ℂ) := fun t =>
    ⟨fun s => H (s, t), H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let uSlice : unitInterval → C(unitInterval, ℂ) := fun t =>
    normalizeCurve (hSlice t) (fun s => hH (s, t))
  obtain ⟨liftR, hliftR⟩ := unit_exists_lift (normalizeCurve right (fun t => hH (1, t)))
    (norm_normalizeCurve right (fun t => hH (1, t)))
  obtain ⟨liftL, hliftL⟩ := unit_exists_lift (normalizeCurve left (fun t => hH (0, t)))
    (norm_normalizeCurve left (fun t => hH (0, t)))
  have huc : UniformContinuous U := CompactSpace.uniformContinuous_of_continuous U.continuous
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδpos, hδ⟩ := huc 1 zero_lt_one
  let Φ : unitInterval → ℝ := fun t =>
    angleChange (hSlice t) (fun s => hH (s, t)) - liftR t + liftL t
  have hlc : IsLocallyConstant Φ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t₀
    obtain ⟨f₀, hf₀⟩ := unit_exists_lift (uSlice t₀) (norm_normalizeCurve _ _)
    have hnb1 : {t : unitInterval | dist t t₀ < δ} ∈ nhds t₀ :=
      Metric.ball_mem_nhds t₀ hδpos
    have hnbR : {t : unitInterval | |liftR t - liftR t₀| < Real.pi / 2} ∈ nhds t₀ := by
      have hc : ContinuousAt (fun t => liftR t - liftR t₀) t₀ :=
        (liftR.continuous.sub continuous_const).continuousAt
      have hm : Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∈ nhds (0 : ℝ) :=
        Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      filter_upwards [hc.preimage_mem_nhds (by simpa using hm)] with t ht
      exact abs_lt.mpr ht
    have hnbL : {t : unitInterval | |liftL t - liftL t₀| < Real.pi / 2} ∈ nhds t₀ := by
      have hc : ContinuousAt (fun t => liftL t - liftL t₀) t₀ :=
        (liftL.continuous.sub continuous_const).continuousAt
      have hm : Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∈ nhds (0 : ℝ) :=
        Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      filter_upwards [hc.preimage_mem_nhds (by simpa using hm)] with t ht
      exact abs_lt.mpr ht
    filter_upwards [Filter.inter_mem hnb1 (Filter.inter_mem hnbR hnbL)] with t ⟨htδ, htR, htL⟩
    change Dist.dist t t₀ < δ at htδ
    change |liftR t - liftR t₀| < Real.pi / 2 at htR
    change |liftL t - liftL t₀| < Real.pi / 2 at htL
    have hre : ∀ s : unitInterval, 0 < (U (s, t) / U (s, t₀)).re := fun s =>
      re_div_pos_of_norm_sub_lt_one (hUnorm _) (hUnorm _) (by
        have hdist : dist (s, t) (s, t₀) < δ := by
          rw [Prod.dist_eq]
          dsimp only
          rw [_root_.dist_self]
          exact max_lt hδpos htδ
        simpa [dist_eq_norm] using hδ hdist)
    let ft : C(unitInterval, ℝ) :=
      ⟨fun s => f₀ s + Complex.arg (U (s, t) / U (s, t₀)), by
        refine f₀.continuous.add ?_
        rw [continuous_iff_continuousAt]
        intro s
        have harg : ContinuousAt Complex.arg (U (s, t) / U (s, t₀)) :=
          Complex.continuousAt_arg (Or.inl (hre s))
        have hdiv : ContinuousAt (fun s' => U (s', t) / U (s', t₀)) s :=
          (U.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt.div
            (U.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
            (by intro h0; have := hUnorm (s, t₀); simp [h0] at this)
        exact ContinuousAt.comp (g := Complex.arg) (f := fun s' => U (s', t) / U (s', t₀)) harg hdiv⟩
    have hft_lift : ∀ s : unitInterval, Complex.exp (ft s * I) = H (s, t) / (‖H (s, t)‖ : ℂ) := fun s => by
      change Complex.exp (((f₀ s + Complex.arg (U (s, t) / U (s, t₀)) : ℝ) : ℂ) * I) = U (s, t)
      rw [ofReal_add, add_mul, Complex.exp_add]
      have hf0s : Complex.exp (f₀ s * I) = U (s, t₀) := hf₀ s
      have hnd : ‖U (s, t) / U (s, t₀)‖ = 1 := by
        rw [norm_div, hUnorm, hUnorm, div_one]
      rw [hf0s, exp_arg_mul_I_of_norm_eq_one hnd]
      have hne : U (s, t₀) ≠ 0 := by intro h0; have := hUnorm (s, t₀); simp [h0] at this
      exact mul_div_cancel₀ _ hne
    have hargR : Complex.arg (U (1, t) / U (1, t₀)) = liftR t - liftR t₀ := by
      have hexp1 : Complex.exp (Complex.arg (U (1, t) / U (1, t₀)) * I) = U (1, t) / U (1, t₀) :=
        exp_arg_mul_I_of_norm_eq_one (by rw [norm_div, hUnorm, hUnorm, div_one])
      have hexp2 : Complex.exp (((liftR t - liftR t₀ : ℝ) : ℂ) * I) = U (1, t) / U (1, t₀) := by
        rw [ofReal_sub, sub_mul, Complex.exp_sub, hliftR t, hliftR t₀]
        rfl
      have habs1 : |Complex.arg (U (1, t) / U (1, t₀))| < Real.pi / 2 :=
        abs_arg_lt_pi_div_two_of_re_pos (hre 1)
      have habs : |Complex.arg (U (1, t) / U (1, t₀)) - (liftR t - liftR t₀)| < 2 * Real.pi := by
        have htri := abs_sub_le (Complex.arg (U (1, t) / U (1, t₀))) 0 (liftR t - liftR t₀)
        simp only [sub_zero, zero_sub, abs_neg] at htri
        linarith [Real.pi_pos]
      exact eq_of_exp_mul_I_eq_of_abs_sub_lt (hexp1.trans hexp2.symm) habs
    have hargL : Complex.arg (U (0, t) / U (0, t₀)) = liftL t - liftL t₀ := by
      have hexp1 : Complex.exp (Complex.arg (U (0, t) / U (0, t₀)) * I) = U (0, t) / U (0, t₀) :=
        exp_arg_mul_I_of_norm_eq_one (by rw [norm_div, hUnorm, hUnorm, div_one])
      have hexp2 : Complex.exp (((liftL t - liftL t₀ : ℝ) : ℂ) * I) = U (0, t) / U (0, t₀) := by
        rw [ofReal_sub, sub_mul, Complex.exp_sub, hliftL t, hliftL t₀]
        rfl
      have habs1 : |Complex.arg (U (0, t) / U (0, t₀))| < Real.pi / 2 :=
        abs_arg_lt_pi_div_two_of_re_pos (hre 0)
      have habs : |Complex.arg (U (0, t) / U (0, t₀)) - (liftL t - liftL t₀)| < 2 * Real.pi := by
        have htri := abs_sub_le (Complex.arg (U (0, t) / U (0, t₀))) 0 (liftL t - liftL t₀)
        simp only [sub_zero, zero_sub, abs_neg] at htri
        linarith [Real.pi_pos]
      exact eq_of_exp_mul_I_eq_of_abs_sub_lt (hexp1.trans hexp2.symm) habs
    dsimp only [Φ]
    rw [angleChange_eq_of_lift (fun s => hH (s, t)) hft_lift,
      angleChange_eq_of_lift (fun s => hH (s, t₀)) hf₀]
    dsimp only [ft, ContinuousMap.coe_mk]
    linarith
  have hΦeq : Φ 1 = Φ 0 := hlc.apply_eq_of_isPreconnected isPreconnected_univ
    (Set.mem_univ 1) (Set.mem_univ 0)
  dsimp only [Φ] at hΦeq
  have hR : angleChange right (fun t => hH (1, t)) = liftR 1 - liftR 0 :=
    angleChange_eq_of_lift _ hliftR
  have hL : angleChange left (fun t => hH (0, t)) = liftL 1 - liftL 0 :=
    angleChange_eq_of_lift _ hliftL
  change angleChange top (fun s => hH (s, 1)) - liftR 1 + liftL 1 =
    angleChange bot (fun s => hH (s, 0)) - liftR 0 + liftL 0 at hΦeq
  linarith

-- ### Section 2: Orientation, Straight Segments, Crossing Parity, and Triangle Identity

/-- Twice the signed area of triangle `(a, b, c)`. -/
def orient (a b c : ℂ) : ℝ :=
  (b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re)

lemma orient_cycle (a b c : ℂ) : orient b c a = orient a b c := by
  unfold orient; ring

lemma orient_swap (a b c : ℂ) : orient a c b = -orient a b c := by
  unfold orient; ring

lemma orient_swap_first (a b c : ℂ) : orient b a c = -orient a b c := by
  unfold orient; ring

lemma orient_plucker (a b c d : ℂ) :
    orient a b c + orient b a d = orient c d b + orient d c a := by
  unfold orient; ring

lemma orient_affine_right (a b c d : ℂ) (t : ℝ) :
    orient a b ((1 - t) * c + t * d) = (1 - t) * orient a b c + t * orient a b d := by
  unfold orient
  simp only [add_re, add_im, mul_re, mul_im, sub_re, sub_im, one_re, one_im,
    ofReal_re, ofReal_im]
  ring

lemma ne_of_orient_ne_zero {a b c : ℂ} (h : orient a b c ≠ 0) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;> apply h <;> unfold orient <;> ring

lemma div_im_eq_orient (a b c : ℂ) :
    ((b - c) / (a - c)).im = orient a b c / Complex.normSq (a - c) := by
  rw [Complex.div_im]
  unfold orient
  simp only [sub_re, sub_im]
  ring

lemma div_im_pos_iff_orient_pos {a b c : ℂ} (h : orient a b c ≠ 0) :
    0 < ((b - c) / (a - c)).im ↔ 0 < orient a b c := by
  have hac : a - c ≠ 0 := sub_ne_zero.mpr (ne_of_orient_ne_zero h).2.1
  have hns : 0 < Complex.normSq (a - c) := Complex.normSq_pos.mpr hac
  rw [div_im_eq_orient, div_pos_iff_of_pos_right hns]

lemma div_im_neg_iff_orient_neg {a b c : ℂ} (h : orient a b c ≠ 0) :
    ((b - c) / (a - c)).im < 0 ↔ orient a b c < 0 := by
  have hac : a - c ≠ 0 := sub_ne_zero.mpr (ne_of_orient_ne_zero h).2.1
  have hns : 0 < Complex.normSq (a - c) := Complex.normSq_pos.mpr hac
  rw [div_im_eq_orient, div_neg_iff]
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · linarith
    · exact h1
  · intro h1
    exact Or.inr ⟨h1, hns⟩

/-- Straight-line path in `ℂ` from `a` to `b`. -/
def segPath (a b : ℂ) : Path a b where
  toFun := fun s => ((1 - (s : ℝ) : ℝ) : ℂ) * a + ((s : ℝ) : ℂ) * b
  continuous_toFun :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).mul continuous_const).add
      ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
  source' := by simp
  target' := by simp

/-- Directed angle from `a - c` to `b - c`. -/
noncomputable def segAngle (a b c : ℂ) : ℝ :=
  Complex.arg ((b - c) / (a - c))

lemma segAngle_swap {a b c : ℂ} (h : orient a b c ≠ 0) :
    segAngle b a c = -segAngle a b c := by
  unfold segAngle
  have hne : ((b - c) / (a - c)).im ≠ 0 := by
    rw [div_im_eq_orient]
    exact div_ne_zero h (Complex.normSq_pos.mpr (sub_ne_zero.mpr (ne_of_orient_ne_zero h).2.1)).ne'
  have hinv : (a - c) / (b - c) = ((b - c) / (a - c))⁻¹ := (inv_div (b - c) (a - c)).symm
  rw [hinv, Complex.arg_inv]
  have hnot : ¬ ((((b - c) / (a - c)).im = 0) ∧ (((b - c) / (a - c)).re ≤ 0)) := fun hc => hne hc.1
  have hpi : Complex.arg ((b - c) / (a - c)) ≠ Real.pi := by
    intro harg
    have hsin := Complex.sin_arg ((b - c) / (a - c))
    rw [harg, Real.sin_pi] at hsin
    have hnz : (b - c) / (a - c) ≠ 0 :=
      div_ne_zero (sub_ne_zero.mpr (ne_of_orient_ne_zero h).2.2)
        (sub_ne_zero.mpr (ne_of_orient_ne_zero h).2.1)
    have : ((b - c) / (a - c)).im = 0 := by
      have hpos : (0 : ℝ) < ‖(b - c) / (a - c)‖ := norm_pos_iff.mpr hnz
      exact (div_eq_zero_iff.mp hsin.symm).resolve_right hpos.ne'
    exact hne this
  rw [if_neg hpi]

lemma segAngle_pos_of_orient_pos {a b c : ℂ} (h : 0 < orient a b c) :
    0 < segAngle a b c ∧ segAngle a b c < Real.pi := by
  have him : 0 < ((b - c) / (a - c)).im := (div_im_pos_iff_orient_pos h.ne').mpr h
  have hmem := Complex.arg_mem_Ioc ((b - c) / (a - c))
  have hsin : 0 < Real.sin (segAngle a b c) := by
    unfold segAngle
    rw [Complex.sin_arg]
    have hnz : (b - c) / (a - c) ≠ 0 := by intro h0; simp [h0] at him
    exact div_pos him (norm_pos_iff.mpr hnz)
  constructor
  · by_contra hle
    push Not at hle
    have hsn : Real.sin (segAngle a b c) ≤ 0 := by
      have h1 : 0 ≤ -(segAngle a b c) := by linarith
      have h2 : -(segAngle a b c) ≤ Real.pi := by unfold segAngle; linarith [hmem.1]
      have h3 := Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
      rw [Real.sin_neg] at h3
      linarith
    linarith
  · exact lt_of_le_of_ne hmem.2 (by intro heq; change Complex.arg ((b - c) / (a - c)) = Real.pi at heq; unfold segAngle at hsin; rw [heq, Real.sin_pi] at hsin; linarith)

lemma segAngle_neg_of_orient_neg {a b c : ℂ} (h : orient a b c < 0) :
    -Real.pi < segAngle a b c ∧ segAngle a b c < 0 := by
  have hpos : 0 < orient b a c := by rw [orient_swap_first]; linarith
  have h1 := segAngle_pos_of_orient_pos hpos
  rw [segAngle_swap h.ne] at h1
  constructor <;> linarith

lemma segPath_sub_ne_zero {a b c : ℂ} (h : orient a b c ≠ 0) (s : unitInterval) :
    segPath a b s - c ≠ 0 := by
  intro heq
  have hsub : segPath a b s - c = ((1 - (s : ℝ) : ℝ) : ℂ) * (a - c) + ((s : ℝ) : ℂ) * (b - c) := by
    change ((1 - (s : ℝ) : ℝ) : ℂ) * a + ((s : ℝ) : ℂ) * b - c = _
    push_cast; ring
  have hor := orient_affine_right a b a b (s : ℝ)
  have hzero : orient a c (segPath a b s) = 0 := by
    have : segPath a b s = c := sub_eq_zero.mp heq
    rw [this]; unfold orient; ring
  have hlin : orient a c (segPath a b s) = (s : ℝ) * orient a c b := by
    have h1 := orient_affine_right a c a b (s : ℝ)
    have h2 : orient a c a = 0 := by unfold orient; ring
    change orient a c (((1 - (s : ℝ) : ℝ) : ℂ) * a + ((s : ℝ) : ℂ) * b) = _
    have hcast : ((1 - (s : ℝ) : ℝ) : ℂ) = 1 - ((s : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, h1, h2, mul_zero, zero_add]
  rw [hlin, orient_swap] at hzero
  have hs0 : (s : ℝ) = 0 := by
    rcases mul_eq_zero.mp hzero with hs0 | hneg
    · exact hs0
    · exact absurd (neg_eq_zero.mp hneg) h
  have : a - c = 0 := by
    have h0 : segPath a b s = a := by
      change ((1 - (s : ℝ) : ℝ) : ℂ) * a + ((s : ℝ) : ℂ) * b = a
      rw [hs0]; simp
    rwa [h0] at heq
  exact (ne_of_orient_ne_zero h).2.1 (sub_eq_zero.mp this)

lemma angleChange_segPath {a b c : ℂ} (h : orient a b c ≠ 0) :
    let γ : C(unitInterval, ℂ) := ⟨fun s => segPath a b s - c, (segPath a b).continuous.sub continuous_const⟩
    angleChange γ (segPath_sub_ne_zero h) = segAngle a b c := by
  intro γ
  have hac : a - c ≠ 0 := sub_ne_zero.mpr (ne_of_orient_ne_zero h).2.1
  let ratio : unitInterval → ℂ := fun s => (segPath a b s - c) / (a - c)
  have hratio_eq : ∀ s : unitInterval,
      ratio s = ((1 - (s : ℝ) : ℝ) : ℂ) + ((s : ℝ) : ℂ) * ((b - c) / (a - c)) := fun s => by
    dsimp only [ratio, segPath, Path.coe_mk_mk]
    field_simp [hac]
    push_cast; ring
  have hratio_slit : ∀ s : unitInterval, ratio s ∈ Complex.slitPlane := fun s => by
    rcases eq_or_lt_of_le s.2.1 with hs0 | hspos
    · left
      rw [hratio_eq, ← hs0]
      simp
    · right
      rw [hratio_eq]
      simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_add]
      rw [div_im_eq_orient]
      exact mul_ne_zero hspos.ne' (div_ne_zero h (Complex.normSq_pos.mpr hac).ne')
  let f : C(unitInterval, ℝ) :=
    ⟨fun s => Complex.arg (a - c) + Complex.arg (ratio s), by
      refine continuous_const.add ?_
      rw [continuous_iff_continuousAt]
      intro s
      have hcont_r : ContinuousAt ratio s :=
        ((segPath a b).continuous.sub continuous_const).continuousAt.div continuousAt_const hac
      exact (Complex.continuousAt_arg (hratio_slit s)).comp hcont_r⟩
  have hflift : ∀ s : unitInterval, Complex.exp (f s * I) = γ s / (‖γ s‖ : ℂ) := fun s => by
    change Complex.exp (((Complex.arg (a - c) + Complex.arg (ratio s) : ℝ) : ℂ) * I) =
      (segPath a b s - c) / (‖segPath a b s - c‖ : ℂ)
    rw [ofReal_add, add_mul, Complex.exp_add]
    have h1 : Complex.exp (Complex.arg (a - c) * I) = (a - c) / (‖a - c‖ : ℂ) := by
      have hm := Complex.norm_mul_exp_arg_mul_I (a - c)
      have hnz : (‖a - c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hac)
      exact eq_div_of_mul_eq hnz (by rw [mul_comm]; exact hm)
    have hrz : ratio s ≠ 0 := div_ne_zero (segPath_sub_ne_zero h s) hac
    have h2 : Complex.exp (Complex.arg (ratio s) * I) = ratio s / (‖ratio s‖ : ℂ) := by
      have hm := Complex.norm_mul_exp_arg_mul_I (ratio s)
      have hnz : (‖ratio s‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hrz)
      exact eq_div_of_mul_eq hnz (by rw [mul_comm]; exact hm)
    rw [h1, h2]
    dsimp only [ratio]
    have hna : (‖a - c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hac)
    have hns : (‖segPath a b s - c‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (segPath_sub_ne_zero h s))
    rw [norm_div, ofReal_div]
    field_simp [hac, hna, hns]
  rw [angleChange_eq_of_lift (segPath_sub_ne_zero h) hflift]
  dsimp only [f, ratio, ContinuousMap.coe_mk]
  have hr0 : (segPath a b 0 - c) / (a - c) = 1 := by simp [segPath, div_self hac]
  have hr1 : (segPath a b 1 - c) / (a - c) = (b - c) / (a - c) := by simp [segPath]
  rw [hr0, hr1, Complex.arg_one]
  unfold segAngle
  ring

/-- Mod-2 crossing predicate for two straight segments `[a, b]` and `[c, d]` in general position. -/
noncomputable def crossZ2 (a b c d : ℂ) : ZMod 2 :=
  if orient a b c * orient a b d < 0 ∧ orient c d a * orient c d b < 0 then 1 else 0

lemma crossZ2_swap_left (a b c d : ℂ) : crossZ2 b a c d = crossZ2 a b c d := by
  unfold crossZ2
  rw [orient_swap_first b a c, orient_swap_first b a d, neg_mul_neg]
  have hcomm : orient c d b * orient c d a = orient c d a * orient c d b := mul_comm _ _
  rw [hcomm]

lemma crossZ2_swap_right (a b c d : ℂ) : crossZ2 a b d c = crossZ2 a b c d := by
  unfold crossZ2
  rw [orient_swap_first d c a, orient_swap_first d c b, neg_mul_neg]
  have hcomm : orient a b d * orient a b c = orient a b c * orient a b d := mul_comm _ _
  rw [hcomm]

lemma crossZ2_comm (a b c d : ℂ) : crossZ2 c d a b = crossZ2 a b c d := by
  unfold crossZ2
  simp only [and_comm]

/-- For four points in general position, the straight-segment angle difference `Δ`
equals `2π * k` for an integer `k` with `(k : ZMod 2) = crossZ2 a b c d`. -/
lemma segAngle_square_eq_crossZ2 {a b c d : ℂ}
    (habc : orient a b c ≠ 0) (habd : orient a b d ≠ 0)
    (hcda : orient c d a ≠ 0) (hcdb : orient c d b ≠ 0) :
    ∃ k : ℤ,
      segAngle a b c + segAngle c d b - segAngle a b d - segAngle c d a =
        (k : ℝ) * (2 * Real.pi) ∧
      (k : ZMod 2) = crossZ2 a b c d := by
  by_cases hcr : orient a b c * orient a b d < 0 ∧ orient c d a * orient c d b < 0
  · have hcr1 : crossZ2 a b c d = 1 := if_pos hcr
    have hexp_prod : Complex.exp (((segAngle a b c + segAngle c d b - segAngle a b d - segAngle c d a : ℝ) : ℂ) * I) = 1 := by
      have hbad : orient b a d ≠ 0 := by rw [orient_swap_first]; exact neg_ne_zero.mpr habd
      have hdca : orient d c a ≠ 0 := by rw [orient_swap_first]; exact neg_ne_zero.mpr hcda
      have hsum : segAngle a b c + segAngle c d b - segAngle a b d - segAngle c d a =
          segAngle a b c + segAngle c d b + segAngle b a d + segAngle d c a := by
        rw [segAngle_swap habd, segAngle_swap hcda]; ring
      rw [hsum]
      have hexp1 : ∀ x y z : ℂ, orient x y z ≠ 0 →
          Complex.exp (segAngle x y z * I) = ((y - z) / (x - z)) / (‖(y - z) / (x - z)‖ : ℂ) := by
        intro x y z hxyz
        unfold segAngle
        have hnz : (y - z) / (x - z) ≠ 0 :=
          div_ne_zero (sub_ne_zero.mpr (ne_of_orient_ne_zero hxyz).2.2)
            (sub_ne_zero.mpr (ne_of_orient_ne_zero hxyz).2.1)
        have hm := Complex.norm_mul_exp_arg_mul_I ((y - z) / (x - z))
        exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hnz))
          (by rw [mul_comm]; exact hm)
      push_cast
      rw [add_mul, add_mul, add_mul, Complex.exp_add, Complex.exp_add, Complex.exp_add,
        hexp1 a b c habc, hexp1 c d b hcdb, hexp1 b a d hbad, hexp1 d c a hdca]
      have hbc : b - c ≠ 0 := sub_ne_zero.mpr (ne_of_orient_ne_zero habc).2.2
      have hac : a - c ≠ 0 := sub_ne_zero.mpr (ne_of_orient_ne_zero habc).2.1
      have hdb : d - b ≠ 0 := sub_ne_zero.mpr (ne_of_orient_ne_zero hcdb).2.2
      have hcb : c - b ≠ 0 := sub_ne_zero.mpr (ne_of_orient_ne_zero hcdb).2.1
      have had : a - d ≠ 0 := sub_ne_zero.mpr (ne_of_orient_ne_zero hbad).2.2
      have hbd : b - d ≠ 0 := sub_ne_zero.mpr (ne_of_orient_ne_zero hbad).2.1
      have hca : c - a ≠ 0 := sub_ne_zero.mpr (ne_of_orient_ne_zero hdca).2.2
      have hda : d - a ≠ 0 := sub_ne_zero.mpr (ne_of_orient_ne_zero hdca).2.1
      have hprod1 : ((b - c) / (a - c)) * ((d - b) / (c - b)) *
          ((a - d) / (b - d)) * ((c - a) / (d - a)) = 1 := by
        field_simp [hac, hcb, hbd, hda]
        ring
      have hnorm1 : ‖(b - c) / (a - c)‖ * ‖(d - b) / (c - b)‖ *
          ‖(a - d) / (b - d)‖ * ‖(c - a) / (d - a)‖ = 1 := by
        rw [← norm_mul, ← norm_mul, ← norm_mul, hprod1, norm_one]
      have hnorm1C : (‖(b - c) / (a - c)‖ : ℂ) * (‖(d - b) / (c - b)‖ : ℂ) *
          (‖(a - d) / (b - d)‖ : ℂ) * (‖(c - a) / (d - a)‖ : ℂ) = 1 := by
        exact_mod_cast hnorm1
      calc
        ((b - c) / (a - c) / ↑‖(b - c) / (a - c)‖) * ((d - b) / (c - b) / ↑‖(d - b) / (c - b)‖) *
            ((a - d) / (b - d) / ↑‖(a - d) / (b - d)‖) * ((c - a) / (d - a) / ↑‖(c - a) / (d - a)‖)
          = (((b - c) / (a - c)) * ((d - b) / (c - b)) * ((a - d) / (b - d)) * ((c - a) / (d - a))) /
              ((↑‖(b - c) / (a - c)‖) * (↑‖(d - b) / (c - b)‖) *
                (↑‖(a - d) / (b - d)‖) * (↑‖(c - a) / (d - a)‖)) := by ring
        _ = 1 / 1 := by rw [hprod1, hnorm1C]
        _ = 1 := by norm_num
    rcases lt_or_gt_of_ne habc with hneg | hpos
    · have habd_pos : 0 < orient a b d := by nlinarith [hcr.1]
      have hbad_neg : orient b a d < 0 := by rw [orient_swap_first]; linarith
      have hsum_neg : orient c d b + orient d c a < 0 := by
        rw [← orient_plucker]; linarith
      have hsame : 0 < orient c d b * orient d c a := by
        rw [orient_swap_first c d a]; nlinarith [hcr.2]
      have hcdb_neg : orient c d b < 0 := by nlinarith
      have hdca_neg : orient d c a < 0 := by nlinarith
      have h1 := segAngle_neg_of_orient_neg hneg
      have h2 := segAngle_neg_of_orient_neg hcdb_neg
      have h3 := segAngle_neg_of_orient_neg hbad_neg
      have h4 := segAngle_neg_of_orient_neg hdca_neg
      have hrew : segAngle a b c + segAngle c d b - segAngle a b d - segAngle c d a =
          segAngle a b c + segAngle c d b + segAngle b a d + segAngle d c a := by
        rw [segAngle_swap habd, segAngle_swap hcda]; ring
      have hlt0 : segAngle a b c + segAngle c d b - segAngle a b d - segAngle c d a < 0 := by linarith
      have hgt4 : -4 * Real.pi < segAngle a b c + segAngle c d b - segAngle a b d - segAngle c d a := by linarith
      have heq : segAngle a b c + segAngle c d b - segAngle a b d - segAngle c d a = -2 * Real.pi := by
        apply eq_of_exp_mul_I_eq_of_abs_sub_lt
        · rw [hexp_prod]
          have : ((-2 * Real.pi : ℝ) : ℂ) * I = -(2 * Real.pi * I) := by push_cast; ring
          rw [this, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
        · rw [abs_lt]; constructor <;> linarith
      refine ⟨-1, ?_, ?_⟩
      · rw [heq]; push_cast; ring
      · rw [hcr1]; decide
    · have habd_neg : orient a b d < 0 := by nlinarith [hcr.1]
      have hbad_pos : 0 < orient b a d := by rw [orient_swap_first]; linarith
      have hsum_pos : 0 < orient c d b + orient d c a := by
        rw [← orient_plucker]; linarith
      have hsame : 0 < orient c d b * orient d c a := by
        rw [orient_swap_first c d a]; nlinarith [hcr.2]
      have hcdb_pos : 0 < orient c d b := by nlinarith
      have hdca_pos : 0 < orient d c a := by nlinarith
      have h1 := segAngle_pos_of_orient_pos hpos
      have h2 := segAngle_pos_of_orient_pos hcdb_pos
      have h3 := segAngle_pos_of_orient_pos hbad_pos
      have h4 := segAngle_pos_of_orient_pos hdca_pos
      have hrew : segAngle a b c + segAngle c d b - segAngle a b d - segAngle c d a =
          segAngle a b c + segAngle c d b + segAngle b a d + segAngle d c a := by
        rw [segAngle_swap habd, segAngle_swap hcda]; ring
      have hgt0 : 0 < segAngle a b c + segAngle c d b - segAngle a b d - segAngle c d a := by linarith
      have hlt4 : segAngle a b c + segAngle c d b - segAngle a b d - segAngle c d a < 4 * Real.pi := by linarith
      have heq : segAngle a b c + segAngle c d b - segAngle a b d - segAngle c d a = 2 * Real.pi := by
        apply eq_of_exp_mul_I_eq_of_abs_sub_lt
        · rw [hexp_prod]
          have : ((2 * Real.pi : ℝ) : ℂ) * I = 2 * Real.pi * I := by push_cast; ring
          rw [this, Complex.exp_two_pi_mul_I]
        · rw [abs_lt]; constructor <;> linarith
      refine ⟨1, ?_, ?_⟩
      · rw [heq]; push_cast; ring
      · rw [hcr1]; decide
  · have hcr0 : crossZ2 a b c d = 0 := if_neg hcr
    let H : C(unitInterval × unitInterval, ℂ) :=
      ⟨fun p => segPath a b p.1 - segPath c d p.2,
        ((segPath a b).continuous.comp continuous_fst).sub
          ((segPath c d).continuous.comp continuous_snd)⟩
    have hH : ∀ p, H p ≠ 0 := by
      intro ⟨s, t⟩ heq
      have hpeq : segPath a b s = segPath c d t := sub_eq_zero.mp heq
      have hor1 : orient a b (segPath c d t) = 0 := by
        rw [← hpeq]
        have h1 := orient_affine_right a b a b (s : ℝ)
        have h2 : orient a b a = 0 := by unfold orient; ring
        have h3 : orient a b b = 0 := by unfold orient; ring
        have hcast : segPath a b s = (1 - ((s : ℝ) : ℂ)) * a + ((s : ℝ) : ℂ) * b := by
          change ((1 - (s : ℝ) : ℝ) : ℂ) * a + ((s : ℝ) : ℂ) * b = _; push_cast; ring
        rw [hcast, h1, h2, h3]; ring
      have hor1' : (1 - (t : ℝ)) * orient a b c + (t : ℝ) * orient a b d = 0 := by
        have hcast : segPath c d t = (1 - ((t : ℝ) : ℂ)) * c + ((t : ℝ) : ℂ) * d := by
          change ((1 - (t : ℝ) : ℝ) : ℂ) * c + ((t : ℝ) : ℂ) * d = _; push_cast; ring
        rw [hcast, orient_affine_right] at hor1
        exact hor1
      have hor2 : orient c d (segPath a b s) = 0 := by
        rw [hpeq]
        have h1 := orient_affine_right c d c d (t : ℝ)
        have h2 : orient c d c = 0 := by unfold orient; ring
        have h3 : orient c d d = 0 := by unfold orient; ring
        have hcast : segPath c d t = (1 - ((t : ℝ) : ℂ)) * c + ((t : ℝ) : ℂ) * d := by
          change ((1 - (t : ℝ) : ℝ) : ℂ) * c + ((t : ℝ) : ℂ) * d = _; push_cast; ring
        rw [hcast, h1, h2, h3]; ring
      have hor2' : (1 - (s : ℝ)) * orient c d a + (s : ℝ) * orient c d b = 0 := by
        have hcast : segPath a b s = (1 - ((s : ℝ) : ℂ)) * a + ((s : ℝ) : ℂ) * b := by
          change ((1 - (s : ℝ) : ℝ) : ℂ) * a + ((s : ℝ) : ℂ) * b = _; push_cast; ring
        rw [hcast, orient_affine_right] at hor2
        exact hor2
      have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (by intro h0; rw [← h0] at hor1'; simp [habc] at hor1')
      have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (by intro h1; rw [h1] at hor1'; simp [habd] at hor1')
      have hs0 : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (by intro h0; rw [← h0] at hor2'; simp [hcda] at hor2')
      have hs1 : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 (by intro h1; rw [h1] at hor2'; simp [hcdb] at hor2')
      have hprod1 : orient a b c * orient a b d < 0 := by
        have h1 : orient a b c = -((t : ℝ) / (1 - (t : ℝ))) * orient a b d := by
          have hne : 1 - (t : ℝ) ≠ 0 := by linarith
          field_simp [hne]; linarith
        rw [h1]
        have hpos : 0 < (t : ℝ) / (1 - (t : ℝ)) := div_pos ht0 (by linarith)
        have hsq : 0 < orient a b d ^ 2 := sq_pos_of_ne_zero habd
        nlinarith
      have hprod2 : orient c d a * orient c d b < 0 := by
        have h1 : orient c d a = -((s : ℝ) / (1 - (s : ℝ))) * orient c d b := by
          have hne : 1 - (s : ℝ) ≠ 0 := by linarith
          field_simp [hne]; linarith
        rw [h1]
        have hpos : 0 < (s : ℝ) / (1 - (s : ℝ)) := div_pos hs0 (by linarith)
        have hsq : 0 < orient c d b ^ 2 := sq_pos_of_ne_zero hcdb
        nlinarith
      exact hcr ⟨hprod1, hprod2⟩
    have hsq := angleChange_square H hH
    have hbot : angleChange ⟨fun s => H (s, 0), H.continuous.comp (continuous_id.prodMk continuous_const)⟩
        (fun s => hH (s, 0)) = segAngle a b c := by
      have heq : (⟨fun s => H (s, 0), H.continuous.comp (continuous_id.prodMk continuous_const)⟩ : C(unitInterval, ℂ)) =
          ⟨fun s => segPath a b s - c, (segPath a b).continuous.sub continuous_const⟩ := by
        ext s; change segPath a b s - segPath c d 0 = segPath a b s - c; simp [segPath]
      simpa [heq] using angleChange_segPath habc
    have htop : angleChange ⟨fun s => H (s, 1), H.continuous.comp (continuous_id.prodMk continuous_const)⟩
        (fun s => hH (s, 1)) = segAngle a b d := by
      have heq : (⟨fun s => H (s, 1), H.continuous.comp (continuous_id.prodMk continuous_const)⟩ : C(unitInterval, ℂ)) =
          ⟨fun s => segPath a b s - d, (segPath a b).continuous.sub continuous_const⟩ := by
        ext s; change segPath a b s - segPath c d 1 = segPath a b s - d; simp [segPath]
      simpa [heq] using angleChange_segPath habd
    have hright : angleChange ⟨fun t => H (1, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
        (fun t => hH (1, t)) = segAngle c d b := by
      let γR : C(unitInterval, ℂ) := ⟨fun t => segPath c d t - b, (segPath c d).continuous.sub continuous_const⟩
      have heq : (⟨fun t => H (1, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩ : C(unitInterval, ℂ)) = -γR := by
        ext t; change segPath a b 1 - segPath c d t = -(segPath c d t - b); simp [segPath]
      have h1 : angleChange (-γR) (fun t => by rw [← heq]; exact hH (1, t)) =
          angleChange γR (segPath_sub_ne_zero hcdb) := angleChange_neg (segPath_sub_ne_zero hcdb) _
      have h2 := angleChange_segPath hcdb
      simpa [heq, γR] using h1.trans h2
    have hleft : angleChange ⟨fun t => H (0, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
        (fun t => hH (0, t)) = segAngle c d a := by
      let γL : C(unitInterval, ℂ) := ⟨fun t => segPath c d t - a, (segPath c d).continuous.sub continuous_const⟩
      have heq : (⟨fun t => H (0, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩ : C(unitInterval, ℂ)) = -γL := by
        ext t; change segPath a b 0 - segPath c d t = -(segPath c d t - a); simp [segPath]
      have h1 : angleChange (-γL) (fun t => by rw [← heq]; exact hH (0, t)) =
          angleChange γL (segPath_sub_ne_zero hcda) := angleChange_neg (segPath_sub_ne_zero hcda) _
      have h2 := angleChange_segPath hcda
      simpa [heq, γL] using h1.trans h2
    refine ⟨0, ?_, ?_⟩
    · dsimp only at hsq
      rw [hbot, htop, hright, hleft] at hsq
      simp [hsq]
    · simp [hcr0]

/-- Mod-2 indicator of whether `p` lies strictly inside triangle `(a, b, c)`. -/
noncomputable def inTri (a b c p : ℂ) : ZMod 2 :=
  if (0 < orient a b p ∧ 0 < orient b c p ∧ 0 < orient c a p) ∨
     (orient a b p < 0 ∧ orient b c p < 0 ∧ orient c a p < 0) then 1 else 0

lemma segAngle_tri_winding {a b c p : ℂ}
    (hab : orient a b p ≠ 0) (hbc : orient b c p ≠ 0) (hca : orient c a p ≠ 0) :
    ∃ k : ℤ,
      segAngle a b p + segAngle b c p + segAngle c a p = (k : ℝ) * (2 * Real.pi) ∧
      (k : ZMod 2) = inTri a b c p := by
  have hexp : Complex.exp (((segAngle a b p + segAngle b c p + segAngle c a p : ℝ) : ℂ) * I) = 1 := by
    have hexp1 : ∀ x y : ℂ, orient x y p ≠ 0 →
        Complex.exp (segAngle x y p * I) = ((y - p) / (x - p)) / (‖(y - p) / (x - p)‖ : ℂ) := by
      intro x y hxy
      unfold segAngle
      have hnz : (y - p) / (x - p) ≠ 0 :=
        div_ne_zero (sub_ne_zero.mpr (ne_of_orient_ne_zero hxy).2.2)
          (sub_ne_zero.mpr (ne_of_orient_ne_zero hxy).2.1)
      have hm := Complex.norm_mul_exp_arg_mul_I ((y - p) / (x - p))
      exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hnz))
        (by rw [mul_comm]; exact hm)
    push_cast
    rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add,
      hexp1 a b hab, hexp1 b c hbc, hexp1 c a hca]
    have hap : a - p ≠ 0 := sub_ne_zero.mpr (ne_of_orient_ne_zero hab).2.1
    have hbp : b - p ≠ 0 := sub_ne_zero.mpr (ne_of_orient_ne_zero hab).2.2
    have hcp : c - p ≠ 0 := sub_ne_zero.mpr (ne_of_orient_ne_zero hbc).2.2
    have hprod1 : ((b - p) / (a - p)) * ((c - p) / (b - p)) * ((a - p) / (c - p)) = 1 := by
      field_simp [hap, hbp, hcp]
    have hnorm1 : ‖(b - p) / (a - p)‖ * ‖(c - p) / (b - p)‖ * ‖(a - p) / (c - p)‖ = 1 := by
      rw [← norm_mul, ← norm_mul, hprod1, norm_one]
    have hnorm1C : (‖(b - p) / (a - p)‖ : ℂ) * (‖(c - p) / (b - p)‖ : ℂ) *
        (‖(a - p) / (c - p)‖ : ℂ) = 1 := by exact_mod_cast hnorm1
    calc
      ((b - p) / (a - p) / ↑‖(b - p) / (a - p)‖) * ((c - p) / (b - p) / ↑‖(c - p) / (b - p)‖) *
          ((a - p) / (c - p) / ↑‖(a - p) / (c - p)‖)
        = (((b - p) / (a - p)) * ((c - p) / (b - p)) * ((a - p) / (c - p))) /
            ((↑‖(b - p) / (a - p)‖) * (↑‖(c - p) / (b - p)‖) * (↑‖(a - p) / (c - p)‖)) := by ring
      _ = 1 / 1 := by rw [hprod1, hnorm1C]
      _ = 1 := by norm_num
  have hpi : ∀ x y : ℂ, orient x y p ≠ 0 →
      (0 < orient x y p → 0 < segAngle x y p ∧ segAngle x y p < Real.pi) ∧
      (orient x y p < 0 → -Real.pi < segAngle x y p ∧ segAngle x y p < 0) :=
    fun _ _ _ => ⟨segAngle_pos_of_orient_pos, segAngle_neg_of_orient_neg⟩
  rcases lt_or_gt_of_ne hab with hab' | hab' <;>
    rcases lt_or_gt_of_ne hbc with hbc' | hbc' <;>
    rcases lt_or_gt_of_ne hca with hca' | hca'
  · have h1 := segAngle_neg_of_orient_neg hab'
    have h2 := segAngle_neg_of_orient_neg hbc'
    have h3 := segAngle_neg_of_orient_neg hca'
    have heq : segAngle a b p + segAngle b c p + segAngle c a p = -2 * Real.pi := by
      apply eq_of_exp_mul_I_eq_of_abs_sub_lt
      · rw [hexp]
        have : ((-2 * Real.pi : ℝ) : ℂ) * I = -(2 * Real.pi * I) := by push_cast; ring
        rw [this, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
      · rw [abs_lt]; constructor <;> linarith
    refine ⟨-1, by rw [heq]; push_cast; ring, ?_⟩
    unfold inTri
    rw [if_pos (Or.inr ⟨hab', hbc', hca'⟩)]
    decide
  · have h1 := segAngle_neg_of_orient_neg hab'
    have h2 := segAngle_neg_of_orient_neg hbc'
    have h3 := segAngle_pos_of_orient_pos hca'
    have heq : segAngle a b p + segAngle b c p + segAngle c a p = 0 := by
      apply eq_of_exp_mul_I_eq_of_abs_sub_lt
      · simpa using hexp
      · rw [sub_zero, abs_lt]; constructor <;> linarith
    refine ⟨0, by simp [heq], ?_⟩
    unfold inTri
    rw [if_neg (by rintro (⟨h1, _, _⟩ | ⟨_, _, h3⟩) <;> linarith)]
    simp
  · have h1 := segAngle_neg_of_orient_neg hab'
    have h2 := segAngle_pos_of_orient_pos hbc'
    have h3 := segAngle_neg_of_orient_neg hca'
    have heq : segAngle a b p + segAngle b c p + segAngle c a p = 0 := by
      apply eq_of_exp_mul_I_eq_of_abs_sub_lt
      · simpa using hexp
      · rw [sub_zero, abs_lt]; constructor <;> linarith
    refine ⟨0, by simp [heq], ?_⟩
    unfold inTri
    rw [if_neg (by rintro (⟨h1, _, _⟩ | ⟨_, h2, _⟩) <;> linarith)]
    simp
  · have h1 := segAngle_neg_of_orient_neg hab'
    have h2 := segAngle_pos_of_orient_pos hbc'
    have h3 := segAngle_pos_of_orient_pos hca'
    have heq : segAngle a b p + segAngle b c p + segAngle c a p = 0 := by
      apply eq_of_exp_mul_I_eq_of_abs_sub_lt
      · simpa using hexp
      · rw [sub_zero, abs_lt]; constructor <;> linarith
    refine ⟨0, by simp [heq], ?_⟩
    unfold inTri
    rw [if_neg (by rintro (⟨h1, _, _⟩ | ⟨_, h2, _⟩) <;> linarith)]
    simp
  · have h1 := segAngle_pos_of_orient_pos hab'
    have h2 := segAngle_neg_of_orient_neg hbc'
    have h3 := segAngle_neg_of_orient_neg hca'
    have heq : segAngle a b p + segAngle b c p + segAngle c a p = 0 := by
      apply eq_of_exp_mul_I_eq_of_abs_sub_lt
      · simpa using hexp
      · rw [sub_zero, abs_lt]; constructor <;> linarith
    refine ⟨0, by simp [heq], ?_⟩
    unfold inTri
    rw [if_neg (by rintro (⟨_, h2, _⟩ | ⟨h1, _, _⟩) <;> linarith)]
    simp
  · have h1 := segAngle_pos_of_orient_pos hab'
    have h2 := segAngle_neg_of_orient_neg hbc'
    have h3 := segAngle_pos_of_orient_pos hca'
    have heq : segAngle a b p + segAngle b c p + segAngle c a p = 0 := by
      apply eq_of_exp_mul_I_eq_of_abs_sub_lt
      · simpa using hexp
      · rw [sub_zero, abs_lt]; constructor <;> linarith
    refine ⟨0, by simp [heq], ?_⟩
    unfold inTri
    rw [if_neg (by rintro (⟨_, h2, _⟩ | ⟨h1, _, _⟩) <;> linarith)]
    simp
  · have h1 := segAngle_pos_of_orient_pos hab'
    have h2 := segAngle_pos_of_orient_pos hbc'
    have h3 := segAngle_neg_of_orient_neg hca'
    have heq : segAngle a b p + segAngle b c p + segAngle c a p = 0 := by
      apply eq_of_exp_mul_I_eq_of_abs_sub_lt
      · simpa using hexp
      · rw [sub_zero, abs_lt]; constructor <;> linarith
    refine ⟨0, by simp [heq], ?_⟩
    unfold inTri
    rw [if_neg (by rintro (⟨_, _, h3⟩ | ⟨h1, _, _⟩) <;> linarith)]
    simp
  · have h1 := segAngle_pos_of_orient_pos hab'
    have h2 := segAngle_pos_of_orient_pos hbc'
    have h3 := segAngle_pos_of_orient_pos hca'
    have heq : segAngle a b p + segAngle b c p + segAngle c a p = 2 * Real.pi := by
      apply eq_of_exp_mul_I_eq_of_abs_sub_lt
      · rw [hexp]
        have : ((2 * Real.pi : ℝ) : ℂ) * I = 2 * Real.pi * I := by push_cast; ring
        rw [this, Complex.exp_two_pi_mul_I]
      · rw [abs_lt]; constructor <;> linarith
    refine ⟨1, by rw [heq]; push_cast; ring, ?_⟩
    unfold inTri
    rw [if_pos (Or.inl ⟨hab', hbc', hca'⟩)]
    decide

/-- Purely algebraic mod-2 triangle crossing identity for any 5 points in general position. -/
lemma cross_tri_identity {q₀ q₁ w x y : ℂ}
    (h1 : orient q₀ w x ≠ 0) (h2 : orient q₀ w y ≠ 0)
    (h3 : orient x y q₀ ≠ 0) (h4 : orient x y w ≠ 0)
    (h5 : orient q₁ w x ≠ 0) (h6 : orient q₁ w y ≠ 0)
    (h7 : orient x y q₁ ≠ 0)
    (h8 : orient q₀ q₁ x ≠ 0) (h9 : orient q₀ q₁ y ≠ 0) :
    crossZ2 q₀ w x y + crossZ2 q₁ w x y =
      crossZ2 q₀ q₁ x y + inTri q₀ q₁ w x + inTri q₀ q₁ w y := by
  have h5' : orient w q₁ x ≠ 0 := by rw [orient_swap_first]; exact neg_ne_zero.mpr h5
  have h6' : orient w q₁ y ≠ 0 := by rw [orient_swap_first]; exact neg_ne_zero.mpr h6
  have h8' : orient q₁ q₀ x ≠ 0 := by rw [orient_swap_first]; exact neg_ne_zero.mpr h8
  have h9' : orient q₁ q₀ y ≠ 0 := by rw [orient_swap_first]; exact neg_ne_zero.mpr h9
  obtain ⟨k₁, hk₁, hc₁⟩ := segAngle_square_eq_crossZ2 h1 h2 h3 h4
  obtain ⟨k₂, hk₂, hc₂⟩ := segAngle_square_eq_crossZ2 h5' h6' h4 h7
  obtain ⟨k₃, hk₃, hc₃⟩ := segAngle_square_eq_crossZ2 h8' h9' h7 h3
  have hw_q₀_x : orient w q₀ x ≠ 0 := by rw [orient_swap_first]; exact neg_ne_zero.mpr h1
  have hw_q₀_y : orient w q₀ y ≠ 0 := by rw [orient_swap_first]; exact neg_ne_zero.mpr h2
  obtain ⟨m₁, hm₁, hi₁⟩ := segAngle_tri_winding h8 h5 hw_q₀_x
  obtain ⟨m₂, hm₂, hi₂⟩ := segAngle_tri_winding h9 h6 hw_q₀_y
  have hsw1 : segAngle w q₀ x = -segAngle q₀ w x := segAngle_swap h1
  have hsw2 : segAngle w q₀ y = -segAngle q₀ w y := segAngle_swap h2
  have hsw3 : segAngle q₁ q₀ x = -segAngle q₀ q₁ x := segAngle_swap h8
  have hsw4 : segAngle q₁ q₀ y = -segAngle q₀ q₁ y := segAngle_swap h9
  have hsw5 : segAngle w q₁ x = -segAngle q₁ w x := segAngle_swap h5
  have hsw6 : segAngle w q₁ y = -segAngle q₁ w y := segAngle_swap h6
  have hsum_real : ((k₁ + k₂ + k₃ + m₁ - m₂ : ℤ) : ℝ) * (2 * Real.pi) = 0 := by
    push_cast
    linarith
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hsum_int : k₁ + k₂ + k₃ + m₁ - m₂ = 0 := by
    exact_mod_cast (mul_eq_zero.mp hsum_real).resolve_right hpi
  have hsum_z2 : (k₁ : ZMod 2) + (k₂ : ZMod 2) + (k₃ : ZMod 2) + (m₁ : ZMod 2) - (m₂ : ZMod 2) = 0 := by
    have h0 : ((k₁ + k₂ + k₃ + m₁ - m₂ : ℤ) : ZMod 2) = 0 := by rw [hsum_int]; simp
    push_cast at h0
    exact h0
  rw [hc₁, hc₂, hc₃, hi₁, hi₂, crossZ2_swap_left q₁ w x y, crossZ2_swap_left q₀ q₁ x y] at hsum_z2
  have hchar : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
  have hneg : ∀ a : ZMod 2, -a = a := by decide
  have hsub : ∀ a b : ZMod 2, a - b = a + b := by decide
  rw [hsub] at hsum_z2
  have hgoal : (crossZ2 q₀ w x y + crossZ2 q₁ w x y) +
      (crossZ2 q₀ q₁ x y + inTri q₀ q₁ w x + inTri q₀ q₁ w y) = 0 := by
    simpa [add_assoc] using hsum_z2
  exact (hchar _ _).mp hgoal

-- ### Section 3: General Position Perturbation

private lemma exists_avoid_quads {ι : Type*} [Fintype ι] (A B C : ι → ℝ)
    (hAB : ∀ i, A i ≠ 0 ∨ B i ≠ 0) :
    ∃ t ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ i, A i * t ^ 2 + B i * t + C i ≠ 0 := by
  have hfin : ∀ i, ({t : ℝ | A i * t ^ 2 + B i * t + C i = 0}).Finite := by
    intro i
    let S : Set ℝ := {t : ℝ | A i * t ^ 2 + B i * t + C i = 0}
    by_cases h1 : S.Nonempty
    · obtain ⟨t₁, ht₁⟩ := h1
      by_cases h2 : (S \ {t₁}).Nonempty
      · obtain ⟨t₂, ht₂, hne12⟩ := h2
        have hsub : S ⊆ ({t₁, t₂} : Set ℝ) := by
          intro t₃ ht₃
          by_contra hnot
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
          have h12 : (t₂ - t₁) * (A i * (t₂ + t₁) + B i) = 0 := by
            change A i * t₁ ^ 2 + B i * t₁ + C i = 0 at ht₁
            change A i * t₂ ^ 2 + B i * t₂ + C i = 0 at ht₂
            nlinarith
          have h13 : (t₃ - t₁) * (A i * (t₃ + t₁) + B i) = 0 := by
            change A i * t₁ ^ 2 + B i * t₁ + C i = 0 at ht₁
            change A i * t₃ ^ 2 + B i * t₃ + C i = 0 at ht₃
            nlinarith
          have hA1 : A i * (t₂ + t₁) + B i = 0 :=
            (mul_eq_zero.mp h12).resolve_left (sub_ne_zero.mpr hne12)
          have hA2 : A i * (t₃ + t₁) + B i = 0 :=
            (mul_eq_zero.mp h13).resolve_left (sub_ne_zero.mpr hnot.1)
          have hA0 : A i = 0 := by
            have : A i * (t₂ - t₃) = 0 := by linarith
            exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr (Ne.symm hnot.2))
          have hB0 : B i = 0 := by rw [hA0] at hA1; linarith
          rcases hAB i with hA | hB
          · exact hA hA0
          · exact hB hB0
        exact ((Set.finite_singleton t₂).insert t₁).subset hsub
      · rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h2
        exact (Set.finite_singleton t₁).subset h2
    · rw [Set.not_nonempty_iff_eq_empty] at h1
      change S.Finite
      rw [h1]; exact Set.finite_empty
  have hUfin : (⋃ i, {t : ℝ | A i * t ^ 2 + B i * t + C i = 0}).Finite := Set.finite_iUnion hfin
  have hinf : (Set.Ioo (0 : ℝ) (1 / 2)).Infinite := Set.Ioo_infinite (by norm_num)
  obtain ⟨t, htIoo, htnot⟩ := (hinf.sdiff hUfin).nonempty
  refine ⟨t, htIoo, fun i hi => htnot (Set.mem_iUnion.mpr ⟨i, hi⟩)⟩

/-- Given a finite set `S` of points, a center `p₀`, and `ε > 0`, there is a point `q`
within `ε` of `p₀` not lying in `S` and not collinear with any pair of distinct points of `S`. -/
lemma exists_point_avoid_lines (S : Finset ℂ) (p₀ : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℂ, ‖q - p₀‖ < ε ∧ q ∉ S ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → orient a b q ≠ 0 := by
  let pairs := S.offDiag
  let ι := Option pairs
  let A : ι → ℝ := fun
    | none => 0
    | some p => (ε / 2) * (p.1.2.re - p.1.1.re)
  let B : ι → ℝ := fun
    | none => 1
    | some p => -(ε / 2) * (p.1.2.im - p.1.1.im)
  let C : ι → ℝ := fun
    | none => 0
    | some p => orient p.1.1 p.1.2 p₀
  -- Also avoid S itself by adding linear conditions on re(q) = re(s)
  let ι' := S ⊕ pairs
  let A' : ι' → ℝ := Sum.elim (fun _ => 0) (fun p => (ε / 2) * (p.1.2.re - p.1.1.re))
  let B' : ι' → ℝ := Sum.elim (fun _ => ε / 2) (fun p => -(ε / 2) * (p.1.2.im - p.1.1.im))
  let C' : ι' → ℝ := Sum.elim (fun s => p₀.re - s.1.re) (fun p => orient p.1.1 p.1.2 p₀)
  have hAB : ∀ i : ι', A' i ≠ 0 ∨ B' i ≠ 0 := by
    rintro (s | ⟨⟨a, b⟩, hab⟩)
    · right; dsimp only [B', Sum.elim_inl]; positivity
    · dsimp only [A', B', Sum.elim_inr]
      have hne : a ≠ b := (Finset.mem_offDiag.mp hab).2.2
      by_cases hre : b.re - a.re = 0
      · right
        have him : b.im - a.im ≠ 0 := by
          intro him0
          apply hne
          apply Complex.ext <;> linarith
        exact mul_ne_zero (by linarith) him
      · left
        exact mul_ne_zero (by positivity) hre
  obtain ⟨t, ht, havoid⟩ := exists_avoid_quads A' B' C' hAB
  let q : ℂ := p₀ + ⟨(ε / 2) * t, (ε / 2) * t ^ 2⟩
  refine ⟨q, ?_, ?_, ?_⟩
  · have hsub : q - p₀ = ⟨(ε / 2) * t, (ε / 2) * t ^ 2⟩ := by
      dsimp only [q]; ring
    rw [hsub]
    have hsq : ‖(⟨(ε / 2) * t, (ε / 2) * t ^ 2⟩ : ℂ)‖ ^ 2 < ε ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp only
      have ht0 : 0 < t := ht.1
      have ht1 : t < 1 / 2 := ht.2
      have htsq : t ^ 2 + t ^ 4 < 1 := by
        have h1 : t ^ 2 < 1 / 4 := by nlinarith
        have h2 : t ^ 4 < 1 / 16 := by nlinarith
        linarith
      have hfac : ε / 2 * t * (ε / 2 * t) + ε / 2 * t ^ 2 * (ε / 2 * t ^ 2) =
          (ε ^ 2 / 4) * (t ^ 2 + t ^ 4) := by ring
      have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
      nlinarith
    nlinarith [norm_nonneg (⟨(ε / 2) * t, (ε / 2) * t ^ 2⟩ : ℂ)]
  · intro hmem
    have h0 := havoid (Sum.inl ⟨q, hmem⟩)
    dsimp only [A', B', C', Sum.elim_inl] at h0
    apply h0
    have hre : q.re = p₀.re + (ε / 2) * t := by dsimp only [q]; simp
    linarith
  · intro a ha b hb hab
    have h0 := havoid (Sum.inr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩⟩)
    dsimp only [A', B', C', Sum.elim_inr] at h0
    have heq : orient a b q =
        (ε / 2) * (b.re - a.re) * t ^ 2 + -(ε / 2) * (b.im - a.im) * t + orient a b p₀ := by
      unfold orient
      have hqre : q.re = p₀.re + (ε / 2) * t := by dsimp only [q]; simp
      have hqim : q.im = p₀.im + (ε / 2) * t ^ 2 := by dsimp only [q]; simp
      rw [hqre, hqim]; ring
    rw [heq]
    exact h0

/-- General position predicate for a vertex placement `pos : V → ℂ`. -/
def GeneralPosition {V : Type*} (pos : V → ℂ) : Prop :=
  ∀ a b c : V, a ≠ b → a ≠ c → b ≠ c → orient (pos a) (pos b) (pos c) ≠ 0

lemma exists_generalPosition_near {n : ℕ} (pos : Fin n → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ pos' : Fin n → ℂ, (∀ v, ‖pos' v - pos v‖ < ε) ∧ Function.Injective pos' ∧ GeneralPosition pos' := by
  induction n with
  | zero =>
    exact ⟨pos, fun v => Fin.elim0 v, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
  | succ n ih =>
    obtain ⟨pos₀, hnear₀, hinj₀, hgp₀⟩ := ih (fun i : Fin n => pos i.castSucc)
    let S : Finset ℂ := Finset.univ.image pos₀
    obtain ⟨q, hq_near, hq_not, hq_orient⟩ := exists_point_avoid_lines S (pos (Fin.last n)) hε
    let pos' : Fin (n + 1) → ℂ := Fin.snoc pos₀ q
    refine ⟨pos', ?_, ?_, ?_⟩
    · intro v
      refine Fin.lastCases ?_ ?_ v
      · simpa [pos'] using hq_near
      · intro i; simpa [pos'] using hnear₀ i
    · intro a b
      refine Fin.lastCases ?_ ?_ a
      · refine Fin.lastCases (fun _ => rfl) (fun j hj => ?_) b
        simp only [pos', Fin.snoc_last, Fin.snoc_castSucc] at hj
        exact absurd (hj ▸ Finset.mem_image_of_mem pos₀ (Finset.mem_univ j)) hq_not
      · intro i
        refine Fin.lastCases (fun hj => ?_) (fun j hj => ?_) b
        · simp only [pos', Fin.snoc_last, Fin.snoc_castSucc] at hj
          exact absurd (hj.symm ▸ Finset.mem_image_of_mem pos₀ (Finset.mem_univ i)) hq_not
        · simp only [pos', Fin.snoc_castSucc] at hj
          exact congrArg Fin.castSucc (hinj₀ hj)
    · intro a b c
      refine Fin.lastCases ?_ ?_ a
      · refine Fin.lastCases (fun h _ _ => absurd rfl h) (fun j _ => ?_) b
        refine Fin.lastCases (fun h _ => absurd rfl h) (fun k _ hjk => ?_) c
        simp only [pos', Fin.snoc_last, Fin.snoc_castSucc]
        rw [← orient_cycle]
        exact hq_orient (pos₀ j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
          (pos₀ k) (Finset.mem_image_of_mem _ (Finset.mem_univ k))
          (fun h => hjk (congrArg Fin.castSucc (hinj₀ h)))
      · intro i
        refine Fin.lastCases ?_ ?_ b
        · refine Fin.lastCases (fun _ _ h => absurd rfl h) (fun k _ hik _ => ?_) c
          simp only [pos', Fin.snoc_last, Fin.snoc_castSucc]
          rw [orient_swap]
          exact neg_ne_zero.mpr (hq_orient (pos₀ i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
            (pos₀ k) (Finset.mem_image_of_mem _ (Finset.mem_univ k))
            (fun h => hik (congrArg Fin.castSucc (hinj₀ h))))
        · intro j
          refine Fin.lastCases (fun hij _ _ => ?_) (fun k hij hik hjk => ?_) c
          · simp only [pos', Fin.snoc_last, Fin.snoc_castSucc]
            exact hq_orient (pos₀ i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
              (pos₀ j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
              (fun h => hij (congrArg Fin.castSucc (hinj₀ h)))
          · simp only [pos', Fin.snoc_castSucc]
            exact hgp₀ i j k (fun h => hij (congrArg Fin.castSucc h))
              (fun h => hik (congrArg Fin.castSucc h))
              (fun h => hjk (congrArg Fin.castSucc h))

/-- Every `DisjointDrawing` on `Fin n` can be perturbed to one whose vertices lie in general position. -/
lemma disjointDrawing_exists_generalPosition {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (D : DisjointDrawing G) :
    ∃ D' : DisjointDrawing G, GeneralPosition D'.pos := by
  let P := (Finset.univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter
    (fun p => G.Adj p.1.1 p.1.2 ∧ G.Adj p.2.1 p.2.2 ∧
      p.1.1 ≠ p.2.1 ∧ p.1.1 ≠ p.2.2 ∧ p.1.2 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2)
  have hex_eps : ∃ ε > 0, ∀ p (hp : p ∈ P), ∀ s t : unitInterval,
      4 * ε ≤ ‖D.arc p.1.1 p.1.2 (Finset.mem_filter.mp hp).2.1 s -
        D.arc p.2.1 p.2.2 (Finset.mem_filter.mp hp).2.2.1 t‖ := by
    have hpair : ∀ p (hp : p ∈ P),
        ∃ d > 0, ∀ s t : unitInterval,
          d ≤ ‖D.arc p.1.1 p.1.2 (Finset.mem_filter.mp hp).2.1 s -
            D.arc p.2.1 p.2.2 (Finset.mem_filter.mp hp).2.2.1 t‖ := by
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      let f : unitInterval × unitInterval → ℝ := fun q =>
        ‖D.arc p.1.1 p.1.2 hp'.1 q.1 - D.arc p.2.1 p.2.2 hp'.2.1 q.2‖
      have hf_cont : Continuous f :=
        continuous_norm.comp
          (((D.arc p.1.1 p.1.2 hp'.1).continuous.comp continuous_fst).sub
            ((D.arc p.2.1 p.2.2 hp'.2.1).continuous.comp continuous_snd))
      obtain ⟨q₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
      have hpos : 0 < f q₀ := norm_pos_iff.mpr (sub_ne_zero.mpr
        (D.disjoint_arcs p.1.1 p.1.2 p.2.1 p.2.2 hp'.1 hp'.2.1
          hp'.2.2.1 hp'.2.2.2.1 hp'.2.2.2.2.1 hp'.2.2.2.2.2 q₀.1 q₀.2))
      exact ⟨f q₀, hpos, fun s t => hmin (Set.mem_univ (s, t))⟩
    choose d hd_pos hd_le using hpair
    by_cases hPne : P.Nonempty
    · let S := P.attach.image (fun x => d x.1 x.2)
      have hSne : S.Nonempty := hPne.attach.image _
      let m := S.min' hSne
      have hm_pos : 0 < m := by
        obtain ⟨x, _, hxm⟩ := Finset.mem_image.mp (Finset.min'_mem S hSne)
        dsimp only [m]
        rw [← hxm]; exact hd_pos x.1 x.2
      refine ⟨m / 4, by positivity, fun p hp s t => ?_⟩
      have hle : m ≤ d p hp := Finset.min'_le S _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨p, hp⟩))
      have hle2 := hd_le p hp s t
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hPne
      exact ⟨1, zero_lt_one, fun p hp => by simp [hPne] at hp⟩
  obtain ⟨ε, hεpos, hε⟩ := hex_eps
  obtain ⟨pos', hnear, _, hgp⟩ := exists_generalPosition_near D.pos hεpos
  let arc' : ∀ u v : Fin n, G.Adj u v → Path (pos' u) (pos' v) := fun u v h =>
    (segPath (pos' u) (D.pos u)).trans ((D.arc u v h).trans (segPath (D.pos v) (pos' v)))
  have harc'_close : ∀ u v (h : G.Adj u v) (s : unitInterval),
      ∃ s₀ : unitInterval, ‖arc' u v h s - D.arc u v h s₀‖ < ε := by
    intro u v h s
    dsimp only [arc']
    rw [Path.trans_apply]
    split_ifs with hs1
    · refine ⟨0, ?_⟩
      rw [(D.arc u v h).source]
      let r : ℝ := (⟨2 * (s : ℝ), by linarith [s.2.1], by linarith⟩ : unitInterval)
      change ‖((1 - r : ℝ) : ℂ) * pos' u + (r : ℂ) * D.pos u - D.pos u‖ < ε
      have hrew : ((1 - r : ℝ) : ℂ) * pos' u + (r : ℂ) * D.pos u - D.pos u =
          ((1 - r : ℝ) : ℂ) * (pos' u - D.pos u) := by push_cast; ring
      rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by dsimp only [r]; linarith)]
      have hle1 : 1 - r ≤ 1 := by dsimp only [r]; linarith [s.2.1]
      nlinarith [norm_nonneg (pos' u - D.pos u), hnear u]
    · rw [Path.trans_apply]
      split_ifs with hs2
      · refine ⟨⟨2 * (2 * (s : ℝ) - 1), ?_, ?_⟩, ?_⟩
        · linarith
        · linarith
        · rw [sub_self, norm_zero]; exact hεpos
      · refine ⟨1, ?_⟩
        rw [(D.arc u v h).target]
        let r : ℝ := 2 * (2 * (s : ℝ) - 1) - 1
        have hr0 : 0 ≤ r := by dsimp only [r]; linarith
        have hr1 : r ≤ 1 := by dsimp only [r]; linarith [s.2.2]
        change ‖((1 - r : ℝ) : ℂ) * D.pos v + (r : ℂ) * pos' v - D.pos v‖ < ε
        have hrew : ((1 - r : ℝ) : ℂ) * D.pos v + (r : ℂ) * pos' v - D.pos v =
            (r : ℂ) * (pos' v - D.pos v) := by push_cast; ring
        rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
        nlinarith [norm_nonneg (pos' v - D.pos v), hnear v]
  refine ⟨⟨pos', arc', ?_⟩, hgp⟩
  intro u₁ v₁ u₂ v₂ h₁ h₂ hu₁₂ hu₁v₂ hv₁u₂ hv₁₂ s t heq
  obtain ⟨s₀, hs₀⟩ := harc'_close u₁ v₁ h₁ s
  obtain ⟨t₀, ht₀⟩ := harc'_close u₂ v₂ h₂ t
  have hp : ((u₁, v₁), (u₂, v₂)) ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁, h₂, hu₁₂, hu₁v₂, hv₁u₂, hv₁₂⟩
  have hge := hε ((u₁, v₁), (u₂, v₂)) hp s₀ t₀
  have htri : ‖D.arc u₁ v₁ h₁ s₀ - D.arc u₂ v₂ h₂ t₀‖ ≤
      ‖arc' u₁ v₁ h₁ s - D.arc u₁ v₁ h₁ s₀‖ + ‖arc' u₂ v₂ h₂ t - D.arc u₂ v₂ h₂ t₀‖ := by
    have hsub : D.arc u₁ v₁ h₁ s₀ - D.arc u₂ v₂ h₂ t₀ =
        -(arc' u₁ v₁ h₁ s - D.arc u₁ v₁ h₁ s₀) + (arc' u₂ v₂ h₂ t - D.arc u₂ v₂ h₂ t₀) := by
      rw [heq]; ring
    rw [hsub]
    exact (norm_add_le _ _).trans (by rw [norm_neg])
  linarith

-- ### Section 4: Condition (E), Hanani-Tutte Parity, and Vertex-Move Invariance

/-- Evenness of outside-edge neighborhood degrees (holds for both `K_5` and `K_{3,3}`). -/
def ConditionE {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  ∀ a b c : Fin n, G.Adj a b → c ≠ a → c ≠ b →
    Even (Finset.univ.filter (fun w => G.Adj c w ∧ w ≠ a ∧ w ≠ b)).card

/-- Every vertex outside an edge has at least one neighbor outside that edge. -/
def NoIsolatedOutsideEdge {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ u v w : Fin n, G.Adj u v → w ≠ u → w ≠ v →
    ∃ w' : Fin n, G.Adj w w' ∧ w' ≠ u ∧ w' ≠ v

def orderedEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)

def disjointEdgePairs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
  (orderedEdges G ×ˢ orderedEdges G).filter
    (fun p => p.1.1 < p.2.1 ∧ p.1.1 ≠ p.2.2 ∧ p.1.2 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2)

noncomputable def cr2 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (pos : Fin n → ℂ) : ZMod 2 :=
  ∑ p ∈ disjointEdgePairs G, crossZ2 (pos p.1.1) (pos p.1.2) (pos p.2.1) (pos p.2.2)

private lemma even_cast_zmod2 {k : ℕ} (hk : Even k) : (k : ZMod 2) = 0 := by
  rcases hk with ⟨m, rfl⟩
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  calc (m : ZMod 2) + (m : ZMod 2) = 2 * (m : ZMod 2) := by ring
    _ = 0 * (m : ZMod 2) := by rw [h2]
    _ = 0 := zero_mul _

private lemma sum_orderedEdges_disjoint_eq_zero {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hE : ConditionE G) {a b : Fin n} (hab : G.Adj a b) (g : Fin n → ZMod 2) :
    ∑ f ∈ (orderedEdges G).filter (fun f => f.1 ≠ a ∧ f.1 ≠ b ∧ f.2 ≠ a ∧ f.2 ≠ b),
      (g f.1 + g f.2) = 0 := by
  let S := (orderedEdges G).filter (fun f => f.1 ≠ a ∧ f.1 ≠ b ∧ f.2 ≠ a ∧ f.2 ≠ b)
  let T := (Finset.univ : Finset (Fin n × Fin n)).filter
    (fun f => G.Adj f.1 f.2 ∧ f.1 ≠ a ∧ f.1 ≠ b ∧ f.2 ≠ a ∧ f.2 ≠ b)
  have hdisj : Disjoint S (S.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx2
    have hxlt : y.2 < y.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1).2.1
    have hylt : y.1 < y.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2.1
    exact lt_asymm hxlt hylt
  have hunion : S ∪ S.image Prod.swap = T := by
    ext ⟨x, y⟩
    simp only [Finset.mem_union, Finset.mem_image, S, T, orderedEdges, Finset.mem_filter,
      Finset.mem_univ, true_and, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro (⟨⟨_, hadj⟩, h1, h2, h3, h4⟩ | ⟨u, v, ⟨⟨_, hadj⟩, h1, h2, h3, h4⟩, rfl, rfl⟩)
      · exact ⟨hadj, h1, h2, h3, h4⟩
      · exact ⟨hadj.symm, h3, h4, h1, h2⟩
    · rintro ⟨hadj, h1, h2, h3, h4⟩
      rcases lt_or_gt_of_ne (G.ne_of_adj hadj) with hlt | hgt
      · exact Or.inl ⟨⟨hlt, hadj⟩, h1, h2, h3, h4⟩
      · exact Or.inr ⟨y, x, ⟨⟨hgt, hadj.symm⟩, h3, h4, h1, h2⟩, rfl, rfl⟩
  have hsum_swap : ∑ f ∈ S, g f.2 = ∑ f ∈ S.image Prod.swap, g f.1 := by
    rw [Finset.sum_image (fun _ _ _ _ h => Prod.swap_injective h)]
    rfl
  calc
    ∑ f ∈ S, (g f.1 + g f.2)
      = (∑ f ∈ S, g f.1) + (∑ f ∈ S, g f.2) := Finset.sum_add_distrib
    _ = (∑ f ∈ S, g f.1) + (∑ f ∈ S.image Prod.swap, g f.1) := by rw [hsum_swap]
    _ = ∑ f ∈ S ∪ S.image Prod.swap, g f.1 := (Finset.sum_union hdisj).symm
    _ = ∑ f ∈ T, g f.1 := by rw [hunion]
    _ = ∑ x ∈ Finset.univ.filter (fun x => x ≠ a ∧ x ≠ b),
          ∑ y ∈ Finset.univ.filter (fun y => G.Adj x y ∧ y ≠ a ∧ y ≠ b), g x := by
      rw [Finset.sum_sigma' (Finset.univ.filter (fun x => x ≠ a ∧ x ≠ b))
        (fun x => Finset.univ.filter (fun y => G.Adj x y ∧ y ≠ a ∧ y ≠ b)) (fun x _ => g x)]
      refine Finset.sum_nbij (fun p => ⟨p.1, p.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro ⟨x, y⟩ hp
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨hp.2.1, hp.2.2.1⟩, hp.1, hp.2.2.2.1, hp.2.2.2.2⟩
      · intro a₁ _ a₂ _ h
        cases a₁; cases a₂
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      · intro ⟨x, y⟩ hp
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨(x, y), by
          simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hp.2.1, hp.1.1, hp.1.2, hp.2.2.1, hp.2.2.2⟩, rfl⟩
    _ = ∑ x ∈ Finset.univ.filter (fun x => x ≠ a ∧ x ≠ b),
          ((Finset.univ.filter (fun y => G.Adj x y ∧ y ≠ a ∧ y ≠ b)).card : ZMod 2) * g x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx' := (Finset.mem_filter.mp hx).2
      rw [even_cast_zmod2 (hE a b x hab hx'.1 hx'.2), zero_mul]

/-- Hanani-Tutte mod-2 theorem: any `DisjointDrawing` in general position of a graph
satisfying `ConditionE` and `NoIsolatedOutsideEdge` has `cr2 G D.pos = 0`. -/
lemma hanani_tutte_cr2_eq_zero {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hE : ConditionE G) (hdeg : NoIsolatedOutsideEdge G)
    (D : DisjointDrawing G) (hgp : GeneralPosition D.pos) :
    cr2 G D.pos = 0 := by
  have harc_avoid : ∀ u v (h : G.Adj u v) w, w ≠ u → w ≠ v →
      ∀ s : unitInterval, D.arc u v h s - D.pos w ≠ 0 := by
    intro u v h w hwu hwv s heq
    obtain ⟨w', hww', hw'u, hw'v⟩ := hdeg u v w h hwu hwv
    have h0 := D.disjoint_arcs u v w w' h hww' hwu.symm hw'u.symm hwv.symm hw'v.symm s 0
    rw [(D.arc w w' hww').source] at h0
    exact h0 (sub_eq_zero.mp heq)
  have hex_int : ∀ u v (h : G.Adj u v) w (hwu : w ≠ u) (hwv : w ≠ v),
      ∃ m : ℤ,
        angleChange ⟨fun s => D.arc u v h s - D.pos w, (D.arc u v h).continuous.sub continuous_const⟩
          (harc_avoid u v h w hwu hwv) - segAngle (D.pos u) (D.pos v) (D.pos w) =
        (m : ℝ) * (2 * Real.pi) := by
    intro u v h w hwu hwv
    let γ : C(unitInterval, ℂ) :=
      ⟨fun s => D.arc u v h s - D.pos w, (D.arc u v h).continuous.sub continuous_const⟩
    have hor : orient (D.pos u) (D.pos v) (D.pos w) ≠ 0 :=
      hgp u v w (G.ne_of_adj h) hwu.symm hwv.symm
    let σ : C(unitInterval, ℂ) :=
      ⟨fun s => segPath (D.pos u) (D.pos v) s - D.pos w,
        (segPath (D.pos u) (D.pos v)).continuous.sub continuous_const⟩
    have hγ0 : γ 0 = D.pos u - D.pos w := by dsimp only [γ]; simp [(D.arc u v h).source]
    have hγ1 : γ 1 = D.pos v - D.pos w := by dsimp only [γ]; simp [(D.arc u v h).target]
    have hσ0 : σ 0 = D.pos u - D.pos w := by dsimp only [σ]; simp [segPath]
    have hσ1 : σ 1 = D.pos v - D.pos w := by dsimp only [σ]; simp [segPath]
    have hexp_eq : Complex.exp (angleChange γ (harc_avoid u v h w hwu hwv) * I) =
        Complex.exp (segAngle (D.pos u) (D.pos v) (D.pos w) * I) := by
      rw [← angleChange_segPath hor]
      rw [exp_angleChange_mul_I, exp_angleChange_mul_I]
      rw [hγ0, hγ1, hσ0, hσ1]
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp_eq
    rcases hexp_eq with ⟨m, hm⟩
    have him := congrArg Complex.im hm
    simp only [ofReal_re, add_im, mul_im, intCast_re, intCast_im, re_ofNat, im_ofNat,
      ofReal_im, mul_re, zero_mul, sub_zero, add_zero, I_re, I_im, mul_one, mul_zero] at him
    exact ⟨m, by linarith⟩
  let F : (Fin n × Fin n) → Fin n → ZMod 2 := fun e w =>
    if h : G.Adj e.1 e.2 ∧ w ≠ e.1 ∧ w ≠ e.2 then
      ((Classical.choose (hex_int e.1 e.2 h.1 w h.2.1 h.2.2) : ℤ) : ZMod 2)
    else 0
  have hpair_eq : ∀ p ∈ disjointEdgePairs G,
      crossZ2 (D.pos p.1.1) (D.pos p.1.2) (D.pos p.2.1) (D.pos p.2.2) =
        F p.1 p.2.1 + F p.1 p.2.2 + F p.2 p.1.1 + F p.2 p.1.2 := by
    intro ⟨⟨u, v⟩, ⟨x, y⟩⟩ hp
    simp only [disjointEdgePairs, orderedEdges, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and] at hp
    rcases hp with ⟨⟨⟨huv_lt, huv⟩, ⟨hxy_lt, hxy⟩⟩, hux_lt, huy, hvx, hvy⟩
    have hux : u ≠ x := ne_of_lt hux_lt
    have huv_ne : u ≠ v := ne_of_lt huv_lt
    have hxy_ne : x ≠ y := ne_of_lt hxy_lt
    let H : C(unitInterval × unitInterval, ℂ) :=
      ⟨fun q => D.arc u v huv q.1 - D.arc x y hxy q.2,
        ((D.arc u v huv).continuous.comp continuous_fst).sub
          ((D.arc x y hxy).continuous.comp continuous_snd)⟩
    have hH : ∀ q, H q ≠ 0 := fun q =>
      sub_ne_zero.mpr (D.disjoint_arcs u v x y huv hxy hux huy hvx hvy q.1 q.2)
    have hsq := angleChange_square H hH
    have hbot : angleChange ⟨fun s => H (s, 0), H.continuous.comp (continuous_id.prodMk continuous_const)⟩
        (fun s => hH (s, 0)) =
        angleChange ⟨fun s => D.arc u v huv s - D.pos x, (D.arc u v huv).continuous.sub continuous_const⟩
          (harc_avoid u v huv x hux.symm hvx.symm) := by
      have heq : (⟨fun s => H (s, 0), H.continuous.comp (continuous_id.prodMk continuous_const)⟩ : C(unitInterval, ℂ)) =
          ⟨fun s => D.arc u v huv s - D.pos x, (D.arc u v huv).continuous.sub continuous_const⟩ := by
        ext s; change D.arc u v huv s - D.arc x y hxy 0 = D.arc u v huv s - D.pos x
        rw [(D.arc x y hxy).source]
      congr 1
    have htop : angleChange ⟨fun s => H (s, 1), H.continuous.comp (continuous_id.prodMk continuous_const)⟩
        (fun s => hH (s, 1)) =
        angleChange ⟨fun s => D.arc u v huv s - D.pos y, (D.arc u v huv).continuous.sub continuous_const⟩
          (harc_avoid u v huv y huy.symm hvy.symm) := by
      have heq : (⟨fun s => H (s, 1), H.continuous.comp (continuous_id.prodMk continuous_const)⟩ : C(unitInterval, ℂ)) =
          ⟨fun s => D.arc u v huv s - D.pos y, (D.arc u v huv).continuous.sub continuous_const⟩ := by
        ext s; change D.arc u v huv s - D.arc x y hxy 1 = D.arc u v huv s - D.pos y
        rw [(D.arc x y hxy).target]
      congr 1
    have hright : angleChange ⟨fun t => H (1, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
        (fun t => hH (1, t)) =
        angleChange ⟨fun t => D.arc x y hxy t - D.pos v, (D.arc x y hxy).continuous.sub continuous_const⟩
          (harc_avoid x y hxy v hvx hvy) := by
      let γR : C(unitInterval, ℂ) :=
        ⟨fun t => D.arc x y hxy t - D.pos v, (D.arc x y hxy).continuous.sub continuous_const⟩
      have heq : (⟨fun t => H (1, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩ : C(unitInterval, ℂ)) = -γR := by
        ext t; change D.arc u v huv 1 - D.arc x y hxy t = -(D.arc x y hxy t - D.pos v)
        rw [(D.arc u v huv).target]; ring
      have h1 : angleChange (-γR) (fun t => by rw [← heq]; exact hH (1, t)) =
          angleChange γR (harc_avoid x y hxy v hvx hvy) := angleChange_neg (harc_avoid x y hxy v hvx hvy) _
      simpa [heq, γR] using h1
    have hleft : angleChange ⟨fun t => H (0, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
        (fun t => hH (0, t)) =
        angleChange ⟨fun t => D.arc x y hxy t - D.pos u, (D.arc x y hxy).continuous.sub continuous_const⟩
          (harc_avoid x y hxy u hux huy) := by
      let γL : C(unitInterval, ℂ) :=
        ⟨fun t => D.arc x y hxy t - D.pos u, (D.arc x y hxy).continuous.sub continuous_const⟩
      have heq : (⟨fun t => H (0, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩ : C(unitInterval, ℂ)) = -γL := by
        ext t; change D.arc u v huv 0 - D.arc x y hxy t = -(D.arc x y hxy t - D.pos u)
        rw [(D.arc u v huv).source]; ring
      have h1 : angleChange (-γL) (fun t => by rw [← heq]; exact hH (0, t)) =
          angleChange γL (harc_avoid x y hxy u hux huy) := angleChange_neg (harc_avoid x y hxy u hux huy) _
      simpa [heq, γL] using h1
    dsimp only at hsq
    rw [hbot, htop, hright, hleft] at hsq
    obtain ⟨k, hk, hck⟩ := segAngle_square_eq_crossZ2
      (hgp u v x huv_ne hux hvx) (hgp u v y huv_ne huy hvy)
      (hgp x y u hxy_ne hux.symm huy.symm) (hgp x y v hxy_ne hvx.symm hvy.symm)
    have hm1 := Classical.choose_spec (hex_int u v huv x hux.symm hvx.symm)
    have hm2 := Classical.choose_spec (hex_int x y hxy v hvx hvy)
    have hm3 := Classical.choose_spec (hex_int u v huv y huy.symm hvy.symm)
    have hm4 := Classical.choose_spec (hex_int x y hxy u hux huy)
    set m1 := Classical.choose (hex_int u v huv x hux.symm hvx.symm)
    set m2 := Classical.choose (hex_int x y hxy v hvx hvy)
    set m3 := Classical.choose (hex_int u v huv y huy.symm hvy.symm)
    set m4 := Classical.choose (hex_int x y hxy u hux huy)
    have hreal : ((m1 + m2 - m3 - m4 + k : ℤ) : ℝ) * (2 * Real.pi) = 0 := by
      push_cast; linarith
    have hint : m1 + m2 - m3 - m4 + k = 0 := by
      exact_mod_cast (mul_eq_zero.mp hreal).resolve_right (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    have hz2 : (m1 : ZMod 2) + (m2 : ZMod 2) - (m3 : ZMod 2) - (m4 : ZMod 2) + (k : ZMod 2) = 0 := by
      have h0 : ((m1 + m2 - m3 - m4 + k : ℤ) : ZMod 2) = 0 := by rw [hint]; simp
      push_cast at h0
      exact h0
    have hF1 : F (u, v) x = (m1 : ZMod 2) := dif_pos ⟨huv, hux.symm, hvx.symm⟩
    have hF2 : F (x, y) v = (m2 : ZMod 2) := dif_pos ⟨hxy, hvx, hvy⟩
    have hF3 : F (u, v) y = (m3 : ZMod 2) := dif_pos ⟨huv, huy.symm, hvy.symm⟩
    have hF4 : F (x, y) u = (m4 : ZMod 2) := dif_pos ⟨hxy, hux, huy⟩
    rw [hck, ← hF1, ← hF2, ← hF3, ← hF4] at hz2
    have hsub : ∀ a b : ZMod 2, a - b = a + b := by decide
    have hchar : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
    rw [hsub, hsub] at hz2
    have hre : crossZ2 (D.pos u) (D.pos v) (D.pos x) (D.pos y) +
        (F (u, v) x + F (u, v) y + F (x, y) u + F (x, y) v) = 0 := by
      calc crossZ2 (D.pos u) (D.pos v) (D.pos x) (D.pos y) +
            (F (u, v) x + F (u, v) y + F (x, y) u + F (x, y) v)
          = F (u, v) x + F (x, y) v + F (u, v) y + F (x, y) u +
              crossZ2 (D.pos u) (D.pos v) (D.pos x) (D.pos y) := by ring
        _ = 0 := hz2
    exact (hchar _ _).mp hre
  unfold cr2
  rw [Finset.sum_congr rfl hpair_eq]
  let Dset := (orderedEdges G ×ˢ orderedEdges G).filter
    (fun p => p.1.1 ≠ p.2.1 ∧ p.1.1 ≠ p.2.2 ∧ p.1.2 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2)
  have hdisj : Disjoint (disjointEdgePairs G) ((disjointEdgePairs G).image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp2
    have h1 : q.2.1 < q.1.1 := (Finset.mem_filter.mp hp1).2.1
    have h2 : q.1.1 < q.2.1 := (Finset.mem_filter.mp hq).2.1
    exact lt_asymm h1 h2
  have hunion : disjointEdgePairs G ∪ (disjointEdgePairs G).image Prod.swap = Dset := by
    ext ⟨e, f⟩
    simp only [Finset.mem_union, Finset.mem_image, disjointEdgePairs, Dset, Finset.mem_filter,
      Finset.mem_product]
    constructor
    · rintro (⟨⟨he, hf⟩, hlt, h1, h2, h3⟩ | ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hlt, h1, h2, h3⟩, hsw⟩)
      · exact ⟨⟨he, hf⟩, ne_of_lt hlt, h1, h2, h3⟩
      · simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hsw
        rcases hsw with ⟨rfl, rfl⟩
        exact ⟨⟨hb, ha⟩, ne_of_gt hlt, h2.symm, h1.symm, h3.symm⟩
    · rintro ⟨⟨he, hf⟩, h1, h2, h3, h4⟩
      rcases lt_or_gt_of_ne h1 with hlt | hgt
      · exact Or.inl ⟨⟨he, hf⟩, hlt, h2, h3, h4⟩
      · exact Or.inr ⟨(f, e), ⟨⟨hf, he⟩, hgt, h3.symm, h2.symm, h4.symm⟩, rfl⟩
  have hswap : ∑ p ∈ disjointEdgePairs G, (F p.2 p.1.1 + F p.2 p.1.2) =
      ∑ p ∈ (disjointEdgePairs G).image Prod.swap, (F p.1 p.2.1 + F p.1 p.2.2) := by
    rw [Finset.sum_image (fun _ _ _ _ h => Prod.swap_injective h)]
    rfl
  calc
    ∑ p ∈ disjointEdgePairs G, (F p.1 p.2.1 + F p.1 p.2.2 + F p.2 p.1.1 + F p.2 p.1.2)
      = (∑ p ∈ disjointEdgePairs G, (F p.1 p.2.1 + F p.1 p.2.2)) +
          (∑ p ∈ disjointEdgePairs G, (F p.2 p.1.1 + F p.2 p.1.2)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => by ring
    _ = ∑ p ∈ disjointEdgePairs G ∪ (disjointEdgePairs G).image Prod.swap,
          (F p.1 p.2.1 + F p.1 p.2.2) := by
        rw [hswap, ← Finset.sum_union hdisj]
    _ = ∑ p ∈ Dset, (F p.1 p.2.1 + F p.1 p.2.2) := by rw [hunion]
    _ = ∑ e ∈ orderedEdges G,
          ∑ f ∈ (orderedEdges G).filter (fun f => f.1 ≠ e.1 ∧ f.1 ≠ e.2 ∧ f.2 ≠ e.1 ∧ f.2 ≠ e.2),
            (F e f.1 + F e f.2) := by
        rw [Finset.sum_sigma' (orderedEdges G)
          (fun e => (orderedEdges G).filter (fun f => f.1 ≠ e.1 ∧ f.1 ≠ e.2 ∧ f.2 ≠ e.1 ∧ f.2 ≠ e.2))
          (fun e f => F e f.1 + F e f.2)]
        refine Finset.sum_nbij (fun p => ⟨p.1, p.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro p hp
          simp only [Dset, Finset.mem_filter, Finset.mem_product] at hp
          simp only [Finset.mem_sigma, Finset.mem_filter]
          exact ⟨hp.1.1, hp.1.2, hp.2.1.symm, hp.2.2.2.1.symm, hp.2.2.1.symm, hp.2.2.2.2.symm⟩
        · intro a _ b _ h
          cases a; cases b
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
          exact Prod.ext h.1 h.2
        · intro ⟨e, f⟩ h
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter] at h
          exact ⟨(e, f), by
            simp only [Dset, Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
            exact ⟨⟨h.1, h.2.1⟩, h.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.2.symm⟩, rfl⟩
    _ = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        have hadj : G.Adj e.1 e.2 := (Finset.mem_filter.mp he).2.2
        exact sum_orderedEdges_disjoint_eq_zero G hE hadj (F e)

/-- Bijection between disjoint edge pairs touching `v` and `(w, f)` with `w ∈ N(v)` and `f` disjoint from `{v, w}`. -/
private lemma sum_touch_eq_sum_pairsWithV {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (pos : Fin n → ℂ) (v : Fin n) (q₀ q₁ : ℂ) :
    let pos₀ := Function.update pos v q₀
    let pos₁ := Function.update pos v q₁
    let touch := (disjointEdgePairs G).filter (fun p => p.1.1 = v ∨ p.1.2 = v ∨ p.2.1 = v ∨ p.2.2 = v)
    let P := (Finset.univ.filter (G.Adj v) ×ˢ orderedEdges G).filter
      (fun q => q.2.1 ≠ v ∧ q.2.1 ≠ q.1 ∧ q.2.2 ≠ v ∧ q.2.2 ≠ q.1)
    ∑ p ∈ touch,
      (crossZ2 (pos₀ p.1.1) (pos₀ p.1.2) (pos₀ p.2.1) (pos₀ p.2.2) +
       crossZ2 (pos₁ p.1.1) (pos₁ p.1.2) (pos₁ p.2.1) (pos₁ p.2.2)) =
    ∑ q ∈ P,
      (crossZ2 q₀ (pos q.1) (pos q.2.1) (pos q.2.2) +
       crossZ2 q₁ (pos q.1) (pos q.2.1) (pos q.2.2)) := by
  intro pos₀ pos₁ touch P
  let mkPair : Fin n × (Fin n × Fin n) → (Fin n × Fin n) × (Fin n × Fin n) := fun q =>
    let e := if v < q.1 then (v, q.1) else (q.1, v)
    if e.1 < q.2.1 then (e, q.2) else (q.2, e)
  let unPair : (Fin n × Fin n) × (Fin n × Fin n) → Fin n × (Fin n × Fin n) := fun p =>
    if p.1.1 = v then (p.1.2, p.2)
    else if p.1.2 = v then (p.1.1, p.2)
    else if p.2.1 = v then (p.2.2, p.1)
    else (p.2.1, p.1)
  have hleft_inv : ∀ q ∈ P, unPair (mkPair q) = q := by
    intro ⟨w, ⟨x, y⟩⟩ hq
    simp only [P, orderedEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨⟨hvw, _, _⟩, hxv, _, hyv, _⟩
    have hvw_ne : v ≠ w := G.ne_of_adj hvw
    dsimp only [mkPair, unPair]
    split_ifs <;> simp_all
  refine (Finset.sum_nbij mkPair ?_ ?_ ?_ ?_).symm
  · intro ⟨w, ⟨x, y⟩⟩ hq
    simp only [P, orderedEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨⟨hvw, hxy_lt, hxy⟩, hxv, hxw, hyv, hyw⟩
    have hvw_ne : v ≠ w := G.ne_of_adj hvw
    dsimp only [mkPair]
    simp only [touch, disjointEdgePairs, orderedEdges, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and]
    split_ifs with hlt1 hlt2 hlt3
    · refine ⟨⟨⟨⟨hlt1, hvw⟩, ⟨hxy_lt, hxy⟩⟩, hlt2, hyv.symm, hxw.symm, hyw.symm⟩, Or.inl rfl⟩
    · have hgt : x < v := lt_of_le_of_ne (not_lt.mp hlt2) hxv
      refine ⟨⟨⟨⟨hxy_lt, hxy⟩, ⟨hlt1, hvw⟩⟩, hgt, hxw, hyv, hyw⟩, Or.inr (Or.inr (Or.inl rfl))⟩
    · have hgt1 : w < v := lt_of_le_of_ne (not_lt.mp hlt1) hvw_ne.symm
      refine ⟨⟨⟨⟨hgt1, hvw.symm⟩, ⟨hxy_lt, hxy⟩⟩, hlt3, hyw.symm, hxv.symm, hyv.symm⟩, Or.inr (Or.inl rfl)⟩
    · have hgt1 : w < v := lt_of_le_of_ne (not_lt.mp hlt1) hvw_ne.symm
      have hgt3 : x < w := lt_of_le_of_ne (not_lt.mp hlt3) hxw
      refine ⟨⟨⟨⟨hxy_lt, hxy⟩, ⟨hgt1, hvw.symm⟩⟩, hgt3, hxv, hyw, hyv⟩, Or.inr (Or.inr (Or.inr rfl))⟩
  · intro q₁ h1 q₂ h2 heq
    rw [← hleft_inv q₁ (Finset.mem_coe.mp h1), ← hleft_inv q₂ (Finset.mem_coe.mp h2), heq]
  · intro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hp
    simp only [Finset.mem_coe, touch, disjointEdgePairs, orderedEdges, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and] at hp
    rcases hp with ⟨⟨⟨⟨hab_lt, hab⟩, ⟨hcd_lt, hcd⟩⟩, hac_lt, had, hbc, hbd⟩, htv⟩
    rcases htv with rfl | rfl | rfl | rfl
    · refine ⟨(b, (c, d)), ?_, ?_⟩
      · simp only [Finset.mem_coe, P, orderedEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        exact ⟨⟨hab, hcd_lt, hcd⟩, ne_of_gt hac_lt, hbc.symm, had.symm, hbd.symm⟩
      · dsimp only [mkPair]; rw [if_pos hab_lt, if_pos hac_lt]
    · refine ⟨(a, (c, d)), ?_, ?_⟩
      · simp only [Finset.mem_coe, P, orderedEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        exact ⟨⟨hab.symm, hcd_lt, hcd⟩, hbc.symm, ne_of_gt hac_lt, hbd.symm, had.symm⟩
      · dsimp only [mkPair]; rw [if_neg (not_lt.mpr hab_lt.le), if_pos hac_lt]
    · refine ⟨(d, (a, b)), ?_, ?_⟩
      · simp only [Finset.mem_coe, P, orderedEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        exact ⟨⟨hcd, hab_lt, hab⟩, ne_of_lt hac_lt, had, hbc, hbd⟩
      · dsimp only [mkPair]; rw [if_pos hcd_lt, if_neg (not_lt.mpr hac_lt.le)]
    · refine ⟨(c, (a, b)), ?_, ?_⟩
      · simp only [Finset.mem_coe, P, orderedEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        exact ⟨⟨hcd.symm, hab_lt, hab⟩, had, ne_of_lt hac_lt, hbd, hbc⟩
      · dsimp only [mkPair]; rw [if_neg (not_lt.mpr hcd_lt.le), if_neg (not_lt.mpr hac_lt.le)]
  · intro ⟨w, ⟨x, y⟩⟩ hq
    simp only [P, orderedEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨⟨hvw, _, _⟩, hxv, _, hyv, _⟩
    have hwv : w ≠ v := (G.ne_of_adj hvw).symm
    dsimp only [mkPair]
    have hpos : ∀ q : ℂ,
        let f := Function.update pos v q
        f v = q ∧ f w = pos w ∧ f x = pos x ∧ f y = pos y := fun q =>
      ⟨Function.update_self v q pos, Function.update_of_ne hwv q pos,
        Function.update_of_ne hxv q pos, Function.update_of_ne hyv q pos⟩
    obtain ⟨h0v, h0w, h0x, h0y⟩ := hpos q₀
    obtain ⟨h1v, h1w, h1x, h1y⟩ := hpos q₁
    split_ifs
    · simp only [pos₀, pos₁, h0v, h0w, h0x, h0y, h1v, h1w, h1x, h1y]
    · simp only [pos₀, pos₁, h0v, h0w, h0x, h0y, h1v, h1w, h1x, h1y, crossZ2_comm]
    · simp only [pos₀, pos₁, h0v, h0w, h0x, h0y, h1v, h1w, h1x, h1y, crossZ2_swap_left]
    · simp only [pos₀, pos₁, h0v, h0w, h0x, h0y, h1v, h1w, h1x, h1y, crossZ2_comm, crossZ2_swap_left]

/-- Single-vertex move invariance of `cr2` when the line through `q₀, q₁` avoids all other vertices. -/
private lemma cr2_update_eq_of_line_avoid {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hE : ConditionE G) (pos : Fin n → ℂ) (v : Fin n) (q₀ q₁ : ℂ)
    (hgp0 : GeneralPosition (Function.update pos v q₀))
    (hgp1 : GeneralPosition (Function.update pos v q₁))
    (hline : ∀ u : Fin n, u ≠ v → orient q₀ q₁ (pos u) ≠ 0) :
    cr2 G (Function.update pos v q₀) = cr2 G (Function.update pos v q₁) := by
  let pos₀ := Function.update pos v q₀
  let pos₁ := Function.update pos v q₁
  have hchar : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
  rw [← hchar]
  unfold cr2
  rw [← Finset.sum_add_distrib]
  let touch := (disjointEdgePairs G).filter (fun p => p.1.1 = v ∨ p.1.2 = v ∨ p.2.1 = v ∨ p.2.2 = v)
  let notTouch := (disjointEdgePairs G).filter (fun p => ¬ (p.1.1 = v ∨ p.1.2 = v ∨ p.2.1 = v ∨ p.2.2 = v))
  have hsplit : ∑ p ∈ disjointEdgePairs G,
      (crossZ2 (pos₀ p.1.1) (pos₀ p.1.2) (pos₀ p.2.1) (pos₀ p.2.2) +
       crossZ2 (pos₁ p.1.1) (pos₁ p.1.2) (pos₁ p.2.1) (pos₁ p.2.2)) =
      ∑ p ∈ touch,
      (crossZ2 (pos₀ p.1.1) (pos₀ p.1.2) (pos₀ p.2.1) (pos₀ p.2.2) +
       crossZ2 (pos₁ p.1.1) (pos₁ p.1.2) (pos₁ p.2.1) (pos₁ p.2.2)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (disjointEdgePairs G)
      (fun p => p.1.1 = v ∨ p.1.2 = v ∨ p.2.1 = v ∨ p.2.2 = v)]
    have hzero : ∑ p ∈ notTouch,
        (crossZ2 (pos₀ p.1.1) (pos₀ p.1.2) (pos₀ p.2.1) (pos₀ p.2.2) +
         crossZ2 (pos₁ p.1.1) (pos₁ p.1.2) (pos₁ p.2.1) (pos₁ p.2.2)) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have hnot := (Finset.mem_filter.mp hp).2
      push Not at hnot
      simp only [pos₀, pos₁, Function.update_of_ne hnot.1, Function.update_of_ne hnot.2.1,
        Function.update_of_ne hnot.2.2.1, Function.update_of_ne hnot.2.2.2]
      exact (hchar _ _).mpr rfl
    rw [hzero, add_zero]
  have hbij := sum_touch_eq_sum_pairsWithV G pos v q₀ q₁
  dsimp only at hbij
  rw [hsplit, hbij]
  let P := (Finset.univ.filter (G.Adj v) ×ˢ orderedEdges G).filter
    (fun q => q.2.1 ≠ v ∧ q.2.1 ≠ q.1 ∧ q.2.2 ≠ v ∧ q.2.2 ≠ q.1)
  have hrew : ∀ q ∈ P,
      crossZ2 q₀ (pos q.1) (pos q.2.1) (pos q.2.2) +
        crossZ2 q₁ (pos q.1) (pos q.2.1) (pos q.2.2) =
      crossZ2 q₀ q₁ (pos q.2.1) (pos q.2.2) +
        (inTri q₀ q₁ (pos q.1) (pos q.2.1) + inTri q₀ q₁ (pos q.1) (pos q.2.2)) := by
    intro ⟨w, ⟨x, y⟩⟩ hq
    simp only [P, orderedEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨⟨hvw, hxy_lt, _⟩, hxv, hxw, hyv, hyw⟩
    have hvw_ne : v ≠ w := G.ne_of_adj hvw
    have hxy_ne : x ≠ y := ne_of_lt hxy_lt
    have h0v : pos₀ v = q₀ := Function.update_self v q₀ pos
    have h1v : pos₁ v = q₁ := Function.update_self v q₁ pos
    have h0w : pos₀ w = pos w := Function.update_of_ne hvw_ne.symm q₀ pos
    have h1w : pos₁ w = pos w := Function.update_of_ne hvw_ne.symm q₁ pos
    have h0x : pos₀ x = pos x := Function.update_of_ne hxv q₀ pos
    have h1x : pos₁ x = pos x := Function.update_of_ne hxv q₁ pos
    have h0y : pos₀ y = pos y := Function.update_of_ne hyv q₀ pos
    have h1y : pos₁ y = pos y := Function.update_of_ne hyv q₁ pos
    have hc := cross_tri_identity (q₀ := q₀) (q₁ := q₁) (w := pos w) (x := pos x) (y := pos y)
      (by rw [← h0v, ← h0w, ← h0x]; exact hgp0 v w x hvw_ne hxv.symm hxw.symm)
      (by rw [← h0v, ← h0w, ← h0y]; exact hgp0 v w y hvw_ne hyv.symm hyw.symm)
      (by rw [← h0x, ← h0y, ← h0v]; exact hgp0 x y v hxy_ne hxv hyv)
      (by rw [← h0x, ← h0y, ← h0w]; exact hgp0 x y w hxy_ne hxw hyw)
      (by rw [← h1v, ← h1w, ← h1x]; exact hgp1 v w x hvw_ne hxv.symm hxw.symm)
      (by rw [← h1v, ← h1w, ← h1y]; exact hgp1 v w y hvw_ne hyv.symm hyw.symm)
      (by rw [← h1x, ← h1y, ← h1v]; exact hgp1 x y v hxy_ne hxv hyv)
      (hline x hxv) (hline y hyv)
    simpa [add_assoc] using hc
  rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib]
  have hsum1 : ∑ q ∈ P, crossZ2 q₀ q₁ (pos q.2.1) (pos q.2.2) = 0 := by
    calc
      ∑ q ∈ P, crossZ2 q₀ q₁ (pos q.2.1) (pos q.2.2)
        = ∑ f ∈ (orderedEdges G).filter (fun f => f.1 ≠ v ∧ f.2 ≠ v),
            ∑ w ∈ Finset.univ.filter (fun w => G.Adj v w ∧ w ≠ f.1 ∧ w ≠ f.2),
              crossZ2 q₀ q₁ (pos f.1) (pos f.2) := by
          rw [Finset.sum_sigma' ((orderedEdges G).filter (fun f => f.1 ≠ v ∧ f.2 ≠ v))
            (fun f => Finset.univ.filter (fun w => G.Adj v w ∧ w ≠ f.1 ∧ w ≠ f.2))
            (fun f _ => crossZ2 q₀ q₁ (pos f.1) (pos f.2))]
          refine Finset.sum_nbij (fun q => ⟨q.2, q.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro ⟨w, f⟩ hq
            simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq
            simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨⟨hq.1.2, hq.2.1, hq.2.2.2.1⟩, hq.1.1, hq.2.2.1.symm, hq.2.2.2.2.symm⟩
          · intro a _ b _ h
            cases a; cases b
            simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
            exact Prod.ext h.2 h.1
          · intro ⟨f, w⟩ h
            simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h
            exact ⟨(w, f), by
              simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
              exact ⟨⟨h.2.1, h.1.1⟩, h.1.2.1, h.2.2.1.symm, h.1.2.2, h.2.2.2.symm⟩, rfl⟩
      _ = ∑ f ∈ (orderedEdges G).filter (fun f => f.1 ≠ v ∧ f.2 ≠ v),
            ((Finset.univ.filter (fun w => G.Adj v w ∧ w ≠ f.1 ∧ w ≠ f.2)).card : ZMod 2) *
              crossZ2 q₀ q₁ (pos f.1) (pos f.2) := by
          refine Finset.sum_congr rfl fun f _ => by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 0 := by
          refine Finset.sum_eq_zero fun f hf => ?_
          have hf' := Finset.mem_filter.mp hf
          have hadj : G.Adj f.1 f.2 := (Finset.mem_filter.mp hf'.1).2.2
          rw [even_cast_zmod2 (hE f.1 f.2 v hadj hf'.2.1.symm hf'.2.2.symm), zero_mul]
  have hsum2 : ∑ q ∈ P, (inTri q₀ q₁ (pos q.1) (pos q.2.1) + inTri q₀ q₁ (pos q.1) (pos q.2.2)) = 0 := by
    calc
      ∑ q ∈ P, (inTri q₀ q₁ (pos q.1) (pos q.2.1) + inTri q₀ q₁ (pos q.1) (pos q.2.2))
        = ∑ w ∈ Finset.univ.filter (G.Adj v),
            ∑ f ∈ (orderedEdges G).filter (fun f => f.1 ≠ v ∧ f.1 ≠ w ∧ f.2 ≠ v ∧ f.2 ≠ w),
              (inTri q₀ q₁ (pos w) (pos f.1) + inTri q₀ q₁ (pos w) (pos f.2)) := by
          rw [Finset.sum_sigma' (Finset.univ.filter (G.Adj v))
            (fun w => (orderedEdges G).filter (fun f => f.1 ≠ v ∧ f.1 ≠ w ∧ f.2 ≠ v ∧ f.2 ≠ w))
            (fun w f => inTri q₀ q₁ (pos w) (pos f.1) + inTri q₀ q₁ (pos w) (pos f.2))]
          refine Finset.sum_nbij (fun q => ⟨q.1, q.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro ⟨w, f⟩ hq
            simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq
            simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hq.1.1, hq.1.2, hq.2⟩
          · intro a _ b _ h
            cases a; cases b
            simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
            exact Prod.ext h.1 h.2
          · intro ⟨w, f⟩ h
            simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h
            exact ⟨(w, f), by
              simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
              exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩, rfl⟩
      _ = 0 := by
          refine Finset.sum_eq_zero fun w hw => ?_
          have hvw : G.Adj v w := (Finset.mem_filter.mp hw).2
          exact sum_orderedEdges_disjoint_eq_zero G hE hvw (fun z => inTri q₀ q₁ (pos w) (pos z))
  rw [hsum1, hsum2, add_zero]

/-- Single-vertex move invariance of `cr2` between any two general-position placements
differing at a single vertex `v` (for `3 ≤ n`). -/
private lemma cr2_update_eq {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hE : ConditionE G) (pos : Fin n → ℂ) (v : Fin n) (q₀ q₁ : ℂ)
    (hgp0 : GeneralPosition (Function.update pos v q₀))
    (hgp1 : GeneralPosition (Function.update pos v q₁)) :
    cr2 G (Function.update pos v q₀) = cr2 G (Function.update pos v q₁) := by
  have hex3 : ∀ u : Fin n, u ≠ v → ∃ w : Fin n, w ≠ v ∧ w ≠ u := by
    intro u huv
    have hcard : ({v, u} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    have hne : (Finset.univ \ ({v, u} : Finset (Fin n))).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hem
      have hsub : (Finset.univ : Finset (Fin n)) ⊆ {v, u} := Finset.sdiff_eq_empty_iff_subset.mp hem
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin] at hle
      omega
    obtain ⟨w, hw⟩ := hne
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hw
    push Not at hw
    exact ⟨w, hw.2.1, hw.2.2⟩
  let S : Finset ℂ := insert q₀ (insert q₁ ((Finset.univ.erase v).image pos))
  obtain ⟨m, _, _, hm_orient⟩ := exists_point_avoid_lines S 0 zero_lt_one
  have hgp_m : GeneralPosition (Function.update pos v m) := by
    intro a b c hab hac hbc
    by_cases hav : a = v
    · subst hav
      have hbv : b ≠ a := hab.symm
      have hcv : c ≠ a := hac.symm
      simp only [Function.update_self, Function.update_of_ne hbv, Function.update_of_ne hcv]
      rw [← orient_cycle]
      have hpb : pos b ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hbv, Finset.mem_univ _⟩)))
      have hpc : pos c ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hcv, Finset.mem_univ _⟩)))
      have hpne : pos b ≠ pos c := by
        have h0 := hgp0 a b c hab hac hbc
        simp only [Function.update_of_ne hbv, Function.update_of_ne hcv] at h0
        exact (ne_of_orient_ne_zero h0).2.2
      exact hm_orient _ hpb _ hpc hpne
    · by_cases hbv : b = v
      · subst hbv
        have hcv : c ≠ b := hbc.symm
        simp only [Function.update_self, Function.update_of_ne hav, Function.update_of_ne hcv]
        rw [orient_swap]
        have hpa : pos a ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hav, Finset.mem_univ _⟩)))
        have hpc : pos c ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hcv, Finset.mem_univ _⟩)))
        have hpne : pos a ≠ pos c := by
          have h0 := hgp0 a b c hab hac hbc
          simp only [Function.update_of_ne hav, Function.update_of_ne hcv] at h0
          exact (ne_of_orient_ne_zero h0).2.1
        exact neg_ne_zero.mpr (hm_orient _ hpa _ hpc hpne)
      · by_cases hcv : c = v
        · subst hcv
          simp only [Function.update_self, Function.update_of_ne hav, Function.update_of_ne hbv]
          have hpa : pos a ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hav, Finset.mem_univ _⟩)))
          have hpb : pos b ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hbv, Finset.mem_univ _⟩)))
          have hpne : pos a ≠ pos b := by
            have h0 := hgp0 a b c hab hac hbc
            simp only [Function.update_of_ne hav, Function.update_of_ne hbv] at h0
            exact (ne_of_orient_ne_zero h0).1
          exact hm_orient _ hpa _ hpb hpne
        · simp only [Function.update_of_ne hav, Function.update_of_ne hbv, Function.update_of_ne hcv]
          have h0 := hgp0 a b c hab hac hbc
          simpa [Function.update_of_ne hav, Function.update_of_ne hbv, Function.update_of_ne hcv] using h0
  have hline0 : ∀ u : Fin n, u ≠ v → orient q₀ m (pos u) ≠ 0 := by
    intro u huv
    rw [orient_swap]
    have hq0S : q₀ ∈ S := Finset.mem_insert_self _ _
    have huS : pos u ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ _⟩)))
    obtain ⟨w, hwv, hwu⟩ := hex3 u huv
    have h0 := hgp0 v u w huv.symm hwv.symm hwu.symm
    simp only [Function.update_self, Function.update_of_ne huv, Function.update_of_ne hwv] at h0
    exact neg_ne_zero.mpr (hm_orient _ hq0S _ huS (ne_of_orient_ne_zero h0).1)
  have hline1 : ∀ u : Fin n, u ≠ v → orient q₁ m (pos u) ≠ 0 := by
    intro u huv
    rw [orient_swap]
    have hq1S : q₁ ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have huS : pos u ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ _⟩)))
    obtain ⟨w, hwv, hwu⟩ := hex3 u huv
    have h1 := hgp1 v u w huv.symm hwv.symm hwu.symm
    simp only [Function.update_self, Function.update_of_ne huv, Function.update_of_ne hwv] at h1
    exact neg_ne_zero.mpr (hm_orient _ hq1S _ huS (ne_of_orient_ne_zero h1).1)
  exact (cr2_update_eq_of_line_avoid G hE pos v q₀ m hgp0 hgp_m hline0).trans
    (cr2_update_eq_of_line_avoid G hE pos v q₁ m hgp1 hgp_m hline1).symm

/-- Build `m` fresh points avoiding a base finite set `S₀` and all lines through pairs of earlier points. -/
private lemma exists_fresh_avoid (S₀ : Finset ℂ) (m : ℕ) :
    ∃ f : Fin m → ℂ,
      (∀ i, f i ∉ S₀) ∧
      Function.Injective f ∧
      (∀ (i : Fin m) (a b : ℂ),
        (a ∈ S₀ ∨ ∃ j : Fin m, j < i ∧ a = f j) →
        (b ∈ S₀ ∨ ∃ j : Fin m, j < i ∧ b = f j) →
        a ≠ b → orient a b (f i) ≠ 0) := by
  induction m with
  | zero =>
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨f₀, hnot₀, hinj₀, hor₀⟩ := ih
    let S : Finset ℂ := S₀ ∪ Finset.univ.image f₀
    obtain ⟨q, _, hq_not, hq_or⟩ := exists_point_avoid_lines S 0 zero_lt_one
    refine ⟨Fin.snoc f₀ q, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.snoc_last]
        intro hmem; exact hq_not (Finset.mem_union_left _ hmem)
      · intro j; simp only [Fin.snoc_castSucc]; exact hnot₀ j
    · intro i j
      refine Fin.lastCases ?_ ?_ i
      · refine Fin.lastCases (fun _ => rfl) (fun k hk => ?_) j
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hk
        exact absurd (Finset.mem_union_right _ (hk ▸ Finset.mem_image_of_mem f₀ (Finset.mem_univ k))) hq_not
      · intro k
        refine Fin.lastCases (fun hk => ?_) (fun l hl => ?_) j
        · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hk
          exact absurd (Finset.mem_union_right _ (hk.symm ▸ Finset.mem_image_of_mem f₀ (Finset.mem_univ k))) hq_not
        · simp only [Fin.snoc_castSucc] at hl
          exact congrArg Fin.castSucc (hinj₀ hl)
    · intro i a b
      refine Fin.lastCases ?_ ?_ i
      · intro ha hb hab
        simp only [Fin.snoc_last]
        have haS : a ∈ S := by
          rcases ha with ha | ⟨j, hj, rfl⟩
          · exact Finset.mem_union_left _ ha
          · refine Finset.mem_union_right _ ?_
            have hlt : j.val < m := Fin.lt_def.mp hj
            refine Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, ?_⟩
            have hj_eq : (⟨j.val, hlt⟩ : Fin m).castSucc = j := Fin.ext rfl
            have hsn := congrArg (Fin.snoc f₀ q) hj_eq
            rwa [Fin.snoc_castSucc] at hsn
        have hbS : b ∈ S := by
          rcases hb with hb | ⟨j, hj, rfl⟩
          · exact Finset.mem_union_left _ hb
          · refine Finset.mem_union_right _ ?_
            have hlt : j.val < m := Fin.lt_def.mp hj
            refine Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, ?_⟩
            have hj_eq : (⟨j.val, hlt⟩ : Fin m).castSucc = j := Fin.ext rfl
            have hsn := congrArg (Fin.snoc f₀ q) hj_eq
            rwa [Fin.snoc_castSucc] at hsn
        exact hq_or a haS b hbS hab
      · intro k ha hb hab
        simp only [Fin.snoc_castSucc]
        have ha' : a ∈ S₀ ∨ ∃ j : Fin m, j < k ∧ a = f₀ j := by
          rcases ha with ha | ⟨j, hj, rfl⟩
          · exact Or.inl ha
          · have hlt : j.val < k.val := Fin.lt_def.mp hj
            have hltm : j.val < m := lt_trans hlt k.isLt
            refine Or.inr ⟨⟨j.val, hltm⟩, hlt, ?_⟩
            have hj_eq : j = (⟨j.val, hltm⟩ : Fin m).castSucc := Fin.ext rfl
            have hsn := congrArg (Fin.snoc f₀ q) hj_eq
            rwa [Fin.snoc_castSucc] at hsn
        have hb' : b ∈ S₀ ∨ ∃ j : Fin m, j < k ∧ b = f₀ j := by
          rcases hb with hb | ⟨j, hj, rfl⟩
          · exact Or.inl hb
          · have hlt : j.val < k.val := Fin.lt_def.mp hj
            have hltm : j.val < m := lt_trans hlt k.isLt
            refine Or.inr ⟨⟨j.val, hltm⟩, hlt, ?_⟩
            have hj_eq : j = (⟨j.val, hltm⟩ : Fin m).castSucc := Fin.ext rfl
            have hsn := congrArg (Fin.snoc f₀ q) hj_eq
            rwa [Fin.snoc_castSucc] at hsn
        exact hor₀ k a b ha' hb' hab

/-- Global invariance: under `ConditionE G` and `3 ≤ n`, `cr2 G pos` is independent of the
general-position placement `pos`. -/
lemma cr2_invariant {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hE : ConditionE G) {pos₁ pos₂ : Fin n → ℂ}
    (hgp1 : GeneralPosition pos₁) (hgp2 : GeneralPosition pos₂) :
    cr2 G pos₁ = cr2 G pos₂ := by
  let S₀ : Finset ℂ := Finset.univ.image pos₁ ∪ Finset.univ.image pos₂
  obtain ⟨pos₃, hnot₃, hinj₃, hor₃⟩ := exists_fresh_avoid S₀ n
  have move_to_pos₃ : ∀ (pos : Fin n → ℂ), GeneralPosition pos →
      (∀ i, pos i ∈ S₀) → cr2 G pos = cr2 G pos₃ := by
    intro pos hgp hmemS
    have hpos_inj : Function.Injective pos := by
      intro a b hab
      by_contra hne
      have hcard : ({a, b} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      have hex : ∃ c : Fin n, c ≠ a ∧ c ≠ b := by
        have hne' : (Finset.univ \ ({a, b} : Finset (Fin n))).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hem
          have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hem)
          rw [Finset.card_univ, Fintype.card_fin] at hle
          omega
        obtain ⟨c, hc⟩ := hne'
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hc
        push Not at hc
        exact ⟨c, hc.2.1, hc.2.2⟩
      obtain ⟨c, hca, hcb⟩ := hex
      exact (ne_of_orient_ne_zero (hgp a b c hne hca.symm hcb.symm)).1 hab
    let hybrid : ℕ → Fin n → ℂ := fun k i => if i.val < k then pos₃ i else pos i
    have hhybrid_gp : ∀ k : ℕ, k ≤ n → GeneralPosition (hybrid k) := by
      intro k _ a b c hab hac hbc
      have hne_val : ∀ x y : Fin n, x ≠ y → hybrid k x ≠ hybrid k y := by
        intro x y hxy
        dsimp only [hybrid]
        split_ifs with hx hy hy
        · exact fun h => hxy (hinj₃ h)
        · exact fun h => hnot₃ x (h ▸ hmemS y)
        · exact fun h => hnot₃ y (h.symm ▸ hmemS x)
        · exact fun h => hxy (hpos_inj h)
      have hor_max : ∀ u v w : Fin n, u ≠ v → u ≠ w → v ≠ w →
          w.val < k → (u.val < k → u < w) → (v.val < k → v < w) →
          orient (hybrid k u) (hybrid k v) (hybrid k w) ≠ 0 := by
        intro u v w huv huw hvw hwk huw' hvw'
        have hw : hybrid k w = pos₃ w := if_pos hwk
        rw [hw]
        have huS : hybrid k u ∈ S₀ ∨ ∃ j : Fin n, j < w ∧ hybrid k u = pos₃ j := by
          dsimp only [hybrid]
          split_ifs with huk
          · exact Or.inr ⟨u, huw' huk, rfl⟩
          · exact Or.inl (hmemS u)
        have hvS : hybrid k v ∈ S₀ ∨ ∃ j : Fin n, j < w ∧ hybrid k v = pos₃ j := by
          dsimp only [hybrid]
          split_ifs with hvk
          · exact Or.inr ⟨v, hvw' hvk, rfl⟩
          · exact Or.inl (hmemS v)
        exact hor₃ w (hybrid k u) (hybrid k v) huS hvS (hne_val u v huv)
      by_cases ha : a.val < k
      · by_cases hb : b.val < k
        · by_cases hc : c.val < k
          · rcases lt_or_gt_of_ne hab with h1 | h1
            · rcases lt_or_gt_of_ne hbc with h2 | h2
              · exact hor_max a b c hab hac hbc hc (fun _ => lt_trans h1 h2) (fun _ => h2)
              · rw [orient_swap]
                exact neg_ne_zero.mpr (hor_max a c b hac hab hbc.symm hb (fun _ => h1) (fun _ => h2))
            · rcases lt_or_gt_of_ne hac with h2 | h2
              · exact hor_max a b c hab hac hbc hc (fun _ => h2) (fun _ => lt_trans h1 h2)
              · rw [← orient_cycle]
                exact hor_max b c a hbc hab.symm hac.symm ha (fun _ => h1) (fun _ => h2)
          · rcases lt_or_gt_of_ne hab with h1 | h1
            · rw [orient_swap]
              exact neg_ne_zero.mpr (hor_max a c b hac hab hbc.symm hb (fun _ => h1) (fun h => absurd h hc))
            · rw [← orient_cycle]
              exact hor_max b c a hbc hab.symm hac.symm ha (fun _ => h1) (fun h => absurd h hc)
        · by_cases hc : c.val < k
          · rcases lt_or_gt_of_ne hac with h1 | h1
            · exact hor_max a b c hab hac hbc hc (fun _ => h1) (fun h => absurd h hb)
            · rw [← orient_cycle]
              exact hor_max b c a hbc hab.symm hac.symm ha (fun h => absurd h hb) (fun _ => h1)
          · rw [← orient_cycle]
            exact hor_max b c a hbc hab.symm hac.symm ha (fun h => absurd h hb) (fun h => absurd h hc)
      · by_cases hb : b.val < k
        · by_cases hc : c.val < k
          · rcases lt_or_gt_of_ne hbc with h1 | h1
            · exact hor_max a b c hab hac hbc hc (fun h => absurd h ha) (fun _ => h1)
            · rw [orient_swap]
              exact neg_ne_zero.mpr (hor_max a c b hac hab hbc.symm hb (fun h => absurd h ha) (fun _ => h1))
          · rw [orient_swap]
            exact neg_ne_zero.mpr (hor_max a c b hac hab hbc.symm hb (fun h => absurd h ha) (fun h => absurd h hc))
        · by_cases hc : c.val < k
          · exact hor_max a b c hab hac hbc hc (fun h => absurd h ha) (fun h => absurd h hb)
          · simp only [hybrid, if_neg ha, if_neg hb, if_neg hc]
            exact hgp a b c hab hac hbc
    have hstep : ∀ k : ℕ, k ≤ n → cr2 G (hybrid 0) = cr2 G (hybrid k) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hprev := ih (Nat.le_of_succ_le hk)
        let v : Fin n := ⟨k, hk⟩
        have hupd0 : Function.update (hybrid k) v (pos v) = hybrid k := by
          ext i
          by_cases hiv : i = v
          · subst hiv; simp [hybrid, v]
          · simp [Function.update_of_ne hiv]
        have hupd1 : Function.update (hybrid k) v (pos₃ v) = hybrid (k + 1) := by
          ext i
          by_cases hiv : i = v
          · subst hiv; simp [hybrid, v]
          · rw [Function.update_of_ne hiv]
            dsimp only [hybrid]
            have hne : i.val ≠ k := fun h => hiv (Fin.ext h)
            have hiff : i.val < k ↔ i.val < k + 1 := by omega
            simp [hiff]
        have hgp_k : GeneralPosition (Function.update (hybrid k) v (pos v)) := by
          rw [hupd0]; exact hhybrid_gp k (Nat.le_of_succ_le hk)
        have hgp_k1 : GeneralPosition (Function.update (hybrid k) v (pos₃ v)) := by
          rw [hupd1]; exact hhybrid_gp (k + 1) hk
        have heq_step := cr2_update_eq hn G hE (hybrid k) v (pos v) (pos₃ v) hgp_k hgp_k1
        rw [hupd0, hupd1] at heq_step
        exact hprev.trans heq_step
    have h0 : hybrid 0 = pos := by ext i; simp [hybrid]
    have hn' : hybrid n = pos₃ := by ext i; simp [hybrid, i.isLt]
    rw [← h0, ← hn']
    exact hstep n le_rfl
  exact (move_to_pos₃ pos₁ hgp1 (fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).trans
    (move_to_pos₃ pos₂ hgp2 (fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).symm

-- ### Section 5: Non-planarity of `K_5` and `K_{3,3}`

private def intToC (p : ℤ × ℤ) : ℂ := ⟨(p.1 : ℝ), (p.2 : ℝ)⟩

private def orientInt (a b c : ℤ × ℤ) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private def crossInt (a b c d : ℤ × ℤ) : ZMod 2 :=
  if orientInt a b c * orientInt a b d < 0 ∧ orientInt c d a * orientInt c d b < 0 then 1 else 0

private lemma orient_intToC (a b c : ℤ × ℤ) :
    orient (intToC a) (intToC b) (intToC c) = (orientInt a b c : ℝ) := by
  unfold orient orientInt intToC
  push_cast; ring

private lemma crossZ2_intToC (a b c d : ℤ × ℤ) :
    crossZ2 (intToC a) (intToC b) (intToC c) (intToC d) = crossInt a b c d := by
  unfold crossZ2 crossInt
  simp only [orient_intToC]
  have h1 : ((orientInt a b c : ℝ) * (orientInt a b d : ℝ) < 0) ↔
      (orientInt a b c * orientInt a b d < 0) := by
    exact_mod_cast (Int.cast_lt (R := ℝ) (m := orientInt a b c * orientInt a b d) (n := 0))
  have h2 : ((orientInt c d a : ℝ) * (orientInt c d b : ℝ) < 0) ↔
      (orientInt c d a * orientInt c d b < 0) := by
    exact_mod_cast (Int.cast_lt (R := ℝ) (m := orientInt c d a * orientInt c d b) (n := 0))
  simp only [h1, h2]

private lemma generalPosition_of_int {n : ℕ} (pts : Fin n → ℤ × ℤ)
    (h : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c → orientInt (pts a) (pts b) (pts c) ≠ 0) :
    GeneralPosition (fun i => intToC (pts i)) := by
  intro a b c hab hac hbc
  rw [orient_intToC]
  exact Int.cast_ne_zero.mpr (h a b c hab hac hbc)

private lemma cr2_eq_int {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (pts : Fin n → ℤ × ℤ) :
    cr2 G (fun i => intToC (pts i)) =
      ∑ p ∈ disjointEdgePairs G, crossInt (pts p.1.1) (pts p.1.2) (pts p.2.1) (pts p.2.2) := by
  unfold cr2
  exact Finset.sum_congr rfl fun p _ => crossZ2_intToC _ _ _ _

/-- The complete bipartite graph `K_{3,3}` on `Fin 6` (`{0, 1, 2}` vs `{3, 4, 5}`). -/
def K33Graph : SimpleGraph (Fin 6) :=
  SimpleGraph.comap (fun i : Fin 6 => decide (i.val < 3)) (⊤ : SimpleGraph Bool)

instance : DecidableRel K33Graph.Adj := fun i j =>
  inferInstanceAs (Decidable (decide (i.val < 3) ≠ decide (j.val < 3)))

private def k5Pts : Fin 5 → ℤ × ℤ
  | 0 => (0, 0)
  | 1 => (2, 0)
  | 2 => (3, 2)
  | 3 => (1, 3)
  | 4 => (-1, 2)

private def k33Pts : Fin 6 → ℤ × ℤ
  | 0 => (0, 0)
  | 1 => (2, 0)
  | 2 => (4, 1)
  | 3 => (0, 3)
  | 4 => (2, 4)
  | 5 => (4, 3)

/-- `K_5` has no `DisjointDrawing`. -/
theorem not_disjointDrawing_K5 : IsEmpty (DisjointDrawing (⊤ : SimpleGraph (Fin 5))) := by
  refine ⟨fun D => ?_⟩
  have hE : ConditionE (⊤ : SimpleGraph (Fin 5)) := by
    intro a b c hab hca hcb
    have : (Finset.univ.filter (fun w : Fin 5 => (⊤ : SimpleGraph (Fin 5)).Adj c w ∧ w ≠ a ∧ w ≠ b)).card = 2 := by
      revert a b c hab hca hcb; decide
    rw [this]; exact even_two
  have hdeg : NoIsolatedOutsideEdge (⊤ : SimpleGraph (Fin 5)) := by
    unfold NoIsolatedOutsideEdge; decide
  obtain ⟨D', hgp'⟩ := disjointDrawing_exists_generalPosition D
  have hzero : cr2 (⊤ : SimpleGraph (Fin 5)) D'.pos = 0 :=
    hanani_tutte_cr2_eq_zero (⊤ : SimpleGraph (Fin 5)) hE hdeg D' hgp'
  have hgp0 : GeneralPosition (fun i => intToC (k5Pts i)) :=
    generalPosition_of_int k5Pts (by decide)
  have hinv : cr2 (⊤ : SimpleGraph (Fin 5)) D'.pos =
      cr2 (⊤ : SimpleGraph (Fin 5)) (fun i => intToC (k5Pts i)) :=
    cr2_invariant (by omega) (⊤ : SimpleGraph (Fin 5)) hE hgp' hgp0
  have hone : cr2 (⊤ : SimpleGraph (Fin 5)) (fun i => intToC (k5Pts i)) = 1 := by
    rw [cr2_eq_int]; decide
  rw [hinv, hone] at hzero
  exact one_ne_zero hzero

/-- `K_{3,3}` has no `DisjointDrawing`. -/
theorem not_disjointDrawing_K33 : IsEmpty (DisjointDrawing K33Graph) := by
  refine ⟨fun D => ?_⟩
  have hE : ConditionE K33Graph := by
    intro a b c hab hca hcb
    have : (Finset.univ.filter (fun w : Fin 6 => K33Graph.Adj c w ∧ w ≠ a ∧ w ≠ b)).card = 2 := by
      revert a b c hab hca hcb; decide
    rw [this]; exact even_two
  have hdeg : NoIsolatedOutsideEdge K33Graph := by
    unfold NoIsolatedOutsideEdge; decide
  obtain ⟨D', hgp'⟩ := disjointDrawing_exists_generalPosition D
  have hzero : cr2 K33Graph D'.pos = 0 :=
    hanani_tutte_cr2_eq_zero K33Graph hE hdeg D' hgp'
  have hgp0 : GeneralPosition (fun i => intToC (k33Pts i)) :=
    generalPosition_of_int k33Pts (by decide)
  have hinv : cr2 K33Graph D'.pos = cr2 K33Graph (fun i => intToC (k33Pts i)) :=
    cr2_invariant (by omega) K33Graph hE hgp' hgp0
  have hone : cr2 K33Graph (fun i => intToC (k33Pts i)) = 1 := by
    rw [cr2_eq_int]; decide
  rw [hinv, hone] at hzero
  exact one_ne_zero hzero


end PartA

section PartB

open SimpleGraph OMA.S_opg_jones_conjecture

def NoDisjointCycles {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u₁ u₂ (c₁ : G.Walk u₁ u₁) (c₂ : G.Walk u₂ u₂),
    c₁.IsCycle → c₂.IsCycle → ∃ x, x ∈ c₁.support ∧ x ∈ c₂.support

-- ### Section 1: DisjointDrawing Transformations (`induce`, `walkPath`, `ofSubdivision`)

def DisjointDrawing.induce {V : Type*} {G : SimpleGraph V} (D : DisjointDrawing G) (S : Set V) :
    DisjointDrawing (G.induce S) where
  pos x := D.pos x.1
  arc x y h := D.arc x.1 y.1 h
  disjoint_arcs x₁ y₁ x₂ y₂ h₁ h₂ h1 h2 h3 h4 s t :=
    D.disjoint_arcs x₁.1 y₁.1 x₂.1 y₂.1 h₁ h₂
      (fun heq => h1 (Subtype.ext heq)) (fun heq => h2 (Subtype.ext heq))
      (fun heq => h3 (Subtype.ext heq)) (fun heq => h4 (Subtype.ext heq)) s t

noncomputable def DisjointDrawing.walkPath {V : Type*} {G : SimpleGraph V} (D : DisjointDrawing G) :
    ∀ {u v : V}, G.Walk u v → Path (D.pos u) (D.pos v)
  | u, _, .nil => Path.refl (D.pos u)
  | _, _, .cons h w => (D.arc _ _ h).trans (D.walkPath w)

lemma DisjointDrawing.walkPath_mem_arc {V : Type*} {G : SimpleGraph V} (D : DisjointDrawing G) :
    ∀ {u v : V} (w : G.Walk u v), ¬ w.Nil → ∀ t : unitInterval,
      ∃ (a b : V) (hab : G.Adj a b) (s : unitInterval),
        a ∈ w.support ∧ b ∈ w.support ∧ D.walkPath w t = D.arc a b hab s := by
  intro u v w
  induction w with
  | nil => intro hnil; exact absurd Walk.Nil.nil hnil
  | cons h w' ih =>
    rename_i u x v'
    intro _ t
    dsimp only [DisjointDrawing.walkPath]
    rw [Path.trans_apply]
    split_ifs with ht
    · refine ⟨u, x, h, ⟨2 * (t : ℝ), by linarith [t.2.1], by linarith⟩,
        Walk.start_mem_support _, by simp, rfl⟩
    · cases w' with
      | nil =>
        refine ⟨u, x, h, 1, Walk.start_mem_support _, by simp, ?_⟩
        change D.pos x = D.arc u x h 1
        exact (D.arc u x h).target.symm
      | cons h' w'' =>
        obtain ⟨a, b, hab, s, ha, hb, heq⟩ :=
          ih (by simp) ⟨2 * (t : ℝ) - 1, by linarith, by linarith [t.2.2]⟩
        exact ⟨a, b, hab, s, List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb, heq⟩

/-- Building a `DisjointDrawing H` from a topological subdivision of `H` in `G`
where vertex-disjoint edges of `H` map to vertex-disjoint walks in `G`. -/
noncomputable def DisjointDrawing.ofSubdivision {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (D : DisjointDrawing G) (f : W ↪ V)
    (w : ∀ x y : W, H.Adj x y → G.Walk (f x) (f y))
    (hdisj : ∀ x₁ y₁ x₂ y₂ (h₁ : H.Adj x₁ y₁) (h₂ : H.Adj x₂ y₂),
      x₁ ≠ x₂ → x₁ ≠ y₂ → y₁ ≠ x₂ → y₁ ≠ y₂ →
      ∀ z, z ∈ (w x₁ y₁ h₁).support → z ∉ (w x₂ y₂ h₂).support) :
    DisjointDrawing H where
  pos x := D.pos (f x)
  arc x y h := D.walkPath (w x y h)
  disjoint_arcs x₁ y₁ x₂ y₂ h₁ h₂ h1 h2 h3 h4 s t := by
    have hnn1 : ¬ (w x₁ y₁ h₁).Nil := by
      intro hnil
      have heq : f x₁ = f y₁ := Walk.Nil.eq hnil
      exact H.ne_of_adj h₁ (f.injective heq)
    have hnn2 : ¬ (w x₂ y₂ h₂).Nil := by
      intro hnil
      have heq : f x₂ = f y₂ := Walk.Nil.eq hnil
      exact H.ne_of_adj h₂ (f.injective heq)
    obtain ⟨a₁, b₁, hab₁, s', ha₁, hb₁, hs⟩ := D.walkPath_mem_arc (w x₁ y₁ h₁) hnn1 s
    obtain ⟨a₂, b₂, hab₂, t', ha₂, hb₂, ht⟩ := D.walkPath_mem_arc (w x₂ y₂ h₂) hnn2 t
    rw [hs, ht]
    have hd := hdisj x₁ y₁ x₂ y₂ h₁ h₂ h1 h2 h3 h4
    exact D.disjoint_arcs a₁ b₁ a₂ b₂ hab₁ hab₂
      (fun heq => hd a₁ ha₁ (heq ▸ ha₂)) (fun heq => hd a₁ ha₁ (heq ▸ hb₂))
      (fun heq => hd b₁ hb₁ (heq ▸ ha₂)) (fun heq => hd b₁ hb₁ (heq ▸ hb₂)) s' t'

-- ### Section 2: Elementary Cycle, Path, Degree, and Component Helpers

def walkInduce {V : Type*} {G : SimpleGraph V} (S : Set V) :
    ∀ {u v : V} (w : G.Walk u v) (hw : ∀ x ∈ w.support, x ∈ S),
      (G.induce S).Walk ⟨u, hw u w.start_mem_support⟩ ⟨v, hw v w.end_mem_support⟩
  | _, _, .nil, _ => .nil
  | u, v, .cons (v := m) h w, hw =>
    @Walk.cons _ (G.induce S) ⟨u, hw u (List.mem_cons_self ..)⟩
      ⟨m, hw m (List.mem_cons_of_mem u w.start_mem_support)⟩
      ⟨v, hw v (List.mem_cons_of_mem u w.end_mem_support)⟩
      (show (G.induce S).Adj _ _ from h)
      (walkInduce S w (fun x hx => hw x (List.mem_cons_of_mem u hx)))

lemma walkInduce_support {V : Type*} {G : SimpleGraph V} (S : Set V) :
    ∀ {u v : V} (w : G.Walk u v) (hw : ∀ x ∈ w.support, x ∈ S),
      (walkInduce S w hw).support.map Subtype.val = w.support
  | _, _, .nil, _ => rfl
  | _, _, .cons _ w, hw => by
    change _ :: (walkInduce S w _).support.map Subtype.val = _ :: w.support
    rw [walkInduce_support S w _]

lemma walkInduce_edges {V : Type*} {G : SimpleGraph V} (S : Set V) :
    ∀ {u v : V} (w : G.Walk u v) (hw : ∀ x ∈ w.support, x ∈ S),
      (walkInduce S w hw).edges.map (Sym2.map Subtype.val) = w.edges
  | _, _, .nil, _ => rfl
  | _, _, .cons _ w, hw => by
    change Sym2.map Subtype.val s(_, _) :: (walkInduce S w _).edges.map (Sym2.map Subtype.val) =
      s(_, _) :: w.edges
    rw [Sym2.map_mk, walkInduce_edges S w _]

def walkOfInduce {V : Type*} {G : SimpleGraph V} {S : Set V} :
    ∀ {u v : (S : Set V)}, (G.induce S).Walk u v → G.Walk u.1 v.1
  | _, _, .nil => .nil
  | _, _, .cons h w => Walk.cons (show G.Adj _ _ from h) (walkOfInduce w)

lemma walkOfInduce_support {V : Type*} {G : SimpleGraph V} {S : Set V} :
    ∀ {u v : (S : Set V)} (w : (G.induce S).Walk u v),
      (walkOfInduce w).support = w.support.map Subtype.val
  | _, _, .nil => rfl
  | _, _, .cons _ w => by
    change _ :: (walkOfInduce w).support = _ :: w.support.map Subtype.val
    rw [walkOfInduce_support w]

lemma walkOfInduce_isPath {V : Type*} {G : SimpleGraph V} {S : Set V}
    {u v : (S : Set V)} {w : (G.induce S).Walk u v} (hw : w.IsPath) :
    (walkOfInduce w).IsPath := by
  rw [Walk.isPath_def, walkOfInduce_support]
  exact hw.support_nodup.map Subtype.val_injective

private lemma list_map_tail {α β : Type*} (f : α → β) (l : List α) :
    (l.map f).tail = l.tail.map f := by
  cases l <;> rfl

lemma isAcyclic_induce_iff {V : Type*} {G : SimpleGraph V} {S : Set V} :
    (G.induce S).IsAcyclic ↔
      ∀ u (c : G.Walk u u), c.IsCycle → ∃ x ∈ c.support, x ∉ S := by
  constructor
  · intro hA u c hc
    by_contra hall
    push Not at hall
    let c' := walkInduce S c hall
    have hsup : c'.support.map Subtype.val = c.support := walkInduce_support S c hall
    have hedg : c'.edges.map (Sym2.map Subtype.val) = c.edges := walkInduce_edges S c hall
    have hc' : c'.IsCycle := by
      have hne : c' ≠ .nil := by
        intro hnil
        rw [hnil, Walk.support_nil, List.map_cons, List.map_nil] at hsup
        have hlen := hc.three_le_length
        have h2 : c.support.length = c.length + 1 := Walk.length_support c
        rw [← hsup, List.length_singleton] at h2
        omega
      have htrail : c'.IsTrail := by
        rw [Walk.isTrail_def]
        exact List.Nodup.of_map _ (hedg.symm ▸ hc.edges_nodup)
      have hnod_sup : c'.support.tail.Nodup := by
        have hnod := hc.support_nodup
        rw [← hsup, list_map_tail] at hnod
        exact List.Nodup.of_map _ hnod
      exact ⟨⟨htrail, hne⟩, hnod_sup⟩
    exact hA c' hc'
  · intro h u c hc
    let cm := c.map (Embedding.induce (G := G) S).toHom
    have hc' : cm.IsCycle := hc.map Subtype.val_injective
    obtain ⟨x, hx, hxnot⟩ := h _ cm hc'
    have hsup : cm.support = c.support.map (Embedding.induce (G := G) S).toHom := Walk.support_map _ c
    rw [hsup, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact hxnot y.2

lemma noDisjointCycles_induce {V : Type*} {G : SimpleGraph V} (hnd : NoDisjointCycles G) (S : Set V) :
    NoDisjointCycles (G.induce S) := by
  intro u₁ u₂ c₁ c₂ hc₁ hc₂
  let cm₁ := c₁.map (Embedding.induce (G := G) S).toHom
  let cm₂ := c₂.map (Embedding.induce (G := G) S).toHom
  obtain ⟨x, hx₁, hx₂⟩ := hnd _ _ cm₁ cm₂ (hc₁.map Subtype.val_injective) (hc₂.map Subtype.val_injective)
  have hs1 : cm₁.support = c₁.support.map (Embedding.induce (G := G) S).toHom := Walk.support_map _ c₁
  have hs2 : cm₂.support = c₂.support.map (Embedding.induce (G := G) S).toHom := Walk.support_map _ c₂
  rw [hs1, List.mem_map] at hx₁
  rw [hs2, List.mem_map] at hx₂
  obtain ⟨y₁, hy₁, rfl⟩ := hx₁
  obtain ⟨y₂, hy₂, heq⟩ := hx₂
  have hy : y₁ = y₂ := Subtype.ext heq.symm
  exact ⟨y₁, hy₁, hy ▸ hy₂⟩

/-- Every vertex lying on a cycle has at least 2 distinct neighbors on that cycle. -/
lemma exists_two_adj_on_cycle {V : Type*} {G : SimpleGraph V} {u v : V}
    {c : G.Walk u u} (hc : c.IsCycle) (hv : v ∈ c.support) :
    ∃ a b : V, a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧ a ∈ c.support ∧ b ∈ c.support := by
  classical
  let c' := c.rotate v hv
  have hc' : c'.IsCycle := hc.rotate hv
  have hlen : 3 ≤ c'.length := hc'.three_le_length
  have hsup_eq : ∀ x, x ∈ c'.support → x ∈ c.support := fun x hx =>
    (Walk.mem_support_rotate_iff c v hv).mp hx
  cases hcw : c' with
  | nil => simp [hcw] at hlen
  | cons hva w₁ =>
    rename_i a
    cases hw1 : w₁ with
    | nil => simp [hcw, hw1] at hlen
    | cons had w₂ =>
      rename_i d
      let r := (Walk.cons hva (Walk.cons had w₂)).reverse
      have hr : r.IsCycle := by
        dsimp only [r]
        rw [← hw1, ← hcw]
        exact hc'.reverse
      cases hrw : r with
      | nil => exact absurd hrw hr.ne_nil
      | cons hvb w₃ =>
        rename_i b
        have hba_ne : a ≠ b := by
          intro hab
          subst hab
          have hnod_e : c'.edges.Nodup := hc'.edges_nodup
          have hfirst : c'.edges = s(v, a) :: (Walk.cons had w₂).edges := by
            rw [hcw, hw1, Walk.edges_cons]
          have hlast_mem : s(a, v) ∈ (Walk.cons had w₂).edges := by
            have h2 : r = (Walk.cons had w₂).reverse.append (Walk.cons hva.symm .nil) :=
              Walk.reverse_cons hva _
            have h3 : s(v, a) ∈ (Walk.cons had w₂).reverse.edges := by
              cases hwr : (Walk.cons had w₂).reverse with
              | nil => exact absurd rfl (G.ne_of_adj hva)
              | cons hstep wrest =>
                rename_i mid
                rw [h2, hwr, Walk.cons_append] at hrw
                have hmid : mid = a := by
                  have hg := congrArg (fun p => p.getVert 1) hrw
                  simpa using hg
                subst hmid
                simp
            rw [Walk.edges_reverse, List.mem_reverse] at h3
            simpa [Sym2.eq_swap] using h3
          rw [hfirst, List.nodup_cons] at hnod_e
          exact hnod_e.1 (by simpa [Sym2.eq_swap] using hlast_mem)
        have ha_mem : a ∈ c.support := hsup_eq a (by rw [hcw]; simp)
        have hb_mem : b ∈ c.support := by
          have hb_r : b ∈ r.support := by rw [hrw]; simp
          have hb_c' : b ∈ c'.support := by
            rw [hcw, hw1]
            rw [← List.mem_reverse, ← Walk.support_reverse]
            exact hb_r
          exact hsup_eq b hb_c'
        exact ⟨a, b, hba_ne, hva, hvb, ha_mem, hb_mem⟩

/-- A vertex of degree `≤ 1` inside `S` cannot lie on any cycle contained in `S`. -/
lemma not_mem_cycle_of_deg_le_one {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {u v : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hsub : ∀ x ∈ c.support, x ∈ S)
    (hdeg : (S.filter (G.Adj v)).card ≤ 1) : v ∉ c.support := by
  intro hv
  obtain ⟨a, b, hab, hva, hvb, ha, hb⟩ := exists_two_adj_on_cycle hc hv
  have h2 : ({a, b} : Finset V) ⊆ S.filter (G.Adj v) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hsub x ha, hva⟩
    · exact Finset.mem_filter.mpr ⟨hsub x hb, hvb⟩
  have hcard := Finset.card_le_card h2
  rw [Finset.card_pair hab] at hcard
  omega

/-- Every cycle has at least 3 vertices in its support finset. -/
lemma three_le_card_support_toFinset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) : 3 ≤ c.support.toFinset.card := by
  have hnod : c.support.tail.Nodup := hc.support_nodup
  have hlen : 3 ≤ c.support.tail.length := by
    have h1 := hc.three_le_length
    have h2 : c.support.length = c.length + 1 := Walk.length_support c
    cases hsup : c.support with
    | nil => simp [hsup] at h2
    | cons _ t => simp only [hsup, List.length_cons, List.tail_cons] at h2 ⊢; omega
  have hcard : c.support.tail.toFinset.card = c.support.tail.length := List.toFinset_card_of_nodup hnod
  have hsub : c.support.tail.toFinset ⊆ c.support.toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx ⊢
    exact List.mem_of_mem_tail hx
  have hle := Finset.card_le_card hsub
  omega

/-- Closing a simple path `p : G.Walk v u` with an edge `h : G.Adj u v` not in `p.edges` yields a cycle. -/
lemma isCycle_cons_of_isPath {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk v u} (hp : p.IsPath) (h : G.Adj u v) (hnot : s(u, v) ∉ p.edges) :
    (Walk.cons h p).IsCycle := by
  refine ⟨⟨?_, by simp⟩, ?_⟩
  · rw [Walk.isTrail_def, Walk.edges_cons, List.nodup_cons]
    exact ⟨hnot, hp.edges_nodup⟩
  · rw [Walk.support_cons, List.tail_cons]
    exact hp.support_nodup

/-- Prepending an edge `(x, u)` to a path `p : G.Walk u v` where `x` is adjacent to `v`
and `x ∉ p.support` and `u ≠ v` yields a cycle `x → u → ... → v → x` of length `p.length + 2`. -/
lemma cycle_of_path_and_vertex {V : Type*} {G : SimpleGraph V} {x u v : V}
    (p : G.Walk u v) (hp : p.IsPath) (hne : u ≠ v) (hx : x ∉ p.support)
    (hxu : G.Adj x u) (hvx : G.Adj v x) :
    let c : G.Walk v v := Walk.cons hvx (Walk.cons hxu p)
    c.IsCycle ∧ c.length = p.length + 2 ∧
      ∀ z ∈ c.support, z = x ∨ z ∈ p.support := by
  intro c
  have hpath1 : (Walk.cons hxu p).IsPath := hp.cons hx
  have hnot_e : s(v, x) ∉ (Walk.cons hxu p).edges := by
    rw [Walk.edges_cons, List.mem_cons]
    rintro (heq | hmem)
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact G.ne_of_adj hvx h1
      · exact hne h1.symm
    · exact hx (Walk.fst_mem_support_of_mem_edges p (by simpa [Sym2.eq_swap] using hmem))
  refine ⟨isCycle_cons_of_isPath hpath1 hvx hnot_e, by simp [c], fun z hz => ?_⟩
  simp only [c, Walk.support_cons, List.mem_cons] at hz
  rcases hz with rfl | rfl | hpz
  · exact Or.inr p.end_mem_support
  · exact Or.inl rfl
  · exact Or.inr hpz

/-- Helper: in a path `p = Walk.cons huv₁ p' : G.Walk u v`, if `w ∈ p.support` with `G.Adj w u`
and `w ≠ v₁`, then `Walk.cons hwu (p.takeUntil w hw)` is a cycle inside `p.support`. -/
lemma cycle_of_path_back_edge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v₁ v w : V} (huv₁ : G.Adj u v₁) (p' : G.Walk v₁ v)
    (hp : (Walk.cons huv₁ p').IsPath) (hw : w ∈ (Walk.cons huv₁ p').support)
    (hwu : G.Adj w u) (hwv₁ : w ≠ v₁) :
    let q := (Walk.cons huv₁ p').takeUntil w hw
    (Walk.cons hwu q).IsCycle ∧ ∀ z ∈ (Walk.cons hwu q).support, z ∈ (Walk.cons huv₁ p').support := by
  intro q
  have hq_path : q.IsPath := hp.takeUntil hw
  have hwu_ne : w ≠ u := G.ne_of_adj hwu
  have hnot_e : s(w, u) ∉ q.edges := by
    have hq_eq : q = Walk.cons huv₁ (p'.takeUntil w (by
      simp only [Walk.support_cons, List.mem_cons] at hw
      exact hw.resolve_left hwu_ne)) := by
      dsimp only [q]
      rw [Walk.takeUntil_cons]
      simp [hwu_ne.symm]
    rw [hq_eq, Walk.edges_cons, List.mem_cons]
    rintro (heq | hmem)
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hwu_ne h1
      · exact hwv₁ h1
    · have hu_mem : u ∈ (p'.takeUntil w _).support :=
        Walk.snd_mem_support_of_mem_edges _ hmem
      have hu_p' : u ∈ p'.support := Walk.support_takeUntil_subset_support _ _ hu_mem
      have hnod := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnod
      exact hnod.1 hu_p'
  refine ⟨isCycle_cons_of_isPath hq_path hwu hnot_e, fun z hz => ?_⟩
  simp only [Walk.support_cons, List.mem_cons] at hz
  rcases hz with rfl | hz'
  · exact hw
  · exact Walk.support_takeUntil_subset_support _ _ hz'

/-- Existence of a maximum-length path inside any nonempty finset `S`. -/
lemma exists_max_path_in {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} (hSne : S.Nonempty) :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ (∀ z ∈ p.support, z ∈ S) ∧
      ∀ (u' v' : V) (p' : G.Walk u' v'), p'.IsPath → (∀ z ∈ p'.support, z ∈ S) →
        p'.length ≤ p.length := by
  classical
  let L : Finset ℕ := (Finset.range (S.card + 1)).filter
    (fun k => ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ (∀ z ∈ p.support, z ∈ S) ∧ p.length = k)
  have h0 : 0 ∈ L := by
    obtain ⟨x, hx⟩ := hSne
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
      x, x, .nil, Walk.IsPath.nil, fun z hz => by simp at hz; rwa [hz], rfl⟩
  let m := L.max' ⟨0, h0⟩
  have hm_mem : m ∈ L := Finset.max'_mem L ⟨0, h0⟩
  obtain ⟨u, v, p, hp, hpsub, hplen⟩ := (Finset.mem_filter.mp hm_mem).2
  refine ⟨u, v, p, hp, hpsub, fun u' v' p' hp' hp'sub => ?_⟩
  have hlt : p'.length < S.card + 1 := by
    have hcard : p'.support.toFinset.card ≤ S.card :=
      Finset.card_le_card (fun z hz => hp'sub z (List.mem_toFinset.mp hz))
    rw [List.toFinset_card_of_nodup hp'.support_nodup, Walk.length_support] at hcard
    omega
  have hmem : p'.length ∈ L :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, u', v', p', hp', hp'sub, rfl⟩
  have hle := Finset.le_max' L p'.length hmem
  omega

/-- If every vertex in a nonempty finset `S` has at least `2` neighbors in `S`,
then `S` contains a cycle. -/
lemma exists_cycle_of_min_deg_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hSne : S.Nonempty) (hdeg : ∀ v ∈ S, 2 ≤ (S.filter (G.Adj v)).card) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ ∀ z ∈ c.support, z ∈ S := by
  obtain ⟨u, v, p, hp, hpsub, hmax⟩ := exists_max_path_in (G := G) hSne
  have huS : u ∈ S := hpsub u p.start_mem_support
  cases hp_eq : p with
  | nil =>
    have hpos : 0 < (S.filter (G.Adj u)).card := by linarith [hdeg u huS]
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at hw
    let p1 : G.Walk w u := Walk.cons hw.2.symm .nil
    have hle := hmax w u p1 (Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hw.2.symm]))
      (fun z hz => by simp [p1] at hz; rcases hz with rfl | rfl; exact hw.1; exact huS)
    simp [p1, hp_eq] at hle
  | cons huv₁ p' =>
    rename_i v₁
    have hgt1 : 1 < (S.filter (G.Adj u)).card := by linarith [hdeg u huS]
    obtain ⟨w, hw, hwv₁⟩ := Finset.exists_mem_ne hgt1 v₁
    rw [Finset.mem_filter] at hw
    by_cases hwin : w ∈ (Walk.cons huv₁ p').support
    · obtain ⟨hcyc, hcsub⟩ := cycle_of_path_back_edge huv₁ p' (hp_eq ▸ hp) hwin hw.2.symm hwv₁
      exact ⟨w, _, hcyc, fun z hz => hpsub z (by rw [hp_eq]; exact hcsub z hz)⟩
    · let p2 : G.Walk w v := Walk.cons hw.2.symm (Walk.cons huv₁ p')
      have hp2 : p2.IsPath := (hp_eq ▸ hp).cons hwin
      have hle := hmax w v p2 hp2 (fun z hz => by
        dsimp only [p2] at hz
        rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact hw.1
        · exact hpsub z (by rw [hp_eq]; exact hz'))
      simp [p2, hp_eq] at hle

/-- Every nonempty acyclic finset `S` contains a vertex of degree `≤ 1` inside `S`. -/
lemma exists_deg_le_one_of_acyclic {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hSne : S.Nonempty) (hacyc : ∀ u (c : G.Walk u u), c.IsCycle → ∃ z ∈ c.support, z ∉ S) :
    ∃ x ∈ S, (S.filter (G.Adj x)).card ≤ 1 := by
  by_contra hno
  push Not at hno
  obtain ⟨u, c, hc, hsub⟩ := exists_cycle_of_min_deg_two hSne (fun v hv => hno v hv)
  obtain ⟨z, hz, hznot⟩ := hacyc u c hc
  exact hznot (hsub z hz)

/-- Every connected acyclic finset `S` with at least `2` vertices has at least `2` distinct leaves. -/
lemma exists_two_leaves_of_acyclic_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hcard : 2 ≤ S.card)
    (hacyc : ∀ u (c : G.Walk u u), c.IsCycle → ∃ z ∈ c.support, z ∉ S)
    (hconn : ∀ x ∈ S, ∀ y ∈ S, ∃ p : G.Walk x y, p.IsPath ∧ ∀ z ∈ p.support, z ∈ S) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ (S.filter (G.Adj x)).card = 1 ∧ (S.filter (G.Adj y)).card = 1 := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u, v, p, hp, hpsub, hmax⟩ := exists_max_path_in (G := G) hSne
  have hlen1 : 1 ≤ p.length := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    obtain ⟨q, hq, hqsub⟩ := hconn a ha b hb
    have hqpos : 1 ≤ q.length := by
      cases hq_eq : q with
      | nil => exact absurd rfl hab
      | cons _ _ => simp
    exact le_trans hqpos (hmax a b q hq hqsub)
  have huv_ne : u ≠ v := by
    intro heq
    subst heq
    cases hp_eq : p with
    | nil => simp [hp_eq] at hlen1
    | cons _ _ =>
      have hnod := hp.support_nodup
      rw [hp_eq, Walk.support_cons, List.nodup_cons] at hnod
      exact hnod.1 (Walk.end_mem_support _)
  have end_leaf : ∀ {a b : V} (q : G.Walk a b), q.IsPath → 1 ≤ q.length →
      (∀ z ∈ q.support, z ∈ S) →
      (∀ u' v' (p' : G.Walk u' v'), p'.IsPath → (∀ z ∈ p'.support, z ∈ S) → p'.length ≤ q.length) →
      (S.filter (G.Adj a)).card = 1 := by
    intro a b q hq hqlen hqsub hqmax
    cases hq_eq : q with
    | nil => simp [hq_eq] at hqlen
    | cons hav₁ q' =>
      rename_i v₁
      have hv₁_mem : v₁ ∈ S.filter (G.Adj a) :=
        Finset.mem_filter.mpr ⟨hqsub v₁ (by rw [hq_eq]; simp), hav₁⟩
      have hsub_sing : S.filter (G.Adj a) ⊆ {v₁} := by
        intro w hw
        rw [Finset.mem_singleton]
        rw [Finset.mem_filter] at hw
        by_contra hwv₁
        by_cases hwin : w ∈ (Walk.cons hav₁ q').support
        · obtain ⟨hcyc, hcsub⟩ := cycle_of_path_back_edge hav₁ q' (hq_eq ▸ hq) hwin hw.2.symm hwv₁
          obtain ⟨z, hz, hznot⟩ := hacyc w _ hcyc
          exact hznot (hqsub z (by rw [hq_eq]; exact hcsub z hz))
        · let q2 : G.Walk w b := Walk.cons hw.2.symm (Walk.cons hav₁ q')
          have hle := hqmax w b q2 ((hq_eq ▸ hq).cons hwin) (fun z hz => by
            dsimp only [q2] at hz
            rw [Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz'
            · exact hw.1
            · exact hqsub z (by rw [hq_eq]; exact hz'))
          simp [q2, hq_eq] at hle
      have heq : S.filter (G.Adj a) = {v₁} :=
        Finset.Subset.antisymm hsub_sing (Finset.singleton_subset_iff.mpr hv₁_mem)
      rw [heq, Finset.card_singleton]
  have hdeg_u := end_leaf p hp hlen1 hpsub hmax
  have hdeg_v := end_leaf p.reverse hp.reverse (by simpa using hlen1)
    (fun z hz => hpsub z (by simpa [Walk.support_reverse] using hz))
    (fun u' v' p' hp' hp'sub => by simpa using hmax u' v' p' hp' hp'sub)
  exact ⟨u, hpsub u p.start_mem_support, v, hpsub v p.end_mem_support, huv_ne, hdeg_u, hdeg_v⟩

/-- Components of `G.induce (S : Set V)` as finsets of `V`. -/
noncomputable def compFinset {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (S : Finset V) (K : (G.induce (S : Set V)).ConnectedComponent) : Finset V :=
  by classical exact S.filter (fun v => ∃ hv : v ∈ S, (G.induce (S : Set V)).connectedComponentMk ⟨v, hv⟩ = K)

lemma mem_compFinset_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {K : (G.induce (S : Set V)).ConnectedComponent} {v : V} :
    v ∈ compFinset S K ↔ ∃ hv : v ∈ S, (G.induce (S : Set V)).connectedComponentMk ⟨v, hv⟩ = K := by
  classical
  unfold compFinset
  simp only [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

lemma compFinset_subset {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {K : (G.induce (S : Set V)).ConnectedComponent} :
    compFinset S K ⊆ S := fun _ hv => (mem_compFinset_iff.mp hv).1

lemma compFinset_nonempty {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} (K : (G.induce (S : Set V)).ConnectedComponent) :
    (compFinset S K).Nonempty := by
  obtain ⟨⟨v, hv⟩, hK⟩ := K.exists_rep
  exact ⟨v, mem_compFinset_iff.mpr ⟨hv, hK⟩⟩

lemma compFinset_disjoint {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {K₁ K₂ : (G.induce (S : Set V)).ConnectedComponent} (hne : K₁ ≠ K₂) :
    Disjoint (compFinset S K₁) (compFinset S K₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  obtain ⟨h1, e1⟩ := mem_compFinset_iff.mp hv₁
  obtain ⟨h2, e2⟩ := mem_compFinset_iff.mp hv₂
  exact hne (e1.symm.trans e2)

lemma compFinset_connected {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {K : (G.induce (S : Set V)).ConnectedComponent} :
    ∀ x ∈ compFinset S K, ∀ y ∈ compFinset S K,
      ∃ p : G.Walk x y, p.IsPath ∧ ∀ z ∈ p.support, z ∈ compFinset S K := by
  intro x hx y hy
  obtain ⟨hxS, hxK⟩ := mem_compFinset_iff.mp hx
  obtain ⟨hyS, hyK⟩ := mem_compFinset_iff.mp hy
  have hreach : (G.induce (S : Set V)).Reachable ⟨x, hxS⟩ ⟨y, hyS⟩ :=
    ConnectedComponent.exact (hxK.trans hyK.symm)
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  refine ⟨walkOfInduce p, walkOfInduce_isPath hp, fun z hz => ?_⟩
  rw [walkOfInduce_support, List.mem_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hreach_w : (G.induce (S : Set V)).Reachable ⟨x, hxS⟩ w := ⟨p.takeUntil w hw⟩
  exact mem_compFinset_iff.mpr ⟨w.2, (ConnectedComponent.sound hreach_w).symm.trans hxK⟩

lemma compFinset_closed_adj {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {K : (G.induce (S : Set V)).ConnectedComponent}
    {x y : V} (hx : x ∈ compFinset S K) (hyS : y ∈ S) (hxy : G.Adj x y) :
    y ∈ compFinset S K := by
  obtain ⟨hxS, hxK⟩ := mem_compFinset_iff.mp hx
  have hreach : (G.induce (S : Set V)).Reachable ⟨x, hxS⟩ ⟨y, hyS⟩ :=
    Adj.reachable hxy
  exact mem_compFinset_iff.mpr ⟨hyS, (ConnectedComponent.sound hreach).symm.trans hxK⟩

/-- A cycle contained in `S` lies entirely in a single connected component of `S`. -/
lemma cycle_subset_compFinset {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {u : V} {c : G.Walk u u} (hsub : ∀ z ∈ c.support, z ∈ S) :
    ∃ K : (G.induce (S : Set V)).ConnectedComponent, ∀ z ∈ c.support, z ∈ compFinset S K := by
  have huS : u ∈ S := hsub u c.start_mem_support
  let K := (G.induce (S : Set V)).connectedComponentMk ⟨u, huS⟩
  refine ⟨K, fun z hz => ?_⟩
  have hwalk := walkInduce (S : Set V) (c.takeUntil z hz)
    (fun w hw => hsub w (Walk.support_takeUntil_subset_support c hz hw))
  have hreach : (G.induce (S : Set V)).Reachable ⟨u, huS⟩ ⟨z, hsub z hz⟩ := ⟨hwalk⟩
  exact mem_compFinset_iff.mpr ⟨hsub z hz, (ConnectedComponent.sound hreach).symm⟩

-- ### Section 3: 3-Connectivity (`connected_compl_of_card_le_two`)

/-- Under `δ(G) ≥ 3`, `NoDisjointCycles G`, and `fvs(G) ≥ 3`, removing at most `2` vertices
leaves a connected subgraph. -/
lemma connected_compl_of_card_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hnd : NoDisjointCycles G)
    (hdeg3 : ∀ v : V, 3 ≤ (Finset.univ.filter (G.Adj v)).card)
    (hfvs3 : ∀ X : Finset V, X.card ≤ 2 →
      ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ ∀ z ∈ c.support, z ∉ X)
    {X : Finset V} (hX : X.card ≤ 2) :
    let S := Finset.univ \ X
    ∀ K₁ K₂ : (G.induce (S : Set V)).ConnectedComponent, K₁ = K₂ := by
  intro S K₁ K₂
  by_contra hne
  obtain ⟨u₀, c₀, hc₀, hc₀_out⟩ := hfvs3 X hX
  have hc₀_S : ∀ z ∈ c₀.support, z ∈ S := fun z hz =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hc₀_out z hz⟩
  obtain ⟨Kc, hKc⟩ := cycle_subset_compFinset hc₀_S
  have hex_other : ∃ B : (G.induce (S : Set V)).ConnectedComponent, B ≠ Kc := by
    by_cases h1 : K₁ = Kc
    · exact ⟨K₂, h1 ▸ Ne.symm hne⟩
    · exact ⟨K₁, h1⟩
  obtain ⟨B, hBne⟩ := hex_other
  let BV := compFinset S B
  have hBdisj : Disjoint BV (compFinset S Kc) := compFinset_disjoint hBne
  have hBacyc : ∀ u (c : G.Walk u u), c.IsCycle → ∃ z ∈ c.support, z ∉ BV := by
    intro u c hc
    by_contra hall
    push Not at hall
    obtain ⟨z, hz1, hz2⟩ := hnd u u₀ c c₀ hc hc₀
    exact Finset.disjoint_left.mp hBdisj (hall z hz1) (hKc z hz2)
  have hBne_set : BV.Nonempty := compFinset_nonempty B
  have hBcard : 2 ≤ BV.card := by
    by_contra hlt
    have h1 : BV.card = 1 := by
      have hpos := Finset.card_pos.mpr hBne_set
      omega
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp h1
    have hwB : w ∈ BV := by rw [hw_eq]; exact Finset.mem_singleton_self w
    have hsub : Finset.univ.filter (G.Adj w) ⊆ X := by
      intro z hz
      rw [Finset.mem_filter] at hz
      by_contra hzX
      have hzS : z ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzX⟩
      have hzB : z ∈ BV := compFinset_closed_adj hwB hzS hz.2
      rw [hw_eq, Finset.mem_singleton] at hzB
      exact G.ne_of_adj hz.2 hzB.symm
    have hle := Finset.card_le_card hsub
    have h3 := hdeg3 w
    omega
  obtain ⟨w₁, hw₁, w₂, hw₂, hw12, hdeg1, hdeg2⟩ :=
    exists_two_leaves_of_acyclic_connected hBcard hBacyc compFinset_connected
  have hX_sub : ∀ w ∈ BV, (BV.filter (G.Adj w)).card = 1 →
      2 ≤ (X.filter (G.Adj w)).card := by
    intro w hwB hdw
    have hpart : Finset.univ.filter (G.Adj w) ⊆ BV.filter (G.Adj w) ∪ X.filter (G.Adj w) := by
      intro z hz
      rw [Finset.mem_filter] at hz
      by_cases hzX : z ∈ X
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzX, hz.2⟩)
      · have hzS : z ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzX⟩
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨compFinset_closed_adj hwB hzS hz.2, hz.2⟩)
    have hle := (Finset.card_le_card hpart).trans (Finset.card_union_le _ _)
    have h3 := hdeg3 w
    omega
  have hx1 := hX_sub w₁ hw₁ hdeg1
  have hx2 := hX_sub w₂ hw₂ hdeg2
  have hX2 : X.card = 2 := by
    have hle : (X.filter (G.Adj w₁)).card ≤ X.card := Finset.card_filter_le _ _
    omega
  obtain ⟨a, b, hab, hXeq⟩ := Finset.card_eq_two.mp hX2
  have hall1 : X.filter (G.Adj w₁) = X :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  have hall2 : X.filter (G.Adj w₂) = X :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  have ha1 : G.Adj w₁ a := (Finset.mem_filter.mp (hall1 ▸ (hXeq ▸ Finset.mem_insert_self a {b}))).2
  have hb1 : G.Adj w₁ b := (Finset.mem_filter.mp (hall1 ▸ (hXeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))).2
  have ha2 : G.Adj w₂ a := (Finset.mem_filter.mp (hall2 ▸ (hXeq ▸ Finset.mem_insert_self a {b}))).2
  have hb2 : G.Adj w₂ b := (Finset.mem_filter.mp (hall2 ▸ (hXeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))).2
  -- Build 4-cycle `a - w₁ - b - w₂ - a` disjoint from `c₀`
  have hw₁X : w₁ ∉ X := (Finset.mem_sdiff.mp (compFinset_subset hw₁)).2
  have hw₂X : w₂ ∉ X := (Finset.mem_sdiff.mp (compFinset_subset hw₂)).2
  have ha_ne_w₁ : a ≠ w₁ := fun h => hw₁X (h ▸ (hXeq ▸ Finset.mem_insert_self a {b}))
  have hb_ne_w₁ : b ≠ w₁ := fun h => hw₁X (h ▸ (hXeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
  have ha_ne_w₂ : a ≠ w₂ := fun h => hw₂X (h ▸ (hXeq ▸ Finset.mem_insert_self a {b}))
  have hb_ne_w₂ : b ≠ w₂ := fun h => hw₂X (h ▸ (hXeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
  let p3 : G.Walk w₁ w₂ := Walk.cons hb1 (Walk.cons hb2.symm .nil)
  have hp3 : p3.IsPath := by
    refine Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hb_ne_w₂])) ?_
    simp [hb_ne_w₁.symm, hw12]
  have ha_not : a ∉ p3.support := by
    simp [p3, ha_ne_w₁, hab, ha_ne_w₂]
  obtain ⟨hc4, _, hc4sub⟩ := cycle_of_path_and_vertex p3 hp3 hw12 ha_not ha1.symm ha2
  obtain ⟨z, hz1, hz2⟩ := hnd w₂ u₀ _ c₀ hc4 hc₀
  have hzc0_S : z ∈ compFinset S Kc := hKc z hz2
  have hz_out : z ∉ X := hc₀_out z hz2
  rcases hc4sub z hz1 with rfl | hzp3
  · exact hz_out (hXeq ▸ Finset.mem_insert_self z {b})
  · simp only [p3, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzp3
    rcases hzp3 with rfl | rfl | rfl
    · exact Finset.disjoint_left.mp hBdisj hw₁ hzc0_S
    · exact hz_out (hXeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
    · exact Finset.disjoint_left.mp hBdisj hw₂ hzc0_S

/-- Every connected component of `G - {a, b, c}` has a neighbor of `c` (and hence of all three). -/
lemma comp_has_adj_of_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hnd : NoDisjointCycles G)
    (hdeg3 : ∀ v : V, 3 ≤ (Finset.univ.filter (G.Adj v)).card)
    (hfvs3 : ∀ X : Finset V, X.card ≤ 2 →
      ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ ∀ z ∈ c.support, z ∉ X)
    {a b c : V} (hac : a ≠ c) (hbc : b ≠ c)
    (K : (G.induce ((Finset.univ \ ({a, b, c} : Finset V) : Finset V) : Set V)).ConnectedComponent) :
    ∃ x ∈ compFinset (Finset.univ \ ({a, b, c} : Finset V)) K, G.Adj x c := by
  by_contra hno
  push Not at hno
  let S3 : Finset V := Finset.univ \ {a, b, c}
  let S2 : Finset V := Finset.univ \ {a, b}
  obtain ⟨x₀, hx₀⟩ := compFinset_nonempty K
  have hx₀_S3 : x₀ ∈ S3 := compFinset_subset hx₀
  have hx₀_S2 : x₀ ∈ S2 := by
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx₀_S3
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨Finset.mem_univ _, fun h => hx₀_S3.2 (by tauto)⟩
  have hc_S2 : c ∈ S2 := by
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨Finset.mem_univ _, by push Not; exact ⟨hac.symm, hbc.symm⟩⟩
  have hconn2 := connected_compl_of_card_le_two hnd hdeg3 hfvs3 (X := {a, b}) Finset.card_le_two
  let Kx := (G.induce (S2 : Set V)).connectedComponentMk ⟨x₀, hx₀_S2⟩
  let Kc := (G.induce (S2 : Set V)).connectedComponentMk ⟨c, hc_S2⟩
  have heq : Kx = Kc := hconn2 Kx Kc
  have hreach : (G.induce (S2 : Set V)).Reachable ⟨x₀, hx₀_S2⟩ ⟨c, hc_S2⟩ :=
    ConnectedComponent.exact heq
  obtain ⟨p⟩ := hreach
  have hexit : ∀ {u v : (S2 : Set V)} (q : (G.induce (S2 : Set V)).Walk u v),
      u.1 ∈ compFinset S3 K → v.1 ∉ compFinset S3 K →
      ∃ x ∈ compFinset S3 K, G.Adj x c := by
    intro u v q
    induction q with
    | nil => intro hu hv; exact absurd hu hv
    | cons huw q' ih =>
      rename_i u w v'
      intro hu hv
      by_cases hw : w.1 ∈ compFinset S3 K
      · exact ih hw hv
      · by_cases hwc : w.1 = c
        · exact ⟨u.1, hu, hwc ▸ huw⟩
        · have hwS3 : w.1 ∈ S3 := by
            have hwS2 := w.2
            change w.1 ∈ S2 at hwS2
            rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hwS2
            rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨Finset.mem_univ _, by rintro (h1 | h2 | h3) <;> tauto⟩
          exact absurd (compFinset_closed_adj hu hwS3 huw) hw
  have hc_not : c ∉ compFinset S3 K := by
    intro hcK
    have := compFinset_subset hcK
    simp [S3] at this
  obtain ⟨x, hx, hxc⟩ := hexit p hx₀ hc_not
  exact hno x hx hxc

-- ### Section 4: Degree-2 Suppression (`suppress_step`)

private lemma suppress_step {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : DisjointDrawing G) (hnd : NoDisjointCycles G)
    {v a b : V} (hab : a ≠ b) (hnadj : ¬ G.Adj a b)
    (hNv : Finset.univ.filter (G.Adj v) = {a, b})
    (ih : ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V →
      Nonempty (DisjointDrawing H) → NoDisjointCycles H →
      ∃ X : Finset W, X.card ≤ 2 ∧ (H.induce ((X : Set W)ᶜ)).IsAcyclic) :
    ∃ X : Finset V, X.card ≤ 2 ∧ (G.induce ((X : Set V)ᶜ)).IsAcyclic := by
  classical
  have hva : G.Adj v a := (Finset.mem_filter.mp (hNv ▸ Finset.mem_insert_self a {b})).2
  have hvb : G.Adj v b :=
    (Finset.mem_filter.mp (hNv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2
  have hav_ne : a ≠ v := (G.ne_of_adj hva).symm
  have hbv_ne : b ≠ v := (G.ne_of_adj hvb).symm
  let W := {x : V // x ≠ v}
  let G' : SimpleGraph W :=
    { Adj := fun x y => G.Adj x.1 y.1 ∨ (x.1 = a ∧ y.1 = b) ∨ (x.1 = b ∧ y.1 = a)
      symm := ⟨fun x y h => by
        rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      loopless := ⟨fun x h => by
        rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact G.loopless.irrefl x.1 h
        · exact hab (h1.symm.trans h2)
        · exact hab (h2.symm.trans h1)⟩ }
  have hcardW : Fintype.card W < Fintype.card V := by
    have h1 : Fintype.card W = Fintype.card V - 1 := by
      dsimp only [W]
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  -- 1. Build `DisjointDrawing G'` via `DisjointDrawing.ofSubdivision`
  let emb : W ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let walkOf : ∀ x y : W, G'.Adj x y → G.Walk x.1 y.1 := fun x y h =>
    if hG : G.Adj x.1 y.1 then Walk.cons hG .nil
    else if hab' : x.1 = a ∧ y.1 = b then
      hab'.1 ▸ hab'.2 ▸ Walk.cons hva.symm (Walk.cons hvb .nil)
    else
      have hba' : x.1 = b ∧ y.1 = a := by
        rcases h with h | h | h
        · exact absurd h hG
        · exact absurd h hab'
        · exact h
      hba'.1 ▸ hba'.2 ▸ Walk.cons hvb.symm (Walk.cons hva .nil)
  have hwalkOf_sup : ∀ x y (h : G'.Adj x y) z, z ∈ (walkOf x y h).support →
      z = x.1 ∨ z = y.1 ∨ (z = v ∧ ((x.1 = a ∧ y.1 = b) ∨ (x.1 = b ∧ y.1 = a))) := by
    intro x y h z hz
    dsimp only [walkOf] at hz
    split_ifs at hz with hG hab'
    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rcases hab' with ⟨hx, hy⟩
      cases x with | mk xv hxv =>
      cases y with | mk yv hyv =>
      dsimp only at hx hy hz
      subst hx; subst hy
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
      · exact Or.inr (Or.inl rfl)
    · have hba' : x.1 = b ∧ y.1 = a := by
        rcases h with h | h | h
        · exact absurd h hG
        · exact absurd h hab'
        · exact h
      rcases hba' with ⟨hx, hy⟩
      cases x with | mk xv hxv =>
      cases y with | mk yv hyv =>
      dsimp only at hx hy hz
      subst hx; subst hy
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
      · exact Or.inr (Or.inl rfl)
  have hD' : DisjointDrawing G' := by
    refine D.ofSubdivision emb walkOf ?_
    intro x₁ y₁ x₂ y₂ h₁ h₂ h1 h2 h3 h4 z hz1 hz2
    have s1 := hwalkOf_sup x₁ y₁ h₁ z hz1
    have s2 := hwalkOf_sup x₂ y₂ h₂ z hz2
    have h1' : x₁.1 ≠ x₂.1 := fun h => h1 (Subtype.ext h)
    have h2' : x₁.1 ≠ y₂.1 := fun h => h2 (Subtype.ext h)
    have h3' : y₁.1 ≠ x₂.1 := fun h => h3 (Subtype.ext h)
    have h4' : y₁.1 ≠ y₂.1 := fun h => h4 (Subtype.ext h)
    rcases s1 with rfl | rfl | ⟨rfl, hs1⟩ <;> rcases s2 with h | h | ⟨h, hs2⟩
    · exact h1' h
    · exact h2' h
    · exact x₁.2 h
    · exact h3' h
    · exact h4' h
    · exact y₁.2 h
    · exact x₂.2 h.symm
    · exact y₂.2 h.symm
    · rcases hs1 with ⟨ha1, hb1⟩ | ⟨hb1, ha1⟩ <;> rcases hs2 with ⟨ha2, hb2⟩ | ⟨hb2, ha2⟩
      · exact h1' (ha1.trans ha2.symm)
      · exact h2' (ha1.trans ha2.symm)
      · exact h3' (ha1.trans ha2.symm)
      · exact h4' (ha1.trans ha2.symm)
  -- 2. Lift any cycle in `G'` to a cycle in `G` whose support is ⊆ `c'.support.map val ∪ {v}`
  --    (and avoids `v` if `a ∉ c'.support`)
  let aW : W := ⟨a, hav_ne⟩
  let bW : W := ⟨b, hbv_ne⟩
  have liftWalk : ∀ {x y : W} (p : G'.Walk x y),
      s(aW, bW) ∉ p.edges →
      ∃ q : G.Walk x.1 y.1, q.support = p.support.map Subtype.val ∧
        q.edges = p.edges.map (Sym2.map Subtype.val) ∧ q.length = p.length := by
    intro x y p
    induction p with
    | nil => intro _; exact ⟨.nil, rfl, rfl, rfl⟩
    | cons huw p' ih =>
      rename_i u w y'
      intro hnot
      rw [Walk.edges_cons, List.mem_cons] at hnot
      push Not at hnot
      have hadjG : G.Adj u.1 w.1 := by
        rcases huw with hG | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hG
        · exfalso; apply hnot.1; rw [Sym2.eq_iff]; left; exact ⟨Subtype.ext h1.symm, Subtype.ext h2.symm⟩
        · exfalso; apply hnot.1; rw [Sym2.eq_iff]; right; exact ⟨Subtype.ext h2.symm, Subtype.ext h1.symm⟩
      obtain ⟨q', hqsup, hqedg, hqlen⟩ := ih hnot.2
      exact ⟨Walk.cons hadjG q', by simp [hqsup], by simp [hqedg, Sym2.map_mk], by simp [hqlen]⟩
  have liftCycle : ∀ (x : W) (c' : G'.Walk x x), c'.IsCycle →
      ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧
        (∀ z ∈ c.support, (∃ y ∈ c'.support, y.1 = z) ∨ (z = v ∧ aW ∈ c'.support)) := by
    intro x c' hc'
    by_cases he : s(aW, bW) ∈ c'.edges
    · have ha_mem : aW ∈ c'.support := Walk.fst_mem_support_of_mem_edges c' he
      let c1 := c'.rotate aW ha_mem
      have hc1 : c1.IsCycle := hc'.rotate ha_mem
      have he1 : s(aW, bW) ∈ c1.edges := by
        have hspec := Walk.take_spec c' ha_mem
        have he_split : s(aW, bW) ∈ (c'.takeUntil aW ha_mem).edges ∨
            s(aW, bW) ∈ (c'.dropUntil aW ha_mem).edges := by
          rw [← hspec, Walk.edges_append, List.mem_append] at he
          exact he
        change s(aW, bW) ∈ ((c'.dropUntil aW ha_mem).append (c'.takeUntil aW ha_mem)).edges
        rw [Walk.edges_append, List.mem_append]
        exact he_split.symm
      have hex_orient : ∃ p : G'.Walk bW aW, p.IsPath ∧ s(aW, bW) ∉ p.edges ∧
          ∀ y ∈ p.support, y ∈ c'.support := by
        have check_dir : ∀ (r : G'.Walk aW aW), r.IsCycle →
            (∀ y ∈ r.support, y ∈ c'.support) → s(aW, bW) ∈ r.edges →
            (r.getVert 1 = bW) →
            ∃ p : G'.Walk bW aW, p.IsPath ∧ s(aW, bW) ∉ p.edges ∧
              ∀ y ∈ p.support, y ∈ c'.support := by
          intro r hr hrsub _ hget
          cases hr_eq : r with
          | nil => exact absurd hr_eq hr.ne_nil
          | cons hay p =>
            rename_i y
            have hy : y = bW := by simpa [hr_eq] using hget
            subst hy
            have hnod_e := hr.edges_nodup
            rw [hr_eq, Walk.edges_cons, List.nodup_cons] at hnod_e
            have hp_path : p.IsPath := by
              rw [Walk.isPath_def]
              have hnod_s := hr.support_nodup
              rw [hr_eq, Walk.support_cons, List.tail_cons] at hnod_s
              exact hnod_s
            exact ⟨p, hp_path, hnod_e.1, fun z hz => hrsub z (by rw [hr_eq]; exact List.mem_cons_of_mem _ hz)⟩
        by_cases hdir : c1.getVert 1 = bW
        · exact check_dir c1 hc1 (fun y hy => (Walk.mem_support_rotate_iff c' aW ha_mem).mp hy) he1 hdir
        · have hrev_get : c1.reverse.getVert 1 = bW := by
            cases hc1_eq : c1 with
            | nil => exact absurd hc1_eq hc1.ne_nil
            | cons hay p =>
              rename_i y
              have hyb : y ≠ bW := by simpa [hc1_eq] using hdir
              have hp_nod : p.support.Nodup := by
                have hnod_s := hc1.support_nodup
                rwa [hc1_eq, Walk.support_cons, List.tail_cons] at hnod_s
              have he_p : s(aW, bW) ∈ p.edges := by
                rw [hc1_eq, Walk.edges_cons, List.mem_cons] at he1
                refine he1.resolve_left ?_
                rw [Sym2.eq_iff]
                rintro (⟨_, h2⟩ | ⟨h1, _⟩)
                · exact hyb h2.symm
                · exact G'.ne_of_adj hay h1
              have he_pr : s(aW, bW) ∈ p.reverse.edges := by
                rw [Walk.edges_reverse, List.mem_reverse]; exact he_p
              have hpr_nod : p.reverse.support.Nodup := by
                rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hp_nod
              cases hpr_eq : p.reverse with
              | nil => simp [hpr_eq] at he_pr
              | cons haz q =>
                rename_i z
                have hza_not : aW ∉ q.support := by
                  rw [hpr_eq, Walk.support_cons, List.nodup_cons] at hpr_nod
                  exact hpr_nod.1
                have hz_eq : z = bW := by
                  rw [hpr_eq, Walk.edges_cons, List.mem_cons] at he_pr
                  rcases he_pr with heq | hmem
                  · rw [Sym2.eq_iff] at heq
                    rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
                    · exact h2.symm
                    · exact absurd h1 (G'.ne_of_adj haz)
                  · exact absurd (Walk.fst_mem_support_of_mem_edges q hmem) hza_not
                have hrev_eq : (Walk.cons hay p).reverse = Walk.cons haz (q.append (Walk.cons hay.symm .nil)) := by
                  rw [Walk.reverse_cons, hpr_eq, Walk.cons_append]
                rw [hrev_eq]
                simpa using hz_eq
          exact check_dir c1.reverse hc1.reverse
            (fun y hy => (Walk.mem_support_rotate_iff c' aW ha_mem).mp
              (by rw [Walk.support_reverse, List.mem_reverse] at hy; exact hy))
            (by rw [Walk.edges_reverse, List.mem_reverse]; exact he1) hrev_get
      obtain ⟨p, hp, hnot_e, hpsub⟩ := hex_orient
      obtain ⟨q, hqsup, _, _⟩ := liftWalk p hnot_e
      have hq_path : q.IsPath := by
        rw [Walk.isPath_def, hqsup]
        exact hp.support_nodup.map Subtype.val_injective
      have hv_not : v ∉ q.support := by
        rw [hqsup, List.mem_map]
        rintro ⟨y, _, hy⟩
        exact y.2 hy
      obtain ⟨hcG, _, hcGsub⟩ := cycle_of_path_and_vertex q hq_path hab.symm hv_not hvb hva.symm
      refine ⟨a, _, hcG, fun z hz => ?_⟩
      rcases hcGsub z hz with rfl | hzq
      · exact Or.inr ⟨rfl, ha_mem⟩
      · rw [hqsup, List.mem_map] at hzq
        obtain ⟨y, hy, rfl⟩ := hzq
        exact Or.inl ⟨y, hpsub y hy, rfl⟩
    · obtain ⟨q, hqsup, hqedg, hqlen⟩ := liftWalk c' he
      have hq_cyc : q.IsCycle := by
        have hne : q ≠ .nil := by
          intro h0; have := congrArg Walk.length h0; rw [hqlen, Walk.length_nil] at this
          have := hc'.three_le_length; omega
        have hnod_s : q.support.tail.Nodup := by
          rw [hqsup, list_map_tail]
          exact hc'.support_nodup.map Subtype.val_injective
        have htrail : q.IsTrail := by
          rw [Walk.isTrail_def, hqedg]
          exact hc'.edges_nodup.map (Sym2.map.injective Subtype.val_injective)
        exact ⟨⟨htrail, hne⟩, hnod_s⟩
      refine ⟨x.1, q, hq_cyc, fun z hz => ?_⟩
      rw [hqsup, List.mem_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      exact Or.inl ⟨y, hy, rfl⟩
  -- 3. `NoDisjointCycles G'`
  have hnd' : NoDisjointCycles G' := by
    intro x₁ x₂ c₁ c₂ hc₁ hc₂
    obtain ⟨u₁, g₁, hg₁, hsub₁⟩ := liftCycle x₁ c₁ hc₁
    obtain ⟨u₂, g₂, hg₂, hsub₂⟩ := liftCycle x₂ c₂ hc₂
    obtain ⟨z, hz1, hz2⟩ := hnd u₁ u₂ g₁ g₂ hg₁ hg₂
    rcases hsub₁ z hz1 with ⟨y₁, hy₁, rfl⟩ | ⟨rfl, ha1⟩
    · rcases hsub₂ y₁.1 hz2 with ⟨y₂, hy₂, heq⟩ | ⟨hv, _⟩
      · exact ⟨y₁, hy₁, Subtype.ext heq ▸ hy₂⟩
      · exact absurd hv y₁.2
    · rcases hsub₂ z hz2 with ⟨y₂, _, hv⟩ | ⟨_, ha2⟩
      · exact absurd hv y₂.2
      · exact ⟨aW, ha1, ha2⟩
  -- 4. Apply IH to `G'` and lift `X'` back to `G`
  obtain ⟨X', hX'card, hX'acyc⟩ := ih W G' hcardW ⟨hD'⟩ hnd'
  let X : Finset V := X'.image Subtype.val
  refine ⟨X, (Finset.card_image_le).trans hX'card, ?_⟩
  rw [isAcyclic_induce_iff]
  intro u c hc
  by_contra hall
  push Not at hall
  have hc_avoid : ∀ z ∈ c.support, z ∉ X := fun z hz => by
    have := hall z hz
    simpa using this
  by_cases hv : v ∈ c.support
  · let c1 := c.rotate v hv
    have hc1 : c1.IsCycle := hc.rotate hv
    have hc1_sub : ∀ z ∈ c1.support, z ∈ c.support := fun z hz =>
      (Walk.mem_support_rotate_iff c v hv).mp hz
    cases hc1_eq : c1 with
    | nil => exact absurd hc1_eq hc1.ne_nil
    | cons hvy₁ rest =>
      rename_i y₁
      have hy₁_in : y₁ ∈ ({a, b} : Finset V) := by rw [← hNv]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy₁⟩
      have hrest_nod : rest.support.Nodup := by
        have hnod := hc1.support_nodup
        rwa [hc1_eq, Walk.support_cons, List.tail_cons] at hnod
      cases hrr : rest.reverse with
      | nil =>
        have hlen := hc1.three_le_length
        have hrl : rest.length = 0 := by
          have := congrArg Walk.length hrr
          rwa [Walk.length_reverse, Walk.length_nil] at this
        rw [hc1_eq, Walk.length_cons] at hlen; omega
      | cons hvy₂ mid =>
        rename_i y₂
        have hy₂_in : y₂ ∈ ({a, b} : Finset V) := by rw [← hNv]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy₂⟩
        have hmid_nod : mid.support.Nodup := by
          have h1 : rest.reverse.support.Nodup := by rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hrest_nod
          rw [hrr, Walk.support_cons, List.nodup_cons] at h1
          exact h1.2
        have hv_not_mid : v ∉ mid.support := by
          have h1 : rest.reverse.support.Nodup := by rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hrest_nod
          rw [hrr, Walk.support_cons, List.nodup_cons] at h1
          exact h1.1
        have hy12_ne : y₁ ≠ y₂ := by
          intro heq
          subst heq
          have hlen := hc1.three_le_length
          have hmid_len : mid.length = rest.length - 1 := by
            have := congrArg Walk.length hrr
            simp at this; omega
          have hmid_pos : 1 ≤ mid.length := by simp [hc1_eq] at hlen; omega
          cases hmeq : mid with
          | nil => simp [hmeq] at hmid_pos
          | cons _ _ =>
            rw [hmeq, Walk.support_cons, List.nodup_cons] at hmid_nod
            exact hmid_nod.1 (Walk.end_mem_support _)
        -- Now `{y₁, y₂} = {a, b}`, so `G'.Adj ⟨y₁, _⟩ ⟨y₂, _⟩` via the new edge!
        have hmid_sub : ∀ z ∈ mid.support, z ≠ v := fun z hz hzv => hv_not_mid (hzv ▸ hz)
        have hmid_G' : ∀ {x y : V} (w : G.Walk x y) (hw : ∀ z ∈ w.support, z ≠ v),
            ∃ w' : G'.Walk ⟨x, hw x w.start_mem_support⟩ ⟨y, hw y w.end_mem_support⟩,
              w'.support.map Subtype.val = w.support ∧
              ∀ p q : W, s(p, q) ∈ w'.edges → G.Adj p.1 q.1 := by
          intro x y w
          induction w with
          | nil => intro hw; exact ⟨.nil, rfl, fun _ _ h => by simp at h⟩
          | cons h w' ih =>
            intro hw
            obtain ⟨q', hq', hq_edg⟩ := ih (fun z hz => hw z (List.mem_cons_of_mem _ hz))
            refine ⟨Walk.cons (Or.inl h) q', by simp [hq'], fun p q hmem => ?_⟩
            rw [Walk.edges_cons, List.mem_cons] at hmem
            rcases hmem with heq | hmem'
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact h
              · exact h.symm
            · exact hq_edg p q hmem'
        obtain ⟨mid', hmid'_sup, hmid'_edg⟩ := hmid_G' mid hmid_sub
        have hmid'_path : mid'.IsPath := by
          rw [Walk.isPath_def]
          exact List.Nodup.of_map Subtype.val (hmid'_sup.symm ▸ hmid_nod)
        have hnew_adj : G'.Adj ⟨y₁, hmid_sub y₁ mid.end_mem_support⟩ ⟨y₂, hmid_sub y₂ mid.start_mem_support⟩ := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy₁_in hy₂_in
          rcases hy₁_in with rfl | rfl <;> rcases hy₂_in with rfl | rfl
          · exact absurd rfl hy12_ne
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · exact absurd rfl hy12_ne
        have hnot_e : s(⟨y₁, hmid_sub y₁ mid.end_mem_support⟩, ⟨y₂, hmid_sub y₂ mid.start_mem_support⟩) ∉ mid'.edges := by
          have hno_Gadj : ¬ G.Adj y₁ y₂ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy₁_in hy₂_in
            rcases hy₁_in with rfl | rfl <;> rcases hy₂_in with rfl | rfl
            · exact absurd rfl hy12_ne
            · exact hnadj
            · exact fun h => hnadj h.symm
            · exact absurd rfl hy12_ne
          intro hmem
          exact hno_Gadj (hmid'_edg _ _ hmem)
        have hcyc' : (Walk.cons hnew_adj mid').IsCycle := isCycle_cons_of_isPath hmid'_path hnew_adj hnot_e
        rw [isAcyclic_induce_iff] at hX'acyc
        obtain ⟨y, hy_mem, hy_in⟩ := hX'acyc _ _ hcyc'
        simp only [Set.mem_compl_iff, Finset.mem_coe, not_not] at hy_in
        have hy_mid : y.1 ∈ mid.support := by
          simp only [Walk.support_cons, List.mem_cons] at hy_mem
          rcases hy_mem with rfl | hy'
          · exact mid.end_mem_support
          · rw [← hmid'_sup, List.mem_map]; exact ⟨y, hy', rfl⟩
        have hy_c : y.1 ∈ c.support := by
          apply hc1_sub
          rw [hc1_eq]
          apply List.mem_cons_of_mem
          have h1 : y.1 ∈ rest.reverse.support := by rw [hrr]; exact List.mem_cons_of_mem _ hy_mid
          simpa [Walk.support_reverse] using h1
        exact hc_avoid y.1 hy_c (Finset.mem_image_of_mem _ hy_in)
  · -- `v ∉ c.support`: pull `c` directly into `G'`
    have hc_ne_v : ∀ z ∈ c.support, z ≠ v := fun z hz hzv => hv (hzv ▸ hz)
    have pull : ∀ {x y : V} (w : G.Walk x y) (hw : ∀ z ∈ w.support, z ≠ v),
        ∃ w' : G'.Walk ⟨x, hw x w.start_mem_support⟩ ⟨y, hw y w.end_mem_support⟩,
          w'.support.map Subtype.val = w.support ∧
          w'.edges.map (Sym2.map Subtype.val) = w.edges := by
      intro x y w
      induction w with
      | nil => intro _; exact ⟨.nil, rfl, rfl⟩
      | cons h w' ih =>
        intro hw
        obtain ⟨q', hq1, hq2⟩ := ih (fun z hz => hw z (List.mem_cons_of_mem _ hz))
        exact ⟨Walk.cons (Or.inl h) q', by simp [hq1], by simp [hq2, Sym2.map_mk]⟩
    obtain ⟨c', hc'sup, hc'edg⟩ := pull c hc_ne_v
    have hc'_cyc : c'.IsCycle := by
      have hne : c' ≠ .nil := by
        intro h0; rw [h0, Walk.support_nil, List.map_cons, List.map_nil] at hc'sup
        have hlen := hc.three_le_length
        have h2 : c.support.length = c.length + 1 := Walk.length_support c
        rw [← hc'sup, List.length_singleton] at h2
        omega
      have htrail : c'.IsTrail := by
        rw [Walk.isTrail_def]
        exact List.Nodup.of_map _ (hc'edg.symm ▸ hc.edges_nodup)
      have hnod : c'.support.tail.Nodup := by
        have h1 := hc.support_nodup
        rw [← hc'sup, list_map_tail] at h1
        exact List.Nodup.of_map _ h1
      exact ⟨⟨htrail, hne⟩, hnod⟩
    rw [isAcyclic_induce_iff] at hX'acyc
    obtain ⟨y, hy_mem, hy_in⟩ := hX'acyc _ c' hc'_cyc
    simp only [Set.mem_compl_iff, Finset.mem_coe, not_not] at hy_in
    have hy_c : y.1 ∈ c.support := by rw [← hc'sup, List.mem_map]; exact ⟨y, hy_mem, rfl⟩
    exact hc_avoid y.1 hy_c (Finset.mem_image_of_mem _ hy_in)

-- ### Section 5: `|V| ≤ 5` Contradiction and Shortest Cycle `L ≤ 4`

/-- Under `DisjointDrawing G`, `NoDisjointCycles G`, and `fvs(G) ≥ 3`, we must have `6 ≤ |V|`. -/
lemma six_le_card_of_fvs3 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hK5 : IsEmpty (DisjointDrawing (⊤ : SimpleGraph (Fin 5))))
    (D : DisjointDrawing G)
    (hfvs3 : ∀ X : Finset V, X.card ≤ 2 →
      ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ ∀ z ∈ c.support, z ∉ X) :
    6 ≤ Fintype.card V := by
  by_contra hlt
  have hle5 : Fintype.card V ≤ 5 := by omega
  by_cases h5 : Fintype.card V = 5
  · by_cases hcomp : ∀ x y : V, x ≠ y → G.Adj x y
    · let e : Fin 5 ≃ V := (Fintype.equivFinOfCardEq h5).symm
      let D5 : DisjointDrawing (⊤ : SimpleGraph (Fin 5)) :=
        D.ofSubdivision e.toEmbedding (fun i j h => Walk.cons (hcomp _ _ (e.injective.ne h)) .nil)
          (fun i₁ j₁ i₂ j₂ _ _ h1 h2 h3 h4 z hz1 hz2 => by
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz1 hz2
            rcases hz1 with rfl | rfl <;> rcases hz2 with heq | heq
            · exact h1 (e.injective heq)
            · exact h2 (e.injective heq)
            · exact h3 (e.injective heq)
            · exact h4 (e.injective heq))
      exact hK5.false D5
    · push Not at hcomp
      obtain ⟨x, y, hxy, hnadj⟩ := hcomp
      let R : Finset V := Finset.univ \ {x, y}
      have hRcard : R.card = 3 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_pair hxy, h5]
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
      obtain ⟨u, c, hc, hcout⟩ := hfvs3 {a, b} Finset.card_le_two
      let U : Finset V := Finset.univ \ {a, b}
      have hUcard : U.card = 3 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_pair hab, h5]
      have hcsub : c.support.toFinset ⊆ U := by
        intro z hz
        rw [List.mem_toFinset] at hz
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hcout z hz⟩
      have hceq : c.support.toFinset = U :=
        Finset.eq_of_subset_of_card_le hcsub (by linarith [three_le_card_support_toFinset hc])
      have hxU : x ∈ U := by
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨Finset.mem_univ _, ?_⟩
        rintro (rfl | rfl)
        · exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_insert_self _ _)
        · exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_insert_self _ _)
      have hyU : y ∈ U := by
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨Finset.mem_univ _, ?_⟩
        rintro (rfl | rfl)
        · exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hxc : x ∈ c.support := List.mem_toFinset.mp (hceq.symm ▸ hxU)
      obtain ⟨p, q, hpq, hxp, hxq, hpc, hqc⟩ := exists_two_adj_on_cycle hc hxc
      have hsub3 : ({x, p, q} : Finset V) ⊆ U := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hxU
        · exact hceq ▸ List.mem_toFinset.mpr hpc
        · exact hceq ▸ List.mem_toFinset.mpr hqc
      have hcard3 : ({x, p, q} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hpq]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨G.ne_of_adj hxp, G.ne_of_adj hxq⟩
      have heq3 : ({x, p, q} : Finset V) = U :=
        Finset.eq_of_subset_of_card_le hsub3 (by omega)
      have hyin : y ∈ ({x, p, q} : Finset V) := heq3.symm ▸ hyU
      simp only [Finset.mem_insert, Finset.mem_singleton] at hyin
      rcases hyin with rfl | rfl | rfl
      · exact hxy rfl
      · exact hnadj hxp
      · exact hnadj hxq
  · -- `Fintype.card V ≤ 4`
    have hle4 : Fintype.card V ≤ 4 := by omega
    by_cases hle2 : Fintype.card V ≤ 2
    · obtain ⟨u, c, hc, hcout⟩ := hfvs3 Finset.univ (by simpa using hle2)
      exact hcout u c.start_mem_support (Finset.mem_univ u)
    · obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp (by rw [Finset.card_univ]; omega : 1 < (Finset.univ : Finset V).card)
      obtain ⟨u, c, hc, hcout⟩ := hfvs3 {a, b} Finset.card_le_two
      have hsub : c.support.toFinset ⊆ Finset.univ \ {a, b} := by
        intro z hz
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcout z (List.mem_toFinset.mp hz)⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_pair hab] at hle
      have h3 := three_le_card_support_toFinset hc
      omega

/-- Splitting a cycle `c` at two distinct vertices `a ≠ b ∈ c.support` into two internally
edge-disjoint simple paths `p₁ : a → b` and `p₂ : b → a` inside `c.support` with `p₁.length + p₂.length = c.length`. -/
lemma split_cycle_two_paths {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u a b : V} {c : G.Walk u u} (hc : c.IsCycle)
    (ha : a ∈ c.support) (hb : b ∈ c.support) (hab : a ≠ b) :
    ∃ (p₁ : G.Walk a b) (p₂ : G.Walk b a),
      p₁.IsPath ∧ p₂.IsPath ∧
      1 ≤ p₁.length ∧ 1 ≤ p₂.length ∧
      p₁.length + p₂.length = c.length ∧
      (∀ z ∈ p₁.support, z ∈ c.support) ∧
      (∀ z ∈ p₂.support, z ∈ c.support) := by
  have hca0 : (c.rotate a ha).IsCycle := hc.rotate ha
  have hb0 : b ∈ (c.rotate a ha).support := (Walk.mem_support_rotate_iff c a ha).mpr hb
  have hlen0 : (c.rotate a ha).length = c.length := Walk.length_rotate c a ha
  have hsup0 : ∀ z ∈ (c.rotate a ha).support, z ∈ c.support := fun z hz =>
    (Walk.mem_support_rotate_iff c a ha).mp hz
  generalize c.rotate a ha = ca at hca0 hb0 hlen0 hsup0
  cases ca with
  | nil => exact absurd rfl hca0.ne_nil
  | cons had rest =>
    rename_i d
    have hrest_nod : rest.support.Nodup := by
      have hnod := hca0.support_nodup
      rwa [Walk.support_cons, List.tail_cons] at hnod
    have hb_rest : b ∈ rest.support := by
      rw [Walk.support_cons, List.mem_cons] at hb0
      exact hb0.resolve_left hab.symm
    let p₁ : G.Walk a b := Walk.cons had (rest.takeUntil b hb_rest)
    let p₂ : G.Walk b a := rest.dropUntil b hb_rest
    have hrspec : (rest.takeUntil b hb_rest).append p₂ = rest := Walk.take_spec rest hb_rest
    have hlen_sum : p₁.length + p₂.length = c.length := by
      have h1 := congrArg Walk.length hrspec
      rw [Walk.length_append] at h1
      dsimp only [p₁]
      rw [Walk.length_cons]
      rw [Walk.length_cons] at hlen0
      omega
    have hp1_len : 1 ≤ p₁.length := by simp [p₁]
    have hp2_len : 1 ≤ p₂.length := by
      cases hp : p₂ with
      | nil => exact absurd rfl hab.symm
      | cons _ _ => simp
    have hrest_path : rest.IsPath := (Walk.isPath_def rest).mpr hrest_nod
    have hp2_path : p₂.IsPath := hrest_path.dropUntil hb_rest
    have hp1_path : p₁.IsPath := by
      refine Walk.IsPath.cons (hrest_path.takeUntil hb_rest) ?_
      intro ha_in
      have hsup_app : rest.support = (rest.takeUntil b hb_rest).support ++ p₂.support.tail := by
        conv_lhs => rw [← hrspec]
        rw [Walk.support_append]
      rw [hsup_app, List.nodup_append] at hrest_nod
      have ha_tail : a ∈ p₂.support.tail := by
        cases hd : p₂ with
        | nil => exact absurd rfl hab.symm
        | cons _ w' =>
          rw [Walk.support_cons, List.tail_cons]
          exact w'.end_mem_support
      exact hrest_nod.2.2 a ha_in a ha_tail rfl
    have hsup1 : ∀ z ∈ p₁.support, z ∈ c.support := fun z hz => by
      apply hsup0
      simp only [p₁, Walk.support_cons, List.mem_cons] at hz ⊢
      rcases hz with rfl | hz'
      · exact Or.inl rfl
      · exact Or.inr (Walk.support_takeUntil_subset_support rest hb_rest hz')
    have hsup2 : ∀ z ∈ p₂.support, z ∈ c.support := fun z hz => by
      apply hsup0
      rw [Walk.support_cons, List.mem_cons]
      exact Or.inr (Walk.support_dropUntil_subset_support rest hb_rest hz)
    exact ⟨p₁, p₂, hp1_path, hp2_path, hp1_len, hp2_len, hlen_sum, hsup1, hsup2⟩

/-- In a minimum-length cycle `c` of length `L`, we must have `L ≤ 4`. -/
lemma min_cycle_length_le_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hnd : NoDisjointCycles G)
    (hdeg3 : ∀ v : V, 3 ≤ (Finset.univ.filter (G.Adj v)).card)
    {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle)
    (hmin : ∀ (u : V) (c' : G.Walk u u), c'.IsCycle → c.length ≤ c'.length) :
    c.length ≤ 4 := by
  by_contra hgt4
  have h5 : 5 ≤ c.length := by omega
  let VC : Finset V := c.support.toFinset
  let F : Finset V := Finset.univ \ VC
  -- First show `F` is nonempty: every vertex of `VC` has only `2` neighbors in `VC` (chordless!)
  have hFne : F.Nonempty := by
    have hca0 : (c.rotate u₀ c.start_mem_support).IsCycle := hc.rotate c.start_mem_support
    have hca_len : (c.rotate u₀ c.start_mem_support).length = c.length :=
      Walk.length_rotate c u₀ c.start_mem_support
    have hsup0 : ∀ z, z ∈ (c.rotate u₀ c.start_mem_support).support ↔ z ∈ c.support := fun z =>
      Walk.mem_support_rotate_iff c u₀ c.start_mem_support
    generalize c.rotate u₀ c.start_mem_support = ca at hca0 hca_len hsup0
    cases ca with
    | nil => exact absurd rfl hca0.ne_nil
    | cons h1 w1 =>
      rename_i v₁
      cases hwr : w1.reverse with
      | nil =>
        have h3 := hca0.three_le_length
        have hw1l : w1.length = 0 := by
          have := congrArg Walk.length hwr
          rwa [Walk.length_reverse, Walk.length_nil] at this
        rw [Walk.length_cons] at h3; omega
      | cons h2 w2 =>
        rename_i v₂
        have hVC_sub : VC.filter (G.Adj u₀) ⊆ {v₁, v₂} := by
          intro b hb
          rw [Finset.mem_filter] at hb
          have hb_c : b ∈ c.support := List.mem_toFinset.mp hb.1
          have hub : u₀ ≠ b := G.ne_of_adj hb.2
          by_contra hnot12
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot12
          have hcheck : ∀ {x y : V} (p : G.Walk x y), p.IsPath → (hyx : G.Adj y x) → 2 ≤ p.length →
              (Walk.cons hyx p).IsCycle := by
            intro x y p hp hyx h2l
            refine isCycle_cons_of_isPath hp hyx ?_
            intro hmem
            cases hp_eq : p with
            | nil => simp [hp_eq] at h2l
            | cons hxy' p' =>
              rename_i m
              rw [hp_eq, Walk.edges_cons, List.mem_cons] at hmem
              rcases hmem with heq | hmem'
              · rw [Sym2.eq_iff] at heq
                rcases heq with ⟨h1', _⟩ | ⟨h1', _⟩
                · exact G.ne_of_adj hyx h1'
                · subst h1'
                  have hnod := hp.support_nodup
                  rw [hp_eq, Walk.support_cons, List.nodup_cons] at hnod
                  cases hp'_eq : p' with
                  | nil => simp [hp_eq, hp'_eq] at h2l
                  | cons _ _ =>
                    have hnod2 := hnod.2
                    rw [hp'_eq, Walk.support_cons, List.nodup_cons] at hnod2
                    exact hnod2.1 (Walk.end_mem_support _)
              · have hx_in : x ∈ p'.support :=
                  Walk.snd_mem_support_of_mem_edges p' hmem'
                have hnod := hp.support_nodup
                rw [hp_eq, Walk.support_cons, List.nodup_cons] at hnod
                exact hnod.1 hx_in
          have hb_ca : b ∈ (Walk.cons h1 w1).support := (hsup0 b).mpr hb_c
          have hb_w1 : b ∈ w1.support := by
            rw [Walk.support_cons, List.mem_cons] at hb_ca
            exact hb_ca.resolve_left hub.symm
          let q₁ : G.Walk u₀ b := Walk.cons h1 (w1.takeUntil b hb_w1)
          let q₂ : G.Walk b u₀ := w1.dropUntil b hb_w1
          have hq1_2 : 2 ≤ q₁.length := by
            dsimp only [q₁]; rw [Walk.length_cons]
            cases ht : w1.takeUntil b hb_w1 with
            | nil => exact absurd rfl hnot12.1
            | cons _ _ => simp
          have hq2_2 : 2 ≤ q₂.length := by
            by_contra hlt2
            have hq2_1 : q₂.length = 1 := by
              cases hd : q₂ with
              | nil => exact absurd rfl hub.symm
              | cons _ _ => simp [hd] at hlt2 ⊢; omega
            cases hd : q₂ with
            | nil => exact absurd rfl hub.symm
            | cons hbu0 wtail =>
              rename_i mid
              have hw0 : wtail.length = 0 := by rw [hd, Walk.length_cons] at hq2_1; omega
              cases hwt : wtail with
              | cons _ _ => simp [hwt] at hw0
              | nil =>
                have hspec_w1 : (w1.takeUntil b hb_w1).append q₂ = w1 := Walk.take_spec w1 hb_w1
                have hrev_w1 : w1.reverse = Walk.cons hbu0.symm (w1.takeUntil b hb_w1).reverse := by
                  conv_lhs => rw [← hspec_w1]
                  rw [Walk.reverse_append, hd, hwt]
                  simp [Walk.reverse_cons]
                rw [hwr] at hrev_w1
                have hbv2 : b = v₂ := by
                  have hg := congrArg (fun p => p.getVert 1) hrev_w1
                  simpa using hg.symm
                exact hnot12.2 hbv2
          have hw1_spec : (w1.takeUntil b hb_w1).append q₂ = w1 := Walk.take_spec w1 hb_w1
          have hq_sum : q₁.length + q₂.length = c.length := by
            have h1' := congrArg Walk.length hw1_spec
            rw [Walk.length_append] at h1'
            dsimp only [q₁]
            rw [Walk.length_cons]
            rw [Walk.length_cons] at hca_len
            omega
          have hq1_path : q₁.IsPath := by
            have hw1_nod : w1.support.Nodup := by
              have hnod := hca0.support_nodup; rwa [Walk.support_cons, List.tail_cons] at hnod
            refine Walk.IsPath.cons (((Walk.isPath_def w1).mpr hw1_nod).takeUntil hb_w1) ?_
            intro hu_in
            have hsup_app : w1.support = (w1.takeUntil b hb_w1).support ++ q₂.support.tail := by
              conv_lhs => rw [← hw1_spec]
              rw [Walk.support_append]
            rw [hsup_app, List.nodup_append] at hw1_nod
            have hu_tail : u₀ ∈ q₂.support.tail := by
              cases hd : q₂ with
              | nil => exact absurd rfl hub.symm
              | cons _ w' => rw [Walk.support_cons, List.tail_cons]; exact w'.end_mem_support
            exact hw1_nod.2.2 u₀ hu_in u₀ hu_tail rfl
          have hcyc1 : (Walk.cons hb.2.symm q₁).IsCycle := hcheck q₁ hq1_path hb.2.symm hq1_2
          have hle := hmin b _ hcyc1
          rw [Walk.length_cons] at hle
          omega
        have hcard2 : (VC.filter (G.Adj u₀)).card ≤ 2 :=
          (Finset.card_le_card hVC_sub).trans Finset.card_le_two
        have hsub_u : Finset.univ.filter (G.Adj u₀) ⊆ VC.filter (G.Adj u₀) ∪ F.filter (G.Adj u₀) := by
          intro z hz
          rw [Finset.mem_filter] at hz
          by_cases hzV : z ∈ VC
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzV, hz.2⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzV⟩, hz.2⟩)
        have hFpos : 0 < (F.filter (G.Adj u₀)).card := by
          have h1 := (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
          have h3 := hdeg3 u₀
          omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp hFpos
        exact ⟨z, (Finset.mem_filter.mp hz).1⟩
  -- Now `F` is nonempty and acyclic, so pick a vertex `x ∈ F` with `deg_F(x) ≤ 1`
  have hFacyc : ∀ (u : V) (c' : G.Walk u u), c'.IsCycle → ∃ z ∈ c'.support, z ∉ F := by
    intro u c' hc'
    by_contra hall
    push Not at hall
    obtain ⟨z, hz1, hz2⟩ := hnd u u₀ c' c hc' hc
    exact (Finset.mem_sdiff.mp (hall z hz1)).2 (List.mem_toFinset.mpr hz2)
  obtain ⟨x, hxF, hxdeg⟩ := exists_deg_le_one_of_acyclic hFne hFacyc
  have hxVC : 2 ≤ (VC.filter (G.Adj x)).card := by
    have hsub_x : Finset.univ.filter (G.Adj x) ⊆ VC.filter (G.Adj x) ∪ F.filter (G.Adj x) := by
      intro z hz
      rw [Finset.mem_filter] at hz
      by_cases hzV : z ∈ VC
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzV, hz.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzV⟩, hz.2⟩)
    have h1 := (Finset.card_le_card hsub_x).trans (Finset.card_union_le _ _)
    have h3 := hdeg3 x
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (VC.filter (G.Adj x)).card)
  rw [Finset.mem_filter] at ha hb
  obtain ⟨p₁, p₂, hp1, hp2, _, _, hsum, hsup1, hsup2⟩ :=
    split_cycle_two_paths hc (List.mem_toFinset.mp ha.1) (List.mem_toFinset.mp hb.1) hab
  have hxnot1 : x ∉ p₁.support := fun hx => (Finset.mem_sdiff.mp hxF).2 (List.mem_toFinset.mpr (hsup1 x hx))
  have hxnot2 : x ∉ p₂.support := fun hx => (Finset.mem_sdiff.mp hxF).2 (List.mem_toFinset.mpr (hsup2 x hx))
  obtain ⟨hc1, hl1, _⟩ := cycle_of_path_and_vertex p₁ hp1 hab hxnot1 ha.2 hb.2.symm
  obtain ⟨hc2, hl2, _⟩ := cycle_of_path_and_vertex p₂ hp2 hab.symm hxnot2 hb.2 ha.2.symm
  have hle1 := hmin b _ hc1
  have hle2 := hmin a _ hc2
  omega

-- ### Section 6: Cycle of Length 4 Contradiction (`case_cycle_four`)

/-- Helper: building a 4-cycle `a - x - b - y - a` from pairwise distinct `a, b, x, y`. -/
lemma cycle_four {V : Type*} {G : SimpleGraph V} {a b x y : V}
    (hab : a ≠ b) (hxy : x ≠ y)
    (hax : G.Adj a x) (hxb : G.Adj x b) (hby : G.Adj b y) (hya : G.Adj y a) :
    ∃ c : G.Walk y y, c.IsCycle ∧ ∀ z ∈ c.support, z ∈ ({a, b, x, y} : Set V) := by
  have hxb_ne : x ≠ b := G.ne_of_adj hxb
  have hby_ne : b ≠ y := G.ne_of_adj hby
  have hax_ne : a ≠ x := G.ne_of_adj hax
  have hya_ne : y ≠ a := G.ne_of_adj hya
  let p : G.Walk x y := Walk.cons hxb (Walk.cons hby .nil)
  have hp : p.IsPath :=
    Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hby_ne]))
      (by simp [hxb_ne, hxy])
  have hanot : a ∉ p.support := by simp [p, hax_ne, hab, hya_ne.symm]
  obtain ⟨hc, _, hsub⟩ := cycle_of_path_and_vertex p hp hxy hanot hax hya
  refine ⟨_, hc, fun z hz => ?_⟩
  rcases hsub z hz with rfl | hzp
  · exact Or.inl rfl
  · simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzp
    rcases hzp with rfl | rfl | rfl <;> simp

/-- Standalone `K_{3,3}` subdivision from a 4-cycle `(c₀, c₁, c₂, c₃)` plus a path `P : y → x`
outside `{c₀, c₁, c₂, c₃}` with `x` adjacent to `{c₀, c₂}` and `y` adjacent to `{c₁, c₃}`. -/
private lemma k33_of_four_cycle_and_path {V : Type*} {G : SimpleGraph V}
    (hK33 : IsEmpty (DisjointDrawing K33Graph)) (D : DisjointDrawing G)
    {c₀ c₁ c₂ c₃ x y : V}
    (h01 : G.Adj c₀ c₁) (h12 : G.Adj c₁ c₂) (h23 : G.Adj c₂ c₃) (h30 : G.Adj c₃ c₀)
    (h02 : c₀ ≠ c₂) (h13 : c₁ ≠ c₃) (hxy : x ≠ y)
    (hxc0 : G.Adj x c₀) (hxc2 : G.Adj x c₂) (hyc1 : G.Adj y c₁) (hyc3 : G.Adj y c₃)
    (P : G.Walk y x)
    (hPout : ∀ z ∈ P.support, z ≠ c₀ ∧ z ≠ c₁ ∧ z ≠ c₂ ∧ z ≠ c₃) : False := by
  have h01n : c₀ ≠ c₁ := G.ne_of_adj h01
  have h12n : c₁ ≠ c₂ := G.ne_of_adj h12
  have h23n : c₂ ≠ c₃ := G.ne_of_adj h23
  have h30n : c₃ ≠ c₀ := G.ne_of_adj h30
  have hxout := hPout x P.end_mem_support
  have hyout := hPout y P.start_mem_support
  let fFun : Fin 6 → V
    | 0 => c₀
    | 1 => c₂
    | 2 => y
    | 3 => c₁
    | 4 => c₃
    | 5 => x
  have hf_inj : Function.Injective fFun := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [fFun] at hij
    all_goals first
      | rfl
      | exact absurd hij h01n | exact absurd hij.symm h01n
      | exact absurd hij h02 | exact absurd hij.symm h02
      | exact absurd hij h12n | exact absurd hij.symm h12n
      | exact absurd hij h23n | exact absurd hij.symm h23n
      | exact absurd hij h30n | exact absurd hij.symm h30n
      | exact absurd hij h13 | exact absurd hij.symm h13
      | exact absurd hij hxy | exact absurd hij.symm hxy
      | exact absurd hij hxout.1 | exact absurd hij.symm hxout.1
      | exact absurd hij hxout.2.1 | exact absurd hij.symm hxout.2.1
      | exact absurd hij hxout.2.2.1 | exact absurd hij.symm hxout.2.2.1
      | exact absurd hij hxout.2.2.2 | exact absurd hij.symm hxout.2.2.2
      | exact absurd hij hyout.1 | exact absurd hij.symm hyout.1
      | exact absurd hij hyout.2.1 | exact absurd hij.symm hyout.2.1
      | exact absurd hij hyout.2.2.1 | exact absurd hij.symm hyout.2.2.1
      | exact absurd hij hyout.2.2.2 | exact absurd hij.symm hyout.2.2.2
  let mkW : ∀ i j : Fin 6, K33Graph.Adj i j → G.Walk (fFun i) (fFun j) := fun i j hij =>
    match i, j with
    | 0, 3 => Walk.cons h01 .nil
    | 0, 4 => Walk.cons h30.symm .nil
    | 0, 5 => Walk.cons hxc0.symm .nil
    | 1, 3 => Walk.cons h12.symm .nil
    | 1, 4 => Walk.cons h23 .nil
    | 1, 5 => Walk.cons hxc2.symm .nil
    | 2, 3 => Walk.cons hyc1 .nil
    | 2, 4 => Walk.cons hyc3 .nil
    | 2, 5 => P
    | 3, 0 => Walk.cons h01.symm .nil
    | 4, 0 => Walk.cons h30 .nil
    | 5, 0 => Walk.cons hxc0 .nil
    | 3, 1 => Walk.cons h12 .nil
    | 4, 1 => Walk.cons h23.symm .nil
    | 5, 1 => Walk.cons hxc2 .nil
    | 3, 2 => Walk.cons hyc1.symm .nil
    | 4, 2 => Walk.cons hyc3.symm .nil
    | 5, 2 => P.reverse
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2
    | 3, 3 | 3, 4 | 3, 5 | 4, 3 | 4, 4 | 4, 5 | 5, 3 | 5, 4 | 5, 5 =>
      by exfalso; revert hij; decide
  have hsup_sub : ∀ i j (h : K33Graph.Adj i j) z, z ∈ (mkW i j h).support →
      z = fFun i ∨ z = fFun j ∨ (z ∈ P.support ∧ ((i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 2))) := by
    intro i j h z hz
    fin_cases i <;> fin_cases j <;> dsimp only at h hz ⊢
    all_goals first
      | (exfalso; simp only [K33Graph, SimpleGraph.comap_adj, SimpleGraph.top_adj] at h; exact h rfl)
      | (right; right; constructor
         · dsimp only [mkW] at hz; simpa [Walk.support_reverse] using hz
         · decide)
      | (dsimp only [mkW] at hz
         rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hz
         rcases hz with rfl | rfl
         · exact Or.inl rfl
         · exact Or.inr (Or.inl rfl))
  have hD33 : DisjointDrawing K33Graph := by
    refine D.ofSubdivision ⟨fFun, hf_inj⟩ mkW ?_
    intro i₁ j₁ i₂ j₂ h₁ h₂ h1 h2 h3 h4 z hz1 hz2
    have s1 := hsup_sub i₁ j₁ h₁ z hz1
    have s2 := hsup_sub i₂ j₂ h₂ z hz2
    have hne1 : fFun i₁ ≠ fFun i₂ := hf_inj.ne h1
    have hne2 : fFun i₁ ≠ fFun j₂ := hf_inj.ne h2
    have hne3 : fFun j₁ ≠ fFun i₂ := hf_inj.ne h3
    have hne4 : fFun j₁ ≠ fFun j₂ := hf_inj.ne h4
    have hCmem : ∀ k : Fin 6, k ≠ 2 → k ≠ 5 →
        fFun k = c₀ ∨ fFun k = c₁ ∨ fFun k = c₂ ∨ fFun k = c₃ := by
      intro k hk2 hk5; fin_cases k <;> simp [fFun] at hk2 hk5 ⊢
    rcases s1 with rfl | rfl | ⟨hzP1, hij1⟩ <;> rcases s2 with h | h | ⟨hzP2, hij2⟩
    · exact hne1 h
    · exact hne2 h
    · have hi : i₁ ≠ 2 ∧ i₁ ≠ 5 := by
        rcases hij2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨h1, h2⟩
        · exact ⟨h2, h1⟩
      have hP := hPout (fFun i₁) hzP2
      rcases hCmem i₁ hi.1 hi.2 with heq | heq | heq | heq
      · exact hP.1 heq
      · exact hP.2.1 heq
      · exact hP.2.2.1 heq
      · exact hP.2.2.2 heq
    · exact hne3 h
    · exact hne4 h
    · have hj : j₁ ≠ 2 ∧ j₁ ≠ 5 := by
        rcases hij2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨h3, h4⟩
        · exact ⟨h4, h3⟩
      have hP := hPout (fFun j₁) hzP2
      rcases hCmem j₁ hj.1 hj.2 with heq | heq | heq | heq
      · exact hP.1 heq
      · exact hP.2.1 heq
      · exact hP.2.2.1 heq
      · exact hP.2.2.2 heq
    · have hi : i₂ ≠ 2 ∧ i₂ ≠ 5 := by
        rcases hij1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨h1.symm, h3.symm⟩
        · exact ⟨h3.symm, h1.symm⟩
      have hP := hPout (fFun i₂) (h ▸ hzP1)
      rcases hCmem i₂ hi.1 hi.2 with heq | heq | heq | heq
      · exact hP.1 heq
      · exact hP.2.1 heq
      · exact hP.2.2.1 heq
      · exact hP.2.2.2 heq
    · have hj : j₂ ≠ 2 ∧ j₂ ≠ 5 := by
        rcases hij1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨h2.symm, h4.symm⟩
        · exact ⟨h4.symm, h2.symm⟩
      have hP := hPout (fFun j₂) (h ▸ hzP1)
      rcases hCmem j₂ hj.1 hj.2 with heq | heq | heq | heq
      · exact hP.1 heq
      · exact hP.2.1 heq
      · exact hP.2.2.1 heq
      · exact hP.2.2.2 heq
    · rcases hij1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hij2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  exact hK33.false hD33

/-- Case `L = 4`: if a shortest cycle has length `4`, we reach a contradiction
(either two disjoint cycles or a `K_{3,3}` subdivision). -/
lemma case_cycle_four {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hK33 : IsEmpty (DisjointDrawing K33Graph))
    (D : DisjointDrawing G) (hnd : NoDisjointCycles G)
    (hdeg3 : ∀ v : V, 3 ≤ (Finset.univ.filter (G.Adj v)).card)
    (hfvs3 : ∀ X : Finset V, X.card ≤ 2 →
      ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ ∀ z ∈ c.support, z ∉ X)
    (hcard6 : 6 ≤ Fintype.card V)
    {c₀ c₁ c₂ c₃ : V}
    (h01 : G.Adj c₀ c₁) (h12 : G.Adj c₁ c₂) (h23 : G.Adj c₂ c₃) (h30 : G.Adj c₃ c₀)
    (h02 : c₀ ≠ c₂) (h13 : c₁ ≠ c₃)
    (htf : ∀ u v w : V, G.Adj u v → G.Adj v w → ¬ G.Adj u w) : False := by
  have h01n : c₀ ≠ c₁ := G.ne_of_adj h01
  have h12n : c₁ ≠ c₂ := G.ne_of_adj h12
  have h23n : c₂ ≠ c₃ := G.ne_of_adj h23
  have h30n : c₃ ≠ c₀ := G.ne_of_adj h30
  let C : Finset V := {c₀, c₁, c₂, c₃}
  let F : Finset V := Finset.univ \ C
  have hCcard : C.card = 4 := by
    dsimp only [C]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h23n]
    · simp [h12n, h13]
    · simp [h01n, h02, h30n.symm]
  have hFcard : 2 ≤ F.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hCcard]; omega
  obtain ⟨c_main, hc_main, hc_main_sub⟩ := cycle_four h02 h13 h01 h12 h23 h30
  have hFacyc : ∀ (u : V) (c : G.Walk u u), c.IsCycle → ∃ z ∈ c.support, z ∉ F := by
    intro u c hc
    by_contra hall
    push Not at hall
    obtain ⟨z, hz1, hz2⟩ := hnd u c₃ c c_main hc hc_main
    have hzC : z ∈ C := by
      have := hc_main_sub z hz2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      simp only [C, Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact (Finset.mem_sdiff.mp (hall z hz1)).2 hzC
  have hNC_dichot : ∀ x ∈ F,
      C.filter (G.Adj x) ⊆ {c₀, c₂} ∨ C.filter (G.Adj x) ⊆ {c₁, c₃} := by
    intro x _
    by_cases h0 : G.Adj x c₀
    · left
      intro z hz
      rw [Finset.mem_filter] at hz
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz.1 with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd h01 (htf c₀ x z h0.symm hz.2)
      · exact Or.inr rfl
      · exact absurd h30.symm (htf c₀ x z h0.symm hz.2)
    · by_cases h2 : G.Adj x c₂
      · left
        intro z hz
        rw [Finset.mem_filter] at hz
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz.1 with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd h12.symm (htf c₂ x z h2.symm hz.2)
        · exact Or.inr rfl
        · exact absurd h23 (htf c₂ x z h2.symm hz.2)
      · right
        intro z hz
        rw [Finset.mem_filter] at hz
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz.1 with rfl | rfl | rfl | rfl
        · exact absurd hz.2 h0
        · exact Or.inl rfl
        · exact absurd hz.2 h2
        · exact Or.inr rfl
  have hNC_le2 : ∀ x ∈ F, (C.filter (G.Adj x)).card ≤ 2 := fun x hx => by
    rcases hNC_dichot x hx with h | h <;> exact (Finset.card_le_card h).trans Finset.card_le_two
  have hFdeg1 : ∀ x ∈ F, 1 ≤ (F.filter (G.Adj x)).card := by
    intro x hx
    have hsub : Finset.univ.filter (G.Adj x) ⊆ C.filter (G.Adj x) ∪ F.filter (G.Adj x) := by
      intro z hz
      rw [Finset.mem_filter] at hz
      by_cases hzC : z ∈ C
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzC, hz.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzC⟩, hz.2⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h3 := hdeg3 x
    have h2 := hNC_le2 x hx
    omega
  have hleaf_pair : ∀ x ∈ F, (F.filter (G.Adj x)).card = 1 →
      C.filter (G.Adj x) = {c₀, c₂} ∨ C.filter (G.Adj x) = {c₁, c₃} := by
    intro x hx hdeg1
    have hsub : Finset.univ.filter (G.Adj x) ⊆ C.filter (G.Adj x) ∪ F.filter (G.Adj x) := by
      intro z hz
      rw [Finset.mem_filter] at hz
      by_cases hzC : z ∈ C
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzC, hz.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzC⟩, hz.2⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h3 := hdeg3 x
    have hge2 : 2 ≤ (C.filter (G.Adj x)).card := by omega
    rcases hNC_dichot x hx with h | h
    · left; exact Finset.eq_of_subset_of_card_le h (by rw [Finset.card_pair h02]; omega)
    · right; exact Finset.eq_of_subset_of_card_le h (by rw [Finset.card_pair h13]; omega)
  have hcomp_leaves : ∀ K : (G.induce (F : Set V)).ConnectedComponent,
      ∃ x ∈ compFinset F K, ∃ y ∈ compFinset F K, x ≠ y ∧
        (F.filter (G.Adj x)).card = 1 ∧ (F.filter (G.Adj y)).card = 1 := by
    intro K
    let KV := compFinset F K
    have hKne : KV.Nonempty := compFinset_nonempty K
    have hdeg_eq : ∀ z ∈ KV, F.filter (G.Adj z) = KV.filter (G.Adj z) := by
      intro z hz
      ext w
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hwF, hzw⟩ => ⟨compFinset_closed_adj hz hwF hzw, hzw⟩,
        fun ⟨hwK, hzw⟩ => ⟨compFinset_subset hwK, hzw⟩⟩
    have hKcard2 : 2 ≤ KV.card := by
      obtain ⟨z, hz⟩ := hKne
      have hpos : 0 < (KV.filter (G.Adj z)).card := by
        rw [← hdeg_eq z hz]; linarith [hFdeg1 z (compFinset_subset hz)]
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_filter] at hw
      have hpair : ({z, w} : Finset V) ⊆ KV := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl; exact hz; exact hw.1
      have hle := Finset.card_le_card hpair
      rw [Finset.card_pair (G.ne_of_adj hw.2)] at hle
      exact hle
    have hKacyc : ∀ (u : V) (c : G.Walk u u), c.IsCycle → ∃ z ∈ c.support, z ∉ KV := fun u c hc => by
      obtain ⟨z, hz, hzF⟩ := hFacyc u c hc
      exact ⟨z, hz, fun hzK => hzF (compFinset_subset hzK)⟩
    obtain ⟨x, hx, y, hy, hxy, hdx, hdy⟩ :=
      exists_two_leaves_of_acyclic_connected hKcard2 hKacyc compFinset_connected
    exact ⟨x, hx, y, hy, hxy, by rw [hdeg_eq x hx]; exact hdx, by rw [hdeg_eq y hy]; exact hdy⟩
  have no_opp_in_comp : ∀ K : (G.induce (F : Set V)).ConnectedComponent,
      ∀ x ∈ compFinset F K, ∀ y ∈ compFinset F K,
        C.filter (G.Adj x) = {c₀, c₂} → C.filter (G.Adj y) = {c₁, c₃} → False := by
    intro K x hx y hy hx02 hy13
    have hxy : x ≠ y := by
      intro heq; subst heq
      have : c₀ ∈ ({c₁, c₃} : Finset V) := by
        rw [← hy13, hx02]; exact Finset.mem_insert_self _ _
      simp [h01n, h30n.symm] at this
    have hxc0 : G.Adj x c₀ := (Finset.mem_filter.mp (hx02 ▸ Finset.mem_insert_self c₀ {c₂})).2
    have hxc2 : G.Adj x c₂ := (Finset.mem_filter.mp (hx02 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂))).2
    have hyc1 : G.Adj y c₁ := (Finset.mem_filter.mp (hy13 ▸ Finset.mem_insert_self c₁ {c₃})).2
    have hyc3 : G.Adj y c₃ := (Finset.mem_filter.mp (hy13 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₃))).2
    obtain ⟨P, _, hPsub⟩ := compFinset_connected y hy x hx
    exact k33_of_four_cycle_and_path hK33 D h01 h12 h23 h30 h02 h13 hxy hxc0 hxc2 hyc1 hyc3 P
      (fun z hz => by
        have hznotC := (Finset.mem_sdiff.mp (compFinset_subset (hPsub z hz))).2
        simp only [C, Finset.mem_insert, Finset.mem_singleton, not_or] at hznotC
        exact hznotC)
  have no_two_leaves_same_pair : ∀ (u w : V) (huw : u ≠ w),
      ∀ x₁ ∈ F, ∀ x₂ ∈ F, x₁ ≠ x₂ →
        (F.filter (G.Adj x₁)).card = 1 → (F.filter (G.Adj x₂)).card = 1 →
        C.filter (G.Adj x₁) = {u, w} → C.filter (G.Adj x₂) = {u, w} → False := by
    intro u w huw x₁ hx₁ x₂ hx₂ hx12 hd1 hd2 hN1 hN2
    have h1u : G.Adj x₁ u := (Finset.mem_filter.mp (hN1 ▸ Finset.mem_insert_self u {w})).2
    have h1w : G.Adj x₁ w := (Finset.mem_filter.mp (hN1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))).2
    have h2u : G.Adj x₂ u := (Finset.mem_filter.mp (hN2 ▸ Finset.mem_insert_self u {w})).2
    have h2w : G.Adj x₂ w := (Finset.mem_filter.mp (hN2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))).2
    obtain ⟨c4, hc4, hc4sub⟩ := cycle_four huw hx12 h1u.symm h1w h2w.symm h2u
    obtain ⟨u', c', hc', hc'out⟩ := hfvs3 {u, w} Finset.card_le_two
    let S : Finset V := Finset.univ \ {u, w}
    have hc'S : ∀ z ∈ c'.support, z ∈ S := fun z hz => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc'out z hz⟩
    have hdegS_le1 : ∀ x ∈ F, (F.filter (G.Adj x)).card = 1 → C.filter (G.Adj x) = {u, w} →
        (S.filter (G.Adj x)).card ≤ 1 := by
      intro x _ hdx hNx
      have hsub : S.filter (G.Adj x) ⊆ F.filter (G.Adj x) := by
        intro z hz
        rw [Finset.mem_filter] at hz ⊢
        by_cases hzC : z ∈ C
        · have hzN : z ∈ ({u, w} : Finset V) := hNx ▸ Finset.mem_filter.mpr ⟨hzC, hz.2⟩
          exact absurd hzN (Finset.mem_sdiff.mp hz.1).2
        · exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzC⟩, hz.2⟩
      exact (Finset.card_le_card hsub).trans (by omega)
    have hx1_not : x₁ ∉ c'.support := not_mem_cycle_of_deg_le_one hc' hc'S (hdegS_le1 x₁ hx₁ hd1 hN1)
    have hx2_not : x₂ ∉ c'.support := not_mem_cycle_of_deg_le_one hc' hc'S (hdegS_le1 x₂ hx₂ hd2 hN2)
    obtain ⟨z, hz1, hz2⟩ := hnd x₂ u' c4 c' hc4 hc'
    have hzin := hc4sub z hz1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hzin
    rcases hzin with rfl | rfl | rfl | rfl
    · exact hc'out z hz2 (Finset.mem_insert_self z {w})
    · exact hc'out z hz2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
    · exact hx1_not hz2
    · exact hx2_not hz2
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
  let K0 := (G.induce (F : Set V)).connectedComponentMk ⟨v₀, hv₀⟩
  obtain ⟨x, hx, y, hy, hxy, hdx, hdy⟩ := hcomp_leaves K0
  rcases hleaf_pair x (compFinset_subset hx) hdx with hx02 | hx13 <;>
    rcases hleaf_pair y (compFinset_subset hy) hdy with hy02 | hy13
  · exact no_two_leaves_same_pair c₀ c₂ h02 x (compFinset_subset hx) y (compFinset_subset hy) hxy hdx hdy hx02 hy02
  · exact no_opp_in_comp K0 x hx y hy hx02 hy13
  · exact no_opp_in_comp K0 y hy x hx hy02 hx13
  · exact no_two_leaves_same_pair c₁ c₃ h13 x (compFinset_subset hx) y (compFinset_subset hy) hxy hdx hdy hx13 hy13

-- ### Section 7: Cycle of Length 3 (`case_cycle_three`) and Main Strong Induction

/-- Closing a path `p : G.Walk x y` (possibly `x = y`) using an outside adjacent pair `u - v`
with `u` adjacent to `x` and `v` adjacent to `y`. -/
lemma cycle_of_path_and_edge {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (p : G.Walk x y) (hp : p.IsPath)
    (huv : G.Adj u v) (hux : G.Adj u x) (hyv : G.Adj y v)
    (hu : u ∉ p.support) (hv : v ∉ p.support) :
    ∃ c : G.Walk y y, c.IsCycle ∧ c.length = p.length + 3 ∧
      ∀ z ∈ c.support, z = u ∨ z = v ∨ z ∈ p.support := by
  let q : G.Walk u y := Walk.cons hux p
  have hq : q.IsPath := hp.cons hu
  have huy : u ≠ y := fun h => hu (h ▸ p.end_mem_support)
  have hvq : v ∉ q.support := by
    simp only [q, Walk.support_cons, List.mem_cons, not_or]
    exact ⟨(G.ne_of_adj huv).symm, hv⟩
  obtain ⟨hc, hlen, hsub⟩ := cycle_of_path_and_vertex q hq huy hvq huv.symm hyv
  refine ⟨_, hc, by rw [hlen]; dsimp only [q]; rw [Walk.length_cons], fun z hz => ?_⟩
  rcases hsub z hz with rfl | hzq
  · exact Or.inr (Or.inl rfl)
  · simp only [q, Walk.support_cons, List.mem_cons] at hzq
    rcases hzq with rfl | hzp
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hzp)

/-- A 3-cycle `u - x - v - u` of length 3. -/
lemma cycle_three {V : Type*} {G : SimpleGraph V} {u v x : V}
    (huv : G.Adj u v) (hux : G.Adj u x) (hxv : G.Adj x v) :
    ∃ c : G.Walk x x, c.IsCycle ∧ c.length = 3 ∧
      ∀ z ∈ c.support, z = u ∨ z = v ∨ z = x := by
  obtain ⟨c, hc, hlen, hsub⟩ := cycle_of_path_and_edge (Walk.nil (u := x)) Walk.IsPath.nil
    huv hux hxv (by simp [G.ne_of_adj hux]) (by simp [(G.ne_of_adj hxv).symm])
  refine ⟨c, hc, by simpa using hlen, fun z hz => ?_⟩
  rcases hsub z hz with rfl | rfl | hz'
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · simp only [Walk.support_nil, List.mem_singleton] at hz'
    exact Or.inr (Or.inr hz')

/-- `K_{3,3}` subdivision from 3 distinct components of `G - {a, b, c}` each seeing `a`, `b`, and `c`. -/
private lemma k33_of_three_comps {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hK33 : IsEmpty (DisjointDrawing K33Graph)) (D : DisjointDrawing G)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (K₀ K₁ K₂ : (G.induce ((Finset.univ \ ({a, b, c} : Finset V) : Finset V) : Set V)).ConnectedComponent)
    (h01 : K₀ ≠ K₁) (h02 : K₀ ≠ K₂) (h12 : K₁ ≠ K₂)
    (hsee : ∀ K : (G.induce ((Finset.univ \ ({a, b, c} : Finset V) : Finset V) : Set V)).ConnectedComponent,
      (∃ x ∈ compFinset (Finset.univ \ {a, b, c}) K, G.Adj x a) ∧
      (∃ x ∈ compFinset (Finset.univ \ {a, b, c}) K, G.Adj x b) ∧
      (∃ x ∈ compFinset (Finset.univ \ {a, b, c}) K, G.Adj x c)) : False := by
  let F : Finset V := Finset.univ \ {a, b, c}
  let K : Fin 3 → (G.induce (F : Set V)).ConnectedComponent
    | 0 => K₀
    | 1 => K₁
    | 2 => K₂
  have hKinj : Function.Injective K := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [K] at hij
    all_goals
      first | rfl | exact absurd hij h01 | exact absurd hij.symm h01 | exact absurd hij h02 | exact absurd hij.symm h02 | exact absurd hij h12 | exact absurd hij.symm h12
  let rhs : Fin 3 → V
    | 0 => a
    | 1 => b
    | 2 => c
  have hrhs_inj : Function.Injective rhs := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [rhs] at hij
    all_goals
      first | rfl | exact absurd hij hab | exact absurd hij.symm hab | exact absurd hij hac | exact absurd hij.symm hac | exact absurd hij hbc | exact absurd hij.symm hbc
  have hrhs_notF : ∀ j : Fin 3, rhs j ∉ F := by
    intro j; fin_cases j <;> simp [F, rhs]
  have hex_rep : ∀ i : Fin 3, ∃ r, r ∈ compFinset F (K i) := fun i => compFinset_nonempty (K i)
  choose rep hrep using hex_rep
  have hex_walk : ∀ (i j : Fin 3),
      ∃ w : G.Walk (rep i) (rhs j), ∀ z ∈ w.support, z ∈ compFinset F (K i) ∨ z = rhs j := by
    intro i j
    have hnb : ∃ x ∈ compFinset F (K i), G.Adj x (rhs j) := by
      have hs := hsee (K i)
      fin_cases j
      · exact hs.1
      · exact hs.2.1
      · exact hs.2.2
    obtain ⟨x, hxK, hxr⟩ := hnb
    obtain ⟨p, _, hpsub⟩ := compFinset_connected (rep i) (hrep i) x hxK
    refine ⟨p.concat hxr, fun z hz => ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    rcases hz with hzp | rfl
    · exact Or.inl (hpsub z hzp)
    · exact Or.inr rfl
  choose wLR hwLR using hex_walk
  let fFun : Fin 6 → V := fun i =>
    if h : i.val < 3 then rep ⟨i.val, h⟩ else rhs ⟨i.val - 3, by omega⟩
  have hf_inj : Function.Injective fFun := by
    intro i j hij
    dsimp only [fFun] at hij
    split_ifs at hij with hi hj hj
    · have hKi : K ⟨i.val, hi⟩ = K ⟨j.val, hj⟩ := by
        by_contra hne
        exact Finset.disjoint_left.mp (compFinset_disjoint hne) (hrep ⟨i.val, hi⟩) (hij ▸ hrep ⟨j.val, hj⟩)
      have heq := hKinj hKi
      exact Fin.ext (congrArg (Fin.val : Fin 3 → ℕ) heq)
    · exact absurd (compFinset_subset (hrep ⟨i.val, hi⟩)) (hij ▸ hrhs_notF _)
    · exact absurd (compFinset_subset (hrep ⟨j.val, hj⟩)) (hij.symm ▸ hrhs_notF _)
    · have heq := hrhs_inj hij
      have hv : i.val - 3 = j.val - 3 := congrArg Fin.val heq
      exact Fin.ext (by omega)
  let walkCast : ∀ {u₁ u₂ v₁ v₂ : V}, u₁ = u₂ → v₁ = v₂ → G.Walk u₂ v₂ → G.Walk u₁ v₁ :=
    fun hu hv w => hu ▸ hv ▸ w
  have walkCast_mem_support : ∀ {u₁ u₂ v₁ v₂ : V} (hu : u₁ = u₂) (hv : v₁ = v₂)
      (w : G.Walk u₂ v₂) {z : V}, z ∈ (walkCast hu hv w).support → z ∈ w.support := by
    rintro u₁ _ v₁ _ rfl rfl w z hz; exact hz
  let mkW : ∀ i j : Fin 6, K33Graph.Adj i j → G.Walk (fFun i) (fFun j) := fun i j hij =>
    if hi : i.val < 3 then
      have hj : ¬ j.val < 3 := by
        intro hj'; apply hij; simp [hi, hj']
      have hfi : fFun i = rep ⟨i.val, hi⟩ := dif_pos hi
      have hfj : fFun j = rhs ⟨j.val - 3, by omega⟩ := dif_neg hj
      walkCast hfi hfj (wLR ⟨i.val, hi⟩ ⟨j.val - 3, by omega⟩)
    else
      have hj : j.val < 3 := by
        by_contra hj'; apply hij; simp [hi, hj']
      have hfi : fFun i = rhs ⟨i.val - 3, by omega⟩ := dif_neg hi
      have hfj : fFun j = rep ⟨j.val, hj⟩ := dif_pos hj
      walkCast hfi hfj (wLR ⟨j.val, hj⟩ ⟨i.val - 3, by omega⟩).reverse
  have hmkW_sup : ∀ i j (h : K33Graph.Adj i j) z, z ∈ (mkW i j h).support →
      (∃ hi : i.val < 3, z ∈ compFinset F (K ⟨i.val, hi⟩) ∨ z = fFun j) ∨
      (∃ hj : j.val < 3, z ∈ compFinset F (K ⟨j.val, hj⟩) ∨ z = fFun i) := by
    intro i j h z hz
    dsimp only [mkW] at hz
    by_cases hi : i.val < 3
    · rw [dif_pos hi] at hz
      left
      have hj : ¬ j.val < 3 := fun hj' => h (by simp [hi, hj'])
      have hfi : fFun i = rep ⟨i.val, hi⟩ := dif_pos hi
      have hfj : fFun j = rhs ⟨j.val - 3, by omega⟩ := dif_neg hj
      have hz' := walkCast_mem_support hfi hfj _ hz
      refine ⟨hi, ?_⟩
      rcases hwLR ⟨i.val, hi⟩ ⟨j.val - 3, by omega⟩ z hz' with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (h2.trans hfj.symm)
    · rw [dif_neg hi] at hz
      right
      have hj : j.val < 3 := by by_contra hj'; exact h (by simp [hi, hj'])
      have hfi : fFun i = rhs ⟨i.val - 3, by omega⟩ := dif_neg hi
      have hfj : fFun j = rep ⟨j.val, hj⟩ := dif_pos hj
      have hz' := walkCast_mem_support hfi hfj _ hz
      rw [Walk.support_reverse, List.mem_reverse] at hz'
      refine ⟨hj, ?_⟩
      rcases hwLR ⟨j.val, hj⟩ ⟨i.val - 3, by omega⟩ z hz' with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (h2.trans hfi.symm)
  have hD33 : DisjointDrawing K33Graph := by
    refine D.ofSubdivision ⟨fFun, hf_inj⟩ mkW ?_
    intro i₁ j₁ i₂ j₂ h₁ h₂ h1 h2 h3 h4 z hz1 hz2
    have hside : ∀ (x y : Fin 6) (h : K33Graph.Adj x y) (hx : x.val < 3),
        fFun y ∉ F := by
      intro x y h hx
      have hy : ¬ y.val < 3 := fun hy' => h (by simp [hx, hy'])
      have hfy : fFun y = rhs ⟨y.val - 3, by omega⟩ := dif_neg hy
      rw [hfy]; exact hrhs_notF _
    have hdisj_case : ∀ (l₁ r₁ l₂ r₂ : Fin 6) (hl1 : l₁.val < 3) (hl2 : l₂.val < 3),
        l₁ ≠ l₂ → r₁ ≠ r₂ → fFun r₁ ∉ F → fFun r₂ ∉ F →
        (z ∈ compFinset F (K ⟨l₁.val, hl1⟩) ∨ z = fFun r₁) →
        (z ∈ compFinset F (K ⟨l₂.val, hl2⟩) ∨ z = fFun r₂) → False := by
      intro l₁ r₁ l₂ r₂ hl1 hl2 hll hrr hr1 hr2 s1 s2
      rcases s1 with hK1 | rfl <;> rcases s2 with hK2 | h
      · have hKne : K ⟨l₁.val, hl1⟩ ≠ K ⟨l₂.val, hl2⟩ :=
          fun heq => hll (Fin.ext (congrArg (Fin.val : Fin 3 → ℕ) (hKinj heq)))
        exact Finset.disjoint_left.mp (compFinset_disjoint hKne) hK1 hK2
      · exact hr2 (h ▸ compFinset_subset hK1)
      · exact hr1 (compFinset_subset hK2)
      · exact hrr (hf_inj h)
    rcases hmkW_sup i₁ j₁ h₁ z hz1 with ⟨hi1, s1⟩ | ⟨hj1, s1⟩ <;>
      rcases hmkW_sup i₂ j₂ h₂ z hz2 with ⟨hi2, s2⟩ | ⟨hj2, s2⟩
    · exact hdisj_case i₁ j₁ i₂ j₂ hi1 hi2 h1 h4 (hside _ _ h₁ hi1) (hside _ _ h₂ hi2) s1 s2
    · exact hdisj_case i₁ j₁ j₂ i₂ hi1 hj2 h2 h3 (hside _ _ h₁ hi1) (hside _ _ h₂.symm hj2) s1 s2
    · exact hdisj_case j₁ i₁ i₂ j₂ hj1 hi2 h3 h2 (hside _ _ h₁.symm hj1) (hside _ _ h₂ hi2) s1 s2
    · exact hdisj_case j₁ i₁ j₂ i₂ hj1 hj2 h4 h1 (hside _ _ h₁.symm hj1) (hside _ _ h₂.symm hj2) s1 s2
  exact hK33.false hD33

/-- Subpath of a simple path `p` between any two distinct vertices in `p.support`. -/
lemma subpath_of_isPath {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b u v : V} (p : G.Walk a b) (hp : p.IsPath)
    (hu : u ∈ p.support) (hv : v ∈ p.support) :
    ∃ q : G.Walk u v, q.IsPath ∧ ∀ z ∈ q.support, z ∈ p.support := by
  by_cases hv_drop : v ∈ (p.dropUntil u hu).support
  · refine ⟨(p.dropUntil u hu).takeUntil v hv_drop, (hp.dropUntil hu).takeUntil hv_drop, fun z hz => ?_⟩
    exact Walk.support_dropUntil_subset_support p hu (Walk.support_takeUntil_subset_support _ hv_drop hz)
  · have hv_take : v ∈ (p.takeUntil u hu).support := by
      have hsup : p.support = (p.takeUntil u hu).support ++ (p.dropUntil u hu).support.tail := by
        conv_lhs => rw [← Walk.take_spec p hu]
        rw [Walk.support_append]
      rw [hsup, List.mem_append] at hv
      exact hv.resolve_right (fun h => hv_drop (List.mem_of_mem_tail h))
    refine ⟨((p.takeUntil u hu).dropUntil v hv_take).reverse,
      ((hp.takeUntil hu).dropUntil hv_take).reverse, fun z hz => ?_⟩
    rw [Walk.support_reverse, List.mem_reverse] at hz
    exact Walk.support_takeUntil_subset_support p hu (Walk.support_dropUntil_subset_support _ hv_take hz)

/-- A vertex of degree `≤ 1` inside `F` cannot be an internal vertex of a simple path inside `F`. -/
lemma not_mem_internal_of_deg_le_one {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {F : Finset V} {u v x : V}
    (p : G.Walk u v) (hp : p.IsPath) (hpsub : ∀ z ∈ p.support, z ∈ F)
    (hxu : x ≠ u) (hxv : x ≠ v) (hdeg : (F.filter (G.Adj x)).card ≤ 1) :
    x ∉ p.support := by
  intro hx
  let p1 := p.takeUntil x hx
  let p2 := p.dropUntil x hx
  cases hp2 : p2 with
  | nil => exact hxv rfl
  | cons hxb q2 =>
    rename_i b
    cases hp1r : p1.reverse with
    | nil => exact hxu rfl
    | cons hxa q1 =>
      rename_i a
      have ha_in : a ∈ p1.support := by
        have : a ∈ p1.reverse.support := by rw [hp1r]; simp
        rwa [Walk.support_reverse, List.mem_reverse] at this
      have hb_in : b ∈ p2.support.tail := by rw [hp2, Walk.support_cons, List.tail_cons]; exact q2.start_mem_support
      have hab : a ≠ b := by
        intro heq; subst heq
        have hnod := hp.support_nodup
        have hsup : p.support = p1.support ++ p2.support.tail := by
          conv_lhs => rw [← Walk.take_spec p hx]
          rw [Walk.support_append]
        rw [hsup, List.nodup_append] at hnod
        exact hnod.2.2 a ha_in a hb_in rfl
      have hsub2 : ({a, b} : Finset V) ⊆ F.filter (G.Adj x) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hpsub z (Walk.support_takeUntil_subset_support p hx ha_in), hxa⟩
        · exact Finset.mem_filter.mpr ⟨hpsub z (Walk.support_dropUntil_subset_support p hx (List.mem_of_mem_tail hb_in)), hxb⟩
      have hle := Finset.card_le_card hsub2
      rw [Finset.card_pair hab] at hle
      omega

/-- In an acyclic finset `F` whose vertices all lie on a simple path `p`, every vertex has degree `≤ 2` in `F`. -/
lemma deg_le_two_on_acyclic_path {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {F : Finset V} {x₁ x₂ : V}
    (p : G.Walk x₁ x₂) (hp : p.IsPath)
    (hFacyc : ∀ (u : V) (c : G.Walk u u), c.IsCycle → ∃ z ∈ c.support, z ∉ F)
    (hFeq : ∀ z ∈ F, z ∈ p.support) (hpsub : ∀ z ∈ p.support, z ∈ F)
    (v : V) (hv : v ∈ F) :
    (F.filter (G.Adj v)).card ≤ 2 := by
  have hvp : v ∈ p.support := hFeq v hv
  let p1 := p.takeUntil v hvp
  let p2 := p.dropUntil v hvp
  -- Every neighbor `w ∈ F` of `v` must be the first vertex of `p1.reverse` or `p2`!
  have hsub : ∃ S : Finset V, S.card ≤ 2 ∧ F.filter (G.Adj v) ⊆ S := by
    have hside : ∀ {y : V} (q : G.Walk v y), q.IsPath → (∀ z ∈ q.support, z ∈ F) →
        ∃ S : Finset V, S.card ≤ 1 ∧ (F.filter (fun w => G.Adj v w ∧ w ∈ q.support)) ⊆ S := by
      intro y q hq hqsub
      cases hq_eq : q with
      | nil =>
        refine ⟨∅, by simp, fun w hw => ?_⟩
        rw [Finset.mem_filter] at hw
        simp only [Walk.support_nil, List.mem_singleton] at hw
        exact absurd hw.2.2.symm (G.ne_of_adj hw.2.1)
      | cons hvu q' =>
        rename_i u₁
        refine ⟨{u₁}, by simp, fun w hw => ?_⟩
        rw [Finset.mem_filter] at hw
        rw [Finset.mem_singleton]
        by_contra hwu
        obtain ⟨hcyc, hcsub⟩ := cycle_of_path_back_edge hvu q' (hq_eq ▸ hq) hw.2.2 hw.2.1.symm hwu
        obtain ⟨z, hz, hznot⟩ := hFacyc w _ hcyc
        exact hznot (hqsub z (by rw [hq_eq]; exact hcsub z hz))
    obtain ⟨S1, hS1c, hS1⟩ := hside p1.reverse (hp.takeUntil hvp).reverse
      (fun z hz => hpsub z (Walk.support_takeUntil_subset_support p hvp (by simpa [Walk.support_reverse] using hz)))
    obtain ⟨S2, hS2c, hS2⟩ := hside p2 (hp.dropUntil hvp)
      (fun z hz => hpsub z (Walk.support_dropUntil_subset_support p hvp hz))
    refine ⟨S1 ∪ S2, (Finset.card_union_le _ _).trans (by omega), fun w hw => ?_⟩
    rw [Finset.mem_filter] at hw
    have hwp : w ∈ p.support := hFeq w hw.1
    have hsup : p.support = p1.support ++ p2.support.tail := by
      conv_lhs => rw [← Walk.take_spec p hvp]
      rw [Walk.support_append]
    rw [hsup, List.mem_append] at hwp
    rcases hwp with hw1 | hw2
    · apply Finset.mem_union_left
      exact hS1 (Finset.mem_filter.mpr ⟨hw.1, hw.2, by simpa [Walk.support_reverse] using hw1⟩)
    · apply Finset.mem_union_right
      exact hS2 (Finset.mem_filter.mpr ⟨hw.1, hw.2, List.mem_of_mem_tail hw2⟩)
  obtain ⟨S, hSc, hSsub⟩ := hsub
  exact (Finset.card_le_card hSsub).trans hSc

/-- If a connected acyclic finset `F` with `3 ≤ F.card` has only two leaves `{x₁, x₂}`,
then every vertex of `F` lies on the path `p` between `x₁` and `x₂`. -/
lemma tree_two_leaves_is_path {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {F : Finset V} {x₁ x₂ : V}
    (hx₁ : x₁ ∈ F) (hx₂ : x₂ ∈ F)
    (hFacyc : ∀ (u : V) (c : G.Walk u u), c.IsCycle → ∃ z ∈ c.support, z ∉ F)
    (hFconn : ∀ x ∈ F, ∀ y ∈ F, ∃ p : G.Walk x y, p.IsPath ∧ ∀ z ∈ p.support, z ∈ F)
    (hleaves : ∀ z ∈ F, (F.filter (G.Adj z)).card = 1 → z = x₁ ∨ z = x₂)
    (p : G.Walk x₁ x₂) (hp : p.IsPath) (hpsub : ∀ z ∈ p.support, z ∈ F) :
    ∀ z ∈ F, z ∈ p.support := by
  by_contra hnot
  push Not at hnot
  let Pset : Finset V := p.support.toFinset
  let R : Finset V := F \ Pset
  obtain ⟨z₀, hz₀F, hz₀p⟩ := hnot
  have hz₀R : z₀ ∈ R := Finset.mem_sdiff.mpr ⟨hz₀F, fun h => hz₀p (List.mem_toFinset.mp h)⟩
  let K := (G.induce (R : Set V)).connectedComponentMk ⟨z₀, hz₀R⟩
  let KV := compFinset R K
  have hKVsubR : KV ⊆ R := compFinset_subset
  have hKVsubF : KV ⊆ F := fun z hz => (Finset.mem_sdiff.mp (hKVsubR hz)).1
  have hKVdisjP : Disjoint KV Pset := by
    rw [Finset.disjoint_left]
    intro z hzK hzP
    exact (Finset.mem_sdiff.mp (hKVsubR hzK)).2 hzP
  -- First, `KV` has at least one edge to `Pset` (by connectivity of `F`)
  have hex_edge : ∃ w ∈ KV, ∃ u ∈ Pset, G.Adj w u := by
    obtain ⟨q, _, hqsub⟩ := hFconn z₀ hz₀F x₁ hx₁
    have hz₀K : z₀ ∈ KV := mem_compFinset_iff.mpr ⟨hz₀R, rfl⟩
    have hx₁_notK : x₁ ∉ KV := fun h => Finset.disjoint_left.mp hKVdisjP h (List.mem_toFinset.mpr p.start_mem_support)
    have hexit : ∀ {a b : V} (w : G.Walk a b), (∀ z ∈ w.support, z ∈ F) → a ∈ KV → b ∉ KV →
        ∃ x ∈ KV, ∃ u ∈ Pset, G.Adj x u := by
      intro a b w
      induction w with
      | nil => intro _ ha hb; exact absurd ha hb
      | cons hab w' ih =>
        rename_i a m b'
        intro hwsub ha hb
        by_cases hmK : m ∈ KV
        · exact ih (fun z hz => hwsub z (List.mem_cons_of_mem _ hz)) hmK hb
        · by_cases hmP : m ∈ Pset
          · exact ⟨a, ha, m, hmP, hab⟩
          · have hmR : m ∈ R := Finset.mem_sdiff.mpr ⟨hwsub m (by simp), hmP⟩
            exact absurd (compFinset_closed_adj ha hmR hab) hmK
    exact hexit q hqsub hz₀K hx₁_notK
  -- Second, `KV` has AT MOST ONE edge `(w, u)` to `Pset` (by acyclicity of `F`)
  have huniq_edge : ∀ w₁ ∈ KV, ∀ u₁ ∈ Pset, G.Adj w₁ u₁ →
      ∀ w₂ ∈ KV, ∀ u₂ ∈ Pset, G.Adj w₂ u₂ → w₁ = w₂ ∧ u₁ = u₂ := by
    intro w₁ hw₁ u₁ hu₁ h1 w₂ hw₂ u₂ hu₂ h2
    by_contra hne
    have hdisj_walk : ∀ (qK : G.Walk w₁ w₂) (qP : G.Walk u₂ u₁),
        qK.IsPath → qP.IsPath → (∀ z ∈ qK.support, z ∈ KV) → (∀ z ∈ qP.support, z ∈ Pset) →
        False := by
      intro qK qP hqK hqP hqKsub hqPsub
      have hjoin : (qK.append (Walk.cons h2 qP)).IsPath := by
        rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append]
        refine ⟨hqK.support_nodup, hqP.support_nodup, fun a ha b hb heq => ?_⟩
        subst heq
        exact Finset.disjoint_left.mp hKVdisjP (hqKsub a ha) (hqPsub a hb)
      have hnot_e : s(u₁, w₁) ∉ (qK.append (Walk.cons h2 qP)).edges := by
        rw [Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons]
        rintro (hK | heq | hP)
        · exact Finset.disjoint_left.mp hKVdisjP (hqKsub u₁ (Walk.fst_mem_support_of_mem_edges qK hK)) hu₁
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨h_eq1, h_eq2⟩
          · exact Finset.disjoint_left.mp hKVdisjP hw₂ hu₁
          · exact hne ⟨h_eq2, h_eq1⟩
        · exact Finset.disjoint_left.mp hKVdisjP hw₁ (hqPsub w₁ (Walk.snd_mem_support_of_mem_edges qP hP))
      have hcyc : (Walk.cons h1.symm (qK.append (Walk.cons h2 qP))).IsCycle :=
        isCycle_cons_of_isPath hjoin h1.symm hnot_e
      obtain ⟨z, hz, hznot⟩ := hFacyc u₁ _ hcyc
      apply hznot
      simp only [Walk.support_cons, Walk.support_append, List.tail_cons, List.mem_cons, List.mem_append] at hz
      rcases hz with rfl | h1' | h2'
      · exact hpsub z (List.mem_toFinset.mp hu₁)
      · exact hKVsubF (hqKsub z h1')
      · exact hpsub z (List.mem_toFinset.mp (hqPsub z h2'))
    obtain ⟨qK, hqK, hqKsub⟩ := compFinset_connected w₁ hw₁ w₂ hw₂
    obtain ⟨qP, hqP, hqPsub⟩ := subpath_of_isPath p hp (List.mem_toFinset.mp hu₂) (List.mem_toFinset.mp hu₁)
    exact hdisj_walk qK qP hqK hqP hqKsub (fun z hz => List.mem_toFinset.mpr (hqPsub z hz))
  obtain ⟨w₀, hw₀, u₀, hu₀, hwu₀⟩ := hex_edge
  -- Now find a leaf of `F` inside `KV` (impossible since all leaves of `F` are in `{x₁, x₂} ⊆ Pset`)!
  have hnot_leaf : ∀ z ∈ KV, (F.filter (G.Adj z)).card ≠ 1 := by
    intro z hz h1
    rcases hleaves z (hKVsubF hz) h1 with rfl | rfl
    · exact Finset.disjoint_left.mp hKVdisjP hz (List.mem_toFinset.mpr p.start_mem_support)
    · exact Finset.disjoint_left.mp hKVdisjP hz (List.mem_toFinset.mpr p.end_mem_support)
  by_cases hK1 : KV.card = 1
  · obtain ⟨z, hKeq⟩ := Finset.card_eq_one.mp hK1
    have hzK : z ∈ KV := by rw [hKeq]; exact Finset.mem_singleton_self z
    have hzw : z = w₀ := by have := hw₀; rw [hKeq, Finset.mem_singleton] at this; exact this.symm
    subst hzw
    have hsub : F.filter (G.Adj z) = {u₀} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hyF, hzy⟩
        by_cases hyP : y ∈ Pset
        · exact (huniq_edge z hzK u₀ hu₀ hwu₀ z hzK y hyP hzy).2.symm
        · have hyR : y ∈ R := Finset.mem_sdiff.mpr ⟨hyF, hyP⟩
          have hyK : y ∈ KV := compFinset_closed_adj hzK hyR hzy
          rw [hKeq, Finset.mem_singleton] at hyK
          exact absurd hyK.symm (G.ne_of_adj hzy)
      · rintro rfl
        exact ⟨hpsub y (List.mem_toFinset.mp hu₀), hwu₀⟩
    exact hnot_leaf z hzK (by rw [hsub, Finset.card_singleton])
  · have hK2 : 2 ≤ KV.card := by
      have hpos : 0 < KV.card := Finset.card_pos.mpr (compFinset_nonempty K)
      omega
    have hKacyc : ∀ (u : V) (c : G.Walk u u), c.IsCycle → ∃ z ∈ c.support, z ∉ KV := fun u c hc => by
      obtain ⟨z, hz, hzF⟩ := hFacyc u c hc
      exact ⟨z, hz, fun hzK => hzF (hKVsubF hzK)⟩
    obtain ⟨z₁, hz₁, z₂, hz₂, hz12, hd1, hd2⟩ :=
      exists_two_leaves_of_acyclic_connected hK2 hKacyc compFinset_connected
    -- At least one of `z₁, z₂` is ≠ `w₀`, hence has NO neighbor in `Pset`, so its degree in `F` is `1`!
    have hex_z : ∃ z ∈ KV, z ≠ w₀ ∧ (KV.filter (G.Adj z)).card = 1 := by
      by_cases h1 : z₁ = w₀
      · exact ⟨z₂, hz₂, h1 ▸ hz12.symm, hd2⟩
      · exact ⟨z₁, hz₁, h1, hd1⟩
    obtain ⟨z, hzK, hzw, hdz⟩ := hex_z
    have hFeqK : F.filter (G.Adj z) = KV.filter (G.Adj z) := by
      ext y
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hyF, hzy⟩
        by_cases hyP : y ∈ Pset
        · exact absurd (huniq_edge w₀ hw₀ u₀ hu₀ hwu₀ z hzK y hyP hzy).1.symm hzw
        · exact ⟨compFinset_closed_adj hzK (Finset.mem_sdiff.mpr ⟨hyF, hyP⟩) hzy, hzy⟩
      · rintro ⟨hyK, hzy⟩
        exact ⟨hKVsubF hyK, hzy⟩
    exact hnot_leaf z hzK (by rw [hFeqK, hdz])

/-- Two components case of `L = 3`. -/
private lemma two_comps_contradiction {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hnd : NoDisjointCycles G)
    (hdeg3 : ∀ v : V, 3 ≤ (Finset.univ.filter (G.Adj v)).card)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hFcard3 : 3 ≤ (Finset.univ \ ({a, b, c} : Finset V)).card)
    (hFacyc : ∀ (u : V) (w : G.Walk u u), w.IsCycle → ∃ z ∈ w.support, z ∉ (Finset.univ \ ({a, b, c} : Finset V)))
    (K₁ K₂ : (G.induce ((Finset.univ \ ({a, b, c} : Finset V) : Finset V) : Set V)).ConnectedComponent)
    (hK12 : K₁ ≠ K₂)
    (hallK : ∀ K : (G.induce ((Finset.univ \ ({a, b, c} : Finset V) : Finset V) : Set V)).ConnectedComponent,
      K = K₁ ∨ K = K₂)
    (hsee : ∀ K : (G.induce ((Finset.univ \ ({a, b, c} : Finset V) : Finset V) : Set V)).ConnectedComponent,
      (∃ x ∈ compFinset (Finset.univ \ {a, b, c}) K, G.Adj x a) ∧
      (∃ x ∈ compFinset (Finset.univ \ {a, b, c}) K, G.Adj x b) ∧
      (∃ x ∈ compFinset (Finset.univ \ {a, b, c}) K, G.Adj x c)) : False := by
  let C : Finset V := {a, b, c}
  let F : Finset V := Finset.univ \ C
  have hcover : F ⊆ compFinset F K₁ ∪ compFinset F K₂ := by
    intro z hz
    rcases hallK ((G.induce (F : Set V)).connectedComponentMk ⟨z, hz⟩) with h1 | h2
    · exact Finset.mem_union_left _ (mem_compFinset_iff.mpr ⟨hz, h1⟩)
    · exact Finset.mem_union_right _ (mem_compFinset_iff.mpr ⟨hz, h2⟩)
  have hsum_card : 3 ≤ (compFinset F K₁).card + (compFinset F K₂).card :=
    hFcard3.trans ((Finset.card_le_card hcover).trans (Finset.card_union_le _ _))
  have solve_wlog : ∀ (A B : (G.induce (F : Set V)).ConnectedComponent),
      A ≠ B → 2 ≤ (compFinset F A).card → False := by
    intro A B hAB hA2
    let AV := compFinset F A
    let BV := compFinset F B
    have hABdisj : Disjoint AV BV := compFinset_disjoint hAB
    have hAacyc : ∀ (u : V) (w : G.Walk u u), w.IsCycle → ∃ z ∈ w.support, z ∉ AV := fun u w hw => by
      obtain ⟨z, hz, hzF⟩ := hFacyc u w hw
      exact ⟨z, hz, fun hzA => hzF (compFinset_subset hzA)⟩
    obtain ⟨x₁, hx₁, x₂, hx₂, hx12, hd1, hd2⟩ :=
      exists_two_leaves_of_acyclic_connected hA2 hAacyc compFinset_connected
    have hNC2 : ∀ x ∈ AV, (AV.filter (G.Adj x)).card = 1 → 2 ≤ (C.filter (G.Adj x)).card := by
      intro x hxA hdx
      have hsub : Finset.univ.filter (G.Adj x) ⊆ AV.filter (G.Adj x) ∪ C.filter (G.Adj x) := by
        intro z hz
        rw [Finset.mem_filter] at hz
        by_cases hzC : z ∈ C
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzC, hz.2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨compFinset_closed_adj hxA (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzC⟩) hz.2, hz.2⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h3 := hdeg3 x
      omega
    have h1 := hNC2 x₁ hx₁ hd1
    have h2 := hNC2 x₂ hx₂ hd2
    have hCcard3 : C.card = 3 := by
      dsimp only [C]
      rw [Finset.card_insert_of_notMem, Finset.card_pair (G.ne_of_adj hbc)]
      simp [G.ne_of_adj hab, (G.ne_of_adj hca).symm]
    have hinter_ne : (C.filter (G.Adj x₁) ∩ C.filter (G.Adj x₂)).Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      have hdisj : Disjoint (C.filter (G.Adj x₁)) (C.filter (G.Adj x₂)) := Finset.disjoint_iff_inter_eq_empty.mpr hem
      have hun : C.filter (G.Adj x₁) ∪ C.filter (G.Adj x₂) ⊆ C :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hle := Finset.card_le_card hun
      rw [Finset.card_union_of_disjoint hdisj] at hle
      omega
    obtain ⟨u, hu⟩ := hinter_ne
    rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hu
    obtain ⟨⟨huC, hx₁u⟩, ⟨_, hx₂u⟩⟩ := hu
    obtain ⟨p₁, hp₁, hp₁sub⟩ := compFinset_connected x₁ hx₁ x₂ hx₂
    have hunotA : u ∉ p₁.support := fun h => (Finset.mem_sdiff.mp (compFinset_subset (hp₁sub u h))).2 huC
    let c₁ : G.Walk x₂ x₂ := Walk.cons hx₂u (Walk.cons hx₁u.symm p₁)
    obtain ⟨hc₁, _, hc₁sub⟩ := cycle_of_path_and_vertex p₁ hp₁ hx12 hunotA hx₁u.symm hx₂u
    -- Now pick the OTHER two vertices `{v, w} = C \ {u}` and build a cycle in `BV ∪ {v, w}`!
    have hex_vw : ∃ v w : V, v ∈ C ∧ w ∈ C ∧ v ≠ u ∧ w ≠ u ∧ G.Adj v w ∧
        (∃ yv ∈ BV, G.Adj yv v) ∧ (∃ yw ∈ BV, G.Adj yw w) := by
      have hs := hsee B
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at huC
      rcases huC with rfl | rfl | rfl
      · exact ⟨b, c, by simp [C], by simp [C], (G.ne_of_adj hab).symm, G.ne_of_adj hca, hbc, hs.2.1, hs.2.2⟩
      · exact ⟨a, c, by simp [C], by simp [C], G.ne_of_adj hab, (G.ne_of_adj hbc).symm, hca.symm, hs.1, hs.2.2⟩
      · exact ⟨a, b, by simp [C], by simp [C], (G.ne_of_adj hca).symm, G.ne_of_adj hbc, hab, hs.1, hs.2.1⟩
    obtain ⟨v, w, hvC, hwC, hvu, hwu, hvw, ⟨yv, hyvB, hyv⟩, ⟨yw, hywB, hyw⟩⟩ := hex_vw
    obtain ⟨p₂, hp₂, hp₂sub⟩ := compFinset_connected yv hyvB yw hywB
    have hvnotB : v ∉ p₂.support := fun h => (Finset.mem_sdiff.mp (compFinset_subset (hp₂sub v h))).2 hvC
    have hwnotB : w ∉ p₂.support := fun h => (Finset.mem_sdiff.mp (compFinset_subset (hp₂sub w h))).2 hwC
    obtain ⟨c₂, hc₂, _, hc₂sub⟩ := cycle_of_path_and_edge p₂ hp₂ hvw hyv.symm hyw hvnotB hwnotB
    obtain ⟨z, hz1, hz2⟩ := hnd _ _ c₁ c₂ hc₁ hc₂
    rcases hc₁sub z hz1 with rfl | hz1' <;> rcases hc₂sub z hz2 with h | h | hz2'
    · exact hvu h.symm
    · exact hwu h.symm
    · exact (Finset.mem_sdiff.mp (compFinset_subset (hp₂sub z hz2'))).2 huC
    · exact (Finset.mem_sdiff.mp (compFinset_subset (hp₁sub z hz1'))).2 (h ▸ hvC)
    · exact (Finset.mem_sdiff.mp (compFinset_subset (hp₁sub z hz1'))).2 (h ▸ hwC)
    · exact Finset.disjoint_left.mp hABdisj (hp₁sub z hz1') (hp₂sub z hz2')
  by_cases h1 : 2 ≤ (compFinset F K₁).card
  · exact solve_wlog K₁ K₂ hK12 h1
  · exact solve_wlog K₂ K₁ hK12.symm (by omega)

/-- Single-tree case of `L = 3` (when `G - {a, b, c}` is connected). -/
private lemma single_tree_contradiction {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hnd : NoDisjointCycles G)
    (hdeg3 : ∀ v : V, 3 ≤ (Finset.univ.filter (G.Adj v)).card)
    (hfvs3 : ∀ X : Finset V, X.card ≤ 2 →
      ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ ∀ z ∈ c.support, z ∉ X)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hFcard3 : 3 ≤ (Finset.univ \ ({a, b, c} : Finset V)).card)
    (hFacyc : ∀ (u : V) (w : G.Walk u u), w.IsCycle → ∃ z ∈ w.support, z ∉ (Finset.univ \ ({a, b, c} : Finset V)))
    (hFconn : ∀ x ∈ (Finset.univ \ ({a, b, c} : Finset V)), ∀ y ∈ (Finset.univ \ ({a, b, c} : Finset V)),
      ∃ p : G.Walk x y, p.IsPath ∧ ∀ z ∈ p.support, z ∈ (Finset.univ \ ({a, b, c} : Finset V))) : False := by
  let C : Finset V := {a, b, c}
  let F : Finset V := Finset.univ \ C
  have hFcard3' : 3 ≤ F.card := hFcard3
  have hFacyc' : ∀ (u : V) (w : G.Walk u u), w.IsCycle → ∃ z ∈ w.support, z ∉ F := hFacyc
  have hFconn' : ∀ x ∈ F, ∀ y ∈ F, ∃ p : G.Walk x y, p.IsPath ∧ ∀ z ∈ p.support, z ∈ F := hFconn
  have habn : a ≠ b := G.ne_of_adj hab
  have hbcn : b ≠ c := G.ne_of_adj hbc
  have hcan : c ≠ a := G.ne_of_adj hca
  have hCcard : C.card = 3 := by
    dsimp only [C]
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbcn]
    simp [habn, hcan.symm]
  have hCadj : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v := by
    intro u hu v hv huv
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    all_goals
      first | exact absurd rfl huv | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hca | exact hca.symm
  let LF : Finset V := F.filter (fun x => (F.filter (G.Adj x)).card = 1)
  have hleaf_NC2 : ∀ x ∈ LF, 2 ≤ (C.filter (G.Adj x)).card := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hsub : Finset.univ.filter (G.Adj x) ⊆ F.filter (G.Adj x) ∪ C.filter (G.Adj x) := by
      intro z hz
      rw [Finset.mem_filter] at hz
      by_cases hzC : z ∈ C
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzC, hz.2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzC⟩, hz.2⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h3 := hdeg3 x
    omega
  -- Common killer: no two distinct leaves `x₁ ≠ x₂` can have the exact same 2-element `N_C`
  have no_two_same_pair : ∀ (u v : V) (huv : u ≠ v),
      ∀ x₁ ∈ LF, ∀ x₂ ∈ LF, x₁ ≠ x₂ →
        C.filter (G.Adj x₁) = {u, v} → C.filter (G.Adj x₂) = {u, v} → False := by
    intro u v huv x₁ hx₁ x₂ hx₂ hx12 hN1 hN2
    rw [Finset.mem_filter] at hx₁ hx₂
    have h1u : G.Adj x₁ u := (Finset.mem_filter.mp (hN1 ▸ Finset.mem_insert_self u {v})).2
    have h1v : G.Adj x₁ v := (Finset.mem_filter.mp (hN1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).2
    have h2u : G.Adj x₂ u := (Finset.mem_filter.mp (hN2 ▸ Finset.mem_insert_self u {v})).2
    have h2v : G.Adj x₂ v := (Finset.mem_filter.mp (hN2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).2
    obtain ⟨c4, hc4, hc4sub⟩ := cycle_four huv hx12 h1u.symm h1v h2v.symm h2u
    obtain ⟨u', c', hc', hc'out⟩ := hfvs3 {u, v} Finset.card_le_two
    let S : Finset V := Finset.univ \ {u, v}
    have hc'S : ∀ z ∈ c'.support, z ∈ S := fun z hz => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc'out z hz⟩
    have hdegS : ∀ x ∈ F, (F.filter (G.Adj x)).card = 1 → C.filter (G.Adj x) = {u, v} →
        (S.filter (G.Adj x)).card ≤ 1 := by
      intro x _ hdx hNx
      have hsub : S.filter (G.Adj x) ⊆ F.filter (G.Adj x) := by
        intro z hz
        rw [Finset.mem_filter] at hz ⊢
        by_cases hzC : z ∈ C
        · exact absurd (hNx ▸ Finset.mem_filter.mpr ⟨hzC, hz.2⟩) (Finset.mem_sdiff.mp hz.1).2
        · exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzC⟩, hz.2⟩
      exact (Finset.card_le_card hsub).trans (by omega)
    have hx1_not := not_mem_cycle_of_deg_le_one hc' hc'S (hdegS x₁ hx₁.1 hx₁.2 hN1)
    have hx2_not := not_mem_cycle_of_deg_le_one hc' hc'S (hdegS x₂ hx₂.1 hx₂.2 hN2)
    obtain ⟨z, hz1, hz2⟩ := hnd x₂ u' c4 c' hc4 hc'
    have hzin := hc4sub z hz1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hzin
    rcases hzin with rfl | rfl | rfl | rfl
    · exact hc'out z hz2 (Finset.mem_insert_self z {v})
    · exact hc'out z hz2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
    · exact hx1_not hz2
    · exact hx2_not hz2
  -- Helper for 3 leaves: if leaf `i` sees `{u, v}` and distinct leaves `j, k` both see `w` (`{u,v,w} = C`)
  have kill_leaf_split : ∀ (i j k u v w : V),
      i ∈ LF → j ∈ LF → k ∈ LF → i ≠ j → i ≠ k → j ≠ k →
      u ∈ C → v ∈ C → w ∈ C → u ≠ v → u ≠ w → v ≠ w →
      G.Adj i u → G.Adj i v → G.Adj j w → G.Adj k w → False := by
    intro i j k u v w hi hj hk hij hik hjk huC hvC hwC huv huw hvw hiu hiv hjw hkw
    rw [Finset.mem_filter] at hi hj hk
    obtain ⟨c1, hc1, _, hc1sub⟩ := cycle_three (hCadj u huC v hvC huv) hiu.symm hiv
    obtain ⟨p, hp, hpsub⟩ := hFconn' j hj.1 k hk.1
    have hi_not_p : i ∉ p.support :=
      not_mem_internal_of_deg_le_one p hp hpsub hij hik (le_of_eq hi.2)
    have hw_not_p : w ∉ p.support := fun h => (Finset.mem_sdiff.mp (hpsub w h)).2 hwC
    let c2 : G.Walk k k := Walk.cons hkw (Walk.cons hjw.symm p)
    obtain ⟨hc2, _, hc2sub⟩ := cycle_of_path_and_vertex p hp hjk hw_not_p hjw.symm hkw
    obtain ⟨z, hz1, hz2⟩ := hnd _ _ c1 c2 hc1 hc2
    rcases hc1sub z hz1 with rfl | rfl | rfl <;> rcases hc2sub z hz2 with h | hzp
    · exact huw h
    · exact (Finset.mem_sdiff.mp (hpsub z hzp)).2 huC
    · exact hvw h
    · exact (Finset.mem_sdiff.mp (hpsub z hzp)).2 hvC
    · exact (Finset.mem_sdiff.mp hi.1).2 (h ▸ hwC)
    · exact hi_not_p hzp
  by_cases hLF3 : 3 ≤ LF.card
  · obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, h12, h13, h23⟩ := Finset.two_lt_card.mp (by omega : 2 < LF.card)
    have hex_split : ∀ (y₁ y₂ y₃ : V), y₁ ∈ LF → y₂ ∈ LF → y₃ ∈ LF →
        y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ → C.filter (G.Adj y₁) = C → False := by
      intro y₁ y₂ y₃ hy₁ hy₂ hy₃ h12' h13' h23' hfull
      have h2 := hleaf_NC2 y₂ hy₂
      have h3 := hleaf_NC2 y₃ hy₃
      have hinter : (C.filter (G.Adj y₂) ∩ C.filter (G.Adj y₃)).Nonempty := by
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty] at hem
        have hle := Finset.card_le_card (Finset.union_subset (Finset.filter_subset (G.Adj y₂) C) (Finset.filter_subset (G.Adj y₃) C))
        rw [Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hem)] at hle
        omega
      obtain ⟨w, hw⟩ := hinter
      rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hw
      have h1a : G.Adj y₁ a := (Finset.mem_filter.mp (by rw [hfull]; simp [C])).2
      have h1b : G.Adj y₁ b := (Finset.mem_filter.mp (by rw [hfull]; simp [C])).2
      have h1c : G.Adj y₁ c := (Finset.mem_filter.mp (by rw [hfull]; simp [C])).2
      have hwC := hw.1.1
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hwC
      rcases hwC with hw_eq | hw_eq | hw_eq
      · rw [hw_eq] at hw
        exact kill_leaf_split y₁ y₂ y₃ b c a hy₁ hy₂ hy₃ h12' h13' h23'
          (by simp [C]) (by simp [C]) (by simp [C]) hbcn habn.symm hcan h1b h1c hw.1.2 hw.2.2
      · rw [hw_eq] at hw
        exact kill_leaf_split y₁ y₂ y₃ a c b hy₁ hy₂ hy₃ h12' h13' h23'
          (by simp [C]) (by simp [C]) (by simp [C]) hcan.symm habn hbcn.symm h1a h1c hw.1.2 hw.2.2
      · rw [hw_eq] at hw
        exact kill_leaf_split y₁ y₂ y₃ a b c hy₁ hy₂ hy₃ h12' h13' h23'
          (by simp [C]) (by simp [C]) (by simp [C]) habn hcan.symm hbcn h1a h1b hw.1.2 hw.2.2
    -- If any of `x₁, x₂, x₃` sees all 3 of `C`, `hex_split` kills it!
    by_cases hfull1 : C.filter (G.Adj x₁) = C
    · exact hex_split x₁ x₂ x₃ hx₁ hx₂ hx₃ h12 h13 h23 hfull1
    by_cases hfull2 : C.filter (G.Adj x₂) = C
    · exact hex_split x₂ x₁ x₃ hx₂ hx₁ hx₃ h12.symm h23 h13 hfull2
    by_cases hfull3 : C.filter (G.Adj x₃) = C
    · exact hex_split x₃ x₁ x₂ hx₃ hx₁ hx₂ h13.symm h23.symm h12 hfull3
    -- Otherwise all three `N_C(x_i)` are 2-subsets of `{a, b, c}`!
    have h2sub : ∀ x ∈ LF, C.filter (G.Adj x) ≠ C →
        C.filter (G.Adj x) = {a, b} ∨ C.filter (G.Adj x) = {b, c} ∨ C.filter (G.Adj x) = {a, c} := by
      intro x hx hne
      have hge2 := hleaf_NC2 x hx
      have hlt3 : (C.filter (G.Adj x)).card < 3 := by
        have hle := Finset.card_le_card (Finset.filter_subset (G.Adj x) C)
        by_contra hge3
        exact hne (Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega))
      have hcard2 : (C.filter (G.Adj x)).card = 2 := by omega
      have hmiss : (C \ C.filter (G.Adj x)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hem
        have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hem)
        omega
      obtain ⟨w, hw⟩ := hmiss
      rw [Finset.mem_sdiff] at hw
      have hsub_er : C.filter (G.Adj x) ⊆ C.erase w := by
        intro z hz
        exact Finset.mem_erase.mpr ⟨fun h => hw.2 (h ▸ hz), (Finset.mem_filter.mp hz).1⟩
      have heq_er : C.filter (G.Adj x) = C.erase w :=
        Finset.eq_of_subset_of_card_le hsub_er (by rw [Finset.card_erase_of_mem hw.1, hCcard]; omega)
      have hwC := hw.1
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hwC
      rcases hwC with rfl | rfl | rfl
      · right; left; rw [heq_er]; ext z
        simp only [C, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, rfl | rfl | rfl⟩
          · exact absurd rfl h1
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨habn.symm, Or.inr (Or.inl rfl)⟩
          · exact ⟨hcan, Or.inr (Or.inr rfl)⟩
      · right; right; rw [heq_er]; ext z
        simp only [C, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exact absurd rfl h1
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨habn, Or.inl rfl⟩
          · exact ⟨hbcn.symm, Or.inr (Or.inr rfl)⟩
      · left; rw [heq_er]; ext z
        simp only [C, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd rfl h1
        · rintro (rfl | rfl)
          · exact ⟨hcan.symm, Or.inl rfl⟩
          · exact ⟨hbcn, Or.inr (Or.inl rfl)⟩
    have h1_ := h2sub x₁ hx₁ hfull1
    have h2_ := h2sub x₂ hx₂ hfull2
    have h3_ := h2sub x₃ hx₃ hfull3
    -- Either two are equal (`no_two_same_pair`), or all three are `{a,b}, {b,c}, {a,c}` (`kill_leaf_split`)!
    have adj_of_eq : ∀ {x u v : V}, C.filter (G.Adj x) = {u, v} → G.Adj x u ∧ G.Adj x v := fun h =>
      ⟨(Finset.mem_filter.mp (h ▸ Finset.mem_insert_self _ _)).2,
       (Finset.mem_filter.mp (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2⟩
    rcases h1_ with s1 | s1 | s1 <;> rcases h2_ with s2 | s2 | s2 <;> rcases h3_ with s3 | s3 | s3
    all_goals first
      | exact no_two_same_pair a b habn x₁ hx₁ x₂ hx₂ h12 s1 s2
      | exact no_two_same_pair a b habn x₁ hx₁ x₃ hx₃ h13 s1 s3
      | exact no_two_same_pair a b habn x₂ hx₂ x₃ hx₃ h23 s2 s3
      | exact no_two_same_pair b c hbcn x₁ hx₁ x₂ hx₂ h12 s1 s2
      | exact no_two_same_pair b c hbcn x₁ hx₁ x₃ hx₃ h13 s1 s3
      | exact no_two_same_pair b c hbcn x₂ hx₂ x₃ hx₃ h23 s2 s3
      | exact no_two_same_pair a c hcan.symm x₁ hx₁ x₂ hx₂ h12 s1 s2
      | exact no_two_same_pair a c hcan.symm x₁ hx₁ x₃ hx₃ h13 s1 s3
      | exact no_two_same_pair a c hcan.symm x₂ hx₂ x₃ hx₃ h23 s2 s3
      | (have ha1 := adj_of_eq s1; have ha2 := adj_of_eq s2; have ha3 := adj_of_eq s3;
         first
         | exact kill_leaf_split x₁ x₂ x₃ a b c hx₁ hx₂ hx₃ h12 h13 h23
             (by simp [C]) (by simp [C]) (by simp [C]) habn hcan.symm hbcn ha1.1 ha1.2 ha2.2 ha3.2
         | exact kill_leaf_split x₂ x₁ x₃ a b c hx₂ hx₁ hx₃ h12.symm h23 h13
             (by simp [C]) (by simp [C]) (by simp [C]) habn hcan.symm hbcn ha2.1 ha2.2 ha1.2 ha3.2
         | exact kill_leaf_split x₃ x₁ x₂ a b c hx₃ hx₁ hx₂ h13.symm h23.symm h12
             (by simp [C]) (by simp [C]) (by simp [C]) habn hcan.symm hbcn ha3.1 ha3.2 ha1.2 ha2.2)
  · -- `LF.card = 2`, so `F` is a path `p : G.Walk x₁ x₂`!
    obtain ⟨x₁, hx₁, x₂, hx₂, hx12, hd1, hd2⟩ :=
      exists_two_leaves_of_acyclic_connected (by omega : 2 ≤ F.card) hFacyc' hFconn'
    have hx₁LF : x₁ ∈ LF := Finset.mem_filter.mpr ⟨hx₁, hd1⟩
    have hx₂LF : x₂ ∈ LF := Finset.mem_filter.mpr ⟨hx₂, hd2⟩
    have hLF_eq : LF = {x₁, x₂} := by
      have hsub : ({x₁, x₂} : Finset V) ⊆ LF := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact hx₁LF; exact hx₂LF
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hx12]; omega)).symm
    have hleaves : ∀ z ∈ F, (F.filter (G.Adj z)).card = 1 → z = x₁ ∨ z = x₂ := by
      intro z hzF hdz
      have hzLF : z ∈ LF := Finset.mem_filter.mpr ⟨hzF, hdz⟩
      rw [hLF_eq, Finset.mem_insert, Finset.mem_singleton] at hzLF
      exact hzLF
    obtain ⟨p, hp, hpsub⟩ := hFconn' x₁ hx₁ x₂ hx₂
    have hFeq : ∀ z ∈ F, z ∈ p.support := tree_two_leaves_is_path hx₁ hx₂ hFacyc' hFconn' hleaves p hp hpsub
    -- Subcase A: one of `x₁, x₂` sees all 3 of `C`!
    have kill_full_end : ∀ (y₁ y₂ : V) (q : G.Walk y₁ y₂),
        y₁ ∈ LF → y₂ ∈ LF → y₁ ≠ y₂ → q.IsPath →
        (∀ z ∈ F, z ∈ q.support) → (∀ z ∈ q.support, z ∈ F) →
        C.filter (G.Adj y₂) = C → False := by
      intro y₁ y₂ q hy₁ hy₂ hy12 hq hqall hqsub hfull
      have h2_1 := hleaf_NC2 y₁ hy₁
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (C.filter (G.Adj y₁)).card)
      rw [Finset.mem_filter] at hu hv
      have hex_w : ∃ w ∈ C, w ≠ u ∧ w ≠ v := by
        have hne : (C \ {u, v}).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro hem
          have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hem)
          rw [Finset.card_pair huv] at hle; omega
        obtain ⟨w, hw⟩ := hne
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        exact ⟨w, hw.1, hw.2.1, hw.2.2⟩
      obtain ⟨w, hwC, hwu, hwv⟩ := hex_w
      have h2u : G.Adj y₂ u := (Finset.mem_filter.mp (by rw [hfull]; exact hu.1)).2
      have h2v : G.Adj y₂ v := (Finset.mem_filter.mp (by rw [hfull]; exact hv.1)).2
      have h2w : G.Adj y₂ w := (Finset.mem_filter.mp (by rw [hfull]; exact hwC)).2
      cases hq_eq : q with
      | nil => exact hy12 rfl
      | cons hy1v2 q' =>
        rename_i v₂
        have hv₂F : v₂ ∈ F := hqsub v₂ (by rw [hq_eq]; simp)
        have hv₂_ne1 : v₂ ≠ y₁ := (G.ne_of_adj hy1v2).symm
        have hv₂_ne2 : v₂ ≠ y₂ := by
          intro heq; subst heq
          have hq'nil : q' = .nil := by
            cases hq' : q' with
            | nil => rfl
            | cons _ _ =>
              have hnod := hq.support_nodup
              rw [hq_eq, hq', Walk.support_cons, Walk.support_cons, List.nodup_cons, List.nodup_cons] at hnod
              exact absurd (Walk.end_mem_support _) hnod.2.1
          have hFsub2 : F ⊆ {y₁, v₂} := by
            intro z hz
            have hzq := hqall z hz
            rw [hq_eq, hq'nil] at hzq
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzq
            simp only [Finset.mem_insert, Finset.mem_singleton]; exact hzq
          have hle := (Finset.card_le_card hFsub2).trans Finset.card_le_two
          omega
        -- `v₂` has `deg_F(v₂) ≤ 2`, hence has a neighbor in `C = {u, v, w}`!
        have hv₂degF : (F.filter (G.Adj v₂)).card ≤ 2 :=
          deg_le_two_on_acyclic_path q hq hFacyc' hqall hqsub v₂ hv₂F
        have hv₂Cpos : 0 < (C.filter (G.Adj v₂)).card := by
          have hsub : Finset.univ.filter (G.Adj v₂) ⊆ F.filter (G.Adj v₂) ∪ C.filter (G.Adj v₂) := by
            intro z hz; rw [Finset.mem_filter] at hz
            by_cases hzC : z ∈ C
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzC, hz.2⟩)
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzC⟩, hz.2⟩)
          have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have h3 := hdeg3 v₂
          omega
        obtain ⟨t, ht⟩ := Finset.card_pos.mp hv₂Cpos
        rw [Finset.mem_filter] at ht
        have ht_cases : t = u ∨ t = v ∨ t = w := by
          have hCeq : C = {u, v, w} := by
            have hsub3 : ({u, v, w} : Finset V) ⊆ C := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl; exact hu.1; exact hv.1; exact hwC
            have hc3 : ({u, v, w} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair hwv.symm]
              simp [huv, hwu.symm]
            exact (Finset.eq_of_subset_of_card_le hsub3 (by omega)).symm
          have := ht.1; rw [hCeq] at this; simpa using this
        have hy₁F : y₁ ∈ F := (Finset.mem_filter.mp hy₁).1
        have hy₂F : y₂ ∈ F := (Finset.mem_filter.mp hy₂).1
        rcases ht_cases with ht_eq | ht_eq | ht_eq
        · -- `v₂` adj to `u`: triangles `u - y₁ - v₂ - u` and `v - y₂ - w - v`!
          rw [ht_eq] at ht
          obtain ⟨c1, hc1, _, hc1sub⟩ := cycle_three hy1v2 hu.2 ht.2.symm
          obtain ⟨c2, hc2, _, hc2sub⟩ := cycle_three (hCadj v hv.1 w hwC hwv.symm) h2v.symm h2w
          obtain ⟨z, hz1, hz2⟩ := hnd _ _ c1 c2 hc1 hc2
          rcases hc1sub z hz1 with rfl | rfl | rfl <;> rcases hc2sub z hz2 with h | h | h
          · exact (Finset.mem_sdiff.mp hy₁F).2 (h ▸ hv.1)
          · exact (Finset.mem_sdiff.mp hy₁F).2 (h ▸ hwC)
          · exact hy12 h
          · exact (Finset.mem_sdiff.mp hv₂F).2 (h ▸ hv.1)
          · exact (Finset.mem_sdiff.mp hv₂F).2 (h ▸ hwC)
          · exact hv₂_ne2 h
          · exact huv h
          · exact hwu.symm h
          · exact (Finset.mem_sdiff.mp hy₂F).2 (h ▸ hu.1)
        · -- `v₂` adj to `v`: triangles `v - y₁ - v₂ - v` and `u - y₂ - w - u`!
          rw [ht_eq] at ht
          obtain ⟨c1, hc1, _, hc1sub⟩ := cycle_three hy1v2 hv.2 ht.2.symm
          obtain ⟨c2, hc2, _, hc2sub⟩ := cycle_three (hCadj u hu.1 w hwC hwu.symm) h2u.symm h2w
          obtain ⟨z, hz1, hz2⟩ := hnd _ _ c1 c2 hc1 hc2
          rcases hc1sub z hz1 with rfl | rfl | rfl <;> rcases hc2sub z hz2 with h | h | h
          · exact (Finset.mem_sdiff.mp hy₁F).2 (h ▸ hu.1)
          · exact (Finset.mem_sdiff.mp hy₁F).2 (h ▸ hwC)
          · exact hy12 h
          · exact (Finset.mem_sdiff.mp hv₂F).2 (h ▸ hu.1)
          · exact (Finset.mem_sdiff.mp hv₂F).2 (h ▸ hwC)
          · exact hv₂_ne2 h
          · exact huv.symm h
          · exact hwv.symm h
          · exact (Finset.mem_sdiff.mp hy₂F).2 (h ▸ hv.1)
        · -- `v₂` adj to `w`: triangle `u - y₁ - v - u` and cycle `w - v₂ - q' - y₂ - w`!
          rw [ht_eq] at ht
          obtain ⟨c1, hc1, _, hc1sub⟩ := cycle_three (hCadj u hu.1 v hv.1 huv) hu.2.symm hv.2
          have hq'path : q'.IsPath := by
            rw [Walk.isPath_def]
            have hnod := hq.support_nodup; rw [hq_eq, Walk.support_cons, List.nodup_cons] at hnod
            exact hnod.2
          have hy1_not_q' : y₁ ∉ q'.support := by
            have hnod := hq.support_nodup; rw [hq_eq, Walk.support_cons, List.nodup_cons] at hnod
            exact hnod.1
          have hq'sub : ∀ z ∈ q'.support, z ∈ F := fun z hz => hqsub z (by rw [hq_eq]; exact List.mem_cons_of_mem _ hz)
          have hw_not_q' : w ∉ q'.support := fun h => (Finset.mem_sdiff.mp (hq'sub w h)).2 hwC
          let c2 : G.Walk y₂ y₂ := Walk.cons h2w (Walk.cons ht.2.symm q')
          obtain ⟨hc2, _, hc2sub⟩ := cycle_of_path_and_vertex q' hq'path hv₂_ne2 hw_not_q' ht.2.symm h2w
          obtain ⟨z, hz1, hz2⟩ := hnd _ _ c1 c2 hc1 hc2
          rcases hc1sub z hz1 with rfl | rfl | rfl <;> rcases hc2sub z hz2 with h | hzq'
          · exact hwu.symm h
          · exact (Finset.mem_sdiff.mp (hq'sub z hzq')).2 hu.1
          · exact hwv.symm h
          · exact (Finset.mem_sdiff.mp (hq'sub z hzq')).2 hv.1
          · exact (Finset.mem_sdiff.mp hy₁F).2 (h ▸ hwC)
          · exact hy1_not_q' hzq'
    by_cases hfull2 : C.filter (G.Adj x₂) = C
    · exact kill_full_end x₁ x₂ p hx₁LF hx₂LF hx12 hp hFeq hpsub hfull2
    by_cases hfull1 : C.filter (G.Adj x₁) = C
    · exact kill_full_end x₂ x₁ p.reverse hx₂LF hx₁LF hx12.symm hp.reverse
        (fun z hz => by simpa [Walk.support_reverse] using hFeq z hz)
        (fun z hz => hpsub z (by simpa [Walk.support_reverse] using hz)) hfull1
    -- Subcase B: `|N_C(x₁)| = |N_C(x₂)| = 2` and `N_C(x₁) ≠ N_C(x₂)`!
    have hcard_eq2 : ∀ x ∈ LF, C.filter (G.Adj x) ≠ C → (C.filter (G.Adj x)).card = 2 := by
      intro x hx hne
      have hge2 := hleaf_NC2 x hx
      have hle3 := Finset.card_le_card (Finset.filter_subset (G.Adj x) C)
      have hne3 : (C.filter (G.Adj x)).card ≠ 3 := fun h3 =>
        hne (Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega))
      omega
    have hc1_2 := hcard_eq2 x₁ hx₁LF hfull1
    have hc2_2 := hcard_eq2 x₂ hx₂LF hfull2
    have hNne : C.filter (G.Adj x₁) ≠ C.filter (G.Adj x₂) := by
      intro heq
      obtain ⟨u, v, huv, hpair⟩ := Finset.card_eq_two.mp hc1_2
      exact no_two_same_pair u v huv x₁ hx₁LF x₂ hx₂LF hx12 hpair (heq.symm.trans hpair)
    obtain ⟨u, v, huv, hN1⟩ := Finset.card_eq_two.mp hc1_2
    have huC : u ∈ C := (Finset.mem_filter.mp (hN1 ▸ Finset.mem_insert_self u {v})).1
    have hvC : v ∈ C := (Finset.mem_filter.mp (hN1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).1
    have hx₁u : G.Adj x₁ u := (Finset.mem_filter.mp (hN1 ▸ Finset.mem_insert_self u {v})).2
    have hx₁v : G.Adj x₁ v := (Finset.mem_filter.mp (hN1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).2
    have hex_w : ∃ w ∈ C, w ≠ u ∧ w ≠ v := by
      have hne : (C \ {u, v}).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hem
        have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hem)
        rw [Finset.card_pair huv] at hle; omega
      obtain ⟨w, hw⟩ := hne
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      exact ⟨w, hw.1, hw.2.1, hw.2.2⟩
    obtain ⟨w, hwC, hwu, hwv⟩ := hex_w
    have hCeq : C = {u, v, w} := by
      have hsub3 : ({u, v, w} : Finset V) ⊆ C := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl; exact huC; exact hvC; exact hwC
      have hc3 : ({u, v, w} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hwv.symm]
        simp [huv, hwu.symm]
      exact (Finset.eq_of_subset_of_card_le hsub3 (by omega)).symm
    have hN2_sub : C.filter (G.Adj x₂) = {v, w} ∨ C.filter (G.Adj x₂) = {u, w} := by
      have hw_in : w ∈ C.filter (G.Adj x₂) := by
        by_contra hwnot
        have hsub : C.filter (G.Adj x₂) ⊆ {u, v} := by
          intro z hz
          have hzC := (Finset.mem_filter.mp hz).1
          rw [hCeq] at hzC
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzC ⊢
          rcases hzC with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hz hwnot
        have heq : C.filter (G.Adj x₂) = {u, v} :=
          Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv]; omega)
        exact hNne (hN1.trans heq.symm)
      by_cases hv2 : v ∈ C.filter (G.Adj x₂)
      · left
        have hsub : ({v, w} : Finset V) ⊆ C.filter (G.Adj x₂) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl; exact hv2; exact hw_in
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hwv.symm]; omega)).symm
      · right
        have hsub : C.filter (G.Adj x₂) ⊆ {u, w} := by
          intro z hz
          have hzC := (Finset.mem_filter.mp hz).1
          rw [hCeq] at hzC
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzC ⊢
          rcases hzC with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hz hv2
          · exact Or.inr rfl
        exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hwu.symm]; omega)
    -- Symmetric helper once `N_C(x₁) = {u', v'}` and `N_C(x₂) = {v', w}`:
    have kill_staggered : ∀ (u' v' : V),
        u' ∈ C → v' ∈ C → u' ≠ v' → u' ≠ w → v' ≠ w →
        C.filter (G.Adj x₁) = {u', v'} → C.filter (G.Adj x₂) = {v', w} → False := by
      intro u' v' hu'C hv'C huv' hu'w hv'w h1' h2'
      have h1u' : G.Adj x₁ u' := (Finset.mem_filter.mp (h1' ▸ Finset.mem_insert_self _ _)).2
      have h1v' : G.Adj x₁ v' := (Finset.mem_filter.mp (h1' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
      have h2v' : G.Adj x₂ v' := (Finset.mem_filter.mp (h2' ▸ Finset.mem_insert_self _ _)).2
      have h2w' : G.Adj x₂ w := (Finset.mem_filter.mp (h2' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
      by_cases hex_int_w : ∃ z ∈ F, z ≠ x₁ ∧ z ≠ x₂ ∧ G.Adj z w
      · obtain ⟨z, hzF, hzx1, hzx2, hzw⟩ := hex_int_w
        have hzp : z ∈ p.support := hFeq z hzF
        let q2 : G.Walk z x₂ := p.dropUntil z hzp
        have hq2p : q2.IsPath := hp.dropUntil hzp
        have hq2sub : ∀ t ∈ q2.support, t ∈ F := fun t ht => hpsub t (Walk.support_dropUntil_subset_support p hzp ht)
        have hx1_not_q2 : x₁ ∉ q2.support := by
          intro hx1in
          have hsup : p.support = (p.takeUntil z hzp).support ++ q2.support.tail := by
            conv_lhs => rw [← Walk.take_spec p hzp]
            rw [Walk.support_append]
          have hnod := hp.support_nodup
          rw [hsup, List.nodup_append] at hnod
          have hx1_tail : x₁ ∈ q2.support.tail := by
            cases hq2 : q2 with
            | nil => exact absurd rfl hzx2
            | cons _ q2' =>
              rw [hq2, Walk.support_cons, List.mem_cons] at hx1in
              rw [Walk.support_cons, List.tail_cons]
              exact hx1in.resolve_left hzx1.symm
          exact hnod.2.2 x₁ (Walk.start_mem_support _) x₁ hx1_tail rfl
        have hw_not_q2 : w ∉ q2.support := fun h => (Finset.mem_sdiff.mp (hq2sub w h)).2 hwC
        obtain ⟨c1, hc1, _, hc1sub⟩ := cycle_three (hCadj u' hu'C v' hv'C huv') h1u'.symm h1v'
        let c2 : G.Walk x₂ x₂ := Walk.cons h2w' (Walk.cons hzw.symm q2)
        obtain ⟨hc2, _, hc2sub⟩ := cycle_of_path_and_vertex q2 hq2p hzx2 hw_not_q2 hzw.symm h2w'
        obtain ⟨t, ht1, ht2⟩ := hnd _ _ c1 c2 hc1 hc2
        rcases hc1sub t ht1 with rfl | rfl | rfl <;> rcases hc2sub t ht2 with h | htq2
        · exact hu'w h
        · exact (Finset.mem_sdiff.mp (hq2sub t htq2)).2 hu'C
        · exact hv'w h
        · exact (Finset.mem_sdiff.mp (hq2sub t htq2)).2 hv'C
        · exact (Finset.mem_sdiff.mp hx₁).2 (h ▸ hwC)
        · exact hx1_not_q2 htq2
      · -- No internal vertex of `F` is adjacent to `w`, and `x₁` is NOT adjacent to `w`!
        -- So `w` has degree `≤ 1` inside `S := Finset.univ \ {u', v'}` (its only neighbor there is `x₂`)!
        push Not at hex_int_w
        obtain ⟨u0, c0, hc0, hc0out⟩ := hfvs3 {u', v'} Finset.card_le_two
        let S : Finset V := Finset.univ \ {u', v'}
        have hc0S : ∀ z ∈ c0.support, z ∈ S := fun z hz => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc0out z hz⟩
        have hw_not_x1 : ¬ G.Adj x₁ w := by
          intro h1w
          have : w ∈ ({u', v'} : Finset V) := h1' ▸ Finset.mem_filter.mpr ⟨hwC, h1w⟩
          simp [hu'w.symm, hv'w.symm] at this
        have hw_degS : (S.filter (G.Adj w)).card ≤ 1 := by
          have hsub : S.filter (G.Adj w) ⊆ {x₂} := by
            intro z hz
            rw [Finset.mem_filter] at hz
            rw [Finset.mem_singleton]
            by_cases hzF : z ∈ F
            · by_contra hzx2
              by_cases hzx1 : z = x₁
              · subst hzx1; exact hw_not_x1 hz.2.symm
              · exact hex_int_w z hzF hzx1 hzx2 hz.2.symm
            · have hzC : z ∈ C := by
                by_contra hnotC
                exact hzF (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotC⟩)
              have hCeq' : C = {u', v', w} := by
                have hsub3 : ({u', v', w} : Finset V) ⊆ C := by
                  intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                  rcases ht with rfl | rfl | rfl; exact hu'C; exact hv'C; exact hwC
                have hc3 : ({u', v', w} : Finset V).card = 3 := by
                  rw [Finset.card_insert_of_notMem, Finset.card_pair hv'w]
                  simp [huv', hu'w]
                exact (Finset.eq_of_subset_of_card_le hsub3 (by omega)).symm
              rw [hCeq'] at hzC
              simp only [Finset.mem_insert, Finset.mem_singleton] at hzC
              rcases hzC with rfl | rfl | rfl
              · exact absurd (Finset.mem_insert_self _ _) (Finset.mem_sdiff.mp hz.1).2
              · exact absurd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Finset.mem_sdiff.mp hz.1).2
              · exact absurd hz.2 (G.loopless.irrefl z)
          exact (Finset.card_le_card hsub).trans (by simp)
        have hw_not_c0 := not_mem_cycle_of_deg_le_one hc0 hc0S hw_degS
        obtain ⟨z, hz, hznotF⟩ := hFacyc u0 c0 hc0
        have hzC : z ∈ C := by
          by_contra hnotC; exact hznotF (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotC⟩)
        have hCeq' : C = {u', v', w} := by
          have hsub3 : ({u', v', w} : Finset V) ⊆ C := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl; exact hu'C; exact hv'C; exact hwC
          have hc3 : ({u', v', w} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hv'w]
            simp [huv', hu'w]
          exact (Finset.eq_of_subset_of_card_le hsub3 (by omega)).symm
        rw [hCeq'] at hzC
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzC
        rcases hzC with rfl | rfl | rfl
        · exact hc0out z hz (Finset.mem_insert_self _ _)
        · exact hc0out z hz (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · exact hw_not_c0 hz
    rcases hN2_sub with h2' | h2'
    · exact kill_staggered u v huC hvC huv hwu.symm hwv.symm hN1 h2'
    · exact kill_staggered v u hvC huC huv.symm hwv.symm hwu.symm
        (by rw [hN1, Finset.pair_comm]) h2'

/-- Case `L = 3`: a triangle `{a, b, c}` contradicts `DisjointDrawing G`, `NoDisjointCycles G`,
`δ(G) ≥ 3`, `fvs(G) ≥ 3`, and `6 ≤ |V|`. -/
lemma case_cycle_three {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hK33 : IsEmpty (DisjointDrawing K33Graph))
    (D : DisjointDrawing G) (hnd : NoDisjointCycles G)
    (hdeg3 : ∀ v : V, 3 ≤ (Finset.univ.filter (G.Adj v)).card)
    (hfvs3 : ∀ X : Finset V, X.card ≤ 2 →
      ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ ∀ z ∈ c.support, z ∉ X)
    (hcard6 : 6 ≤ Fintype.card V)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : False := by
  classical
  let C : Finset V := {a, b, c}
  let F : Finset V := Finset.univ \ C
  have habn : a ≠ b := G.ne_of_adj hab
  have hbcn : b ≠ c := G.ne_of_adj hbc
  have hcan : c ≠ a := G.ne_of_adj hca
  have hCcard : C.card = 3 := by
    dsimp only [C]
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbcn]
    simp [habn, hcan.symm]
  have hFcard3 : 3 ≤ F.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hCcard]; omega
  obtain ⟨c3, hc3, _, hc3sub⟩ := cycle_three hab hca.symm hbc.symm
  have hFacyc : ∀ (u : V) (w : G.Walk u u), w.IsCycle → ∃ z ∈ w.support, z ∉ F := by
    intro u w hw
    by_contra hall
    push Not at hall
    obtain ⟨z, hz1, hz2⟩ := hnd _ _ w c3 hw hc3
    have hzC : z ∈ C := by
      rcases hc3sub z hz2 with rfl | rfl | rfl <;> simp [C]
    exact (Finset.mem_sdiff.mp (hall z hz1)).2 hzC
  have hsee_mem : ∀ (S : Finset V)
      (K : (G.induce ((Finset.univ \ S : Finset V) : Set V)).ConnectedComponent)
      (p q r : V), S = {p, q, r} → p ≠ r → q ≠ r →
      ∃ x ∈ compFinset (Finset.univ \ S) K, G.Adj x r := by
    rintro S K p q r rfl hpr hqr
    exact comp_has_adj_of_three hnd hdeg3 hfvs3 hpr hqr K
  have hsee : ∀ K : (G.induce (F : Set V)).ConnectedComponent,
      (∃ x ∈ compFinset F K, G.Adj x a) ∧
      (∃ x ∈ compFinset F K, G.Adj x b) ∧
      (∃ x ∈ compFinset F K, G.Adj x c) := by
    intro K
    refine ⟨hsee_mem C K b c a (by dsimp only [C]; rw [Finset.insert_comm a b, Finset.pair_comm a c]) habn.symm hcan,
      hsee_mem C K a c b (by dsimp only [C]; rw [Finset.pair_comm b c]) habn hbcn.symm,
      comp_has_adj_of_three hnd hdeg3 hfvs3 hcan.symm hbcn K⟩
  -- Split on the number of components of `G.induce F`!
  let Comps := (G.induce (F : Set V)).ConnectedComponent
  let _ : Fintype Comps := Fintype.ofFinite Comps
  by_cases h3 : 3 ≤ Fintype.card Comps
  · obtain ⟨K₀, _, K₁, _, K₂, _, h01, h02, h12⟩ :=
      Finset.two_lt_card.mp (by rw [Finset.card_univ]; omega : 2 < (Finset.univ : Finset Comps).card)
    exact k33_of_three_comps hK33 D habn hcan.symm hbcn K₀ K₁ K₂ h01 h02 h12 hsee
  · by_cases h2 : Fintype.card Comps = 2
    · obtain ⟨K₁, K₂, h12, huniv⟩ :=
        Finset.card_eq_two.mp (by rw [Finset.card_univ]; exact h2 : (Finset.univ : Finset Comps).card = 2)
      have hallK : ∀ K : Comps, K = K₁ ∨ K = K₂ := fun K => by
        have : K ∈ ({K₁, K₂} : Finset Comps) := huniv ▸ Finset.mem_univ K
        simpa using this
      exact two_comps_contradiction hnd hdeg3 hab hbc hca hFcard3 hFacyc K₁ K₂ h12 hallK hsee
    · -- `Fintype.card Comps = 1` (since `F` is nonempty)
      obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
      let K0 : Comps := (G.induce (F : Set V)).connectedComponentMk ⟨v₀, hv₀⟩
      have hcard1 : Fintype.card Comps = 1 := by
        have hpos : 0 < Fintype.card Comps := Fintype.card_pos_iff.mpr ⟨K0⟩
        omega
      have hsub : Subsingleton Comps := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hFconn : ∀ x ∈ F, ∀ y ∈ F, ∃ p : G.Walk x y, p.IsPath ∧ ∀ z ∈ p.support, z ∈ F := by
        intro x hx y hy
        have hreach : (G.induce (F : Set V)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ :=
          ConnectedComponent.exact (Subsingleton.elim _ _)
        obtain ⟨p, hp⟩ := hreach.exists_isPath
        refine ⟨walkOfInduce p, walkOfInduce_isPath hp, fun z hz => ?_⟩
        rw [walkOfInduce_support, List.mem_map] at hz
        obtain ⟨w, _, rfl⟩ := hz
        exact w.2
      exact single_tree_contradiction hnd hdeg3 hfvs3 hab hbc hca hFcard3 hFacyc hFconn

/-- Extracting the 3 vertices of a length-3 cycle. -/
private lemma vertices_of_cycle_three {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (hlen : c.length = 3) :
    ∃ a b d : V, G.Adj a b ∧ G.Adj b d ∧ G.Adj d a := by
  cases c with
  | nil => simp at hlen
  | cons h1 w1 =>
    rename_i b
    cases w1 with
    | nil => simp at hlen
    | cons h2 w2 =>
      rename_i d
      cases w2 with
      | nil => simp at hlen
      | cons h3 w3 =>
        rename_i e
        cases w3 with
        | nil => exact ⟨u, b, d, h1, h2, h3⟩
        | cons _ _ => simp at hlen

/-- Extracting the 4 distinct vertices of a length-4 cycle. -/
private lemma vertices_of_cycle_four {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (hlen : c.length = 4) :
    ∃ c₀ c₁ c₂ c₃ : V, G.Adj c₀ c₁ ∧ G.Adj c₁ c₂ ∧ G.Adj c₂ c₃ ∧ G.Adj c₃ c₀ ∧
      c₀ ≠ c₂ ∧ c₁ ≠ c₃ := by
  cases c with
  | nil => simp at hlen
  | cons h1 w1 =>
    rename_i c₁
    cases w1 with
    | nil => simp at hlen
    | cons h2 w2 =>
      rename_i c₂
      cases w2 with
      | nil => simp at hlen
      | cons h3 w3 =>
        rename_i c₃
        cases w3 with
        | nil => simp at hlen
        | cons h4 w4 =>
          rename_i e
          cases w4 with
          | nil =>
            have hnod := hc.support_nodup
            simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
              List.mem_cons, List.not_mem_nil, or_false, not_or] at hnod
            exact ⟨u, c₁, c₂, c₃, h1, h2, h3, h4, fun h => hnod.2.1.2 h.symm, hnod.1.2.1⟩
          | cons _ _ => simp at hlen

/-- Main Lovász/Dirac theorem: every finite graph having a `DisjointDrawing` and no two
vertex-disjoint cycles has a feedback vertex set of size at most `2`. -/
theorem fvs_le_two_of_disjointDrawing
    (hK5 : IsEmpty (DisjointDrawing (⊤ : SimpleGraph (Fin 5))))
    (hK33 : IsEmpty (DisjointDrawing K33Graph)) :
    ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n →
      Nonempty (DisjointDrawing G) →
      NoDisjointCycles G →
      ∃ X : Finset V, X.card ≤ 2 ∧ (G.induce ((X : Set V)ᶜ)).IsAcyclic := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ G hcard ⟨D⟩ hnd
    classical
    -- Case 1: `∃ v, deg v ≤ 1`
    by_cases hdeg1 : ∃ v : V, (Finset.univ.filter (G.Adj v)).card ≤ 1
    · obtain ⟨v, hv⟩ := hdeg1
      let W : Type := (({v} : Set V)ᶜ : Set V)
      have hcardW : Fintype.card W < n := by
        have h1 : Fintype.card W = Fintype.card V - 1 := by
          rw [show Fintype.card W = Fintype.card {x : V // ¬ x = v} from
                Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp),
              Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
        omega
      obtain ⟨X', hX'c, hX'a⟩ := ih (Fintype.card W) hcardW W (G.induce ({v}ᶜ)) rfl
        ⟨D.induce _⟩ (noDisjointCycles_induce hnd _)
      refine ⟨X'.image Subtype.val, Finset.card_image_le.trans hX'c, ?_⟩
      rw [isAcyclic_induce_iff]
      intro u c hc
      have hvnot : v ∉ c.support :=
        not_mem_cycle_of_deg_le_one hc (fun z _ => Finset.mem_univ z) hv
      have hne : ∀ z ∈ c.support, z ∈ ({v} : Set V)ᶜ := fun z hz hzv => hvnot (hzv ▸ hz)
      rw [isAcyclic_induce_iff] at hX'a
      let c' := walkInduce ({v}ᶜ) c hne
      have hsup : c'.support.map Subtype.val = c.support := walkInduce_support _ c hne
      have hedg : c'.edges.map (Sym2.map Subtype.val) = c.edges := walkInduce_edges _ c hne
      have hc' : c'.IsCycle := by
        have hne' : c' ≠ .nil := by
          intro h0; rw [h0, Walk.support_nil, List.map_cons, List.map_nil] at hsup
          have hlen := hc.three_le_length
          have h2 : c.support.length = c.length + 1 := Walk.length_support c
          rw [← hsup, List.length_singleton] at h2; omega
        have htr : c'.IsTrail := by rw [Walk.isTrail_def]; exact List.Nodup.of_map _ (hedg.symm ▸ hc.edges_nodup)
        have hnd' : c'.support.tail.Nodup := by
          have h1 := hc.support_nodup; rw [← hsup, list_map_tail] at h1; exact List.Nodup.of_map _ h1
        exact ⟨⟨htr, hne'⟩, hnd'⟩
      obtain ⟨y, hy, hyin⟩ := hX'a _ c' hc'
      simp only [Set.mem_compl_iff, Finset.mem_coe, not_not] at hyin
      exact ⟨y.1, by rw [← hsup, List.mem_map]; exact ⟨y, hy, rfl⟩,
        fun h => h (Finset.mem_image_of_mem _ hyin)⟩
    -- Case 2: `∃ v, deg v = 2`
    by_cases hdeg2 : ∃ v : V, (Finset.univ.filter (G.Adj v)).card = 2
    · obtain ⟨v, hv⟩ := hdeg2
      obtain ⟨a, b, hab, hNv⟩ := Finset.card_eq_two.mp hv
      by_cases hadj : G.Adj a b
      · -- Triangle `a - v - b - a` → `X = {a, b}` hits every cycle!
        have hva : G.Adj v a := (Finset.mem_filter.mp (hNv ▸ Finset.mem_insert_self a {b})).2
        have hvb : G.Adj v b :=
          (Finset.mem_filter.mp (hNv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2
        obtain ⟨c3, hc3, _, hc3sub⟩ := cycle_three hadj hva.symm hvb
        refine ⟨{a, b}, Finset.card_le_two, ?_⟩
        rw [isAcyclic_induce_iff]
        intro u c hc
        obtain ⟨z, hz1, hz2⟩ := hnd _ _ c c3 hc hc3
        rcases hc3sub z hz2 with rfl | rfl | rfl
        · exact ⟨z, hz1, by simp⟩
        · exact ⟨z, hz1, by simp⟩
        · obtain ⟨p, _, _, hvp, _, hp, _⟩ := exists_two_adj_on_cycle hc hz1
          have hp_in : p ∈ ({a, b} : Finset V) := by rw [← hNv]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvp⟩
          exact ⟨p, hp, fun h => h hp_in⟩
      · -- Suppress `v` and apply IH!
        exact suppress_step D hnd hab hadj hNv (fun W _ H hlt hD' hnd' => ih (Fintype.card W) (by omega) W H rfl hD' hnd')
    -- Case 3: `δ(G) ≥ 3`
    have hdeg3 : ∀ v : V, 3 ≤ (Finset.univ.filter (G.Adj v)).card := by
      intro v
      push Not at hdeg1 hdeg2
      have h1 := hdeg1 v
      have h2 := hdeg2 v
      omega
    by_contra hno
    push Not at hno
    have hfvs3 : ∀ X : Finset V, X.card ≤ 2 →
        ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ ∀ z ∈ c.support, z ∉ X := by
      intro X hX
      have hnot := hno X hX
      rw [isAcyclic_induce_iff] at hnot
      push Not at hnot
      obtain ⟨u, c, hc, hall⟩ := hnot
      exact ⟨u, c, hc, fun z hz => by simpa using hall z hz⟩
    have hcard6 : 6 ≤ Fintype.card V := six_le_card_of_fvs3 hK5 D hfvs3
    have hex_len : ∃ k : ℕ, ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = k := by
      obtain ⟨u, c, hc, _⟩ := hfvs3 ∅ (by simp)
      exact ⟨c.length, u, c, hc, rfl⟩
    let L := Nat.find hex_len
    obtain ⟨u₀, c_min, hc_min, hlen_eq⟩ := Nat.find_spec hex_len
    have hmin : ∀ (u : V) (c' : G.Walk u u), c'.IsCycle → c_min.length ≤ c'.length := by
      intro u c' hc'
      rw [hlen_eq]
      exact Nat.find_min' hex_len ⟨u, c', hc', rfl⟩
    have hL3 : 3 ≤ c_min.length := hc_min.three_le_length
    have hL4 : c_min.length ≤ 4 := min_cycle_length_le_four hnd hdeg3 hc_min hmin
    have hLcases : c_min.length = 3 ∨ c_min.length = 4 := by omega
    rcases hLcases with h3 | h4
    · obtain ⟨a, b, d, hab, hbd, hda⟩ := vertices_of_cycle_three hc_min h3
      exact case_cycle_three hK33 D hnd hdeg3 hfvs3 hcard6 hab hbd hda
    · obtain ⟨c₀, c₁, c₂, c₃, h01, h12, h23, h30, h02, h13⟩ := vertices_of_cycle_four hc_min h4
      have htf : ∀ u v w : V, G.Adj u v → G.Adj v w → ¬ G.Adj u w := by
        intro u v w huv hvw huw
        obtain ⟨c3, hc3, hl3, _⟩ := cycle_three huv huw hvw.symm
        have hle := hmin w c3 hc3
        omega
      exact case_cycle_four hK33 D hnd hdeg3 hfvs3 hcard6 h01 h12 h23 h30 h02 h13 htf


end PartB

end JonesH1

theorem OMA.solution : OMA.R_opg_jones_conjecture_R1_H1_R1.H1 := by
  intro V _ G hplanar _ _ _ _ hcp1
  have hnd : JonesH1.NoDisjointCycles G := by
    intro u₁ u₂ c₁ c₂ hc₁ hc₂
    by_contra hdisj
    push Not at hdisj
    have hpack2 : OMA.S_opg_jones_conjecture.HasCyclePacking G 2 := by
      refine ⟨fun i => if i = 0 then ⟨u₁, c₁⟩ else ⟨u₂, c₂⟩, ?_, ?_⟩
      · intro i
        fin_cases i
        · simpa using hc₁
        · simpa using hc₂
      · intro i j hij v hv1 hv2
        fin_cases i <;> fin_cases j <;> simp at hij hv1 hv2
        · exact hdisj v hv1 hv2
        · exact hdisj v hv2 hv1
    have h2le : 2 ≤ OMA.S_opg_jones_conjecture.cyclePackingNumber G :=
      le_csSup (OMA.R_opg_jones_conjecture_R1_H1_R1.bddAbove_cyclePacking V G) hpack2
    omega
  obtain ⟨X, hXc, hXa⟩ := JonesH1.fvs_le_two_of_disjointDrawing
    JonesH1.not_disjointDrawing_K5 JonesH1.not_disjointDrawing_K33
    (Fintype.card V) V G rfl (JonesH1.disjointDrawing_of_isPlanar hplanar) hnd
  have hfvs : OMA.S_opg_jones_conjecture.feedbackVertexNumber G ≤ X.card :=
    Nat.sInf_le ⟨X, rfl, hXa⟩
  rw [hcp1]
  omega
