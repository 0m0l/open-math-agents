import OMAReductions.R_wp_hilbert_arnold_problem_R1_H1_R2

/-! Flatten local bounded-period cyclicity away from equilibria into three self-contained steps:
nonperiodic regular support exclusion, single-crossing on an oriented transverse great-circle arc,
and generic finite-order return displacement on a transverse section, combined via iterated Rolle. -/

namespace OMA.R_wp_hilbert_arnold_problem_R1_H1_R2_H2_R1

open Set TopologicalSpace
open OMA.S_wp_hilbert_arnold_problem
open scoped RealInnerProductSpace ContDiff

private lemma no_finset_zeros_of_iteratedDeriv_ne_zero {m : ℕ} :
    ∀ {a b : ℝ} {g : ℝ → ℝ},
      ContDiffOn ℝ m g (Ioo a b) →
      (∀ x ∈ Ioo a b, iteratedDeriv m g x ≠ 0) →
      ∀ (s : Finset ℝ), (s : Set ℝ) ⊆ Ioo a b → s.card = m + 1 →
      ¬ (∀ x ∈ s, g x = 0) := by
  induction m with
  | zero =>
    intro a b g _ hne s hs_sub hs_card hzero
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hs_card
    subst hx
    have hx_mem : x ∈ Ioo a b := hs_sub (Finset.mem_singleton_self x)
    exact hne x hx_mem (by simpa using hzero x (Finset.mem_singleton_self x))
  | succ m ih =>
    intro a b g hg hne s hs_sub hs_card hzero
    let e : Fin (m + 2) ↪o ℝ := s.orderEmbOfFin hs_card
    have he_mem : ∀ k : Fin (m + 2), e k ∈ s := fun k => s.orderEmbOfFin_mem hs_card k
    have hrolle : ∀ k : Fin (m + 1), ∃ c ∈ Ioo (e k.castSucc) (e k.succ), deriv g c = 0 := by
      intro k
      have hlt : e k.castSucc < e k.succ := e.strictMono k.castSucc_lt_succ
      have hIcc_sub : Icc (e k.castSucc) (e k.succ) ⊆ Ioo a b := by
        intro x hx
        have h1 := hs_sub (he_mem k.castSucc)
        have h2 := hs_sub (he_mem k.succ)
        exact ⟨lt_of_lt_of_le h1.1 hx.1, lt_of_le_of_lt hx.2 h2.2⟩
      have hcont : ContinuousOn g (Icc (e k.castSucc) (e k.succ)) :=
        hg.continuousOn.mono hIcc_sub
      have heq_end : g (e k.castSucc) = g (e k.succ) := by
        rw [hzero _ (he_mem k.castSucc), hzero _ (he_mem k.succ)]
      exact exists_deriv_eq_zero hlt hcont heq_end
    choose c hc_mem hc_zero using hrolle
    have hc_strict : StrictMono c := by
      intro i j hij
      have hi : c i < e i.succ := (hc_mem i).2
      have hj : e j.castSucc < c j := (hc_mem j).1
      have hij_le : e i.succ ≤ e j.castSucc := e.monotone (Fin.succ_le_castSucc_iff.mpr hij)
      linarith
    classical
    let s' : Finset ℝ := Finset.univ.image c
    have hs'_card : s'.card = m + 1 := by
      rw [Finset.card_image_of_injective _ hc_strict.injective, Finset.card_fin]
    have hs'_sub : (s' : Set ℝ) ⊆ Ioo a b := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
      have h1 := hs_sub (he_mem k.castSucc)
      have h2 := hs_sub (he_mem k.succ)
      exact ⟨lt_trans h1.1 (hc_mem k).1, lt_trans (hc_mem k).2 h2.2⟩
    have hs'_zero : ∀ y ∈ s', deriv g y = 0 := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
      exact hc_zero k
    have hg'_cd : ContDiffOn ℝ m (deriv g) (Ioo a b) :=
      hg.deriv_of_isOpen isOpen_Ioo (by norm_cast)
    have hne' : ∀ x ∈ Ioo a b, iteratedDeriv m (deriv g) x ≠ 0 := by
      intro x hx
      rw [← iteratedDeriv_succ']
      exact hne x hx
    exact ih hg'_cd hne' s' hs'_sub hs'_card hs'_zero

private lemma encard_zeros_le_of_iteratedDeriv_ne_zero {m : ℕ} {a b : ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ m g (Ioo a b))
    (hne : ∀ x ∈ Ioo a b, iteratedDeriv m g x ≠ 0) :
    {x ∈ Ioo a b | g x = 0}.encard ≤ m := by
  let Z : Set ℝ := {x ∈ Ioo a b | g x = 0}
  by_contra hlt
  by_cases hfin : Z.Finite
  · have heq : Z.encard = (hfin.toFinset.card : ℕ∞) := hfin.encard_eq_coe_toFinset_card
    rw [heq] at hlt
    have hcard : m + 1 ≤ hfin.toFinset.card :=
      Nat.lt_iff_add_one_le.mp (not_le.mp (by exact_mod_cast hlt))
    obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hcard
    have hsZ : (s : Set ℝ) ⊆ Z := by
      intro x hx
      exact hfin.mem_toFinset.mp (hs_sub hx)
    exact no_finset_zeros_of_iteratedDeriv_ne_zero hg hne s
      (fun x hx => (hsZ hx).1) hs_card (fun x hx => (hsZ hx).2)
  · obtain ⟨s, hsZ, hs_card⟩ := (Set.not_finite.mp hfin).exists_subset_card_eq (m + 1)
    exact no_finset_zeros_of_iteratedDeriv_ne_zero hg hne s
      (fun x hx => (hsZ hx).1) hs_card (fun x hx => (hsZ hx).2)

/-- A nonperiodic regular support has a product neighborhood containing no periodic support. -/
def H1 : Prop :=
  ∀ (n : ℕ) (U : Set (Parameters n)), IsOpen U → ∀ (F : Family n U) (a : Parameters n),
    a ∈ U → ∀ K : NonemptyCompacts Point, (K : Set Point) ⊆ Metric.sphere 0 1 →
    (∀ x ∈ (K : Set Point), F.field (a, x) ≠ 0) →
    ¬ IsPeriodicOrbit (fun x => F.field (a, x)) (K : Set Point) →
    ∃ δ > 0, ∀ (b : Parameters n) (D : NonemptyCompacts Point),
      (b, D) ∈ Metric.ball (a, K) δ →
      ¬ IsPeriodicOrbit (fun x => F.field (b, x)) (D : Set Point)

/-- On an oriented transverse great-circle arc, two periodic orbits agree exactly when
their section coordinates agree. This includes the single-crossing property on the sphere. -/
def H2 : Prop :=
  ∀ (n : ℕ) (U : Set (Parameters n)), IsOpen U → ∀ (F : Family n U) (b : Parameters n),
    b ∈ U → ∀ q v e : Point, ‖q‖ = 1 → ‖v‖ = 1 → ‖e‖ = 1 →
    ⟪q,v⟫ = 0 → ⟪q,e⟫ = 0 → ⟪v,e⟫ = 0 → ∀ r : ℝ, 0 < r → r ≤ 1/4 →
    let sec := fun t : ℝ => Real.cos t • q + Real.sin t • e
    (∀ t ∈ Icc (-2*r) (2*r), 0 < ⟪v,F.field (b,sec t)⟫) →
    ∀ C D : Set Point, IsPeriodicOrbit (fun x => F.field (b,x)) C →
      IsPeriodicOrbit (fun x => F.field (b,x)) D →
      ∀ t ∈ Icc (-r) r, ∀ w ∈ Icc (-r) r, sec t ∈ C → sec w ∈ D → (C = D ↔ t = w)

/-- For a generic family, a finite-order return displacement carries a point of each
nearby cycle to a point of the same cycle on a common transverse arc. -/
def H3 : Prop :=
  ∀ (n : ℕ) (U : Set (Parameters n)), IsOpen U →
    letI := smoothTopology n U
    ∃ O : ℕ → Set (Family n U), (∀ i, IsOpen (O i) ∧ Dense (O i)) ∧
    ∀ F : Family n U, (∀ i, F ∈ O i) → ∀ a ∈ U, ∀ K : NonemptyCompacts Point,
      IsPeriodicOrbit (fun x => F.field (a,x)) (K : Set Point) →
      ∃ (V : Set (Parameters n × NonemptyCompacts Point)) (m : ℕ) (l h : ℝ),
        IsOpen V ∧ (a,K) ∈ V ∧ l < h ∧ m ≤ n+1 ∧ ∀ b : Parameters n,
        ∃ (q v e : Point) (r : ℝ) (g : ℝ → ℝ),
          let sec := fun t : ℝ => Real.cos t • q + Real.sin t • e
          ‖q‖ = 1 ∧ ‖v‖ = 1 ∧ ‖e‖ = 1 ∧ ⟪q,v⟫ = 0 ∧ ⟪q,e⟫ = 0 ∧ ⟪v,e⟫ = 0 ∧
          0 < r ∧ r ≤ 1/4 ∧ ContDiffOn ℝ m g (Ioo l h) ∧
          (∀ t ∈ Ioo l h, iteratedDeriv m g t ≠ 0) ∧
          ∀ D : NonemptyCompacts Point, (b,D) ∈ V →
            IsPeriodicOrbit (fun x => F.field (b,x)) (D : Set Point) →
            (∀ t ∈ Icc (-2*r) (2*r), 0 < ⟪v,F.field (b,sec t)⟫) ∧
            ∃ t ∈ Ioo l h, t ∈ Icc (-r) r ∧ t+g t ∈ Icc (-r) r ∧
              sec t ∈ (D : Set Point) ∧ sec (t+g t) ∈ (D : Set Point)

theorem main : H1 → H2 → H3 → OMA.R_wp_hilbert_arnold_problem_R1_H1_R2.H2 := by
  classical
  intro nonper single charts n U B hU _ hBU
  letI := smoothTopology n U
  intro k
  obtain ⟨O, hO, hcharts⟩ := charts n U hU
  refine ⟨O, hO, ?_⟩
  intro F hF a ha K hK hreg
  by_cases hper : IsPeriodicOrbit (fun x => F.field (a, x)) (K : Set Point)
  · obtain ⟨V, m, l, h, hV, haK, _, _, H⟩ := hcharts F hF a (hBU ha) K hper
    refine ⟨V, m, hV, haK, ?_⟩
    intro b hb
    obtain ⟨q, v, e, r, g, hq, hv, he, hqv, hqe, hve, hr, hr4, hg, hd, ret⟩ := H b
    let sec := fun t : ℝ => Real.cos t • q + Real.sin t • e
    let cycles := {C : Set Point | IsLimitCycle (fun x => F.field (b, x)) C ∧
      ∃ D : NonemptyCompacts Point, (D : Set Point) = C ∧ (b, D) ∈ V}
    have meet {C : Set Point} (hC : C ∈ cycles) :
        (∀ t ∈ Icc (-2*r) (2*r), 0 < ⟪v, F.field (b, sec t)⟫) ∧
        ∃ t ∈ Ioo l h, t ∈ Icc (-r) r ∧ t + g t ∈ Icc (-r) r ∧
          sec t ∈ C ∧ sec (t + g t) ∈ C := by
      obtain ⟨hc, D, rfl, hD⟩ := hC
      exact ret D hD hc.1
    let hit := fun C => if hc : C ∈ cycles then ((meet hc).2).choose else 0
    have spec {C : Set Point} (hc : C ∈ cycles) :
        hit C ∈ Ioo l h ∧ hit C ∈ Icc (-r) r ∧ hit C + g (hit C) ∈ Icc (-r) r ∧
          sec (hit C) ∈ C ∧ sec (hit C + g (hit C)) ∈ C := by
      simpa only [hit, dif_pos hc] using ((meet hc).2).choose_spec
    have hmap : MapsTo hit cycles {t ∈ Ioo l h | g t = 0} := by
      intro C hC
      obtain ⟨ht, htr, hgr, hc, hc'⟩ := spec hC
      have Hs := single n U hU F b (hBU hb) q v e hq hv he hqv hqe hve r hr hr4 (meet hC).1
        C C hC.1.1 hC.1.1 _ htr _ hgr hc hc'
      exact ⟨ht, by linarith [Hs.mp rfl]⟩
    have hinj : InjOn hit cycles := by
      intro C hC D hD heq
      obtain ⟨_, htr, _, hc, _⟩ := spec hC
      obtain ⟨_, hwr, _, hd', _⟩ := spec hD
      exact (single n U hU F b (hBU hb) q v e hq hv he hqv hqe hve r hr hr4 (meet hC).1
        C D hC.1.1 hD.1.1 _ htr _ hwr hc hd').mpr heq
    have hsub : {C : Set Point | IsLimitCycle (fun x => F.field (b, x)) C ∧
        (∃ (γ : ℝ → Point) (T : ℝ), 0 < T ∧ T ≤ (k : ℝ) ∧ Function.Periodic γ T ∧
          (∃ s t, γ s ≠ γ t) ∧ C = range γ ∧
          ∀ t, ‖γ t‖ = 1 ∧ HasDerivAt γ (F.field (b, γ t)) t) ∧
        ∃ D : NonemptyCompacts Point, (D : Set Point) = C ∧ (b, D) ∈ V} ⊆ cycles :=
      fun _ hC => ⟨hC.1, hC.2.2⟩
    exact (encard_mono hsub).trans
      ((encard_le_encard_of_injOn hmap hinj).trans
        (encard_zeros_le_of_iteratedDeriv_ne_zero hg hd))
  · obtain ⟨δ, hδ, hnone⟩ := nonper n U hU F a (hBU ha) K hK hreg hper
    refine ⟨Metric.ball (a, K) δ, 0, Metric.isOpen_ball, Metric.mem_ball_self hδ, ?_⟩
    intro b _
    have hempty : {C : Set Point | IsLimitCycle (fun x => F.field (b, x)) C ∧
        (∃ (γ : ℝ → Point) (T : ℝ), 0 < T ∧ T ≤ (k : ℝ) ∧ Function.Periodic γ T ∧
          (∃ s t, γ s ≠ γ t) ∧ C = range γ ∧
          ∀ t, ‖γ t‖ = 1 ∧ HasDerivAt γ (F.field (b, γ t)) t) ∧
        ∃ D : NonemptyCompacts Point, (D : Set Point) = C ∧
          (b, D) ∈ Metric.ball (a, K) δ} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro C ⟨hcycle, _, D, rfl, hD⟩
      exact hnone b D hD hcycle.1
    rw [hempty, encard_empty]
    exact le_rfl

end OMA.R_wp_hilbert_arnold_problem_R1_H1_R2_H2_R1
