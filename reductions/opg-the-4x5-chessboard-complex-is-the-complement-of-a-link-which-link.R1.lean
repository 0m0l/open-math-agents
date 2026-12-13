import OMAStatements.S_opg_the_4x5_chessboard_complex_is_the_complement_of_a_link_which_link

namespace OMA.R_opg_the_4x5_chessboard_complex_is_the_complement_of_a_link_which_link_R1

open OMA.S_opg_the_4x5_chessboard_complex_is_the_complement_of_a_link_which_link
open Set Topology
open scoped BigOperators

/-- Hypothesis 1 (3-manifold structure of the ideal 4x5 chessboard complex): every point of
IdealChessboard admits an open neighborhood homeomorphic to an open subset of Euclidean 3-space. -/
def H1 : Prop :=
  ∀ x : ↥IdealChessboard,
    ∃ U : Set ↥IdealChessboard, IsOpen U ∧ x ∈ U ∧
      ∃ V : Set (EuclideanSpace ℝ (Fin 3)), IsOpen V ∧ Nonempty (U ≃ₜ V)

/-- Hypothesis 2 (Brouwer invariance of domain for 3-manifolds): every continuous injective map
between topological 3-manifolds (spaces locally homeomorphic to open subsets of Euclidean 3-space)
is an open map. -/
def H2 : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y],
    (∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ V : Set (EuclideanSpace ℝ (Fin 3)), IsOpen V ∧ Nonempty (U ≃ₜ V)) →
    (∀ y : Y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
      ∃ V : Set (EuclideanSpace ℝ (Fin 3)), IsOpen V ∧ Nonempty (U ≃ₜ V)) →
    ∀ f : X → Y, Continuous f → Function.Injective f → IsOpenMap f

/-- Hypothesis 3 (Ideal-tetrahedral realization into the link complement): there exists a
continuous bijection from the 120-tetrahedra ideal triangulation quotient of nonattacking 4-rook
placements onto the complement of chessboardLink in the unit 3-sphere. -/
def H3 : Prop :=
  let Rook := {σ : Fin 4 → Fin 5 // Function.Injective σ}
  let IdealTetra := {t : Fin 4 → ℝ //
    (∀ i, 0 ≤ t i) ∧ (∑ i, t i = 1) ∧ ∃ i j, i ≠ j ∧ 0 < t i ∧ 0 < t j}
  let rel : Rook × IdealTetra → Rook × IdealTetra → Prop :=
    fun p q => ∀ (r : Fin 4) (c : Fin 5),
      (if p.1.1 r = c then p.2.1 r else 0) = (if q.1.1 r = c then q.2.1 r else 0)
  ∃ f : Quot rel → {z : ↥ThreeSphere // z ∉ chessboardLink},
    Continuous f ∧ Function.Bijective f

lemma braidStep_continuous (crossing : ℤ) (slot : Fin 20) :
    Continuous (fun t : ℝ => braidStep crossing slot t) := by
  unfold braidStep
  split_ifs <;> fun_prop

lemma braidStep_snd_abs_le (crossing : ℤ) (slot : Fin 20) (t : ℝ) :
    |(braidStep crossing slot t).2| ≤ 1 / 2 := by
  unfold braidStep
  have hsin : |Real.sin (Real.pi * t)| ≤ 1 := Real.abs_sin_le_one _
  split_ifs <;> dsimp
  all_goals
    simp only [one_mul, neg_mul, neg_div, abs_neg, abs_div, abs_zero]
    norm_num
    try linarith

lemma torusPoint_mem_sphere (x y height : ℝ) (hh : |height| ≤ 1 / 2) :
    torusPoint x y height ∈ ThreeSphere := by
  rw [Metric.mem_sphere, dist_zero_right]
  have h1 : 0 ≤ 1 / 2 - height := by linarith [(abs_le.mp hh).2]
  have h2 : 0 ≤ 1 / 2 + height := by linarith [(abs_le.mp hh).1]
  have hsq : ‖torusPoint x y height‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [torusPoint, Fin.sum_univ_four, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    have hc1 := Real.cos_sq_add_sin_sq (2 * Real.pi * x)
    have hc2 := Real.cos_sq_add_sin_sq (2 * Real.pi * y)
    have hr : Real.sqrt (1 / 2 - height) ^ 2 = 1 / 2 - height := Real.sq_sqrt h1
    have hs : Real.sqrt (1 / 2 + height) ^ 2 = 1 / 2 + height := Real.sq_sqrt h2
    calc
      (Real.sqrt (1 / 2 - height) * Real.cos (2 * Real.pi * x)) ^ 2 +
        (Real.sqrt (1 / 2 - height) * Real.sin (2 * Real.pi * x)) ^ 2 +
        (Real.sqrt (1 / 2 + height) * Real.cos (2 * Real.pi * y)) ^ 2 +
        (Real.sqrt (1 / 2 + height) * Real.sin (2 * Real.pi * y)) ^ 2
        = Real.sqrt (1 / 2 - height) ^ 2 *
            (Real.cos (2 * Real.pi * x) ^ 2 + Real.sin (2 * Real.pi * x) ^ 2) +
          Real.sqrt (1 / 2 + height) ^ 2 *
            (Real.cos (2 * Real.pi * y) ^ 2 + Real.sin (2 * Real.pi * y) ^ 2) := by ring
      _ = (1 / 2 - height) * 1 + (1 / 2 + height) * 1 := by rw [hr, hs, hc1, hc2]
      _ = 1 := by ring
  nlinarith [norm_nonneg (torusPoint x y height)]

lemma torusPoint_continuous : Continuous (fun p : ℝ × ℝ × ℝ => torusPoint p.1 p.2.1 p.2.2) := by
  unfold torusPoint
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i <;> dsimp <;> fun_prop

lemma isClosed_chessboardLink : IsClosed chessboardLink := by
  let P := Fin diagram.length × Fin 20 × Set.Icc (0 : ℝ) 1
  let g : P → ↥ThreeSphere := fun p =>
    ⟨torusPoint (braidStep (diagram.get p.1) p.2.1 p.2.2.1).1
      ((p.1.val + p.2.2.1) / (diagram.length : ℝ))
      (braidStep (diagram.get p.1) p.2.1 p.2.2.1).2,
      torusPoint_mem_sphere _ _ _ (braidStep_snd_abs_le _ _ _)⟩
  have hg_cont : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_prod_of_discrete_left.2 fun k => ?_
    refine continuous_prod_of_discrete_left.2 fun slot => ?_
    have h1 : Continuous (fun t : Set.Icc (0 : ℝ) 1 =>
        ((braidStep (diagram.get k) slot t.1).1,
          ((k.val + t.1) / (diagram.length : ℝ),
            (braidStep (diagram.get k) slot t.1).2))) := by
      have hb : Continuous (fun t : Set.Icc (0 : ℝ) 1 => braidStep (diagram.get k) slot t.1) :=
        (braidStep_continuous (diagram.get k) slot).comp continuous_subtype_val
      exact (continuous_fst.comp hb).prodMk
        (((continuous_const.add continuous_subtype_val).div_const _).prodMk
          (continuous_snd.comp hb))
    exact torusPoint_continuous.comp h1
  have hrange : Set.range g = chessboardLink := by
    ext z
    simp only [Set.mem_range, chessboardLink, g]
    constructor
    · rintro ⟨⟨k, slot, ⟨t, ht⟩⟩, hz⟩
      exact ⟨k, slot, t, ht, congrArg Subtype.val hz.symm⟩
    · rintro ⟨k, slot, t, ht, hz⟩
      exact ⟨⟨k, slot, ⟨t, ht⟩⟩, Subtype.ext hz.symm⟩
  rw [← hrange]
  exact (isCompact_range hg_cont).isClosed

lemma homeomorph_of_continuous_bijective_isOpenMap {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y)
    (hc : Continuous f) (hb : Function.Bijective f) (ho : IsOpenMap f) :
    Nonempty (X ≃ₜ Y) :=
  ⟨{ Equiv.ofBijective f hb with
    continuous_toFun := hc
    continuous_invFun := by
      rw [continuous_def]
      intro U hU
      change IsOpen ((Equiv.ofBijective f hb).symm ⁻¹' U)
      have hpre : (Equiv.ofBijective f hb).symm ⁻¹' U = f '' U := by
        ext y
        constructor
        · intro hy
          exact ⟨(Equiv.ofBijective f hb).symm y, hy, (Equiv.ofBijective f hb).apply_symm_apply y⟩
        · rintro ⟨x, hx, rfl⟩
          simpa using hx
      rw [hpre]
      exact ho U hU }⟩

lemma homeomorph_of_continuous_bijective_isClosedMap {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y)
    (hc : Continuous f) (hb : Function.Bijective f) (hcl : IsClosedMap f) :
    Nonempty (X ≃ₜ Y) :=
  ⟨{ Equiv.ofBijective f hb with
    continuous_toFun := hc
    continuous_invFun := by
      rw [continuous_iff_isClosed]
      intro C hC
      change IsClosed ((Equiv.ofBijective f hb).symm ⁻¹' C)
      have hpre : (Equiv.ofBijective f hb).symm ⁻¹' C = f '' C := by
        ext y
        constructor
        · intro hy
          exact ⟨(Equiv.ofBijective f hb).symm y, hy, (Equiv.ofBijective f hb).apply_symm_apply y⟩
        · rintro ⟨x, hx, rfl⟩
          simpa using hx
      rw [hpre]
      exact hcl C hC }⟩

lemma linkComplement_locally_euclidean :
    ∀ y : {z : ↥ThreeSphere // z ∉ chessboardLink},
      ∃ U : Set {z : ↥ThreeSphere // z ∉ chessboardLink}, IsOpen U ∧ y ∈ U ∧
        ∃ V : Set (EuclideanSpace ℝ (Fin 3)), IsOpen V ∧ Nonempty (U ≃ₜ V) := by
  intro y
  let v : Ambient := -y.1.1
  have hv_norm : ‖v‖ = 1 := by
    simp [v]
  let st := stereographic (E := Ambient) hv_norm
  have hy_mem_src : y.1 ∈ st.source := by
    simp only [st, stereographic_source, Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h
    have hval : y.1.1 = -y.1.1 := congrArg Subtype.val h
    have hz : y.1.1 = 0 := by
      have h2 : (2 : ℝ) • y.1.1 = 0 := by
        rw [two_smul]
        calc y.1.1 + y.1.1 = y.1.1 + (-y.1.1) := by conv_rhs => rw [← hval]
          _ = 0 := add_neg_cancel _
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    have hnorm : ‖y.1.1‖ = 1 := by
      have hmem := y.1.2
      simp only [ThreeSphere, Metric.mem_sphere, dist_zero_right] at hmem
      exact hmem
    rw [hz, norm_zero] at hnorm
    norm_num at hnorm
  have hfin : Module.finrank ℝ (ℝ ∙ v)ᗮ = 3 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
    have hdimA : Module.finrank ℝ Ambient = 4 := by
      simp [Ambient]
    have hv_ne : v ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hv_norm
      norm_num at hv_norm
    have hdimV : Module.finrank ℝ (ℝ ∙ v) = 1 := finrank_span_singleton hv_ne
    omega
  let eOrth : (ℝ ∙ v)ᗮ ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    ((stdOrthonormalBasis ℝ (ℝ ∙ v)ᗮ).reindex (finCongr hfin)).repr.toHomeomorph
  let S : Set ↥ThreeSphere := chessboardLinkᶜ ∩ st.source
  have hS_open : IsOpen S := isClosed_chessboardLink.isOpen_compl.inter st.open_source
  let U : Set {z : ↥ThreeSphere // z ∉ chessboardLink} := Subtype.val ⁻¹' S
  have hU_open : IsOpen U := hS_open.preimage continuous_subtype_val
  have hy_U : y ∈ U := ⟨y.2, hy_mem_src⟩
  let W : Set (ℝ ∙ v)ᗮ := st '' S
  have hW_open : IsOpen W := by
    change IsOpen (st '' S)
    have hpre : st.target ∩ st.symm ⁻¹' S = st '' S := by
      ext x
      constructor
      · rintro ⟨hxt, hxS⟩
        exact ⟨st.symm x, hxS, st.right_inv hxt⟩
      · rintro ⟨s, hsS, rfl⟩
        exact ⟨st.map_source hsS.2, by simpa [st.left_inv hsS.2] using hsS⟩
    rw [← hpre]
    exact st.continuousOn_symm.isOpen_inter_preimage st.open_target hS_open
  let V : Set (EuclideanSpace ℝ (Fin 3)) := eOrth '' W
  have hV_open : IsOpen V := eOrth.isOpenMap W hW_open
  refine ⟨U, hU_open, hy_U, V, hV_open, ⟨?_⟩⟩
  let f : U → V := fun u =>
    ⟨eOrth (st u.1.1), ⟨st u.1.1, ⟨u.1.1, u.2, rfl⟩, rfl⟩⟩
  let g : V → U := fun w =>
    let z := st.symm (eOrth.symm w.1)
    have hzW : eOrth.symm w.1 ∈ W := by
      rcases w.2 with ⟨x, hxW, hxw⟩
      simpa [← hxw] using hxW
    have hzS : z ∈ S := by
      rcases hzW with ⟨s, hsS, hsx⟩
      have hss : st.symm (st s) = s := st.left_inv hsS.2
      simpa [z, ← hsx, hss] using hsS
    ⟨⟨z, hzS.1⟩, hzS⟩
  refine
    { toFun := f
      invFun := g
      left_inv := fun u => by
        apply Subtype.ext
        apply Subtype.ext
        simp only [f, g, Homeomorph.symm_apply_apply]
        exact st.left_inv u.2.2
      right_inv := fun w => by
        apply Subtype.ext
        simp only [f, g]
        rcases w.2 with ⟨x, ⟨s, hsS, rfl⟩, hxw⟩
        have hx : eOrth.symm w.1 = st s := by
          rw [← hxw, Homeomorph.symm_apply_apply]
        rw [hx, st.left_inv hsS.2, hxw]
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine eOrth.continuous.comp ?_
        have hval : Continuous (fun u : U => u.1.1) :=
          continuous_subtype_val.comp continuous_subtype_val
        exact st.continuousOn.comp_continuous hval (fun u => u.2.2)
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        have hinner : Continuous (fun w : V => eOrth.symm w.1) :=
          eOrth.symm.continuous.comp continuous_subtype_val
        exact st.continuousOn_symm.comp_continuous hinner (fun w => by
          rcases w.2 with ⟨x, ⟨s, hsS, rfl⟩, hxw⟩
          have hx : eOrth.symm w.1 = st s := by
            rw [← hxw, Homeomorph.symm_apply_apply]
          rw [hx]
          exact st.map_source hsS.2) }

lemma idealChessboard_homeomorph_quot :
    let Rook := {σ : Fin 4 → Fin 5 // Function.Injective σ}
    let IdealTetra := {t : Fin 4 → ℝ //
      (∀ i, 0 ≤ t i) ∧ (∑ i, t i = 1) ∧ ∃ i j, i ≠ j ∧ 0 < t i ∧ 0 < t j}
    let rel : Rook × IdealTetra → Rook × IdealTetra → Prop :=
      fun p q => ∀ (r : Fin 4) (c : Fin 5),
        (if p.1.1 r = c then p.2.1 r else 0) = (if q.1.1 r = c then q.2.1 r else 0)
    Nonempty (Quot rel ≃ₜ ↥IdealChessboard) := by
  intro Rook IdealTetra rel
  classical
  let ψ : Rook × IdealTetra → ↥IdealChessboard := fun p =>
    ⟨WithLp.toLp 2 (fun c : Cell => if p.1.1 c.1 = c.2 then p.2.1 c.1 else 0), by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro c
        dsimp
        split_ifs
        · exact p.2.2.1 c.1
        · exact le_rfl
      · dsimp
        rw [Fintype.sum_prod_type]
        calc
          ∑ r : Fin 4, ∑ c : Fin 5, (if p.1.1 r = c then p.2.1 r else 0)
            = ∑ r : Fin 4, p.2.1 r := by
              apply Finset.sum_congr rfl
              intro r _
              simp
          _ = 1 := p.2.2.2.1
      · intro c d hcd hc hd
        dsimp at hc hd
        have hc' : p.1.1 c.1 = c.2 := by
          by_contra h
          rw [if_neg h] at hc
          exact lt_irrefl 0 hc
        have hd' : p.1.1 d.1 = d.2 := by
          by_contra h
          rw [if_neg h] at hd
          exact lt_irrefl 0 hd
        have hr : c.1 ≠ d.1 := by
          intro heq
          apply hcd
          exact Prod.ext heq (by rw [← hc', ← hd', heq])
        exact ⟨hr, by rw [← hc', ← hd']; exact fun h => hr (p.1.2 h)⟩
      · rcases p.2.2.2.2 with ⟨i, j, hij, hi, hj⟩
        refine ⟨(i, p.1.1 i), (j, p.1.1 j), ?_, ?_, ?_⟩
        · intro h
          exact hij (congrArg Prod.fst h)
        · simpa using hi
        · simpa using hj⟩
  have hψ_cont : Continuous ψ := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_prod_of_discrete_left.2 fun σ => ?_
    refine (PiLp.continuous_toLp 2 (fun _ : Cell => ℝ)).comp ?_
    rw [continuous_pi_iff]
    intro c
    dsimp
    split_ifs
    · exact (continuous_apply c.1).comp continuous_subtype_val
    · exact continuous_const
  have hψ_ker : ∀ p q, ψ p = ψ q ↔ rel p q := by
    intro p q
    constructor
    · intro h r c
      exact congrFun (congrArg (fun x : ↥IdealChessboard => (x.1 : Cell → ℝ)) h) (r, c)
    · intro h
      apply Subtype.ext
      apply PiLp.ext
      intro c
      exact h c.1 c.2
  have hψ_surj : Function.Surjective ψ := by
    intro x
    let rows : Finset (Fin 4) := Finset.univ.filter (fun r => ∃ c : Fin 5, 0 < x.1 (r, c))
    let cols : Finset (Fin 5) := Finset.univ.filter (fun c => ∃ r : Fin 4, 0 < x.1 (r, c))
    have huniq_col : ∀ r ∈ rows, ∃! c : Fin 5, 0 < x.1 (r, c) := by
      intro r hr
      rcases (Finset.mem_filter.mp hr).2 with ⟨c, hc⟩
      refine ⟨c, hc, fun c' hc' => ?_⟩
      by_contra hne
      have h := x.2.2.2.1 (r, c') (r, c) (fun heq => hne (congrArg Prod.snd heq)) hc' hc
      exact h.1 rfl
    have huniq_row : ∀ c ∈ cols, ∃! r : Fin 4, 0 < x.1 (r, c) := by
      intro c hc
      rcases (Finset.mem_filter.mp hc).2 with ⟨r, hr⟩
      refine ⟨r, hr, fun r' hr' => ?_⟩
      by_contra hne
      have h := x.2.2.2.1 (r', c) (r, c) (fun heq => hne (congrArg Prod.fst heq)) hr' hr
      exact h.2 rfl
    have hcard_eq : rows.card = cols.card := by
      apply Finset.card_bij (fun r hr => Classical.choose (huniq_col r hr).exists)
      · intro r hr
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, ⟨r, Classical.choose_spec (huniq_col r hr).exists⟩⟩
      · intro r₁ hr₁ r₂ hr₂ heq
        have h1 := Classical.choose_spec (huniq_col r₁ hr₁).exists
        have h2 := Classical.choose_spec (huniq_col r₂ hr₂).exists
        rw [← heq] at h2
        by_contra hne
        exact (x.2.2.2.1 _ _ (fun h => hne (congrArg Prod.fst h)) h1 h2).2 rfl
      · intro c hc
        rcases (Finset.mem_filter.mp hc).2 with ⟨r, hr⟩
        have hrm : r ∈ rows := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c, hr⟩⟩
        refine ⟨r, hrm, ?_⟩
        exact (huniq_col r hrm).unique (Classical.choose_spec (huniq_col r hrm).exists) hr
    have hcompl_le : Fintype.card {r : Fin 4 // r ∉ rows} ≤ Fintype.card {c : Fin 5 // c ∉ cols} := by
      simp only [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
      omega
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcompl_le
    let σfun : Fin 4 → Fin 5 := fun r =>
      if hr : r ∈ rows then Classical.choose (huniq_col r hr).exists
      else (emb ⟨r, hr⟩).1
    have hσ_inj : Function.Injective σfun := by
      intro r₁ r₂ h
      by_cases h1 : r₁ ∈ rows <;> by_cases h2 : r₂ ∈ rows
      · simp only [σfun, dif_pos h1, dif_pos h2] at h
        have hp1 := Classical.choose_spec (huniq_col r₁ h1).exists
        have hp2 := Classical.choose_spec (huniq_col r₂ h2).exists
        rw [← h] at hp2
        by_contra hne
        exact (x.2.2.2.1 _ _ (fun heq => hne (congrArg Prod.fst heq)) hp1 hp2).2 rfl
      · simp only [σfun, dif_pos h1, dif_neg h2] at h
        have hp1 := Classical.choose_spec (huniq_col r₁ h1).exists
        have hmem : (emb ⟨r₂, h2⟩).1 ∈ cols := by
          rw [← h, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, ⟨r₁, hp1⟩⟩
        exact absurd hmem (emb ⟨r₂, h2⟩).2
      · simp only [σfun, dif_neg h1, dif_pos h2] at h
        have hp2 := Classical.choose_spec (huniq_col r₂ h2).exists
        have hmem : (emb ⟨r₁, h1⟩).1 ∈ cols := by
          rw [h, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, ⟨r₂, hp2⟩⟩
        exact absurd hmem (emb ⟨r₁, h1⟩).2
      · simp only [σfun, dif_neg h1, dif_neg h2] at h
        have heq := emb.injective (Subtype.ext h)
        exact congrArg Subtype.val heq
    have hpos_eq : ∀ r c, 0 < x.1 (r, c) → σfun r = c := by
      intro r c hrc
      have hr : r ∈ rows := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c, hrc⟩⟩
      simp only [σfun, dif_pos hr]
      exact (huniq_col r hr).unique (Classical.choose_spec (huniq_col r hr).exists) hrc
    have hzero_off : ∀ r c, σfun r ≠ c → x.1 (r, c) = 0 := by
      intro r c hne
      have hge := x.2.1 (r, c)
      rcases lt_or_eq_of_le hge with hlt | heq
      · exact absurd (hpos_eq r c hlt) hne
      · exact heq.symm
    let t : IdealTetra := ⟨fun r => x.1 (r, σfun r), by
      refine ⟨fun r => x.2.1 (r, σfun r), ?_, ?_⟩
      · have hsum := x.2.2.1
        rw [Fintype.sum_prod_type] at hsum
        rw [← hsum]
        apply Finset.sum_congr rfl
        intro r _
        symm
        calc
          ∑ c : Fin 5, x.1 (r, c)
            = ∑ c : Fin 5, (if σfun r = c then x.1 (r, σfun r) else 0) := by
              apply Finset.sum_congr rfl
              intro c _
              split_ifs with hc
              · rw [hc]
              · exact hzero_off r c hc
          _ = x.1 (r, σfun r) := by simp
      · rcases x.2.2.2.2 with ⟨c, d, hcd, hc, hd⟩
        have h1 := hpos_eq c.1 c.2 hc
        have h2 := hpos_eq d.1 d.2 hd
        have hne : c.1 ≠ d.1 := (x.2.2.2.1 c d hcd hc hd).1
        exact ⟨c.1, d.1, hne, by simpa [h1] using hc, by simpa [h2] using hd⟩⟩
    refine ⟨(⟨σfun, hσ_inj⟩, t), ?_⟩
    apply Subtype.ext
    apply PiLp.ext
    intro c
    dsimp [ψ, t]
    split_ifs with hc
    · rw [hc]
    · exact (hzero_off c.1 c.2 hc).symm
  have hψ_closed : IsClosedMap ψ := by
    intro C hC
    have hunion : ψ '' C = ⋃ σ : Rook, (fun t : IdealTetra => ψ (σ, t)) '' {t | (σ, t) ∈ C} := by
      ext x
      simp only [Set.mem_image, Set.mem_iUnion]
      constructor
      · rintro ⟨⟨σ, t⟩, hp, rfl⟩
        exact ⟨σ, t, hp, rfl⟩
      · rintro ⟨σ, t, ht, rfl⟩
        exact ⟨(σ, t), ht, rfl⟩
    rw [hunion]
    refine isClosed_iUnion_of_finite fun σ => ?_
    let Cσ : Set IdealTetra := {t | (σ, t) ∈ C}
    have hCσ : IsClosed Cσ :=
      hC.preimage (Continuous.prodMk continuous_const continuous_id)
    let Fσ : Set ↥IdealChessboard := {x | ∀ r c, σ.1 r ≠ c → x.1 (r, c) = 0}
    have hFσ : IsClosed Fσ := by
      have heq : Fσ = ⋂ (p : {c : Cell // σ.1 c.1 ≠ c.2}),
          {x : ↥IdealChessboard | x.1 p.1 = 0} := by
        ext x
        simp [Fσ]
      rw [heq]
      refine isClosed_iInter fun p => ?_
      exact isClosed_eq ((PiLp.continuous_apply 2 (fun _ : Cell => ℝ) p.1).comp continuous_subtype_val)
        continuous_const
    let πσ : Fσ → IdealTetra := fun x =>
      ⟨fun r => x.1.1 (r, σ.1 r), by
        refine ⟨fun r => x.1.2.1 (r, σ.1 r), ?_, ?_⟩
        · have hsum := x.1.2.2.1
          rw [Fintype.sum_prod_type] at hsum
          rw [← hsum]
          apply Finset.sum_congr rfl
          intro r _
          symm
          calc
            ∑ c : Fin 5, x.1.1 (r, c)
              = ∑ c : Fin 5, (if σ.1 r = c then x.1.1 (r, σ.1 r) else 0) := by
                apply Finset.sum_congr rfl
                intro c _
                split_ifs with hc
                · rw [hc]
                · exact x.2 r c hc
            _ = x.1.1 (r, σ.1 r) := by simp
        · rcases x.1.2.2.2.2 with ⟨c, d, hcd, hc, hd⟩
          have hc' : σ.1 c.1 = c.2 := by
            by_contra hne
            rw [x.2 c.1 c.2 hne] at hc
            exact lt_irrefl 0 hc
          have hd' : σ.1 d.1 = d.2 := by
            by_contra hne
            rw [x.2 d.1 d.2 hne] at hd
            exact lt_irrefl 0 hd
          have hne : c.1 ≠ d.1 := (x.1.2.2.2.1 c d hcd hc hd).1
          exact ⟨c.1, d.1, hne, by simpa [hc'] using hc, by simpa [hd'] using hd⟩⟩
    have hπσ_cont : Continuous πσ := by
      refine Continuous.subtype_mk ?_ _
      rw [continuous_pi_iff]
      intro r
      exact (PiLp.continuous_apply 2 (fun _ : Cell => ℝ) (r, σ.1 r)).comp
        (continuous_subtype_val.comp continuous_subtype_val)
    have himg : (fun t : IdealTetra => ψ (σ, t)) '' Cσ = Subtype.val '' (πσ ⁻¹' Cσ) := by
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        have hxF : ψ (σ, t) ∈ Fσ := by
          intro r c hne
          dsimp [ψ]
          rw [if_neg hne]
        refine ⟨⟨ψ (σ, t), hxF⟩, ?_, rfl⟩
        have hπeq : πσ ⟨ψ (σ, t), hxF⟩ = t := by
          ext r
          dsimp [πσ, ψ]
          rw [if_pos rfl]
        simpa [Set.mem_preimage, hπeq] using ht
      · rintro ⟨⟨x, hxF⟩, hxC, rfl⟩
        refine ⟨πσ ⟨x, hxF⟩, hxC, ?_⟩
        apply Subtype.ext
        apply PiLp.ext
        intro c
        dsimp [ψ, πσ]
        split_ifs with hc
        · rw [hc]
        · exact (hxF c.1 c.2 hc).symm
    rw [himg]
    exact hFσ.isClosedEmbedding_subtypeVal.isClosedMap _ (hCσ.preimage hπσ_cont)
  let qf : Quot rel → ↥IdealChessboard :=
    Quot.lift ψ (fun p q h => (hψ_ker p q).2 h)
  have hqf_cont : Continuous qf := continuous_quot_lift _ hψ_cont
  have hqf_bij : Function.Bijective qf := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      refine Quot.inductionOn a (fun p => Quot.inductionOn b (fun q => ?_)) hab
      intro hpq
      exact Quot.sound ((hψ_ker p q).1 hpq)
    · intro x
      rcases hψ_surj x with ⟨p, rfl⟩
      exact ⟨Quot.mk rel p, rfl⟩
  have hqf_closed : IsClosedMap qf := by
    intro A hA
    have hpre : IsClosed (Quot.mk rel ⁻¹' A) := hA.preimage continuous_quot_mk
    have heq : qf '' A = ψ '' (Quot.mk rel ⁻¹' A) := by
      ext x
      constructor
      · rintro ⟨a, ha, rfl⟩
        refine Quot.inductionOn a (fun p hp => ⟨p, hp, rfl⟩) ha
      · rintro ⟨p, hp, rfl⟩
        exact ⟨Quot.mk rel p, hp, rfl⟩
    rw [heq]
    exact hψ_closed _ hpre
  exact homeomorph_of_continuous_bijective_isClosedMap qf hqf_cont hqf_bij hqf_closed

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_opg_the_4x5_chessboard_complex_is_the_complement_of_a_link_which_link.main := by
  intro h1 h2 h3
  obtain ⟨eQuot⟩ := idealChessboard_homeomorph_quot
  rcases h3 with ⟨f, hf_cont, hf_bij⟩
  let g : ↥IdealChessboard → {z : ↥ThreeSphere // z ∉ chessboardLink} := f ∘ eQuot.symm
  have hg_cont : Continuous g := hf_cont.comp eQuot.symm.continuous
  have hg_bij : Function.Bijective g := hf_bij.comp eQuot.symm.bijective
  have hg_open : IsOpenMap g :=
    h2 ↥IdealChessboard {z : ↥ThreeSphere // z ∉ chessboardLink}
      h1 linkComplement_locally_euclidean g hg_cont hg_bij.1
  exact homeomorph_of_continuous_bijective_isOpenMap g hg_cont hg_bij hg_open

end OMA.R_opg_the_4x5_chessboard_complex_is_the_complement_of_a_link_which_link_R1
