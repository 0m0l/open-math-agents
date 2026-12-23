import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Step PoincareConjecture.poincare_conjecture.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction PoincareConjecture.poincare_conjecture.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1
-- Credit: @ZenimXD

open Geometry Set Filter Metric ContinuousLinearMap
open scoped Topology unitInterval

namespace PoincareH1

variable {m : ℕ}

abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)

noncomputable def q0 (K : SimplicialComplex ℝ (E m)) (s : Finset (E m)) : Set (E m) :=
  letI : DecidableEq (E m) := Classical.decEq (E m)
  ⋃ t ∈ {t | t ∈ K.faces ∧ s ∪ t ∈ K.faces}, convexHull ℝ (t : Set (E m))

def q1 (K : SimplicialComplex ℝ (E m)) (s : Finset (E m)) : Type :=
  {P : Submodule ℝ (E m) //
    Module.finrank ℝ P + 3 = m ∧
    ∀ x ∈ q0 K s, ∀ y ∈ q0 K s, x - y ∈ P → x = y}

noncomputable def q11 (K : SimplicialComplex ℝ (E m)) (s : Finset (E m)) :
    TopologicalSpace (q1 K s) :=
  TopologicalSpace.induced (fun P : q1 K s => P.val.starProjection) inferInstance

def q6 (K : SimplicialComplex ℝ (E m)) (k : ℕ) : Set (E m) :=
  ⋃ s ∈ {s | s ∈ K.faces ∧ s.card ≤ k}, convexHull ℝ (s : Set (E m))

lemma q21 (K : SimplicialComplex ℝ (E m)) {s₁ s₂ : Finset (E m)}
    (hs : s₁ ⊆ s₂) : q0 K s₂ ⊆ q0 K s₁ := by
  letI : DecidableEq (E m) := Classical.decEq (E m)
  intro x hx
  simp only [q0, mem_iUnion, mem_setOf_eq] at hx ⊢
  rcases hx with ⟨t, ⟨ht, q97⟩, hxt⟩
  have hsub : s₁ ∪ t ⊆ s₂ ∪ t := Finset.union_subset_union_left hs
  have hne : (s₁ ∪ t).Nonempty := (K.nonempty_of_mem_faces ht).mono Finset.subset_union_right
  exact ⟨t, ⟨ht, K.down_closed q97 hsub hne⟩, hxt⟩

lemma q35 (K : SimplicialComplex ℝ (E m)) {s₁ s₂ : Finset (E m)}
    (hs : s₁ ⊆ s₂) {P : Submodule ℝ (E m)}
    (hdim : Module.finrank ℝ P + 3 = m)
    (hsec : ∀ x ∈ q0 K s₁, ∀ y ∈ q0 K s₁, x - y ∈ P → x = y) :
    ∀ x ∈ q0 K s₂, ∀ y ∈ q0 K s₂, x - y ∈ P → x = y := by
  intro x hx y hy hxy
  exact hsec x (q21 K hs hx) y (q21 K hs hy) hxy

lemma q2 (s : Finset (E m)) :
    IsCompact (convexHull ℝ (s : Set (E m))) :=
  (Finset.finite_toSet s).isCompact_convexHull ℝ

lemma q36 (K : SimplicialComplex ℝ (E m)) (hfin : K.faces.Finite) (k : ℕ) :
    IsCompact (q6 K k) := by
  have hsub : ({s | s ∈ K.faces ∧ s.card ≤ k} : Set (Finset (E m))).Finite :=
    hfin.subset (fun _ hs => hs.1)
  exact hsub.isCompact_biUnion (fun s _ => q2 s)

lemma q25 (K : SimplicialComplex ℝ (E m)) (hfin : K.faces.Finite) (k : ℕ) :
    IsClosed (q6 K k) :=
  (q36 K hfin k).isClosed

lemma skel_four_eq_space (K : SimplicialComplex ℝ (E m))
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4) :
    q6 K 4 = K.space := by
  ext x
  simp only [q6, SimplicialComplex.mem_space_iff, mem_iUnion, mem_setOf_eq]
  constructor
  · rintro ⟨s, ⟨hs, _⟩, hxs⟩
    exact ⟨s, hs, hxs⟩
  · rintro ⟨s, hs, hxs⟩
    obtain ⟨t, _, hst, ht4⟩ := hpure s hs
    exact ⟨s, ⟨hs, ht4 ▸ Finset.card_le_card hst⟩, hxs⟩

lemma q8 (K : SimplicialComplex ℝ (E m))
    {s : Finset (E m)} (hs : s ∈ K.faces) (k : ℕ) :
    ∀ x ∈ convexHull ℝ (s : Set (E m)) ∩ q6 K k,
      ∃ r : Finset (E m), r ∈ K.faces ∧ r ⊆ s ∧ r.card ≤ k ∧ x ∈ convexHull ℝ (r : Set (E m)) := by
  classical
  rintro x ⟨hxs, q15⟩
  simp only [q6, mem_iUnion, mem_setOf_eq] at q15
  rcases q15 with ⟨t, ⟨ht, htcard⟩, hxt⟩
  have hinter : x ∈ convexHull ℝ ((s ∩ t : Finset (E m)) : Set (E m)) := by
    have h1 : x ∈ convexHull ℝ (s : Set (E m)) ∩ convexHull ℝ (t : Set (E m)) := ⟨hxs, hxt⟩
    rw [K.convexHull_inter_convexHull hs ht] at h1
    simpa [Finset.coe_inter] using h1
  have hne : (s ∩ t).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hinter
  refine ⟨s ∩ t, K.down_closed hs Finset.inter_subset_left hne,
    Finset.inter_subset_left, le_trans (Finset.card_le_card Finset.inter_subset_right) htcard,
    hinter⟩

lemma q9 (K : SimplicialComplex ℝ (E m)) (k : ℕ)
    {P : Submodule ℝ (E m)} {x : E m} (hx : x ∈ q6 K k)
    (hdim : Module.finrank ℝ P + 3 = m)
    (hsk : ∀ r ∈ K.faces, r.card ≤ k → x ∈ convexHull ℝ (r : Set (E m)) →
      ∀ u ∈ q0 K r, ∀ v ∈ q0 K r, u - v ∈ P → u = v) :
    ∀ s ∈ K.faces, x ∈ convexHull ℝ (s : Set (E m)) →
      ∀ u ∈ q0 K s, ∀ v ∈ q0 K s, u - v ∈ P → u = v := by
  intro s hs hxs
  obtain ⟨r, hr, hrs, q16, hxr⟩ := q8 K hs k x ⟨hxs, hx⟩
  exact q35 K hrs hdim (hsk r hr q16 hxr)

lemma q32 (K : SimplicialComplex ℝ (E m))
    (hfin : K.faces.Finite) {k : ℕ} (hk : 1 ≤ k)
    {s : Finset (E m)} (hs : s ∈ K.faces) (hscard : s.card = k + 1)
    (q80 : @ContractibleSpace (q1 K s) (q11 K s))
    (f : E m → Submodule ℝ (E m))
    (hf_cont : ContinuousOn (fun x => (f x).starProjection) (q6 K k))
    (q17 : ∀ x ∈ q6 K k, Module.finrank ℝ (f x) + 3 = m)
    (q19 : ∀ x ∈ q6 K k, ∀ r ∈ K.faces, x ∈ convexHull ℝ (r : Set (E m)) →
      ∀ u ∈ q0 K r, ∀ v ∈ q0 K r, u - v ∈ f x → u = v) :
    ∃ g : E m → Submodule ℝ (E m),
      ContinuousOn (fun x => (g x).starProjection) (convexHull ℝ (s : Set (E m))) ∧
      (∀ x ∈ convexHull ℝ (s : Set (E m)), Module.finrank ℝ (g x) + 3 = m) ∧
      (∀ x ∈ convexHull ℝ (s : Set (E m)),
        ∀ u ∈ q0 K s, ∀ v ∈ q0 K s, u - v ∈ g x → u = v) ∧
      (∀ x ∈ convexHull ℝ (s : Set (E m)) ∩ q6 K k, g x = f x) := by
  classical
  letI : TopologicalSpace (q1 K s) := q11 K s
  haveI : ContractibleSpace (q1 K s) := q80
  have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
  have q5 : (0 : ℝ) < (s.card : ℝ) := by
    exact_mod_cast (show 0 < s.card by omega)
  -- Extend s to an affine basis of E m
  have hindep : AffineIndependent ℝ (Subtype.val : ↥(s : Set (E m)) → E m) := K.indep hs
  obtain ⟨t, hst, ht_indep, ht_span⟩ := exists_subset_affineIndependent_affineSpan_eq_top hindep
  let b : AffineBasis (↥t) ℝ (E m) := ⟨Subtype.val, ht_indep, by simpa using ht_span⟩
  let w : E m → E m → ℝ := fun v x =>
    if hv : v ∈ t then b.coord ⟨v, hv⟩ x else 0
  have q43 : ∀ v ∈ s, Continuous (w v) := by
    intro v hv
    have hvt : v ∈ t := hst hv
    have : w v = fun x => b.coord ⟨v, hvt⟩ x := by
      ext x
      simp [w, hvt]
    rw [this]
    exact continuous_barycentric_coord b ⟨v, hvt⟩
  -- Barycentric coordinate identities for points in convexHull r (r ⊆ s)
  have q10 : ∀ {r : Finset (E m)}, r ⊆ s → ∀ x ∈ convexHull ℝ (r : Set (E m)),
      (∀ v ∈ s, 0 ≤ w v x) ∧ (∑ v ∈ s, w v x = 1) ∧
      (∑ v ∈ s, w v x • v = x) ∧ (∀ v ∈ s, v ∉ r → w v x = 0) := by
    intro r hrs x hx
    rw [Finset.convexHull_eq] at hx
    rcases hx with ⟨c, q27, hc_sum, rfl⟩
    let c' : ↥t → ℝ := fun p => if (p : E m) ∈ r then c p else 0
    let r' : Finset (↥t) := r.attach.map ⟨fun p => ⟨p.1, hst (hrs p.2)⟩, by
      intro a b hab; exact Subtype.ext (congrArg (Subtype.val : ↥t → E m) hab)⟩
    have q37 : r'.sum c' = 1 := by
      rw [Finset.sum_map]
      have : ∑ p ∈ r.attach, c' ⟨p.1, hst (hrs p.2)⟩ = ∑ p ∈ r, c p := by
        calc
          ∑ p ∈ r.attach, c' ⟨p.1, hst (hrs p.2)⟩
              = ∑ p ∈ r.attach, c p.1 := Finset.sum_congr rfl (fun p _ => if_pos p.2)
          _ = ∑ p ∈ r, c p := Finset.sum_attach r c
      exact this.trans hc_sum
    have q47 : r.centerMass c id = r'.affineCombination ℝ b c' := by
      rw [r.centerMass_eq_of_sum_1 id hc_sum, Finset.affineCombination_eq_linear_combination _ _ _ q37]
      rw [Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, id_eq]
      calc
        ∑ p ∈ r, c p • p = ∑ p ∈ r.attach, c p.1 • p.1 := (Finset.sum_attach r (fun p => c p • p)).symm
        _ = ∑ p ∈ r.attach, c' ⟨p.1, hst (hrs p.2)⟩ • b ⟨p.1, hst (hrs p.2)⟩ :=
          Finset.sum_congr rfl (fun p _ => by
            change c p.1 • p.1 = (if p.1 ∈ r then c p.1 else 0) • p.1
            rw [if_pos p.2])
    have q38 : ∀ v ∈ s, w v (r.centerMass c id) = if v ∈ r then c v else 0 := by
      intro v hv
      have hvt : v ∈ t := hst hv
      rw [q47]
      simp only [w, hvt, dite_true]
      by_cases hvr : v ∈ r
      · have hmem : (⟨v, hvt⟩ : ↥t) ∈ r' := by
          simp only [r', Finset.mem_map, Finset.mem_attach, true_and, Function.Embedding.coeFn_mk]
          exact ⟨⟨v, hvr⟩, rfl⟩
        rw [b.coord_apply_combination_of_mem hmem q37]
      · have hnot : (⟨v, hvt⟩ : ↥t) ∉ r' := by
          simp only [r', Finset.mem_map, Finset.mem_attach, true_and, Function.Embedding.coeFn_mk,
            not_exists]
          intro p hp
          have hp' : p.1 = v := congrArg (Subtype.val : ↥t → E m) hp
          exact hvr (hp' ▸ p.2)
        rw [b.coord_apply_combination_of_notMem hnot q37]
        simp [hvr]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v hv
      rw [q38 v hv]
      split_ifs with hvr
      · exact q27 v hvr
      · exact le_rfl
    · calc
        ∑ v ∈ s, w v (r.centerMass c id)
            = ∑ v ∈ s, (if v ∈ r then c v else 0) := Finset.sum_congr rfl q38
        _ = ∑ v ∈ r, c v := by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hrs]
        _ = 1 := hc_sum
    · calc
        ∑ v ∈ s, w v (r.centerMass c id) • v
            = ∑ v ∈ s, (if v ∈ r then c v else 0) • v := Finset.sum_congr rfl (fun v hv => by rw [q38 v hv])
        _ = ∑ v ∈ s, (if v ∈ r then c v • v else 0) := Finset.sum_congr rfl (fun v _ => by split_ifs <;> simp)
        _ = ∑ v ∈ r, c v • v := by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hrs]
        _ = r.centerMass c id := (r.centerMass_eq_of_sum_1 id hc_sum).symm
    · intro v hv hvr
      rw [q38 v hv, if_neg hvr]
  -- Barycenter c_s
  let cs : E m := ((s.card : ℝ)⁻¹) • ∑ v ∈ s, v
  have hcs_mem : cs ∈ convexHull ℝ (s : Set (E m)) := by
    rw [Finset.convexHull_eq]
    refine ⟨fun _ => (s.card : ℝ)⁻¹, fun _ _ => inv_nonneg.mpr q5.le, ?_, ?_⟩
    · simp [q5.ne']
    · rw [s.centerMass_eq_of_sum_1 id (by simp [q5.ne'])]
      simp [cs, Finset.smul_sum]
  have q61 : ∀ v ∈ s, w v cs = (s.card : ℝ)⁻¹ := by
    intro v hv
    have hvt : v ∈ t := hst hv
    have q62 : ∑ _ ∈ s, (s.card : ℝ)⁻¹ = 1 := by simp [q5.ne']
    have q81 : cs = s.centerMass (fun _ => (s.card : ℝ)⁻¹) id := by
      rw [s.centerMass_eq_of_sum_1 id q62]
      simp [cs, Finset.smul_sum]
    let s' : Finset (↥t) := s.attach.map ⟨fun p => ⟨p.1, hst p.2⟩, by
      intro a b hab; exact Subtype.ext (congrArg (Subtype.val : ↥t → E m) hab)⟩
    have hsum' : s'.sum (fun _ => (s.card : ℝ)⁻¹) = 1 := by
      rw [Finset.sum_map]
      simp [q5.ne']
    have q47 : cs = s'.affineCombination ℝ b (fun _ => (s.card : ℝ)⁻¹) := by
      rw [q81, s.centerMass_eq_of_sum_1 id q62,
        Finset.affineCombination_eq_linear_combination _ _ _ hsum', Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, id_eq]
      exact (Finset.sum_attach s (fun p => (s.card : ℝ)⁻¹ • p)).symm
    have hmem : (⟨v, hvt⟩ : ↥t) ∈ s' := by
      simp only [s', Finset.mem_map, Finset.mem_attach, true_and, Function.Embedding.coeFn_mk]
      exact ⟨⟨v, hv⟩, rfl⟩
    rw [q47]
    simp only [w, hvt, dite_true]
    exact b.coord_apply_combination_of_mem hmem hsum'
  -- Minimum coordinate function and scaling lambda
  let q26 : E m → ℝ := fun x => s.inf' hs_ne (fun v => w v x)
  have q51 : Continuous q26 := by
    have : ∀ (r : Finset (E m)) (hr : r.Nonempty), r ⊆ s →
        Continuous (fun x => r.inf' hr (fun v => w v x)) := by
      intro r hr hrs
      induction r using Finset.induction_on with
      | empty => exact (Finset.not_nonempty_empty hr).elim
      | @insert a r' ha ih =>
        by_cases hr' : r'.Nonempty
        · have hsub : r' ⊆ s := Finset.Subset.trans (Finset.subset_insert a r') hrs
          have ha_s : a ∈ s := hrs (Finset.mem_insert_self a r')
          have heq : (fun x => (insert a r').inf' hr (fun v => w v x)) =
              fun x => min (w a x) (r'.inf' hr' (fun v => w v x)) := by
            ext x
            exact Finset.inf'_insert hr' (f := fun v => w v x)
          rw [heq]
          exact (q43 a ha_s).min (ih hr' hsub)
        · rw [Finset.not_nonempty_iff_eq_empty] at hr'
          subst hr'
          have ha_s : a ∈ s := hrs (Finset.mem_insert_self a ∅)
          simpa using q43 a ha_s
    exact this s hs_ne (Finset.Subset.refl s)
  let lam : E m → ℝ := fun x => (s.card : ℝ) * q26 x
  have q13 : Continuous lam := continuous_const.mul q51
  have q4 : ∀ x ∈ convexHull ℝ (s : Set (E m)), 0 ≤ lam x := by
    intro x hx
    have h1 := (q10 (Finset.Subset.refl s) x hx).1
    have hmin : 0 ≤ q26 x := (Finset.le_inf'_iff hs_ne _).mpr h1
    exact mul_nonneg q5.le hmin
  have q3 : ∀ x ∈ convexHull ℝ (s : Set (E m)), lam x ≤ 1 := by
    intro x hx
    have hsum := (q10 (Finset.Subset.refl s) x hx).2.1
    have hle : ∑ _ ∈ s, q26 x ≤ ∑ v ∈ s, w v x :=
      Finset.sum_le_sum (fun v hv => Finset.inf'_le (fun u => w u x) hv)
    rw [Finset.sum_const, nsmul_eq_mul, hsum] at hle
    exact hle
  have q70 : lam cs = 1 := by
    have hmin : q26 cs = (s.card : ℝ)⁻¹ := by
      apply le_antisymm
      · obtain ⟨v, hv⟩ := hs_ne
        exact le_trans (Finset.inf'_le (fun u => w u cs) hv) (q61 v hv).le
      · exact (Finset.le_inf'_iff hs_ne _).mpr (fun v hv => (q61 v hv).ge)
    simp [lam, hmin, q5.ne']
  have hlam_eq_one_iff : ∀ x ∈ convexHull ℝ (s : Set (E m)), lam x = 1 ↔ x = cs := by
    intro x hx
    constructor
    · intro h1
      have q29 : q26 x = (s.card : ℝ)⁻¹ := by
        have : (s.card : ℝ) * q26 x = 1 := h1
        field_simp [q5.ne'] at this ⊢
        linarith
      have hge : ∀ v ∈ s, (s.card : ℝ)⁻¹ ≤ w v x := by
        intro v hv
        rw [← q29]
        exact Finset.inf'_le (fun u => w u x) hv
      have hsum := (q10 (Finset.Subset.refl s) x hx).2.1
      have q71 : ∑ v ∈ s, (w v x - (s.card : ℝ)⁻¹) = 0 := by
        rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, nsmul_eq_mul,
          mul_inv_cancel₀ q5.ne', sub_self]
      have hall : ∀ v ∈ s, w v x = (s.card : ℝ)⁻¹ := by
        intro v hv
        have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun u hu => sub_nonneg.mpr (hge u hu))).mp q71 v hv
        linarith
      have hx_eq := (q10 (Finset.Subset.refl s) x hx).2.2.1
      rw [← hx_eq]
      calc
        ∑ v ∈ s, w v x • v = ∑ v ∈ s, (s.card : ℝ)⁻¹ • v :=
          Finset.sum_congr rfl (fun v hv => by rw [hall v hv])
        _ = cs := by simp [cs, Finset.smul_sum]
    · rintro rfl
      exact q70
  have q33 : ∀ x ∈ convexHull ℝ (s : Set (E m)) ∩ q6 K k, lam x = 0 := by
    intro x hx
    obtain ⟨r, _, hrs, q16, hxr⟩ := q8 K hs k x hx
    have hlt : r.card < s.card := by omega
    have q63 : ¬ s ⊆ r := fun hsr => not_lt_of_ge (Finset.card_le_card hsr) hlt
    obtain ⟨v₀, q34, q98⟩ := Finset.not_subset.mp q63
    have hw0 : w v₀ x = 0 := (q10 hrs x hxr).2.2.2 v₀ q34 q98
    have q72 : q26 x ≤ 0 := hw0 ▸ Finset.inf'_le (fun u => w u x) q34
    have q73 : 0 ≤ q26 x := (Finset.le_inf'_iff hs_ne _).mpr (q10 (Finset.Subset.refl s) x hx.1).1
    have q88 : q26 x = 0 := le_antisymm q72 q73
    simp [lam, q88]
  -- Radial projection onto boundary
  let rad : E m → E m := fun x => (1 - lam x)⁻¹ • (x - lam x • cs)
  have q7 : ∀ x ∈ convexHull ℝ (s : Set (E m)), lam x < 1 →
      rad x ∈ convexHull ℝ (s : Set (E m)) ∩ q6 K k := by
    intro x hx hlt
    have hpos : 0 < 1 - lam x := sub_pos.mpr hlt
    obtain ⟨v₀, q34, q44⟩ := Finset.exists_min_image s (fun v => w v x) hs_ne
    have q29 : q26 x = w v₀ x := by
      apply le_antisymm
      · exact Finset.inf'_le (fun u => w u x) q34
      · exact (Finset.le_inf'_iff hs_ne _).mpr q44
    let r : Finset (E m) := s.erase v₀
    have hrs : r ⊆ s := Finset.erase_subset v₀ s
    have q16 : r.card = k := by
      rw [Finset.card_erase_of_mem q34, hscard]
      omega
    have hr_ne : r.Nonempty := Finset.card_pos.mp (by omega)
    have q74 : r ∈ K.faces := K.down_closed hs hrs hr_ne
    let c : E m → ℝ := fun v => (w v x - w v₀ x) / (1 - lam x)
    have q27 : ∀ v ∈ r, 0 ≤ c v := by
      intro v hv
      exact div_nonneg (sub_nonneg.mpr (q44 v (hrs hv))) hpos.le
    have q64 : c v₀ = 0 := by simp [c]
    have hc_sum : ∑ v ∈ r, c v = 1 := by
      have h1 : ∑ v ∈ r, c v = ∑ v ∈ s, c v := by
        rw [← Finset.add_sum_erase s c q34, q64, zero_add]
      rw [h1]
      have q82 := (q10 (Finset.Subset.refl s) x hx).2.1
      calc
        ∑ v ∈ s, (w v x - w v₀ x) / (1 - lam x)
            = (∑ v ∈ s, (w v x - w v₀ x)) / (1 - lam x) := (Finset.sum_div _ _ _).symm
        _ = (1 - (s.card : ℝ) * w v₀ x) / (1 - lam x) := by
          rw [Finset.sum_sub_distrib, q82, Finset.sum_const, nsmul_eq_mul]
        _ = (1 - lam x) / (1 - lam x) := by rw [← q29]
        _ = 1 := div_self hpos.ne'
    have q75 : rad x = r.centerMass c id := by
      rw [r.centerMass_eq_of_sum_1 id hc_sum]
      simp only [id_eq]
      have h1 : ∑ v ∈ r, c v • v = ∑ v ∈ s, c v • v := by
        rw [← Finset.add_sum_erase s (fun v => c v • v) q34, q64, zero_smul, zero_add]
      rw [h1]
      have q83 := (q10 (Finset.Subset.refl s) x hx).2.2.1
      have q52 : lam x • cs = w v₀ x • ∑ v ∈ s, v := by
        simp only [lam, q29, cs, smul_smul]
        congr 1
        field_simp [q5.ne']
      calc
        rad x = (1 - lam x)⁻¹ • (∑ v ∈ s, w v x • v - w v₀ x • ∑ v ∈ s, v) := by
          dsimp only [rad]
          rw [q83, q52]
        _ = (1 - lam x)⁻¹ • ∑ v ∈ s, (w v x - w v₀ x) • v := by
          rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl (fun v _ => ?_)
          rw [sub_smul]
        _ = ∑ v ∈ s, c v • v := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl (fun v _ => ?_)
          simp only [c, div_eq_inv_mul, mul_smul]
    have q53 : rad x ∈ convexHull ℝ (r : Set (E m)) := by
      rw [Finset.convexHull_eq]
      exact ⟨c, q27, hc_sum, q75.symm⟩
    refine ⟨convexHull_mono (Finset.coe_subset.mpr hrs) q53, ?_⟩
    simp only [q6, mem_iUnion, mem_setOf_eq]
    exact ⟨r, ⟨q74, q16.le⟩, q53⟩
  have q76 : ∀ x ∈ convexHull ℝ (s : Set (E m)) ∩ q6 K k, rad x = x := by
    intro x hx
    simp [rad, q33 x hx]
  -- Contracting homotopy on transGrass K s
  obtain ⟨p₀, ⟨H⟩⟩ := id_nullhomotopic (q1 K s)
  -- Helper to lift f x into transGrass K s for x ∈ Δ_s ∩ skel K k
  let q12 : ∀ x, x ∈ convexHull ℝ (s : Set (E m)) ∩ q6 K k → q1 K s :=
    fun x hx => ⟨f x, q17 x hx.2, q19 x hx.2 s hs hx.1⟩
  -- Define φ : Δ_s → transGrass K s
  let Δ : Set (E m) := convexHull ℝ (s : Set (E m))
  let φ : Δ → q1 K s := fun x =>
    if h : lam x.1 < 1 then
      H (⟨lam x.1, q4 x.1 x.2, q3 x.1 x.2⟩,
        q12 (rad x.1) (q7 x.1 x.2 h))
    else
      p₀
  have hφ_cont : Continuous φ := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hlt : lam x.1 < 1
    · -- Away from barycenter: open set {y : Δ | lam y.1 < 1}
      let U : Set Δ := {y : Δ | lam y.1 < 1}
      have q22 : IsOpen U := isOpen_lt (q13.comp continuous_subtype_val) continuous_const
      have hxU : x ∈ U := hlt
      have q39 : Continuous (fun y : Δ =>
          (⟨lam y.1, q4 y.1 y.2, q3 y.1 y.2⟩ : I)) :=
        Continuous.subtype_mk (q13.comp continuous_subtype_val) _
      have q48 : ContinuousAt (fun y : Δ => rad y.1) x := by
        have hsub : ContinuousAt (fun y : Δ => 1 - lam y.1) x :=
          continuousAt_const.sub (q13.continuousAt.comp continuous_subtype_val.continuousAt)
        have hne : 1 - lam x.1 ≠ 0 := (sub_pos.mpr hlt).ne'
        have hvec : ContinuousAt (fun y : Δ => y.1 - lam y.1 • cs) x :=
          continuous_subtype_val.continuousAt.sub
            ((q13.continuousAt.comp continuous_subtype_val.continuousAt).smul continuousAt_const)
        exact (hsub.inv₀ hne).smul hvec
      have q41 : ContinuousAt (fun y : Δ => (f (rad y.1)).starProjection) x := by
        have q77 : rad x.1 ∈ q6 K k := (q7 x.1 x.2 hlt).2
        have q78 : ContinuousWithinAt (fun z => (f z).starProjection) (q6 K k) (rad x.1) :=
          hf_cont (rad x.1) q77
        have hmaps : ∀ᶠ y in 𝓝 x, rad y.1 ∈ q6 K k := by
          filter_upwards [q22.mem_nhds hxU] with y hy
          exact (q7 y.1 y.2 hy).2
        exact q78.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ q48 hmaps)
      have hind : Topology.IsInducing (fun P : q1 K s => P.val.starProjection) := ⟨rfl⟩
      have q45 : ContinuousAt (fun y : Δ =>
          if h : lam y.1 < 1 then q12 (rad y.1) (q7 y.1 y.2 h) else p₀) x := by
        rw [hind.continuousAt_iff]
        have hev : (fun y : Δ => (if h : lam y.1 < 1 then q12 (rad y.1) (q7 y.1 y.2 h) else p₀).val.starProjection)
            =ᶠ[𝓝 x] (fun y : Δ => (f (rad y.1)).starProjection) := by
          filter_upwards [q22.mem_nhds hxU] with y hy
          have q31 : lam y.1 < 1 := hy
          simp [q31, q12]
        exact q41.congr hev.symm
      have q46 : ContinuousAt (fun y : Δ =>
          H (⟨lam y.1, q4 y.1 y.2, q3 y.1 y.2⟩,
            if h : lam y.1 < 1 then q12 (rad y.1) (q7 y.1 y.2 h) else p₀)) x :=
        H.continuous.continuousAt.comp (q39.continuousAt.prodMk q45)
      have q89 : φ =ᶠ[𝓝 x] (fun y : Δ =>
          H (⟨lam y.1, q4 y.1 y.2, q3 y.1 y.2⟩,
            if h : lam y.1 < 1 then q12 (rad y.1) (q7 y.1 y.2 h) else p₀)) := by
        filter_upwards [q22.mem_nhds hxU] with y hy
        have q31 : lam y.1 < 1 := hy
        simp only [φ, q31, dite_true]
      exact q46.congr q89.symm
    · -- At barycenter: lam x.1 = 1, use compactness of boundary + tube lemma
      have q90 : lam x.1 = 1 := le_antisymm (q3 x.1 x.2) (not_lt.mp hlt)
      have hφx : φ x = p₀ := by simp [φ, hlt]
      rw [ContinuousAt, hφx, _root_.tendsto_nhds]
      intro U q22 q84
      let Bset : Set (E m) := Δ ∩ q6 K k
      have q42 : IsCompact Bset :=
        (q2 s).inter_right (q25 K hfin k)
      let q49 : Bset → q1 K s := fun y => q12 y.1 y.2
      have hind : Topology.IsInducing (fun P : q1 K s => P.val.starProjection) := ⟨rfl⟩
      have q50 : Continuous q49 := by
        rw [hind.continuous_iff]
        have hcomp : (fun P : q1 K s => P.val.starProjection) ∘ q49 =
            (fun z => (f z).starProjection) ∘ (Subtype.val : Bset → E m) := rfl
        rw [hcomp]
        exact (hf_cont.mono Set.inter_subset_right).comp_continuous continuous_subtype_val (fun y => y.2)
      let B : Set (q1 K s) := q49 '' Set.univ
      have q54 : IsCompact B := by
        haveI : CompactSpace Bset := isCompact_iff_compactSpace.mp q42
        exact isCompact_univ.image q50
      have q57 : ({(1 : I)} : Set I) ×ˢ B ⊆ H ⁻¹' U := by
        rintro ⟨t', q⟩ ⟨ht', _⟩
        rw [Set.mem_singleton_iff] at ht'
        subst ht'
        simpa [Set.mem_preimage] using q84
      obtain ⟨u, v, hu_open, _, h1u, hBv, huv⟩ :=
        generalized_tube_lemma isCompact_singleton q54 (q22.preimage H.continuous) q57
      have q39 : Continuous (fun y : Δ =>
          (⟨lam y.1, q4 y.1 y.2, q3 y.1 y.2⟩ : I)) :=
        Continuous.subtype_mk (q13.comp continuous_subtype_val) _
      have q58 : IsOpen ((fun y : Δ =>
          (⟨lam y.1, q4 y.1 y.2, q3 y.1 y.2⟩ : I)) ⁻¹' u) :=
        hu_open.preimage q39
      have q85 : x ∈ (fun y : Δ =>
          (⟨lam y.1, q4 y.1 y.2, q3 y.1 y.2⟩ : I)) ⁻¹' u := by
        have q99 : (⟨lam x.1, q4 x.1 x.2, q3 x.1 x.2⟩ : I) = 1 :=
          Subtype.ext q90
        simpa [Set.mem_preimage, q99] using h1u (Set.mem_singleton (1 : I))
      filter_upwards [q58.mem_nhds q85] with y hy
      change φ y ∈ U
      by_cases q31 : lam y.1 < 1
      · simp only [φ, q31, dite_true]
        have q91 : q12 (rad y.1) (q7 y.1 y.2 q31) ∈ B :=
          ⟨⟨rad y.1, q7 y.1 y.2 q31⟩, Set.mem_univ _, rfl⟩
        have hyu : (⟨lam y.1, q4 y.1 y.2, q3 y.1 y.2⟩ : I) ∈ u := hy
        exact huv ⟨hyu, hBv q91⟩
      · simp only [φ, q31, dite_false]
        exact q84
  -- Define total function g : E m → Submodule ℝ (E m)
  let g : E m → Submodule ℝ (E m) := fun x =>
    if hx : x ∈ Δ then (φ ⟨x, hx⟩).val else p₀.val
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have q55 : Continuous (fun x : Δ => (φ x).val.starProjection) :=
      continuous_induced_dom.comp hφ_cont
    have heq : (convexHull ℝ (s : Set (E m))).domRestrict (fun x => (g x).starProjection) =
        fun x : Δ => (φ x).val.starProjection := by
      funext x
      change (g x.1).starProjection = (φ x).val.starProjection
      have hgx : g x.1 = (φ x).val := dif_pos x.2
      rw [hgx]
    rw [heq]
    exact q55
  · intro x hx
    have hgx : g x = (φ ⟨x, hx⟩).val := dif_pos hx
    generalize hP : g x = P
    have hP' : P = (φ ⟨x, hx⟩).val := hP.symm.trans hgx
    subst hP'
    exact (φ ⟨x, hx⟩).2.1
  · intro x hx
    have hgx : g x = (φ ⟨x, hx⟩).val := dif_pos hx
    rw [hgx]
    exact (φ ⟨x, hx⟩).2.2
  · intro x hx
    have q92 : lam x = 0 := q33 x hx
    have hlt : lam x < 1 := by linarith
    have q93 : rad x = x := q76 x hx
    have hgx : g x = (φ ⟨x, hx.1⟩).val := dif_pos hx.1
    rw [hgx]
    dsimp only [φ]
    rw [dif_pos hlt]
    have q100 : (⟨lam x, q4 x hx.1, q3 x hx.1⟩ : I) = 0 := Subtype.ext q92
    have q65 : q12 (rad x) (q7 x hx.1 hlt) = q12 x hx := by
      apply Subtype.ext
      simp [q12, q93]
    rw [q100, q65]
    change (H (0, q12 x hx)).val = f x
    rw [H.apply_zero]
    rfl

lemma q18 {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {ι : Type*} {s : Set ι} (hs : s.Finite) {t : ι → Set α} {f : α → β}
    (ht : ∀ i ∈ s, IsClosed (t i)) (hf : ∀ i ∈ s, ContinuousOn f (t i)) :
    ContinuousOn f (⋃ i ∈ s, t i) := by
  classical
  have hU : (⋃ i ∈ s, t i) = ⋃ i ∈ hs.toFinset, t i := by
    ext x
    simp
  rw [hU]
  have ht' : ∀ i ∈ hs.toFinset, IsClosed (t i) := fun i hi => ht i (hs.mem_toFinset.mp hi)
  have hf' : ∀ i ∈ hs.toFinset, ContinuousOn f (t i) := fun i hi => hf i (hs.mem_toFinset.mp hi)
  suffices h : ∀ (S : Finset ι), (∀ i ∈ S, IsClosed (t i)) → (∀ i ∈ S, ContinuousOn f (t i)) →
      ContinuousOn f (⋃ i ∈ S, t i) by
    exact h hs.toFinset ht' hf'
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ _
    simp
  | @insert a S _ ih =>
    intro htS hfS
    have hins : (⋃ i ∈ insert a S, t i) = t a ∪ ⋃ i ∈ S, t i := by
      ext x
      simp
    rw [hins]
    have q94 : IsClosed (⋃ i ∈ S, t i) :=
      S.finite_toSet.isClosed_biUnion (fun i hi => htS i (Finset.mem_insert_of_mem hi))
    exact (hfS a (Finset.mem_insert_self a S)).union_of_isClosed
      (ih (fun i hi => htS i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfS i (Finset.mem_insert_of_mem hi)))
      (htS a (Finset.mem_insert_self a S)) q94

lemma skel_extension (K : SimplicialComplex ℝ (E m))
    (hfin : K.faces.Finite)
    (h1 : ∀ s ∈ K.faces, s.card = 1 → Nonempty (q1 K s))
    (h2 : ∀ s ∈ K.faces, 2 ≤ s.card → @ContractibleSpace (q1 K s) (q11 K s)) :
    ∀ k : ℕ, 1 ≤ k →
      ∃ f : E m → Submodule ℝ (E m),
        ContinuousOn (fun x => (f x).starProjection) (q6 K k) ∧
        (∀ x ∈ q6 K k, Module.finrank ℝ (f x) + 3 = m) ∧
        (∀ x ∈ q6 K k, ∀ s ∈ K.faces, x ∈ convexHull ℝ (s : Set (E m)) →
          ∀ u ∈ q0 K s, ∀ v ∈ q0 K s, u - v ∈ f x → u = v) := by
  classical
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    -- Base case k = 1: skel K 1 is a finite set of vertices
    let f : E m → Submodule ℝ (E m) := fun x =>
      if h : {x} ∈ K.faces then (Classical.choice (h1 {x} h (Finset.card_singleton x))).val else ⊥
    have q66 : (q6 K 1).Finite := by
      have hsub : ({s | s ∈ K.faces ∧ s.card ≤ 1} : Set (Finset (E m))).Finite :=
        hfin.subset (fun _ hs => hs.1)
      refine hsub.biUnion (fun s hs => ?_)
      have q30 : s.card = 1 :=
        le_antisymm hs.2 (Finset.card_pos.mpr (K.nonempty_of_mem_faces hs.1))
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp q30
      simp
    have q40 : ∀ x ∈ q6 K 1, {x} ∈ K.faces := by
      intro x hx
      simp only [q6, mem_iUnion, mem_setOf_eq] at hx
      rcases hx with ⟨s, ⟨hs, hcard⟩, hxs⟩
      have q30 : s.card = 1 :=
        le_antisymm hcard (Finset.card_pos.mpr (K.nonempty_of_mem_faces hs))
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp q30
      simp only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hxs
      subst hxs
      exact hs
    refine ⟨f, ?_, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_restrict]
      haveI : Finite (q6 K 1) := q66.to_subtype
      exact continuous_of_discreteTopology
    · intro x hx
      have hx' : {x} ∈ K.faces := q40 x hx
      have hfx : f x = (Classical.choice (h1 {x} hx' (Finset.card_singleton x))).val := dif_pos hx'
      generalize hP : f x = P
      have hP' : P = (Classical.choice (h1 {x} hx' (Finset.card_singleton x))).val := hP.symm.trans hfx
      subst hP'
      exact (Classical.choice (h1 {x} hx' (Finset.card_singleton x))).2.1
    · intro x hx
      have hx' : {x} ∈ K.faces := q40 x hx
      have hfx : f x = (Classical.choice (h1 {x} hx' (Finset.card_singleton x))).val := dif_pos hx'
      have hdim : Module.finrank ℝ (f x) + 3 = m := by
        generalize hP : f x = P
        have hP' : P = (Classical.choice (h1 {x} hx' (Finset.card_singleton x))).val := hP.symm.trans hfx
        subst hP'
        exact (Classical.choice (h1 {x} hx' (Finset.card_singleton x))).2.1
      refine q9 K 1 hx hdim ?_
      intro r hr q16 hxr
      have q30 : r.card = 1 :=
        le_antisymm q16 (Finset.card_pos.mpr (K.nonempty_of_mem_faces hr))
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp q30
      simp only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hxr
      subst hxr
      rw [hfx]
      exact (Classical.choice (h1 {x} hx' (Finset.card_singleton x))).2.2
  | succ k hk ih =>
    obtain ⟨f, hf_cont, q17, q19⟩ := ih
    let F : Set (Finset (E m)) := {s | s ∈ K.faces ∧ s.card = k + 1}
    have q56 : F.Finite := hfin.subset (fun _ hs => hs.1)
    -- For each s ∈ F, choose an extension g s on convexHull ℝ s
    have hex : ∀ s ∈ F, ∃ g : E m → Submodule ℝ (E m),
        ContinuousOn (fun x => (g x).starProjection) (convexHull ℝ (s : Set (E m))) ∧
        (∀ x ∈ convexHull ℝ (s : Set (E m)), Module.finrank ℝ (g x) + 3 = m) ∧
        (∀ x ∈ convexHull ℝ (s : Set (E m)),
          ∀ u ∈ q0 K s, ∀ v ∈ q0 K s, u - v ∈ g x → u = v) ∧
        (∀ x ∈ convexHull ℝ (s : Set (E m)) ∩ q6 K k, g x = f x) := by
      intro s hs
      have hscard : s.card = k + 1 := hs.2
      exact q32 K hfin hk hs.1 hscard (h2 s hs.1 (by omega)) f hf_cont q17 q19
    let g : ∀ s : Finset (E m), s ∈ F → E m → Submodule ℝ (E m) :=
      fun s hs => Classical.choose (hex s hs)
    have q23 : ∀ (s : Finset (E m)) (hs : s ∈ F),
        ContinuousOn (fun x => (g s hs x).starProjection) (convexHull ℝ (s : Set (E m))) ∧
        (∀ x ∈ convexHull ℝ (s : Set (E m)), Module.finrank ℝ (g s hs x) + 3 = m) ∧
        (∀ x ∈ convexHull ℝ (s : Set (E m)),
          ∀ u ∈ q0 K s, ∀ v ∈ q0 K s, u - v ∈ g s hs x → u = v) ∧
        (∀ x ∈ convexHull ℝ (s : Set (E m)) ∩ q6 K k, g s hs x = f x) :=
      fun s hs => Classical.choose_spec (hex s hs)
    -- Glue f on skel K k and g s on convexHull ℝ s for s ∈ F
    let f' : E m → Submodule ℝ (E m) := fun x =>
      if x ∈ q6 K k then f x
      else if h : ∃ s ∈ F, x ∈ convexHull ℝ (s : Set (E m)) then
        g h.choose h.choose_spec.1 x
      else ⊥
    -- Pairwise intersections of distinct (k+1)-simplices lie in skel K k
    have q67 : ∀ s₁ ∈ F, ∀ s₂ ∈ F, s₁ ≠ s₂ →
        convexHull ℝ (s₁ : Set (E m)) ∩ convexHull ℝ (s₂ : Set (E m)) ⊆ q6 K k := by
      intro s₁ hs₁ s₂ hs₂ hne x ⟨hx₁, hx₂⟩
      have h1 : x ∈ convexHull ℝ ((s₁ ∩ s₂ : Finset (E m)) : Set (E m)) := by
        have h := (K.convexHull_inter_convexHull hs₁.1 hs₂.1).subset ⟨hx₁, hx₂⟩
        simpa [Finset.coe_inter] using h
      have q59 : (s₁ ∩ s₂).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        simp [hemp] at h1
      have q68 : (s₁ ∩ s₂).card < k + 1 := by
        have q95 : s₁ ∩ s₂ ⊂ s₁ := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, ?_⟩
          intro heq
          have hsub : s₁ ⊆ s₂ := heq ▸ Finset.inter_subset_right
          exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hs₁.2, hs₂.2]))
        calc
          (s₁ ∩ s₂).card < s₁.card := Finset.card_lt_card q95
          _ = k + 1 := hs₁.2
      simp only [q6, mem_iUnion, mem_setOf_eq]
      exact ⟨s₁ ∩ s₂, ⟨K.down_closed hs₁.1 Finset.inter_subset_left q59, Nat.lt_succ_iff.mp q68⟩, h1⟩
    have q14 : ∀ x ∈ q6 K k, f' x = f x := by
      intro x hx
      simp [f', hx]
    have q24 : ∀ (s : Finset (E m)) (hs : s ∈ F), ∀ x ∈ convexHull ℝ (s : Set (E m)),
        f' x = g s hs x := by
      intro s hs x hxs
      by_cases q15 : x ∈ q6 K k
      · rw [q14 x q15]
        exact ((q23 s hs).2.2.2 x ⟨hxs, q15⟩).symm
      · have q28 : ∃ r ∈ F, x ∈ convexHull ℝ (r : Set (E m)) := ⟨s, hs, hxs⟩
        simp only [f', q15, if_false, q28, dite_true]
        have q86 : q28.choose = s := by
          by_contra hne
          exact q15 (q67 q28.choose q28.choose_spec.1 s hs hne ⟨q28.choose_spec.2, hxs⟩)
        have hg_eq : ∀ (r₁ r₂ : Finset (E m)) (hr₁ : r₁ ∈ F) (hr₂ : r₂ ∈ F), r₁ = r₂ → g r₁ hr₁ x = g r₂ hr₂ x := by
          rintro r₁ r₂ hr₁ hr₂ rfl
          rfl
        exact hg_eq q28.choose s q28.choose_spec.1 hs q86
    have q20 : q6 K (k + 1) = q6 K k ∪ ⋃ s ∈ F, convexHull ℝ (s : Set (E m)) := by
      ext x
      simp only [q6, F, mem_union, mem_iUnion, mem_setOf_eq]
      constructor
      · rintro ⟨s, ⟨hs, hcard⟩, hxs⟩
        rcases Nat.le_succ_iff.mp hcard with hle | heq
        · exact Or.inl ⟨s, ⟨hs, hle⟩, hxs⟩
        · exact Or.inr ⟨s, ⟨hs, heq⟩, hxs⟩
      · rintro (⟨s, ⟨hs, hle⟩, hxs⟩ | ⟨s, ⟨hs, heq⟩, hxs⟩)
        · exact ⟨s, ⟨hs, Nat.le_succ_of_le hle⟩, hxs⟩
        · exact ⟨s, ⟨hs, heq.le⟩, hxs⟩
    refine ⟨f', ?_, ?_, ?_⟩
    · rw [q20]
      have q69 : ContinuousOn (fun x => (f' x).starProjection) (q6 K k) :=
        hf_cont.congr (fun x hx => by rw [q14 x hx])
      have q79 : ContinuousOn (fun x => (f' x).starProjection) (⋃ s ∈ F, convexHull ℝ (s : Set (E m))) :=
        q18 q56
          (fun s _ => (q2 s).isClosed)
          (fun s hs => (q23 s hs).1.congr (fun x hx => by rw [q24 s hs x hx]))
      have q96 : IsClosed (⋃ s ∈ F, convexHull ℝ (s : Set (E m))) :=
        q56.isClosed_biUnion (fun s _ => (q2 s).isClosed)
      exact q69.union_of_isClosed q79 (q25 K hfin k) q96
    · intro x hx
      rw [q20] at hx
      rcases hx with q15 | hxF
      · rw [q14 x q15]
        exact q17 x q15
      · simp only [mem_iUnion] at hxF
        rcases hxF with ⟨s, hs, hxs⟩
        rw [q24 s hs x hxs]
        exact (q23 s hs).2.1 x hxs
    · intro x hx
      have q87 : Module.finrank ℝ (f' x) + 3 = m := by
        rw [q20] at hx
        rcases hx with q15 | hxF
        · rw [q14 x q15]; exact q17 x q15
        · simp only [mem_iUnion] at hxF
          rcases hxF with ⟨s, hs, hxs⟩
          rw [q24 s hs x hxs]; exact (q23 s hs).2.1 x hxs
      refine q9 K (k + 1) hx q87 ?_
      intro r hr q16 hxr
      by_cases q15 : x ∈ q6 K k
      · rw [q14 x q15]
        exact q19 x q15 r hr hxr
      · have q60 : r.card = k + 1 := by
          rcases Nat.le_succ_iff.mp q16 with hle | heq
          · exfalso
            apply q15
            simp only [q6, mem_iUnion, mem_setOf_eq]
            exact ⟨r, ⟨hr, hle⟩, hxr⟩
          · exact heq
        have hrF : r ∈ F := ⟨hr, q60⟩
        rw [q24 r hrF x hxr]
        exact (q23 r hrF).2.2.1 x hxr

end PoincareH1

theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro m K
  dsimp only
  intro hfin hpure h1 h2
  obtain ⟨f, hf_cont, q17, q19⟩ := PoincareH1.skel_extension K hfin h1 h2 4 (by omega)
  have q101 : PoincareH1.q6 K 4 = K.space := PoincareH1.skel_four_eq_space K hpure
  rw [q101] at hf_cont q17 q19
  refine ⟨fun x => f x.1, ?_, ?_, ?_⟩
  · exact (continuousOn_iff_continuous_restrict.mp hf_cont)
  · intro x
    exact q17 x.1 x.2
  · intro x s hs hxs
    exact q19 x.1 x.2 s hs hxs
