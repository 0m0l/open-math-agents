import OMAStatements.S_mo_323527
namespace W323527
open OMA.S_mo_323527 Set Topology Classical

abbrev C := Subtype (fun x : ℝ => x ∈ cantorSet)

noncomputable def φ : C ≃ₜ (ℕ → Bool) := cantorSetHomeomorphNatToBool

noncomputable def apexRep : CantorCylinder := (⟨0, zero_mem_cantorSet⟩, ⟨1, by simp⟩)

noncomputable def apex : CantorFan := Quotient.mk collapseApex apexRep

lemma mk_apex (p : CantorCylinder) (hp : AtApex p) : Quotient.mk collapseApex p = apex :=
  Quotient.sound (Or.inr ⟨hp, rfl⟩)

noncomputable def height : CantorFan → ℝ :=
  Quotient.lift (fun p : CantorCylinder => (p.2 : ℝ)) (by
    intro p q h
    have h' : p = q ∨ (AtApex p ∧ AtApex q) := h
    rcases h' with rfl | ⟨hp, hq⟩
    · rfl
    · exact hp.trans hq.symm)

lemma height_cont : Continuous height :=
  Continuous.quotient_lift (continuous_subtype_val.comp continuous_snd) _

lemma height_apex : height apex = 1 := rfl

lemma height_eq_one {q : CantorFan} (h : height q = 1) : q = apex := by
  induction q using Quotient.inductionOn with
  | _ p => exact mk_apex p h

noncomputable def r (U : Set C) : CantorFan → CantorFan :=
  Quotient.lift (fun p : CantorCylinder =>
    if p.1 ∈ U then Quotient.mk collapseApex p else apex) (by
    intro p q h
    have h' : p = q ∨ (AtApex p ∧ AtApex q) := h
    rcases h' with rfl | ⟨hp, hq⟩
    · rfl
    · show (if p.1 ∈ U then Quotient.mk collapseApex p else apex) =
        (if q.1 ∈ U then Quotient.mk collapseApex q else apex)
      rw [mk_apex p hp, mk_apex q hq]; simp)

lemma r_mk (U : Set C) (p : CantorCylinder) :
    r U (Quotient.mk collapseApex p) = if p.1 ∈ U then Quotient.mk collapseApex p else apex := rfl

lemma r_cont {U : Set C} (hU : IsClopen U) : Continuous (r U) := by
  apply Continuous.quotient_lift
  apply Continuous.if
  · intro p hp
    have h1 : IsClopen {p : CantorCylinder | p.1 ∈ U} := hU.preimage continuous_fst
    rw [h1.frontier_eq] at hp; exact hp.elim
  · exact continuous_quot_mk
  · exact continuous_const

lemma r_apex (U : Set C) : r U apex = apex := by
  show r U (Quotient.mk collapseApex apexRep) = apex
  rw [r_mk]; split_ifs <;> rfl

lemma r_cases (U : Set C) (q : CantorFan) : r U q = q ∨ r U q = apex := by
  induction q using Quotient.inductionOn with
  | _ p => rw [r_mk]; by_cases h : p.1 ∈ U <;> simp [h]

lemma r_compl (U : Set C) (q : CantorFan) : r U q = q ∨ r Uᶜ q = q := by
  induction q using Quotient.inductionOn with
  | _ p => rw [r_mk, r_mk]; by_cases h : p.1 ∈ U <;> simp [h]

lemma r_idem (U : Set C) (q : CantorFan) : r U (r U q) = r U q := by
  induction q using Quotient.inductionOn with
  | _ p =>
    rw [r_mk]; by_cases h : p.1 ∈ U
    · rw [if_pos h, r_mk, if_pos h]
    · rw [if_neg h, r_apex]

lemma r_disj {U V : Set C} (hUV : Disjoint U V) (q : CantorFan) : r V (r U q) = apex := by
  induction q using Quotient.inductionOn with
  | _ p =>
    rw [r_mk]; by_cases h : p.1 ∈ U
    · rw [if_pos h, r_mk, if_neg (fun hv => Set.disjoint_left.mp hUV h hv)]
    · rw [if_neg h, r_apex]

lemma O_open {U : Set C} (hU : IsClopen U) : IsOpen {q : CantorFan | height (r U q) ≠ 1} :=
  isOpen_ne.preimage (height_cont.comp (r_cont hU))

lemma coord_clopen (i : ℕ) (b : Bool) : IsClopen {t : C | φ t i = b} :=
  (isClopen_discrete ({b} : Set Bool)).preimage ((continuous_apply i).comp φ.continuous)

end W323527

open W323527 OMA.S_mo_323527 Set Topology Classical in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323527.main) := by
  rintro ⟨X, hXc, hXd, hprop⟩
  -- a clopen set and its complement
  have hU0 : IsClopen {t : C | φ t 0 = true} := coord_clopen 0 true
  have hO1 := O_open hU0
  have hO2 := O_open hU0.compl
  have hI0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
  have hne1 : ({q : CantorFan | height (r {t : C | φ t 0 = true} q) ≠ 1} ∩ X).Nonempty := by
    apply hXd.inter_open_nonempty _ hO1
    refine ⟨Quotient.mk collapseApex (φ.symm (fun _ => true), ⟨0, hI0⟩), ?_⟩
    show height (r _ (Quotient.mk collapseApex _)) ≠ 1
    rw [r_mk, if_pos (by simp)]
    show (0 : ℝ) ≠ 1
    norm_num
  have hne2 : ({q : CantorFan | height (r {t : C | φ t 0 = true}ᶜ q) ≠ 1} ∩ X).Nonempty := by
    apply hXd.inter_open_nonempty _ hO2
    refine ⟨Quotient.mk collapseApex (φ.symm (fun _ => false), ⟨0, hI0⟩), ?_⟩
    show height (r _ (Quotient.mk collapseApex _)) ≠ 1
    rw [r_mk, if_pos (by simp)]
    show (0 : ℝ) ≠ 1
    norm_num
  have hapex : apex ∈ X := by
    by_contra hA
    have hsub : X ⊆ {q : CantorFan | height (r {t : C | φ t 0 = true} q) ≠ 1} ∪
        {q : CantorFan | height (r {t : C | φ t 0 = true}ᶜ q) ≠ 1} := by
      intro q hq
      have hq1 : height q ≠ 1 := fun h => hA (height_eq_one h ▸ hq)
      rcases r_compl {t : C | φ t 0 = true} q with h | h
      · left; show height (r _ q) ≠ 1; rw [h]; exact hq1
      · right; show height (r _ q) ≠ 1; rw [h]; exact hq1
    obtain ⟨q, _, hq1, hq2⟩ := hXc.isPreconnected _ _ hO1 hO2 hsub
      (by rw [Set.inter_comm]; exact hne1) (by rw [Set.inter_comm]; exact hne2)
    have e1 : r {t : C | φ t 0 = true} q = q := by
      rcases r_cases {t : C | φ t 0 = true} q with h | h
      · exact h
      · exact absurd (by rw [h]; rfl) hq1
    have e2 := r_disj (disjoint_compl_right (a := {t : C | φ t 0 = true})) q
    rw [e1] at e2
    exact hq2 (by rw [e2]; rfl)
  obtain ⟨x, hx1, hxX⟩ := hne1
  obtain ⟨⟨c, h⟩, rfl⟩ := Quotient.exists_rep x
  have hh1 : (h : ℝ) ≠ 1 := by
    intro hh
    apply hx1
    show height (r _ (Quotient.mk collapseApex (c, h))) = 1
    rw [mk_apex (c, h) hh, r_apex]; rfl
  set x : CantorFan := Quotient.mk collapseApex (c, h) with hxdef
  let U : ℕ → Set C := fun n => {t : C | (∀ i ∈ Finset.range n, φ t i = φ c i) ∧ φ t n ≠ φ c n}
  have hUc : ∀ n, IsClopen (U n) := by
    intro n
    have e : U n = (⋂ i ∈ Finset.range n, {t : C | φ t i = φ c i}) ∩ {t : C | φ t n = φ c n}ᶜ := by
      ext t; simp [U]
    rw [e]
    exact (isClopen_biInter_finset (fun i _ => coord_clopen i _)).inter (coord_clopen n _).compl
  have hUd : ∀ n m, n < m → Disjoint (U n) (U m) := by
    intro n m hnm
    rw [Set.disjoint_left]
    intro t ht1 ht2
    exact ht1.2 (ht2.1 n (Finset.mem_range.mpr hnm))
  have hUd' : ∀ n m, n ≠ m → Disjoint (U n) (U m) := by
    intro n m hnm
    rcases lt_or_gt_of_ne hnm with h | h
    · exact hUd n m h
    · exact (hUd m n h).symm
  let t : ℕ → C := fun n => φ.symm (Function.update (φ c) n (!φ c n))
  have htU : ∀ n, t n ∈ U n := by
    intro n
    refine ⟨fun i hi => ?_, ?_⟩
    · have : i ≠ n := ne_of_lt (Finset.mem_range.mp hi)
      simp [t, Function.update_of_ne this]
    · simp [t]
  have htend : Filter.Tendsto t Filter.atTop (𝓝 c) := by
    have h1 : Filter.Tendsto (fun n => Function.update (φ c) n (!φ c n)) Filter.atTop (𝓝 (φ c)) := by
      rw [tendsto_pi_nhds]
      intro i
      apply tendsto_const_nhds.congr'
      filter_upwards [Filter.eventually_gt_atTop i] with n hn
      rw [Function.update_of_ne (ne_of_lt hn)]
    have h2 := (φ.symm.continuous.tendsto (φ c)).comp h1
    rw [Homeomorph.symm_apply_apply] at h2
    exact h2
  have hpi : Continuous (fun s : C => Quotient.mk collapseApex (s, h)) :=
    continuous_quot_mk.comp (Continuous.prodMk continuous_id continuous_const)
  -- the two pieces
  let T : ℕ → Set CantorFan := fun par => ⋃ n, r (U (2 * n + par)) '' X
  have hTsub : ∀ par, T par ⊆ X := by
    intro par q hq
    obtain ⟨n, y, hy, rfl⟩ := Set.mem_iUnion.mp hq
    rcases r_cases (U (2 * n + par)) y with h | h
    · rw [h]; exact hy
    · rw [h]; exact hapex
  have hTapex : ∀ par, apex ∈ T par := fun par =>
    Set.mem_iUnion.mpr ⟨0, apex, hapex, r_apex _⟩
  have hTconn : ∀ par, IsPreconnected (T par) := by
    intro par
    apply isPreconnected_iUnion
    · exact ⟨apex, Set.mem_iInter.mpr (fun n => ⟨apex, hapex, r_apex _⟩)⟩
    · intro n
      exact hXc.isPreconnected.image _ (r_cont (hUc _)).continuousOn
  have hxcl : ∀ par, x ∈ closure (T par) := by
    intro par
    rw [mem_closure_iff]
    intro o ho hxo
    have h1 : Filter.Tendsto (fun n => Quotient.mk collapseApex (t (2 * n + par), h))
        Filter.atTop (𝓝 x) :=
      ((hpi.tendsto c).comp htend).comp
        (Filter.tendsto_atTop_mono (fun n => (show n ≤ 2 * n + par by omega)) Filter.tendsto_id)
    obtain ⟨n, hn⟩ := (h1.eventually (ho.mem_nhds hxo)).exists
    have hG : IsOpen (o ∩ {q : CantorFan | height (r (U (2 * n + par)) q) ≠ 1}) :=
      ho.inter (O_open (hUc _))
    have hGne : (o ∩ {q : CantorFan | height (r (U (2 * n + par)) q) ≠ 1}).Nonempty := by
      refine ⟨_, hn, ?_⟩
      show height (r _ (Quotient.mk collapseApex _)) ≠ 1
      rw [r_mk, if_pos (htU _)]
      exact hh1
    obtain ⟨y, ⟨hyo, hy1⟩, hyX⟩ := hXd.inter_open_nonempty _ hG hGne
    refine ⟨y, hyo, Set.mem_iUnion.mpr ⟨n, y, hyX, ?_⟩⟩
    rcases r_cases (U (2 * n + par)) y with h | h
    · exact h
    · exact absurd (by rw [h]; rfl) hy1
  have hAconn : ∀ par, IsConnected (insert x (T par)) := fun par =>
    ⟨⟨x, Set.mem_insert _ _⟩,
      (hTconn par).subset_closure (Set.subset_insert _ _)
        (Set.insert_subset (hxcl par) subset_closure)⟩
  have hAsub : ∀ par, insert x (T par) ⊆ X := fun par =>
    Set.insert_subset hxX (hTsub par)
  have hpre := hprop _ _ (hAsub 0) (hAsub 1) (hAconn 0) (hAconn 1)
  have hinter : ∀ q ∈ insert x (T 0) ∩ insert x (T 1), q = apex ∨ q = x := by
    rintro q ⟨hq0, hq1⟩
    rcases hq0 with rfl | hq0
    · right; rfl
    rcases hq1 with rfl | hq1
    · right; rfl
    left
    obtain ⟨n, y, _, rfl⟩ := Set.mem_iUnion.mp hq0
    obtain ⟨m, z, _, hz⟩ := Set.mem_iUnion.mp hq1
    have hd : Disjoint (U (2 * n + 0)) (U (2 * m + 1)) := hUd' _ _ (by omega)
    have e1 := r_disj hd y
    have e2 : r (U (2 * m + 1)) (r (U (2 * n + 0)) y) = r (U (2 * n + 0)) y := by
      rw [← hz, r_idem]
    rw [← e2, e1]
  have himg := hpre.image height height_cont.continuousOn
  have hle : (h : ℝ) ≤ 1 := h.2.2
  have hmem := himg.Icc_subset (a := (h : ℝ)) (b := 1)
    ⟨x, ⟨Set.mem_insert _ _, Set.mem_insert _ _⟩, rfl⟩
    ⟨apex, ⟨Set.mem_insert_of_mem _ (hTapex 0), Set.mem_insert_of_mem _ (hTapex 1)⟩, rfl⟩
    (show ((h : ℝ) + 1) / 2 ∈ Set.Icc (h : ℝ) 1 from ⟨by linarith, by linarith⟩)
  obtain ⟨q, hq, hqh⟩ := hmem
  have hlt : (h : ℝ) < 1 := lt_of_le_of_ne hle hh1
  rcases hinter q hq with rfl | rfl
  · have : (1 : ℝ) = ((h : ℝ) + 1) / 2 := hqh
    linarith
  · have : (h : ℝ) = ((h : ℝ) + 1) / 2 := hqh
    linarith
