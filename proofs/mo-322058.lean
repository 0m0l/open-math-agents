import OMAStatements.S_mo_322058
import Mathlib

open OMA.S_mo_322058 Set Filter Topology

namespace MO322058L

lemma isOpen_pt {s : Set Pt} : IsOpen s ↔ ∀ p ∈ s, ∀ q : Pt, q.level < p.level → q ∈ s := Iff.rfl

def Dn (p : Pt) : Set Pt := {q | q = p ∨ q.level < p.level}

lemma isOpen_Dn (p : Pt) : IsOpen (Dn p) := by
  rw [isOpen_pt]
  intro a ha b hb
  rcases ha with rfl | h
  · exact Or.inr hb
  · exact Or.inr (lt_trans hb h)

lemma mono_of_cont (f : Pt → Pt) (hf : Continuous f) (x y : Pt) (h : y.level < x.level) :
    f y = f x ∨ (f y).level < (f x).level := by
  have ho : IsOpen (f ⁻¹' Dn (f x)) := (isOpen_Dn (f x)).preimage hf
  exact (isOpen_pt.mp ho) x (Or.inl rfl) y h

lemma lemA (f : Pt → Pt) (h1 : ∀ x, f x = x ∨ (f x).level < x.level)
    (h2 : ∀ x y : Pt, y.level < x.level → f y = f x ∨ (f y).level < (f x).level) :
    ∀ x, f x = x := by
  have s0 : ∀ i : Fin 2, f ⟨0, i⟩ = ⟨0, i⟩ := by
    intro i
    rcases h1 ⟨0, i⟩ with h | h
    · exact h
    · exact absurd h (by simp)
  have d1 : ∀ (i : Fin 2) (v : Pt), (v = ⟨1, i⟩ ∨ v.level < (⟨1, i⟩ : Pt).level) →
      ((⟨0, 0⟩ : Pt) = v ∨ (⟨0, 0⟩ : Pt).level < v.level) →
      ((⟨0, 1⟩ : Pt) = v ∨ (⟨0, 1⟩ : Pt).level < v.level) → v = ⟨1, i⟩ := by decide
  have s1 : ∀ i : Fin 2, f ⟨1, i⟩ = ⟨1, i⟩ := by
    intro i
    have a0 := h2 ⟨1, i⟩ ⟨0, 0⟩ (by fin_cases i <;> decide)
    have a1 := h2 ⟨1, i⟩ ⟨0, 1⟩ (by fin_cases i <;> decide)
    rw [s0] at a0 a1
    exact d1 i _ (h1 _) a0 a1
  have d2 : ∀ (i : Fin 2) (v : Pt), (v = ⟨2, i⟩ ∨ v.level < (⟨2, i⟩ : Pt).level) →
      ((⟨1, 0⟩ : Pt) = v ∨ (⟨1, 0⟩ : Pt).level < v.level) →
      ((⟨1, 1⟩ : Pt) = v ∨ (⟨1, 1⟩ : Pt).level < v.level) → v = ⟨2, i⟩ := by decide
  have s2 : ∀ i : Fin 2, f ⟨2, i⟩ = ⟨2, i⟩ := by
    intro i
    have a0 := h2 ⟨2, i⟩ ⟨1, 0⟩ (by fin_cases i <;> decide)
    have a1 := h2 ⟨2, i⟩ ⟨1, 1⟩ (by fin_cases i <;> decide)
    rw [s1] at a0 a1
    exact d2 i _ (h1 _) a0 a1
  rintro ⟨l, i⟩
  fin_cases l
  · exact s0 i
  · exact s1 i
  · exact s2 i

lemma lemB (f : Pt → Pt) (h1 : ∀ x, x = f x ∨ x.level < (f x).level)
    (h2 : ∀ x y : Pt, y.level < x.level → f y = f x ∨ (f y).level < (f x).level) :
    ∀ x, f x = x := by
  have s2 : ∀ i : Fin 2, f ⟨2, i⟩ = ⟨2, i⟩ := by
    intro i
    rcases h1 ⟨2, i⟩ with h | h
    · exact h.symm
    · exact absurd h (not_lt.mpr ((by decide : ∀ y : Fin 3, y ≤ 2) _))
  have d1 : ∀ (i : Fin 2) (v : Pt), (⟨1, i⟩ = v ∨ (⟨1, i⟩ : Pt).level < v.level) →
      (v = ⟨2, 0⟩ ∨ v.level < (⟨2, 0⟩ : Pt).level) →
      (v = ⟨2, 1⟩ ∨ v.level < (⟨2, 1⟩ : Pt).level) → v = ⟨1, i⟩ := by decide
  have s1 : ∀ i : Fin 2, f ⟨1, i⟩ = ⟨1, i⟩ := by
    intro i
    have a0 := h2 ⟨2, 0⟩ ⟨1, i⟩ (by fin_cases i <;> decide)
    have a1 := h2 ⟨2, 1⟩ ⟨1, i⟩ (by fin_cases i <;> decide)
    rw [s2] at a0 a1
    exact d1 i _ (h1 _) a0 a1
  have d2 : ∀ (i : Fin 2) (v : Pt), (⟨0, i⟩ = v ∨ (⟨0, i⟩ : Pt).level < v.level) →
      (v = ⟨1, 0⟩ ∨ v.level < (⟨1, 0⟩ : Pt).level) →
      (v = ⟨1, 1⟩ ∨ v.level < (⟨1, 1⟩ : Pt).level) → v = ⟨0, i⟩ := by decide
  have s0 : ∀ i : Fin 2, f ⟨0, i⟩ = ⟨0, i⟩ := by
    intro i
    have a0 := h2 ⟨1, 0⟩ ⟨0, i⟩ (by fin_cases i <;> decide)
    have a1 := h2 ⟨1, 1⟩ ⟨0, i⟩ (by fin_cases i <;> decide)
    rw [s1] at a0 a1
    exact d2 i _ (h1 _) a0 a1
  rintro ⟨l, i⟩
  fin_cases l
  · exact s0 i
  · exact s1 i
  · exact s2 i

lemma not_contr : ¬ ContractibleSpace Pt := by
  intro hc
  obtain ⟨c, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic Pt).mp hc
  have hcont : ∀ t : unitInterval, Continuous (fun x : Pt => H (t, x)) := fun t =>
    H.continuous.comp (Continuous.prodMk continuous_const continuous_id)
  have hmono : ∀ t : unitInterval, ∀ x y : Pt, y.level < x.level →
      H (t, y) = H (t, x) ∨ (H (t, y)).level < (H (t, x)).level :=
    fun t x y h => mono_of_cont (fun x => H (t, x)) (hcont t) x y h
  have hev : ∀ t0 : unitInterval, ∀ᶠ t in 𝓝 t0, ∀ x : Pt,
      H (t, x) = H (t0, x) ∨ (H (t, x)).level < (H (t0, x)).level := by
    intro t0
    rw [Filter.eventually_all]
    intro x
    have hc : Continuous (fun t : unitInterval => H (t, x)) :=
      H.continuous.comp (Continuous.prodMk continuous_id continuous_const)
    have : (fun t : unitInterval => H (t, x)) ⁻¹' Dn (H (t0, x)) ∈ 𝓝 t0 :=
      ((isOpen_Dn _).preimage hc).mem_nhds (Or.inl rfl)
    exact this
  let Z : Set unitInterval := {t | ∀ x, H (t, x) = x}
  have hZo : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]
    intro t0 ht0
    filter_upwards [hev t0] with t ht
    refine lemA (fun x => H (t, x)) ?_ (hmono t)
    intro x
    have := ht x
    rwa [ht0 x] at this
  have hZc : IsClosed Z := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro t0 ht0
    filter_upwards [hev t0] with t ht htZ
    apply ht0
    have hf := lemB (fun x => H (t0, x)) ?_ (hmono t0)
    · exact hf
    · intro x
      have := ht x
      have hx : H (t, x) = x := htZ x
      rw [hx] at this
      exact this
  have hclo : IsClopen Z := ⟨hZc, hZo⟩
  have h0 : (0 : unitInterval) ∈ Z := fun x => H.apply_zero x
  have huniv : Z = univ := hclo.eq_univ ⟨0, h0⟩
  have h1 : (1 : unitInterval) ∈ Z := by rw [huniv]; trivial
  have e0 := h1 ⟨0, 0⟩
  have e1 := h1 ⟨0, 1⟩
  rw [H.apply_one] at e0 e1
  simp at e0 e1
  rw [e0] at e1
  exact absurd e1 (by decide)


lemma isOpen_prop {V : Set Prop} (h : IsOpen V) : V = ∅ ∨ V = {True} ∨ V = univ := by
  by_cases hF : False ∈ V
  · right; right
    have : V ∈ 𝓝 False := h.mem_nhds hF
    rw [nhds_false] at this
    exact Filter.mem_top.mp this
  · have hsub : V ⊆ {True} := by
      intro p hp
      by_contra hne
      have hp' : p = False := by
        by_cases hq : p
        · exact absurd (eq_true hq) hne
        · exact eq_false hq
      rw [hp'] at hp
      exact hF hp
    by_cases hT : True ∈ V
    · right; left
      exact Subset.antisymm hsub (by simpa using hT)
    · left
      apply eq_empty_of_forall_notMem
      intro p hp
      have := hsub hp
      rw [mem_singleton_iff] at this
      rw [this] at hp
      exact hT hp

lemma contr_of_generic {X : Type*} [TopologicalSpace X] (m : X)
    (h : ∀ U : Set X, IsOpen U → U.Nonempty → m ∈ U) : ContractibleSpace X := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨m, ⟨{ toFun := fun p : unitInterval × X => if p.1 = 0 then p.2 else m,
                continuous_toFun := ?_, map_zero_left := ?_, map_one_left := ?_ }⟩⟩
  · rw [continuous_def]
    intro U hU
    by_cases hne : U.Nonempty
    · have hm := h U hU hne
      have : (fun p : unitInterval × X => if p.1 = 0 then p.2 else m) ⁻¹' U
          = {p | p.1 ≠ 0} ∪ {p | p.2 ∈ U} := by
        ext p
        by_cases hp : p.1 = 0
        · simp [hp]
        · simp [hp, hm]
      rw [this]
      exact ((isClosed_singleton (x := (0 : unitInterval))).isOpen_compl.preimage continuous_fst).union
        (hU.preimage continuous_snd)
    · rw [not_nonempty_iff_eq_empty] at hne
      subst hne
      simp
  · intro x; simp
  · intro x; simp

lemma contr_of_top {X : Type*} [TopologicalSpace X] (m : X)
    (h : ∀ U : Set X, IsOpen U → m ∈ U → U = univ) : ContractibleSpace X := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨m, ⟨{ toFun := fun p : unitInterval × X => if p.1 = 1 then m else p.2,
                continuous_toFun := ?_, map_zero_left := ?_, map_one_left := ?_ }⟩⟩
  · rw [continuous_def]
    intro U hU
    by_cases hm : m ∈ U
    · have := h U hU hm
      subst this
      simp
    · have : (fun p : unitInterval × X => if p.1 = 1 then m else p.2) ⁻¹' U
          = {p | p.1 ≠ 1} ∩ {p | p.2 ∈ U} := by
        ext p
        by_cases hp : p.1 = 1
        · simp [hp, hm]
        · simp [hp]
      rw [this]
      exact ((isClosed_singleton (x := (1 : unitInterval))).isOpen_compl.preimage continuous_fst).inter
        (hU.preimage continuous_snd)
  · intro x; simp
  · intro x; simp

lemma phi_key1 : ∀ p q : Pt, phi p → q.level < p.level → phi q := by
  unfold phi; decide

lemma phi_key2 : ∀ x : Pt, ¬ phi x → (⟨0, 0⟩ : Pt).level < x.level := by
  unfold phi; decide

lemma phi_key3 : ∀ x : Pt, ¬ phi x → (⟨1, 1⟩ : Pt) = x ∨ (⟨1, 1⟩ : Pt).level < x.level := by
  unfold phi; decide

lemma phi_key4 : ∀ x : Pt, phi x → x = ⟨1, 0⟩ ∨ x.level < (⟨1, 0⟩ : Pt).level := by
  unfold phi; decide

lemma phi_key5 : ∀ x : Pt, phi x → x.level < 2 := by
  unfold phi; decide

lemma phi_cont : Continuous phi := by
  rw [continuous_def]
  intro V hV
  rcases isOpen_prop hV with rfl | rfl | rfl
  · simp
  · have : phi ⁻¹' {True} = {p | phi p} := by ext p; simp
    rw [this, isOpen_pt]
    intro p hp q hq
    exact phi_key1 p q hp hq
  · simp

lemma phi_openMap : IsOpenMap phi := by
  intro U hU
  rw [isOpen_pt] at hU
  by_cases hF : False ∈ phi '' U
  · obtain ⟨x, hx, hxF⟩ := hF
    have hn : ¬ phi x := by intro h; rw [hxF] at h; exact h
    have h0 : (⟨0, 0⟩ : Pt) ∈ U := hU x hx ⟨0, 0⟩ (phi_key2 x hn)
    have : phi '' U = univ := by
      apply eq_univ_of_forall
      intro p
      by_cases hp : p
      · refine ⟨⟨0, 0⟩, h0, ?_⟩
        rw [eq_true hp]; simp [phi]
      · exact ⟨x, hx, by rw [eq_false hp]; exact hxF⟩
    rw [this]; exact isOpen_univ
  · by_cases hT : True ∈ phi '' U
    · have : phi '' U = {True} := by
        apply Subset.antisymm
        · intro p ⟨x, hx, hxp⟩
          by_cases hp : p
          · rw [eq_true hp]; rfl
          · exact absurd ⟨x, hx, by rw [hxp, eq_false hp]⟩ hF
        · simpa using hT
      rw [this]; exact isOpen_singleton_true
    · have : phi '' U = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro p ⟨x, hx, hxp⟩
        by_cases hp : p
        · exact hT ⟨x, hx, by rw [hxp, eq_true hp]⟩
        · exact hF ⟨x, hx, by rw [hxp, eq_false hp]⟩
      rw [this]; exact isOpen_empty

lemma phi_closedMap : IsClosedMap phi := by
  intro C hC
  have hC' := hC.isOpen_compl
  rw [isOpen_pt] at hC'
  by_cases hT : True ∈ phi '' C
  · obtain ⟨x, hx, hxT⟩ := hT
    have hxp : phi x := by rw [hxT]; trivial
    have h2 : (⟨2, 0⟩ : Pt) ∈ C := by
      by_contra hn
      exact hC' _ hn x (by have := phi_key5 x hxp; exact this) hx
    have : phi '' C = univ := by
      apply eq_univ_of_forall
      intro p
      by_cases hp : p
      · exact ⟨x, hx, by rw [hxT, eq_true hp]⟩
      · exact ⟨⟨2, 0⟩, h2, by rw [eq_false hp]; simp [phi]⟩
    rw [this]; exact isClosed_univ
  · by_cases hF : False ∈ phi '' C
    · have : phi '' C = {False} := by
        apply Subset.antisymm
        · rintro p ⟨x, hx, hxp⟩
          by_cases hp : p
          · exact absurd ⟨x, hx, by rw [hxp, eq_true hp]⟩ hT
          · rw [eq_false hp]; rfl
        · simpa using hF
      rw [this]
      have : ({False} : Set Prop) = ({True} : Set Prop)ᶜ := by
        ext p; simp
      rw [this]
      exact isOpen_singleton_true.isClosed_compl
    · have : phi '' C = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro p ⟨x, hx, hxp⟩
        by_cases hp : p
        · exact hT ⟨x, hx, by rw [hxp, eq_true hp]⟩
        · exact hF ⟨x, hx, by rw [hxp, eq_false hp]⟩
      rw [this]; exact isClosed_empty

lemma phi_proper : IsProperMap phi := by
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  exact ⟨phi_cont, phi_closedMap, fun y => (Set.toFinite _).isCompact⟩

lemma prop_contr : ContractibleSpace Prop := by
  apply contr_of_generic True
  intro U hU ⟨u, hu⟩
  rcases isOpen_prop hU with rfl | rfl | rfl
  · exact absurd hu (by simp)
  · rfl
  · trivial

lemma fiber_contr (y : Prop) : ContractibleSpace (phi ⁻¹' {y}) := by
  by_cases hy : y
  · rw [eq_true hy]
    have hm : (⟨1, 0⟩ : Pt) ∈ phi ⁻¹' {True} := by simp [phi]
    apply contr_of_top ⟨⟨1, 0⟩, hm⟩
    intro V hV hmV
    obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.mp hV
    apply eq_univ_of_forall
    intro x
    have hx : phi x.1 := by
      have := x.2; simpa using this
    rcases phi_key4 x.1 hx with h | h
    · show x.1 ∈ U
      rw [h]; exact hmV
    · exact (isOpen_pt.mp hU) ⟨1, 0⟩ hmV x.1 h
  · rw [eq_false hy]
    have hm : (⟨1, 1⟩ : Pt) ∈ phi ⁻¹' {False} := by simp [phi]
    apply contr_of_generic ⟨⟨1, 1⟩, hm⟩
    intro V hV ⟨x, hx⟩
    obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.mp hV
    have hxn : ¬ phi x.1 := by
      have := x.2
      intro h
      have : phi x.1 = False := this
      rw [this] at h; exact h
    rcases phi_key3 x.1 hxn with h | h
    · show (⟨1, 1⟩ : Pt) ∈ U
      rw [h]; exact hx
    · exact (isOpen_pt.mp hU) x.1 hx ⟨1, 1⟩ h

lemma prop_slc : StronglyLocallyContractibleSpace Prop := by
  classical
  refine StronglyLocallyContractibleSpace.of_bases
    (p := fun _ (_ : Unit) => True) (s := fun x _ => if x then ({True} : Set Prop) else univ) ?_ ?_
  · intro x
    by_cases hx : x
    · rw [eq_true hx, nhds_true]
      rw [if_pos trivial]
      exact Filter.hasBasis_pure True
    · rw [eq_false hx, nhds_false]
      rw [if_neg not_false]
      exact Filter.hasBasis_top
  · intro x _ _
    by_cases hx : x
    · rw [eq_true hx, if_pos trivial]
      haveI : Subsingleton ↥({True} : Set Prop) := ⟨fun a b => Subtype.ext (by rw [a.2, b.2] <;> simp)⟩
      haveI : Nonempty ↥({True} : Set Prop) := ⟨⟨True, rfl⟩⟩
      infer_instance
    · rw [eq_false hx, if_neg not_false]
      exact (Homeomorph.Set.univ Prop).contractibleSpace_iff.mpr prop_contr

end MO322058L

theorem OMA.solution : type_of% @OMA.S_mo_322058.main := by
  haveI := MO322058L.prop_slc
  exact ⟨MO322058L.phi_cont, MO322058L.phi_openMap, MO322058L.phi_proper, MO322058L.prop_contr,
    StronglyLocallyContractibleSpace.locallyContractible,
    MO322058L.prop_slc, MO322058L.fiber_contr, MO322058L.not_contr⟩
