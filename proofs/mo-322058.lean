import OMAStatements.S_mo_322058
import Mathlib

namespace OMA.P_mo_322058

open OMA.S_mo_322058 Topology Filter

/-- A space with a point lying in every nonempty open set is contractible. -/
lemma contr_dense {X : Type*} [TopologicalSpace X] (x0 : X)
    (h : ∀ U : Set X, IsOpen U → U.Nonempty → x0 ∈ U) : ContractibleSpace X := by
  classical
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨x0, ⟨⟨⟨fun p => if p.1 = 0 then p.2 else x0, ?_⟩, ?_, ?_⟩⟩⟩
  · rw [continuous_def]
    intro U hU
    by_cases hne : U.Nonempty
    · have hx := h U hU hne
      have e : (fun p : unitInterval × X => if p.1 = 0 then p.2 else x0) ⁻¹' U
          = ({t | t ≠ 0} ×ˢ Set.univ) ∪ (Set.univ ×ˢ U) := by
        ext ⟨t, x⟩
        by_cases ht : t = 0 <;> simp [ht, hx]
      rw [e]
      exact (isOpen_ne.prod isOpen_univ).union (isOpen_univ.prod hU)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      simp
  · intro x
    simp
  · intro x
    simp

/-- A space with a point whose only open neighbourhood is the whole space is contractible. -/
lemma contr_top {X : Type*} [TopologicalSpace X] (x0 : X)
    (h : ∀ U : Set X, IsOpen U → x0 ∈ U → U = Set.univ) : ContractibleSpace X := by
  classical
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨x0, ⟨⟨⟨fun p => if p.1 = 1 then x0 else p.2, ?_⟩, ?_, ?_⟩⟩⟩
  · rw [continuous_def]
    intro U hU
    by_cases hx : x0 ∈ U
    · rw [h U hU hx]
      simp
    · have e : (fun p : unitInterval × X => if p.1 = 1 then x0 else p.2) ⁻¹' U
          = ({t | t ≠ 1} ×ˢ U) := by
        ext ⟨t, x⟩
        by_cases ht : t = 1 <;> simp [ht, hx]
      rw [e]
      exact isOpen_ne.prod hU
  · intro x
    simp
  · intro x
    simp

lemma open_of_true (u : Set Prop) (h : True ∈ u) : IsOpen u := by
  by_cases hf : False ∈ u
  · have : u = Set.univ := by
      ext p
      by_cases hp : p <;> simp [hp, h, hf]
    rw [this]
    exact isOpen_univ
  · have : u = {True} := by
      ext p
      by_cases hp : p <;> simp [hp, h, hf]
    rw [this]
    exact isOpen_singleton_true

lemma closed_of_false (c : Set Prop) (h : False ∈ c) : IsClosed c := by
  by_cases ht : True ∈ c
  · have : c = Set.univ := by
      ext p
      by_cases hp : p <;> simp [hp, h, ht]
    rw [this]
    exact isClosed_univ
  · have : cᶜ = {True} := by
      ext p
      by_cases hp : p <;> simp [hp, h, ht]
    rw [← isOpen_compl_iff, this]
    exact isOpen_singleton_true

lemma contr_Prop : ContractibleSpace Prop := by
  refine contr_dense True ?_
  rintro U hU ⟨p, hp⟩
  by_cases hq : p
  · rwa [eq_true hq] at hp
  · rw [eq_false hq] at hp
    have h2 : U ∈ 𝓝 False := hU.mem_nhds hp
    rw [nhds_false] at h2
    rw [Filter.mem_top.mp h2]
    trivial

/-- the specialization order: equal, or of strictly lower level -/
def le (a b : Pt) : Prop := a = b ∨ a.level < b.level

instance : DecidableRel le := fun a b => by unfold le; infer_instance

lemma open_lower (b : Pt) : IsOpen {a | le a b} := by
  intro p hp q hq
  rcases hp with rfl | hp
  · exact Or.inr hq
  · exact Or.inr (lt_trans hq hp)

lemma mono_of_cont (f : Pt → Pt) (hf : Continuous f) (p q : Pt) (h : q.level < p.level) :
    le (f q) (f p) := by
  have ho : IsOpen (f ⁻¹' {a | le a (f p)}) := (open_lower (f p)).preimage hf
  exact ho p (Or.inl rfl) q h

lemma D1 : ∀ x a : Pt, le a x → (∀ q : Pt, q.level < x.level → le q a) → a = x := by
  decide

lemma D2 : ∀ x a : Pt, le x a → (∀ q : Pt, x.level < q.level → le a q) → a = x := by
  decide

lemma fix_down (f : Pt → Pt) (hf : Continuous f) (h1 : ∀ x, le (f x) x) (x : Pt) : f x = x := by
  have h : ∀ n : ℕ, ∀ x : Pt, x.level.val < n → f x = x := by
    intro n
    induction n with
    | zero => intro x hx; omega
    | succ n ih =>
      intro x hx
      refine D1 x (f x) (h1 x) ?_
      intro q hq
      have h3 := mono_of_cont f hf x q hq
      have h4 : q.level.val < x.level.val := hq
      rwa [ih q (by omega)] at h3
  exact h 3 x x.level.isLt

lemma fix_up (f : Pt → Pt) (hf : Continuous f) (h1 : ∀ x, le x (f x)) (x : Pt) : f x = x := by
  have h : ∀ n : ℕ, ∀ x : Pt, 3 ≤ x.level.val + n → f x = x := by
    intro n
    induction n with
    | zero => intro x hx; have := x.level.isLt; omega
    | succ n ih =>
      intro x hx
      refine D2 x (f x) (h1 x) ?_
      intro q hq
      have h3 := mono_of_cont f hf q x hq
      have h4 : x.level.val < q.level.val := hq
      rwa [ih q (by omega)] at h3
  exact h 3 x (by omega)

lemma not_contr : ¬ ContractibleSpace Pt := by
  intro hc
  obtain ⟨p, ⟨H⟩⟩ := id_nullhomotopic Pt
  have hcont : ∀ t : unitInterval, Continuous fun x : Pt => H (t, x) := by
    intro t
    fun_prop
  have hcont2 : ∀ x : Pt, Continuous fun t : unitInterval => H (t, x) := by
    intro x
    fun_prop
  let A : Set unitInterval := {t | ∀ x, H (t, x) = x}
  have hopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro t0 ht0
    have h1 : ∀ x : Pt, ∀ᶠ t in 𝓝 t0, le (H (t, x)) x := by
      intro x
      have ho : IsOpen ((fun t : unitInterval => H (t, x)) ⁻¹' {a | le a x}) :=
        (open_lower x).preimage (hcont2 x)
      exact ho.mem_nhds (Or.inl (ht0 x))
    have h2 := Filter.eventually_all.mpr h1
    filter_upwards [h2] with t ht
    exact fun x => fix_down (fun x => H (t, x)) (hcont t) ht x
  have hclosed : IsClosed A := by
    refine isClosed_of_closure_subset ?_
    intro t0 ht0
    rw [mem_closure_iff_nhds] at ht0
    have h1 : ∀ x : Pt, le x (H (t0, x)) := by
      intro x
      have ho : IsOpen ((fun t : unitInterval => H (t, x)) ⁻¹' {a | le a (H (t0, x))}) :=
        (open_lower _).preimage (hcont2 x)
      obtain ⟨t, htV, htA⟩ := ht0 _ (ho.mem_nhds (Or.inl rfl))
      have h3 : le (H (t, x)) (H (t0, x)) := htV
      rwa [htA x] at h3
    exact fun x => fix_up (fun x => H (t0, x)) (hcont t0) h1 x
  have h0 : (0 : unitInterval) ∈ A := fun x => by
    have := H.map_zero_left x
    simpa using this
  have hA : A = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0⟩
  have h1 : (1 : unitInterval) ∈ A := by
    rw [hA]
    trivial
  have e : ∀ x : Pt, x = p := fun x => by
    have h2 := H.map_one_left x
    have h3 : H (1, x) = x := h1 x
    have h4 : H (1, x) = p := by simpa using h2
    rw [← h3, h4]
  have e1 := e ⟨0, 0⟩
  have e2 := e ⟨0, 1⟩
  rw [← e2] at e1
  exact absurd e1 (by decide)

lemma phi_down : ∀ p q : Pt, phi p → q.level < p.level → phi q := by
  unfold phi
  decide

lemma phi_cases : ∀ q : Pt, phi q → q.level = 0 ∨ q = ⟨1, 0⟩ := fun _ h => h

lemma nphi_cases : ∀ q : Pt, ¬ phi q → q = ⟨1, 1⟩ ∨ (1 : Fin 3) < q.level := by
  unfold phi
  decide

lemma phi_top : phi ⟨1, 0⟩ := Or.inr rfl

lemma nphi_bot : ¬ phi ⟨1, 1⟩ := by
  unfold phi
  decide

lemma nphi_two : ∀ q : Pt, q.level = 2 → ¬ phi q := by
  unfold phi
  decide

lemma lt_two : ∀ q : Pt, q.level ≠ 2 → q.level < (⟨2, 0⟩ : Pt).level := by
  decide

lemma zero_lt : ∀ q : Pt, q.level ≠ 0 → (⟨0, 0⟩ : Pt).level < q.level := by
  decide

lemma fiber_true : ContractibleSpace (phi ⁻¹' {True}) := by
  refine contr_top ⟨⟨1, 0⟩, eq_true phi_top⟩ ?_
  intro U hU hx
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  ext ⟨q, hq⟩
  simp only [Set.mem_preimage, Set.mem_univ, iff_true]
  have hq2 : phi q := of_eq_true hq
  rcases phi_cases q hq2 with h | h
  · exact hV ⟨1, 0⟩ hx q (by rw [h]; decide)
  · rw [h]
    exact hx

lemma fiber_false : ContractibleSpace (phi ⁻¹' {False}) := by
  refine contr_dense ⟨⟨1, 1⟩, eq_false nphi_bot⟩ ?_
  rintro U hU ⟨⟨q, hq⟩, hqU⟩
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  have hq2 : ¬ phi q := of_eq_false hq
  have hqV : q ∈ V := hqU
  show (⟨1, 1⟩ : Pt) ∈ V
  rcases nphi_cases q hq2 with h | h
  · rw [← h]
    exact hqV
  · exact hV q hqV ⟨1, 1⟩ h

lemma slc_Prop : StronglyLocallyContractibleSpace Prop := by
  constructor
  intro x
  rw [Filter.hasBasis_self]
  intro t ht
  by_cases hx : x
  · rw [eq_true hx] at ht
    refine ⟨{True}, ?_, ?_, ?_⟩
    · rw [eq_true hx]
      exact isOpen_singleton_true.mem_nhds rfl
    · haveI : Nonempty ({True} : Set Prop) := ⟨⟨True, rfl⟩⟩
      infer_instance
    · rw [nhds_true] at ht
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact ht
  · rw [eq_false hx, nhds_false] at ht
    rw [Filter.mem_top.mp ht]
    refine ⟨Set.univ, Filter.univ_mem, ?_, subset_rfl⟩
    haveI := contr_Prop
    exact (Homeomorph.Set.univ Prop).contractibleSpace

end OMA.P_mo_322058

theorem OMA.solution : type_of% @OMA.S_mo_322058.main := by
  have hcont : Continuous OMA.S_mo_322058.phi := by
    rw [continuous_Prop]
    intro p hp q hq
    exact OMA.P_mo_322058.phi_down p q hp hq
  refine ⟨hcont, ?_, ?_, OMA.P_mo_322058.contr_Prop, ?_, OMA.P_mo_322058.slc_Prop, ?_,
    OMA.P_mo_322058.not_contr⟩
  · intro s hs
    by_cases hne : s.Nonempty
    · obtain ⟨p, hp⟩ := hne
      apply OMA.P_mo_322058.open_of_true
      by_cases h0 : p.level = 0
      · exact ⟨p, hp, eq_true (Or.inl h0)⟩
      · exact ⟨⟨0, 0⟩, hs p hp ⟨0, 0⟩ (OMA.P_mo_322058.zero_lt p h0), eq_true (Or.inl rfl)⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      simp
  · rw [isProperMap_iff_isClosedMap_and_compact_fibers]
    refine ⟨hcont, ?_, fun y => (Set.toFinite _).isCompact⟩
    intro c hc
    by_cases hne : c.Nonempty
    · obtain ⟨p, hp⟩ := hne
      apply OMA.P_mo_322058.closed_of_false
      by_cases h2 : p.level = 2
      · exact ⟨p, hp, eq_false (OMA.P_mo_322058.nphi_two p h2)⟩
      · refine ⟨⟨2, 0⟩, ?_, eq_false (OMA.P_mo_322058.nphi_two _ rfl)⟩
        by_contra hn
        have ho : IsOpen cᶜ := hc.isOpen_compl
        exact ho ⟨2, 0⟩ hn p (OMA.P_mo_322058.lt_two p h2) hp
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      simp
  · haveI := OMA.P_mo_322058.slc_Prop
    exact StronglyLocallyContractibleSpace.locallyContractible
  · intro y
    by_cases hy : y
    · rw [eq_true hy]
      exact OMA.P_mo_322058.fiber_true
    · rw [eq_false hy]
      exact OMA.P_mo_322058.fiber_false
