import OMAReductions.R_opg_seymours_r_graph_conjecture_R2

-- Copyright (c) 2026 Juan Pablo Traverso Gianini. SPDX-License-Identifier: Apache-2.0.
-- Adapted with shortened names from jtraverso/goldberg-seymour and jtraverso/shannon-edge-colouring.

section
namespace ShannonColouring
variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
def Incident (ends : ι → V × V) (i : ι) (v : V) : Prop := (ends i).1 = v ∨ (ends i).2 = v
def degree (ends : ι → V × V) (v : V) : ℕ :=
  (Finset.univ.filter fun i => (ends i).1 = v ∨ (ends i).2 = v).card
end ShannonColouring
end
section
namespace ShannonColouring
open SimpleGraph
theorem not_three_ends_in_component {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (hdeg : ∀ x, H.degree x ≤ 2) {u v w : V} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) (hv : H.Reachable u v) (hw : H.Reachable u w) (du : H.degree u ≤ 1)
    (dv : H.degree v ≤ 1) (dw : H.degree w ≤ 1) : False := by
  classical
  set C := H.connectedComponentMk u
  set s : Set V := C.supp
  have hcon : (H.induce s).Connected := C.connected_toSimpleGraph
  have hus : u ∈ s := rfl
  have hvs : v ∈ s := (ConnectedComponent.eq.mpr hv).symm
  have hws : w ∈ s := (ConnectedComponent.eq.mpr hw).symm
  have hnb : ∀ x : s, H.neighborSet x ⊆ s := by
    intro x y hy
    have hx : (x : V) ∈ s := x.2
    change H.connectedComponentMk y = C
    rw [← hx]
    exact (ConnectedComponent.eq.mpr (Adj.reachable hy)).symm
  have hdegeq : ∀ x : s, (H.induce s).degree x = H.degree x := fun x =>
    degree_induce_of_neighborSet_subset (hnb x)
  have h1 := hcon.card_vert_le_card_edgeSet_add_one
  have h2 := sum_degrees_eq_twice_card_edges (H.induce s)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at h1
  simp only [hdegeq] at h2
  set u' : s := ⟨u, hus⟩
  set v' : s := ⟨v, hvs⟩
  set w' : s := ⟨w, hws⟩
  have hsum : ∑ x : s, H.degree x + 3 ≤ 2 * Fintype.card s := by
    have hu1 : u' ∈ (Finset.univ : Finset s) := Finset.mem_univ _
    have hv1 : v' ∈ (Finset.univ.erase u' : Finset s) := by
      simp [u', v', Subtype.ext_iff, Ne.symm huv]
    have hw1 : w' ∈ ((Finset.univ.erase u').erase v' : Finset s) := by
      simp [u', v', w', Subtype.ext_iff, Ne.symm huw, Ne.symm hvw]
    rw [← Finset.add_sum_erase _ _ hu1, ← Finset.add_sum_erase _ _ hv1,
      ← Finset.add_sum_erase _ _ hw1]
    have hrest : ∑ x ∈ ((Finset.univ.erase u').erase v').erase w', H.degree x ≤
        2 * (((Finset.univ.erase u').erase v').erase w').card := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun x _ => hdeg x
    have hc : (((Finset.univ.erase u').erase v').erase w').card + 3 = Fintype.card s := by
      rw [Finset.card_erase_of_mem hw1, Finset.card_erase_of_mem hv1,
        Finset.card_erase_of_mem hu1, Finset.card_univ]
      have : 3 ≤ Fintype.card s := by
        have := Finset.card_le_univ ({u', v', w'} : Finset s)
        rw [Finset.card_insert_of_notMem (by simp [u', v', w', Subtype.ext_iff, huv, huw]),
          Finset.card_insert_of_notMem (by simp [v', w', Subtype.ext_iff, hvw]),
          Finset.card_singleton] at this
        omega
      omega
    have du' : H.degree (u' : V) ≤ 1 := du
    have dv' : H.degree (v' : V) ≤ 1 := dv
    have dw' : H.degree (w' : V) ≤ 1 := dw
    omega
  omega
end ShannonColouring
end
section
namespace ShannonColouring
variable {V ι : Type*}
def ProperOn (ends : ι → V × V) (s : Finset ι) {k : ℕ} (c : ι → Fin k) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (∃ v, Incident ends i v ∧ Incident ends j v) → c i ≠ c j
def Misses (ends : ι → V × V) (s : Finset ι) {k : ℕ} (c : ι → Fin k) (x : V) (δ : Fin k) :
    Prop :=
  ∀ i ∈ s, Incident ends i x → c i ≠ δ
variable {ends : ι → V × V} {k : ℕ}
theorem ProperOn.mono {s t : Finset ι} {c : ι → Fin k} (h : ProperOn ends s c) (hts : t ⊆ s) :
    ProperOn ends t c := fun i hi j hj => h i (hts hi) j (hts hj)
theorem Misses.mono {s t : Finset ι} {c : ι → Fin k} {x : V} {δ : Fin k}
    (h : Misses ends s c x δ) (hts : t ⊆ s) : Misses ends t c x δ := fun i hi => h i (hts hi)
theorem ProperOn.extend [DecidableEq ι] {s : Finset ι} {c : ι → Fin k} (h : ProperOn ends s c) {e : ι}
    (he : e ∉ s) {δ : Fin k} (h1 : Misses ends s c (ends e).1 δ)
    (h2 : Misses ends s c (ends e).2 δ) : ProperOn ends (insert e s) (Function.update c e δ) := by
  have hm : ∀ j ∈ s, (∃ v, Incident ends e v ∧ Incident ends j v) → c j ≠ δ := by
    rintro j hj ⟨v, hev, hjv⟩
    rcases hev with rfl | rfl
    · exact h1 j hj hjv
    · exact h2 j hj hjv
  intro i hi j hj hij hv
  rw [Finset.mem_insert] at hi hj
  rcases hi with rfl | hi <;> rcases hj with rfl | hj
  · exact absurd rfl hij
  · have hje : j ≠ i := fun h => he (h ▸ hj)
    simp only [Function.update_self, Function.update_of_ne hje]
    exact (hm j hj hv).symm
  · have hie : i ≠ j := fun h => he (h ▸ hi)
    simp only [Function.update_self, Function.update_of_ne hie]
    obtain ⟨v, h1, h2⟩ := hv
    exact hm i hi ⟨v, h2, h1⟩
  · have hie : i ≠ e := fun h => he (h ▸ hi)
    have hje : j ≠ e := fun h => he (h ▸ hj)
    simp only [Function.update_of_ne hie, Function.update_of_ne hje]
    exact h i hi j hj hij hv
theorem ProperOn.recolour [DecidableEq ι] {s : Finset ι} {c : ι → Fin k} (h : ProperOn ends s c) {f : ι}
    (hf : f ∈ s) {δ : Fin k} (hδ : ∀ x, Incident ends f x → Misses ends s c x δ) :
    ProperOn ends s (Function.update c f δ) := by
  have := (h.mono (Finset.erase_subset f s)).extend (Finset.notMem_erase f s)
    ((hδ _ (Or.inl rfl)).mono (Finset.erase_subset f s))
    ((hδ _ (Or.inr rfl)).mono (Finset.erase_subset f s))
  rwa [Finset.insert_erase hf] at this
theorem ProperOn.ne_of_incident {s : Finset ι} {c : ι → Fin k} (h : ProperOn ends s c)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) {x : V} (hix : Incident ends i x)
    (hjx : Incident ends j x) : c i ≠ c j := h i hi j hj hij ⟨x, hix, hjx⟩
def kempeGraph (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (α γ : Fin k) :
    SimpleGraph V where
  Adj a b := a ≠ b ∧ ∃ i ∈ s, (c i = α ∨ c i = γ) ∧
    ((ends i).1 = a ∧ (ends i).2 = b ∨ (ends i).1 = b ∧ (ends i).2 = a)
  symm := ⟨by
    rintro a b ⟨hab, i, hi, hc, h⟩
    exact ⟨hab.symm, i, hi, hc, h.symm⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩
theorem kempeGraph_adj_ends (hloop : ∀ i, (ends i).1 ≠ (ends i).2) {s : Finset ι}
    {c : ι → Fin k} {α γ : Fin k} {i : ι} (hi : i ∈ s) (hc : c i = α ∨ c i = γ) :
    (kempeGraph ends s c α γ).Adj (ends i).1 (ends i).2 :=
  ⟨hloop i, i, hi, hc, Or.inl ⟨rfl, rfl⟩⟩
theorem kempeGraph_degree_le [Fintype V] {s : Finset ι} {c : ι → Fin k} (h : ProperOn ends s c)
    {α γ : Fin k} [DecidableRel (kempeGraph ends s c α γ).Adj] (x : V) (D : Finset (Fin k))
    (hD : ∀ i ∈ s, Incident ends i x → (c i = α ∨ c i = γ) → c i ∈ D) :
    (kempeGraph ends s c α γ).degree x ≤ D.card := by
  classical
  let E := s.filter fun i => Incident ends i x ∧ (c i = α ∨ c i = γ)
  let other : ι → V := fun i => if (ends i).1 = x then (ends i).2 else (ends i).1
  have hsub : (kempeGraph ends s c α γ).neighborFinset x ⊆ E.image other := by
    intro b hb
    rw [SimpleGraph.mem_neighborFinset] at hb
    obtain ⟨hxb, i, hi, hc, hends⟩ := hb
    rw [Finset.mem_image]
    refine ⟨i, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨hi, ?_, hc⟩
      simp only [Incident]
      rcases hends with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
    · simp only [other]
      rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2]
      · simp [h1, Ne.symm hxb]
  have hinj : Set.InjOn c E := by
    intro i hi j hj hij
    simp only [E, Finset.coe_filter, Set.mem_setOf_eq] at hi hj
    by_contra hne
    exact h.ne_of_incident hi.1 hj.1 hne hi.2.1 hj.2.1 hij
  have himg : E.image c ⊆ D := by
    intro d hd
    simp only [E, Finset.mem_image, Finset.mem_filter] at hd
    obtain ⟨i, ⟨hi, hix, hc⟩, rfl⟩ := hd
    exact hD i hi hix hc
  calc (kempeGraph ends s c α γ).degree x
      = ((kempeGraph ends s c α γ).neighborFinset x).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]
    _ ≤ (E.image other).card := Finset.card_le_card hsub
    _ ≤ E.card := Finset.card_image_le
    _ = (E.image c).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ D.card := Finset.card_le_card himg
open Classical in
noncomputable def kempeSwap (ends : ι → V × V) (c : ι → Fin k) (α γ : Fin k) (T : Set V) :
    ι → Fin k :=
  fun i => if (ends i).1 ∈ T ∧ (c i = α ∨ c i = γ) then Equiv.swap α γ (c i) else c i
def KempeClosed (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (α γ : Fin k) (T : Set V) :
    Prop :=
  ∀ i ∈ s, (c i = α ∨ c i = γ) → ((ends i).1 ∈ T ↔ (ends i).2 ∈ T)
theorem KempeClosed.mem_of_incident {s : Finset ι} {c : ι → Fin k} {α γ : Fin k} {T : Set V}
    (hT : KempeClosed ends s c α γ T) {i : ι} (hi : i ∈ s) (hc : c i = α ∨ c i = γ) {x : V}
    (hx : Incident ends i x) : x ∈ T ↔ (ends i).1 ∈ T := by
  rcases hx with rfl | rfl
  · exact Iff.rfl
  · exact (hT i hi hc).symm
theorem kempeSwap_of_not {c : ι → Fin k} {α γ : Fin k} {T : Set V} {i : ι}
    (hc : ¬ (c i = α ∨ c i = γ)) : kempeSwap ends c α γ T i = c i := by
  simp [kempeSwap, hc]
open Classical in
theorem kempeSwap_mem_or {c : ι → Fin k} {α γ : Fin k} {T : Set V} {i : ι}
    (hc : c i = α ∨ c i = γ) :
    kempeSwap ends c α γ T i = (if (ends i).1 ∈ T then Equiv.swap α γ (c i) else c i) := by
  simp [kempeSwap, hc]
theorem swap_mem_or {α γ d : Fin k} (hd : d = α ∨ d = γ) :
    Equiv.swap α γ d = α ∨ Equiv.swap α γ d = γ := by
  rcases hd with rfl | rfl
  · right; exact Equiv.swap_apply_left _ _
  · left; exact Equiv.swap_apply_right _ _
theorem ProperOn.kempeSwap {s : Finset ι} {c : ι → Fin k} (h : ProperOn ends s c) {α γ : Fin k}
    {T : Set V} (hT : KempeClosed ends s c α γ T) :
    ProperOn ends s (kempeSwap ends c α γ T) := by
  intro i hi j hj hij ⟨x, hix, hjx⟩
  have hne := h.ne_of_incident hi hj hij hix hjx
  by_cases hci : c i = α ∨ c i = γ <;> by_cases hcj : c j = α ∨ c j = γ
  · rw [kempeSwap_mem_or hci, kempeSwap_mem_or hcj]
    have ei := hT.mem_of_incident hi hci hix
    have ej := hT.mem_of_incident hj hcj hjx
    by_cases hxT : x ∈ T
    · rw [if_pos (ei.mp hxT), if_pos (ej.mp hxT)]
      exact fun heq => hne ((Equiv.swap α γ).injective heq)
    · rw [if_neg (fun h' => hxT (ei.mpr h')), if_neg (fun h' => hxT (ej.mpr h'))]
      exact hne
  · rw [kempeSwap_of_not hcj, kempeSwap_mem_or hci]
    split_ifs
    · intro heq; exact hcj (heq ▸ swap_mem_or hci)
    · exact hne
  · rw [kempeSwap_of_not hci, kempeSwap_mem_or hcj]
    split_ifs
    · intro heq; exact hci (heq ▸ swap_mem_or hcj)
    · exact hne
  · rw [kempeSwap_of_not hci, kempeSwap_of_not hcj]
    exact hne
theorem Misses.kempeSwap_of_notMem {s : Finset ι} {c : ι → Fin k} {α γ : Fin k} {T : Set V}
    (hT : KempeClosed ends s c α γ T) {x : V} (hx : x ∉ T) {δ : Fin k}
    (h : Misses ends s c x δ) : Misses ends s (kempeSwap ends c α γ T) x δ := by
  intro i hi hix
  by_cases hci : c i = α ∨ c i = γ
  · rw [kempeSwap_mem_or hci, if_neg (fun h' => hx ((hT.mem_of_incident hi hci hix).mpr h'))]
    exact h i hi hix
  · rw [kempeSwap_of_not hci]
    exact h i hi hix
theorem Misses.kempeSwap_of_mem {s : Finset ι} {c : ι → Fin k} {α γ : Fin k} {T : Set V}
    (hT : KempeClosed ends s c α γ T) {x : V} (hx : x ∈ T) {δ : Fin k}
    (h : Misses ends s c x (Equiv.swap α γ δ)) : Misses ends s (kempeSwap ends c α γ T) x δ := by
  intro i hi hix
  by_cases hci : c i = α ∨ c i = γ
  · rw [kempeSwap_mem_or hci, if_pos ((hT.mem_of_incident hi hci hix).mp hx)]
    intro heq
    apply h i hi hix
    rw [← heq, Equiv.swap_apply_self]
  · rw [kempeSwap_of_not hci]
    intro heq
    apply h i hi hix
    rw [heq, Equiv.swap_apply_of_ne_of_ne]
    · intro h'; exact hci (Or.inl (heq.trans h'))
    · intro h'; exact hci (Or.inr (heq.trans h'))
theorem kempeClosed_reachable (hloop : ∀ i, (ends i).1 ≠ (ends i).2) {s : Finset ι}
    {c : ι → Fin k} {α γ : Fin k} (z : V) :
    KempeClosed ends s c α γ {x | (kempeGraph ends s c α γ).Reachable z x} := by
  intro i hi hc
  have hadj := kempeGraph_adj_ends hloop hi hc
  exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.reachable.symm⟩
end ShannonColouring
end
section
namespace ShannonColouring
open Classical
variable {V ι : Type*} [DecidableEq V] [Fintype ι]
theorem card_incident_le (ends : ι → V × V) (s : Finset ι) (x : V) :
    (s.filter fun i => Incident ends i x).card ≤ degree ends x := by
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi; simp only [Incident] at hi
  simp [hi.2]
theorem card_incident_lt (ends : ι → V × V) {s : Finset ι} {e : ι} (he : e ∉ s) {x : V}
    (hex : Incident ends e x) :
    (s.filter fun i => Incident ends i x).card + 1 ≤ degree ends x := by
  have hsub : insert e (s.filter fun i => Incident ends i x) ⊆
      Finset.univ.filter fun i => (ends i).1 = x ∨ (ends i).2 = x := by
    intro i hi
    rw [Finset.mem_insert] at hi
    rcases hi with rfl | hi
    · simpa [Incident] using hex
    · rw [Finset.mem_filter] at hi; simp only [Incident] at hi
      simp [hi.2]
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (fun h => he (Finset.mem_filter.mp h).1)] at this
  exact this
omit [DecidableEq V] [Fintype ι] in
theorem card_misses_add {k : ℕ} (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (x : V) :
    k ≤ (Finset.univ.filter (Misses ends s c x)).card +
      (s.filter fun i => Incident ends i x).card := by
  have hsub : (Finset.univ : Finset (Fin k)) ⊆
      Finset.univ.filter (Misses ends s c x) ∪ (s.filter fun i => Incident ends i x).image c := by
    intro δ _
    by_cases hδ : Misses ends s c x δ
    · exact Finset.mem_union_left _ (by simpa using hδ)
    · apply Finset.mem_union_right
      simp only [Misses, not_forall, not_not] at hδ
      obtain ⟨i, hi, hix, rfl⟩ := hδ
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi, hix⟩)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin] at h1
  refine h1.trans ((Finset.card_union_le _ _).trans ?_)
  convert Nat.add_le_add_left Finset.card_image_le _ using 2
theorem card_misses_ge {k Δ : ℕ} {ends : ι → V × V} (hΔ : ∀ v, degree ends v ≤ Δ)
    (s : Finset ι) (c : ι → Fin k) (x : V) :
    k ≤ (Finset.univ.filter (Misses ends s c x)).card + Δ := by
  have h1 := card_misses_add ends s c x
  have h2 := card_incident_le ends s x
  have h3 := hΔ x
  omega
theorem card_misses_ge_of_incident {k Δ : ℕ} {ends : ι → V × V} (hΔ : ∀ v, degree ends v ≤ Δ)
    {s : Finset ι} {e : ι} (he : e ∉ s) (c : ι → Fin k) {x : V} (hex : Incident ends e x) :
    k + 1 ≤ (Finset.univ.filter (Misses ends s c x)).card + Δ := by
  have h1 := card_misses_add ends s c x
  have h2 := card_incident_lt ends he hex
  have h3 := hΔ x
  omega
end ShannonColouring
end
section
namespace GoldbergSeymour
open ShannonColouring Finset
variable {V ι : Type*} [DecidableEq V]
def edgesIn (ends : ι → V × V) (s : Finset ι) (U : Finset V) : Finset ι :=
  s.filter fun i => (ends i).1 ∈ U ∧ (ends i).2 ∈ U
def DensityLe [Fintype ι] (ends : ι → V × V) (k : ℕ) : Prop :=
  ∀ U : Finset V, Odd U.card → 3 ≤ U.card → 2 * (edgesIn ends univ U).card ≤ k * (U.card - 1)
theorem edgesIn_mono (ends : ι → V × V) {s t : Finset ι} (h : s ⊆ t) (U : Finset V) :
    edgesIn ends s U ⊆ edgesIn ends t U :=
  filter_subset_filter _ h
variable {ends : ι → V × V} {k : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V]
def IsBoundary (ends : ι → V × V) (X : Finset V) (i : ι) : Prop :=
  ((ends i).1 ∈ X ∧ (ends i).2 ∉ X) ∨ ((ends i).1 ∉ X ∧ (ends i).2 ∈ X)
def Elementary (ends : ι → V × V) (s : Finset ι) {k : ℕ} (c : ι → Fin k) (X : Finset V) :
    Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ β, Misses ends s c x β → ¬ Misses ends s c y β
def Closed (ends : ι → V × V) (s : Finset ι) {k : ℕ} (c : ι → Fin k) (X : Finset V) : Prop :=
  ∀ i ∈ s, IsBoundary ends X i → ∀ x ∈ X, ¬ Misses ends s c x (c i)
def StronglyClosed (ends : ι → V × V) (s : Finset ι) {k : ℕ} (c : ι → Fin k) (X : Finset V) :
    Prop :=
  Closed ends s c X ∧ ∀ β, (s.filter fun i => IsBoundary ends X i ∧ c i = β).card ≤ 1
variable {ends : ι → V × V} {k : ℕ}
theorem card_ends_in (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (X : Finset V) (i : ι) :
    (X.filter fun x => Incident ends i x).card =
      2 * (if (ends i).1 ∈ X ∧ (ends i).2 ∈ X then 1 else 0) +
        (if IsBoundary ends X i then 1 else 0) := by
  have hX : (X.filter fun x => Incident ends i x) =
      X ∩ {(ends i).1, (ends i).2} := by
    ext x
    rw [mem_filter, mem_inter, mem_insert, mem_singleton]
    unfold Incident
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact ⟨h1, Or.inl h2.symm⟩
      · exact ⟨h1, Or.inr h2.symm⟩
    · rintro ⟨h1, h2 | h2⟩
      · exact ⟨h1, Or.inl h2.symm⟩
      · exact ⟨h1, Or.inr h2.symm⟩
  rw [hX]
  have hne := hloop i
  by_cases h1 : (ends i).1 ∈ X <;> by_cases h2 : (ends i).2 ∈ X
  · have : X ∩ {(ends i).1, (ends i).2} = {(ends i).1, (ends i).2} :=
      inter_eq_right.mpr (insert_subset_iff.mpr ⟨h1, singleton_subset_iff.mpr h2⟩)
    rw [this, card_pair hne]
    simp [IsBoundary, h1, h2]
  · have : X ∩ {(ends i).1, (ends i).2} = {(ends i).1} := by
      ext x; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hx, rfl | rfl⟩
        · rfl
        · exact absurd hx h2
      · rintro rfl; exact ⟨h1, Or.inl rfl⟩
    rw [this, card_singleton]; simp [IsBoundary, h1, h2]
  · have : X ∩ {(ends i).1, (ends i).2} = {(ends i).2} := by
      ext x; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hx, rfl | rfl⟩
        · exact absurd hx h1
        · rfl
      · rintro rfl; exact ⟨h2, Or.inr rfl⟩
    rw [this, card_singleton]; simp [IsBoundary, h1, h2]
  · have : X ∩ {(ends i).1, (ends i).2} = ∅ := by
      ext x; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨hx, rfl | rfl⟩
      · exact h1 hx
      · exact h2 hx
    rw [this, card_empty]; simp [IsBoundary, h1, h2]
omit [DecidableEq V] in
theorem card_colour_at {s : Finset ι} {c : ι → Fin k} (hc : ProperOn ends s c) (x : V)
    (β : Fin k) :
    ((s.filter fun i => c i = β).filter fun i => Incident ends i x).card =
      if Misses ends s c x β then 0 else 1 := by
  split_ifs with hm
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro i hi hix
    rw [mem_filter] at hi
    exact hm i hi.1 hix hi.2
  · simp only [Misses, not_forall, not_not] at hm
    obtain ⟨i, hi, hix, hci⟩ := hm
    rw [card_eq_one]
    refine ⟨i, ?_⟩
    ext j
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨⟨hj, hcj⟩, hjx⟩
      by_contra hji
      exact hc j hj i hi hji ⟨x, hjx, hix⟩ (hcj.trans hci.symm)
    · rintro rfl; exact ⟨⟨hi, hci⟩, hix⟩
theorem card_eq_colour (hloop : ∀ i, (ends i).1 ≠ (ends i).2) {s : Finset ι} {c : ι → Fin k}
    (hc : ProperOn ends s c) (X : Finset V) (β : Fin k) :
    X.card = (X.filter fun x => Misses ends s c x β).card +
      2 * ((edgesIn ends s X).filter fun i => c i = β).card +
      (s.filter fun i => IsBoundary ends X i ∧ c i = β).card := by
  set S := s.filter fun i => c i = β with hS
  have hdc : ∑ x ∈ X, (S.filter fun i => Incident ends i x).card =
      ∑ i ∈ S, (X.filter fun x => Incident ends i x).card := by
    simp only [card_filter]
    exact sum_comm
  have hleft : ∑ x ∈ X, (S.filter fun i => Incident ends i x).card +
      (X.filter fun x => Misses ends s c x β).card = X.card := by
    rw [sum_congr rfl (fun x _ => card_colour_at hc x β), card_filter, ← sum_add_distrib,
      card_eq_sum_ones]
    exact sum_congr rfl fun x _ => by split_ifs <;> rfl
  have hright : ∑ i ∈ S, (X.filter fun x => Incident ends i x).card =
      2 * ((edgesIn ends s X).filter fun i => c i = β).card +
        (s.filter fun i => IsBoundary ends X i ∧ c i = β).card := by
    have e1 : (S.filter fun i => (ends i).1 ∈ X ∧ (ends i).2 ∈ X) =
        (edgesIn ends s X).filter fun i => c i = β := by
      ext i; simp only [S, edgesIn, mem_filter]; tauto
    have e2 : (S.filter fun i => IsBoundary ends X i) =
        s.filter fun i => IsBoundary ends X i ∧ c i = β := by
      ext i; simp only [S, mem_filter]; tauto
    rw [sum_congr rfl (fun i _ => card_ends_in hloop X i), sum_add_distrib, ← mul_sum,
      ← card_filter, ← card_filter, e1, e2]
  omega
theorem density_of_elementary_stronglyClosed (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {s : Finset ι} {c : ι → Fin k} (hc : ProperOn ends s c) {e : ι} (he : e ∉ s)
    {X : Finset V} (heX : (ends e).1 ∈ X ∧ (ends e).2 ∈ X) {β₀ : Fin k}
    (hβ₀ : Misses ends s c (ends e).1 β₀) (hel : Elementary ends s c X)
    (hsc : StronglyClosed ends s c X) :
    Odd X.card ∧ k * (X.card - 1) < 2 * (edgesIn ends (insert e s) X).card := by
  set u := (ends e).1
  have hM1 : ∀ β, (X.filter fun x => Misses ends s c x β).card ≤ 1 := by
    intro β
    rw [card_le_one]
    intro a ha b hb
    rw [mem_filter] at ha hb
    by_contra hab
    exact hel a ha.1 b hb.1 hab β ha.2 hb.2
  have hB0 : ∀ β, ∀ x ∈ X, Misses ends s c x β →
      (s.filter fun i => IsBoundary ends X i ∧ c i = β).card = 0 := by
    intro β x hx hm
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro i hi ⟨hb, rfl⟩
    exact hsc.1 i hi hb x hx hm
  have hodd : Odd X.card := by
    have h := card_eq_colour hloop hc X β₀
    have h1 : (X.filter fun x => Misses ends s c x β₀).card = 1 := by
      have := hM1 β₀
      have hpos : 0 < (X.filter fun x => Misses ends s c x β₀).card :=
        card_pos.mpr ⟨u, mem_filter.mpr ⟨heX.1, hβ₀⟩⟩
      omega
    rw [h1, hB0 β₀ u heX.1 hβ₀] at h
    exact ⟨((edgesIn ends s X).filter fun i => c i = β₀).card, by omega⟩
  have hcls : ∀ β, 2 * ((edgesIn ends s X).filter fun i => c i = β).card = X.card - 1 := by
    intro β
    have h := card_eq_colour hloop hc X β
    have hm := hM1 β
    have hb := hsc.2 β
    obtain ⟨m, hm'⟩ := hodd
    by_cases hz : (X.filter fun x => Misses ends s c x β).card = 0
    · omega
    · obtain ⟨x, hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
      rw [mem_filter] at hx
      have := hB0 β x hx.1 hx.2
      omega
  have hsum : 2 * (edgesIn ends s X).card = k * (X.card - 1) := by
    have hsplit : (edgesIn ends s X).card =
        ∑ β : Fin k, ((edgesIn ends s X).filter fun i => c i = β).card :=
      card_eq_sum_card_fiberwise (fun i _ => mem_univ (c i))
    rw [hsplit, mul_sum, sum_congr rfl (fun β _ => hcls β), sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hins : edgesIn ends (insert e s) X = insert e (edgesIn ends s X) := by
    ext i
    simp only [edgesIn, mem_filter, mem_insert]
    constructor
    · rintro ⟨rfl | h, h'⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h, h'⟩
    · rintro (rfl | ⟨h, h'⟩)
      · exact ⟨Or.inl rfl, heX⟩
      · exact ⟨Or.inr h, h'⟩
  have hnot : e ∉ edgesIn ends s X := fun h => he (mem_filter.mp h).1
  rw [hins, card_insert_of_notMem hnot]
  exact ⟨hodd, by omega⟩
theorem not_elementary_stronglyClosed [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hρ : DensityLe ends k) {s : Finset ι} {c : ι → Fin k} (hc : ProperOn ends s c) {e : ι}
    (he : e ∉ s) {X : Finset V} (heX : (ends e).1 ∈ X ∧ (ends e).2 ∈ X) {β₀ : Fin k}
    (hβ₀ : Misses ends s c (ends e).1 β₀) (hel : Elementary ends s c X)
    (hsc : StronglyClosed ends s c X) : False := by
  obtain ⟨hodd, hlt⟩ := density_of_elementary_stronglyClosed hloop hc he heX hβ₀ hel hsc
  have h2 : 2 ≤ X.card := by
    have : ({(ends e).1, (ends e).2} : Finset V) ⊆ X := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact heX.1
      · exact heX.2
    have := card_le_card this
    rwa [card_pair (hloop e)] at this
  have h3 : 3 ≤ X.card := by
    obtain ⟨m, hm⟩ := hodd
    omega
  have hle := hρ X hodd h3
  have hsub := card_le_card (edgesIn_mono ends (subset_univ (insert e s)) X)
  omega
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} {ends : ι → V × V} {k : ℕ}
def chain (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (α β : Fin k) (z : V) : Set V :=
  {x | (kempeGraph ends s c α β).Reachable z x}
theorem mem_chain_self (s : Finset ι) (c : ι → Fin k) (α β : Fin k) (z : V) :
    z ∈ chain ends s c α β z :=
  SimpleGraph.Reachable.refl z
theorem chain_closed (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (s : Finset ι) (c : ι → Fin k)
    (α β : Fin k) (z : V) : KempeClosed ends s c α β (chain ends s c α β z) :=
  kempeClosed_reachable hloop z
theorem kempeSwap_eq_of_ne {c : ι → Fin k} {α β : Fin k} {C : Set V} {i : ι} (h1 : c i ≠ α)
    (h2 : c i ≠ β) : kempeSwap ends c α β C i = c i :=
  kempeSwap_of_not (by tauto)
theorem kempeSwap_mem_pair {c : ι → Fin k} {α β : Fin k} {C : Set V} {i : ι} :
    kempeSwap ends c α β C i = c i ∨ kempeSwap ends c α β C i = Equiv.swap α β (c i) := by
  by_cases hc : c i = α ∨ c i = β
  · rw [kempeSwap_mem_or hc]; split_ifs <;> simp
  · exact Or.inl (kempeSwap_of_not hc)
theorem misses_kempeSwap_iff {s : Finset ι} {c : ι → Fin k} {α β : Fin k} {C : Set V}
    (hC : KempeClosed ends s c α β C) (x : V) (δ : Fin k) :
    Misses ends s (kempeSwap ends c α β C) x δ ↔
      Misses ends s c x (if x ∈ C then Equiv.swap α β δ else δ) := by
  constructor
  · intro h i hi hix hci
    apply h i hi hix
    by_cases hx : x ∈ C
    · rw [if_pos hx] at hci
      by_cases hc : c i = α ∨ c i = β
      · rw [kempeSwap_mem_or hc, if_pos ((hC.mem_of_incident hi hc hix).mp hx), hci,
          Equiv.swap_apply_self]
      · rw [kempeSwap_of_not hc, hci]
        have hδ : ¬ (δ = α ∨ δ = β) := by
          rintro (rfl | rfl)
          · exact hc (Or.inr (hci.trans (Equiv.swap_apply_left _ _)))
          · exact hc (Or.inl (hci.trans (Equiv.swap_apply_right _ _)))
        push_neg at hδ
        exact Equiv.swap_apply_of_ne_of_ne hδ.1 hδ.2
    · rw [if_neg hx] at hci
      by_cases hc : c i = α ∨ c i = β
      · rw [kempeSwap_mem_or hc, if_neg (fun h' => hx ((hC.mem_of_incident hi hc hix).mpr h')),
          hci]
      · rw [kempeSwap_of_not hc, hci]
  · intro h
    by_cases hx : x ∈ C
    · rw [if_pos hx] at h
      exact Misses.kempeSwap_of_mem hC hx h
    · rw [if_neg hx] at h
      exact Misses.kempeSwap_of_notMem hC hx h
theorem misses_kempeSwap_of_notMem_iff {s : Finset ι} {c : ι → Fin k} {α β : Fin k} {C : Set V}
    (hC : KempeClosed ends s c α β C) {x : V} (hx : x ∉ C) (δ : Fin k) :
    Misses ends s (kempeSwap ends c α β C) x δ ↔ Misses ends s c x δ := by
  rw [misses_kempeSwap_iff hC, if_neg hx]
theorem misses_kempeSwap_of_mem_iff {s : Finset ι} {c : ι → Fin k} {α β : Fin k} {C : Set V}
    (hC : KempeClosed ends s c α β C) {x : V} (hx : x ∈ C) (δ : Fin k) :
    Misses ends s (kempeSwap ends c α β C) x δ ↔ Misses ends s c x (Equiv.swap α β δ) := by
  rw [misses_kempeSwap_iff hC, if_pos hx]
theorem misses_kempeSwap_of_ne_iff {s : Finset ι} {c : ι → Fin k} {α β : Fin k} {C : Set V}
    (hC : KempeClosed ends s c α β C) (x : V) {δ : Fin k} (h1 : δ ≠ α) (h2 : δ ≠ β) :
    Misses ends s (kempeSwap ends c α β C) x δ ↔ Misses ends s c x δ := by
  rw [misses_kempeSwap_iff hC]
  split_ifs
  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · rfl
theorem kempeGraph_degree_le_one [Fintype V] {s : Finset ι} {c : ι → Fin k}
    (hc : ProperOn ends s c) {α β : Fin k} {x : V}
    (hx : Misses ends s c x α ∨ Misses ends s c x β) :
    (kempeGraph ends s c α β).degree x ≤ 1 := by
  rcases hx with hx | hx
  · have := kempeGraph_degree_le hc (α := α) (γ := β) x {β} (fun i hi hix hci => by
      rcases hci with h | h
      · exact absurd h (hx i hi hix)
      · exact mem_singleton.mpr h)
    simpa using this
  · have := kempeGraph_degree_le hc (α := α) (γ := β) x {α} (fun i hi hix hci => by
      rcases hci with h | h
      · exact mem_singleton.mpr h
      · exact absurd h (hx i hi hix))
    simpa using this
theorem kempeGraph_degree_le_two [Fintype V] {s : Finset ι} {c : ι → Fin k}
    (hc : ProperOn ends s c) (α β : Fin k) (x : V) :
    (kempeGraph ends s c α β).degree x ≤ 2 := by
  have := kempeGraph_degree_le hc (α := α) (γ := β) x {α, β} (fun i hi hix hci => by
    rcases hci with h | h <;> simp [h])
  exact this.trans card_le_two
theorem not_three_missing_in_chain [Fintype V] {s : Finset ι} {c : ι → Fin k}
    (hc : ProperOn ends s c) {α β : Fin k} {u v w : V} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) (hu : Misses ends s c u α ∨ Misses ends s c u β)
    (hv : Misses ends s c v α ∨ Misses ends s c v β)
    (hw : Misses ends s c w α ∨ Misses ends s c w β) (hvC : v ∈ chain ends s c α β u)
    (hwC : w ∈ chain ends s c α β u) : False :=
  not_three_ends_in_component (kempeGraph ends s c α β) (kempeGraph_degree_le_two hc α β)
    huv huw hvw hvC hwC (kempeGraph_degree_le_one hc hu) (kempeGraph_degree_le_one hc hv)
    (kempeGraph_degree_le_one hc hw)
theorem misses_update_iff [DecidableEq ι] {s : Finset ι} {c : ι → Fin k} {f : ι} {δ : Fin k}
    {x : V} (hx : ¬ Incident ends f x) (β : Fin k) :
    Misses ends s (Function.update c f δ) x β ↔ Misses ends s c x β := by
  constructor
  · intro h i hi hix
    have hif : i ≠ f := by rintro rfl; exact hx hix
    have := h i hi hix
    rwa [Function.update_of_ne hif] at this
  · intro h i hi hix
    have hif : i ≠ f := by rintro rfl; exact hx hix
    rw [Function.update_of_ne hif]
    exact h i hi hix
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V]
def Joins (ends : ι → V × V) (i : ι) (a b : V) : Prop :=
  ((ends i).1 = a ∧ (ends i).2 = b) ∨ ((ends i).1 = b ∧ (ends i).2 = a)
structure IsTT (ends : ι → V × V) (s : Finset ι) {k : ℕ} (c : ι → Fin k) (e : ι) (y : ℕ → V)
    (f : ℕ → ι) (p : ℕ) : Prop where
  one_le : 1 ≤ p
  inj : ∀ a ≤ p, ∀ b ≤ p, y a = y b → a = b
  first : f 1 = e
  first_joins : Joins ends e (y 0) (y 1)
  mem : ∀ j, 2 ≤ j → j ≤ p → f j ∈ s
  joins : ∀ j, 2 ≤ j → j ≤ p → ∃ r < j, Joins ends (f j) (y j) (y r)
  col : ∀ j, 2 ≤ j → j ≤ p → ∃ l < j, Misses ends s c (y l) (c (f j))
def ElemUpTo (ends : ι → V × V) (s : Finset ι) {k : ℕ} (c : ι → Fin k) (y : ℕ → V) (r : ℕ) :
    Prop :=
  ∀ a ≤ r, ∀ b ≤ r, a ≠ b → ∀ β, Misses ends s c (y a) β → ¬ Misses ends s c (y b) β
def PathFrom (ends : ι → V × V) (y : ℕ → V) (f : ℕ → ι) (q p : ℕ) : Prop :=
  ∀ j, q < j → j ≤ p → Joins ends (f j) (y j) (y (j - 1))
def Used {k : ℕ} (c : ι → Fin k) (f : ℕ → ι) (r : ℕ) (δ : Fin k) : Prop :=
  ∃ h, 2 ≤ h ∧ h ≤ r ∧ c (f h) = δ
def NoExt (ends : ι → V × V) (s : Finset ι) (e : ι) (k : ℕ) : Prop :=
  ¬ ∃ c' : ι → Fin k, ProperOn ends (insert e s) c'
variable {ends : ι → V × V} {s : Finset ι} {k : ℕ} {c : ι → Fin k} {e : ι}
  {y : ℕ → V} {f : ℕ → ι} {p : ℕ}
theorem Joins.symm {i : ι} {a b : V} (h : Joins ends i a b) : Joins ends i b a := by
  unfold Joins at *; tauto
theorem Joins.incident_left {i : ι} {a b : V} (h : Joins ends i a b) : Incident ends i a := by
  unfold Joins at h; unfold Incident; rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> tauto
theorem Joins.incident_right {i : ι} {a b : V} (h : Joins ends i a b) : Incident ends i b :=
  h.symm.incident_left
theorem Joins.eq_or_eq_of_incident {i : ι} {a b x : V} (h : Joins ends i a b)
    (hx : Incident ends i x) : x = a ∨ x = b := by
  unfold Joins at h; unfold Incident at hx
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hx with hx | hx <;> subst_vars <;> tauto
theorem IsTT.initialSegment (hT : IsTT ends s c e y f p) {r : ℕ} (hr1 : 1 ≤ r) (hrp : r ≤ p) :
    IsTT ends s c e y f r where
  one_le := hr1
  inj a ha b hb hab := hT.inj a (ha.trans hrp) b (hb.trans hrp) hab
  first := hT.first
  first_joins := hT.first_joins
  mem j h2 hj := hT.mem j h2 (hj.trans hrp)
  joins j h2 hj := hT.joins j h2 (hj.trans hrp)
  col j h2 hj := hT.col j h2 (hj.trans hrp)
theorem ElemUpTo.mono {r r' : ℕ} (h : ElemUpTo ends s c y r) (hr : r' ≤ r) :
    ElemUpTo ends s c y r' :=
  fun a ha b hb => h a (ha.trans hr) b (hb.trans hr)
theorem ElemUpTo.eq_of_misses {r : ℕ} (h : ElemUpTo ends s c y r) {a b : ℕ} (ha : a ≤ r)
    (hb : b ≤ r) {β : Fin k} (hma : Misses ends s c (y a) β) (hmb : Misses ends s c (y b) β) :
    a = b := by
  by_contra hab
  exact h a ha b hb hab β hma hmb
theorem PathFrom.mono {q q' : ℕ} (h : PathFrom ends y f q p) (hq : q ≤ q') :
    PathFrom ends y f q' p :=
  fun j hj hjp => h j (lt_of_le_of_lt hq hj) hjp
theorem PathFrom.initialSegment {q r : ℕ} (h : PathFrom ends y f q p) (hr : r ≤ p) :
    PathFrom ends y f q r :=
  fun j hj hjr => h j hj (hjr.trans hr)
theorem PathFrom.zero_of_le_one (hT : IsTT ends s c e y f p) {q : ℕ} (h : PathFrom ends y f q p)
    (hq : q ≤ 1) : PathFrom ends y f 0 p := by
  intro j hj hjp
  by_cases hj1 : j = 1
  · subst hj1; rw [hT.first]; exact hT.first_joins.symm
  · exact h j (by omega) hjp
theorem NoExt.not_common (hno : NoExt ends s e k) (hc : ProperOn ends s c) (he : e ∉ s)
    {δ : Fin k} (h1 : Misses ends s c (ends e).1 δ) (h2 : Misses ends s c (ends e).2 δ) :
    False :=
  hno ⟨_, hc.extend he h1 h2⟩
theorem IsTT.elemUpTo_one (hno : NoExt ends s e k) (hc : ProperOn ends s c) (he : e ∉ s)
    (hT : IsTT ends s c e y f p) : ElemUpTo ends s c y 1 := by
  intro a ha b hb hab β hma hmb
  have key : ∀ {β : Fin k}, Misses ends s c (y 0) β → Misses ends s c (y 1) β → False := by
    intro β h0 h1
    rcases hT.first_joins with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · exact hno.not_common hc he (by rw [e0]; exact h0) (by rw [e1]; exact h1)
    · exact hno.not_common hc he (by rw [e0]; exact h1) (by rw [e1]; exact h0)
  have : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key hma hmb
  · exact key hmb hma
theorem exists_misses [Fintype ι] (hdeg : ∀ v, degree ends v + 1 ≤ k) (s : Finset ι)
    (c : ι → Fin k) (x : V) : ∃ β, Misses ends s c x β := by
  have h := card_misses_ge (ends := ends) (Δ := k - 1)
    (fun v => by have := hdeg v; omega) s c x
  have hk : 1 ≤ k := by have := hdeg x; omega
  have hpos : 0 < (univ.filter (Misses ends s c x)).card := by omega
  obtain ⟨β, hβ⟩ := card_pos.mp hpos
  exact ⟨β, (mem_filter.mp hβ).2⟩
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}
structure IsChainPath (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (α γ : Fin k)
    (x : ℕ → V) (g : ℕ → ι) (m : ℕ) : Prop where
  inj : ∀ a ≤ m, ∀ b ≤ m, x a = x b → a = b
  mem : ∀ l, 1 ≤ l → l ≤ m → g l ∈ s
  col : ∀ l, 1 ≤ l → l ≤ m → c (g l) = α ∨ c (g l) = γ
  joins : ∀ l, 1 ≤ l → l ≤ m → Joins ends (g l) (x l) (x (l - 1))
theorem exists_chainPath {α γ : Fin k} (S : Set V) {w v : V}
    (W : (kempeGraph ends s c α γ).Walk w v) (hv : v ∈ S) (hw : w ∉ S) :
    ∃ (x : ℕ → V) (g : ℕ → ι) (m : ℕ), 1 ≤ m ∧ IsChainPath ends s c α γ x g m ∧ x 0 ∈ S ∧
      x m = w ∧ ∀ l, 1 ≤ l → l ≤ m → x l ∉ S := by
  induction W with
  | nil => exact absurd hv hw
  | @cons w w' v' h W' ih =>
    obtain ⟨hne, i, hi, hc, hends⟩ := h
    have hJ : Joins ends i w w' := hends
    by_cases hw' : w' ∈ S
    · refine ⟨fun n => if n = 0 then w' else w, fun _ => i, 1, le_rfl, ?_, by simp [hw'],
        by simp, ?_⟩
      · refine ⟨fun a ha b hb hab => ?_, fun _ _ _ => hi, fun _ _ _ => hc, fun l h1 h2 => ?_⟩
        · have ha' : a = 0 ∨ a = 1 := by omega
          have hb' : b = 0 ∨ b = 1 := by omega
          rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp_all
        · have hl : l = 1 := by omega
          subst hl; simpa using hJ
      · intro l h1 h2
        have hl : l = 1 := by omega
        subst hl; simpa using hw
    · obtain ⟨x, g, m, hm1, hP, hx0, hxm, hout⟩ := ih hv hw'
      by_cases hin : ∃ t ≤ m, x t = w
      · obtain ⟨t, ht, hxt⟩ := hin
        have ht1 : 1 ≤ t := by
          rcases Nat.eq_zero_or_pos t with rfl | h
          · exact absurd (hxt ▸ hx0) hw
          · exact h
        exact ⟨x, g, t, ht1,
          ⟨fun a ha b hb => hP.inj a (ha.trans ht) b (hb.trans ht),
            fun l h1 h2 => hP.mem l h1 (h2.trans ht), fun l h1 h2 => hP.col l h1 (h2.trans ht),
            fun l h1 h2 => hP.joins l h1 (h2.trans ht)⟩,
          hx0, hxt, fun l h1 h2 => hout l h1 (h2.trans ht)⟩
      · push_neg at hin
        refine ⟨fun n => if n ≤ m then x n else w, fun n => if n ≤ m then g n else i, m + 1,
          by omega, ⟨?_, ?_, ?_, ?_⟩, by simpa using hx0, by simp, ?_⟩
        · intro a ha b hb hab
          by_cases ham : a ≤ m <;> by_cases hbm : b ≤ m
          · simp only [ham, hbm, if_true] at hab; exact hP.inj a ham b hbm hab
          · simp only [ham, hbm, if_true, if_false] at hab; exact absurd hab (hin a ham)
          · simp only [ham, hbm, if_true, if_false] at hab; exact absurd hab.symm (hin b hbm)
          · omega
        · intro l h1 h2
          by_cases hlm : l ≤ m
          · simp only [hlm, if_true]; exact hP.mem l h1 hlm
          · simp only [hlm, if_false]; exact hi
        · intro l h1 h2
          by_cases hlm : l ≤ m
          · simp only [hlm, if_true]; exact hP.col l h1 hlm
          · simp only [hlm, if_false]; exact hc
        · intro l h1 h2
          by_cases hlm : l ≤ m
          · have : l - 1 ≤ m := by omega
            simp only [hlm, this, if_true]; exact hP.joins l h1 hlm
          · have hl : l = m + 1 := by omega
            subst hl
            simp only [show ¬ (m + 1 ≤ m) by omega, if_false, Nat.add_sub_cancel, le_refl,
              if_true, hxm]
            exact hJ
        · intro l h1 h2
          by_cases hlm : l ≤ m
          · simp only [hlm, if_true]; exact hout l h1 hlm
          · simp only [hlm, if_false]; exact hw
variable {e : ι} {y : ℕ → V} {f : ℕ → ι} {p : ℕ}
def graftV (y : ℕ → V) (x : ℕ → V) (r : ℕ) : ℕ → V := fun n => if n ≤ r then y n else x (n - r)
def graftE (f : ℕ → ι) (g : ℕ → ι) (r : ℕ) : ℕ → ι := fun n => if n ≤ r then f n else g (n - r)
theorem graftV_of_le {x : ℕ → V} {r n : ℕ} (h : n ≤ r) : graftV y x r n = y n := if_pos h
theorem graftV_of_gt {x : ℕ → V} {r n : ℕ} (h : r < n) : graftV y x r n = x (n - r) :=
  if_neg (by omega)
theorem graftE_of_le {g : ℕ → ι} {r n : ℕ} (h : n ≤ r) : graftE f g r n = f n := if_pos h
theorem graftE_of_gt {g : ℕ → ι} {r n : ℕ} (h : r < n) : graftE f g r n = g (n - r) :=
  if_neg (by omega)
theorem IsTT.graft (hT : IsTT ends s c e y f p) {r : ℕ} (hr1 : 1 ≤ r) (hrp : r ≤ p)
    {α γ : Fin k} {a b : ℕ} (ha : a ≤ r) (hb : b ≤ r) (hma : Misses ends s c (y a) α)
    (hmb : Misses ends s c (y b) γ) {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c α γ x g m) {i₀ : ℕ} (hi₀ : i₀ ≤ r) (hx0 : x 0 = y i₀)
    (hout : ∀ l, 1 ≤ l → l ≤ m → ∀ n ≤ r, x l ≠ y n) :
    IsTT ends s c e (graftV y x r) (graftE f g r) (r + m) ∧
      PathFrom ends (graftV y x r) (graftE f g r) (r + 1) (r + m) ∧
      (i₀ = r → PathFrom ends (graftV y x r) (graftE f g r) r (r + m)) := by
  have hTT : IsTT ends s c e (graftV y x r) (graftE f g r) (r + m) :=
    { one_le := by omega
      inj := by
        intro u hu v hv huv
        by_cases hur : u ≤ r <;> by_cases hvr : v ≤ r
        · rw [graftV_of_le hur, graftV_of_le hvr] at huv
          exact hT.inj u (hur.trans hrp) v (hvr.trans hrp) huv
        · rw [graftV_of_le hur, graftV_of_gt (by omega)] at huv
          exact absurd huv.symm (hout (v - r) (by omega) (by omega) u hur)
        · rw [graftV_of_gt (by omega), graftV_of_le hvr] at huv
          exact absurd huv (hout (u - r) (by omega) (by omega) v hvr)
        · rw [graftV_of_gt (by omega), graftV_of_gt (by omega)] at huv
          have := hP.inj (u - r) (by omega) (v - r) (by omega) huv
          omega
      first := by rw [graftE_of_le hr1]; exact hT.first
      first_joins := by
        rw [graftV_of_le (by omega : 0 ≤ r), graftV_of_le hr1]; exact hT.first_joins
      mem := by
        intro j h2 hj
        by_cases hjr : j ≤ r
        · rw [graftE_of_le hjr]; exact hT.mem j h2 (hjr.trans hrp)
        · rw [graftE_of_gt (by omega)]; exact hP.mem (j - r) (by omega) (by omega)
      joins := by
        intro j h2 hj
        by_cases hjr : j ≤ r
        · obtain ⟨r', hr', hJ⟩ := hT.joins j h2 (hjr.trans hrp)
          refine ⟨r', hr', ?_⟩
          rw [graftE_of_le hjr, graftV_of_le hjr, graftV_of_le (by omega)]; exact hJ
        · have hJ := hP.joins (j - r) (by omega) (by omega)
          rw [graftE_of_gt (by omega), graftV_of_gt (by omega)]
          by_cases hj1 : j = r + 1
          · subst hj1
            refine ⟨i₀, by omega, ?_⟩
            rw [graftV_of_le hi₀, ← hx0]
            simpa using hJ
          · refine ⟨j - 1, by omega, ?_⟩
            rw [graftV_of_gt (by omega), show j - 1 - r = j - r - 1 by omega]
            exact hJ
      col := by
        intro j h2 hj
        by_cases hjr : j ≤ r
        · obtain ⟨l, hl, hm⟩ := hT.col j h2 (hjr.trans hrp)
          refine ⟨l, hl, ?_⟩
          rw [graftE_of_le hjr, graftV_of_le (by omega)]; exact hm
        · rw [graftE_of_gt (by omega)]
          rcases hP.col (j - r) (by omega) (by omega) with h | h
          · exact ⟨a, by omega, by rw [graftV_of_le ha, h]; exact hma⟩
          · exact ⟨b, by omega, by rw [graftV_of_le hb, h]; exact hmb⟩ }
  refine ⟨hTT, ?_, ?_⟩
  · intro j hj hjm
    have hJ := hP.joins (j - r) (by omega) (by omega)
    rw [graftE_of_gt (by omega), graftV_of_gt (by omega), graftV_of_gt (by omega),
      show j - 1 - r = j - r - 1 by omega]
    exact hJ
  · rintro rfl j hj hjm
    by_cases hj1 : j = i₀ + 1
    · subst hj1
      have hJ := hP.joins 1 le_rfl (by omega)
      rw [graftE_of_gt (by omega), graftV_of_gt (by omega), Nat.add_sub_cancel,
        graftV_of_le le_rfl, Nat.add_sub_cancel_left, ← hx0]
      simpa using hJ
    · have hJ := hP.joins (j - i₀) (by omega) (by omega)
      rw [graftE_of_gt (by omega), graftV_of_gt (by omega), graftV_of_gt (by omega),
        show j - 1 - i₀ = j - i₀ - 1 by omega]
      exact hJ
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {y : ℕ → V} {f : ℕ → ι} {p : ℕ}
def MissAB (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (α β : Fin k) (x : V) : Prop :=
  Misses ends s c x α ∨ Misses ends s c x β
theorem ElemUpTo.kempeSwap {α β : Fin k} {C : Set V} (hC : KempeClosed ends s c α β C) {r : ℕ}
    (h : ElemUpTo ends s c y r)
    (hside : ∀ a ≤ r, ∀ b ≤ r, MissAB ends s c α β (y a) → MissAB ends s c α β (y b) →
      (y a ∈ C ↔ y b ∈ C)) :
    ElemUpTo ends s (ShannonColouring.kempeSwap ends c α β C) y r := by
  intro a ha b hb hab δ hma hmb
  rw [misses_kempeSwap_iff hC] at hma hmb
  by_cases hδ : δ = α ∨ δ = β
  · have hsw : Equiv.swap α β δ = α ∨ Equiv.swap α β δ = β := by
      rcases hδ with rfl | rfl
      · right; exact Equiv.swap_apply_left _ _
      · left; exact Equiv.swap_apply_right _ _
    have hA : MissAB ends s c α β (y a) := by
      unfold MissAB
      split_ifs at hma
      · rcases hsw with h' | h' <;> rw [h'] at hma <;> tauto
      · rcases hδ with rfl | rfl <;> tauto
    have hB : MissAB ends s c α β (y b) := by
      unfold MissAB
      split_ifs at hmb
      · rcases hsw with h' | h' <;> rw [h'] at hmb <;> tauto
      · rcases hδ with rfl | rfl <;> tauto
    have hiff := hside a ha b hb hA hB
    by_cases hya : y a ∈ C
    · rw [if_pos hya] at hma; rw [if_pos (hiff.mp hya)] at hmb
      exact h a ha b hb hab _ hma hmb
    · rw [if_neg hya] at hma; rw [if_neg (fun h' => hya (hiff.mpr h'))] at hmb
      exact h a ha b hb hab _ hma hmb
  · push_neg at hδ
    have hs : Equiv.swap α β δ = δ := Equiv.swap_apply_of_ne_of_ne hδ.1 hδ.2
    rw [hs, ite_self] at hma hmb
    exact h a ha b hb hab _ hma hmb
theorem IsTT.kempeSwap {α β : Fin k} {C : Set V} (hC : KempeClosed ends s c α β C)
    (hT : IsTT ends s c e y f p)
    (hab : ∀ j, 2 ≤ j → j ≤ p → (c (f j) = α ∨ c (f j) = β) →
      (∃ l < j, Misses ends s (ShannonColouring.kempeSwap ends c α β C) (y l) α) ∧
      (∃ l < j, Misses ends s (ShannonColouring.kempeSwap ends c α β C) (y l) β)) :
    IsTT ends s (ShannonColouring.kempeSwap ends c α β C) e y f p where
  one_le := hT.one_le
  inj := hT.inj
  first := hT.first
  first_joins := hT.first_joins
  mem := hT.mem
  joins := hT.joins
  col j h2 hj := by
    by_cases hc : c (f j) = α ∨ c (f j) = β
    · obtain ⟨⟨l1, hl1, h1⟩, ⟨l2, hl2, h2'⟩⟩ := hab j h2 hj hc
      have := swap_mem_or hc
      rw [kempeSwap_mem_or hc]
      split_ifs
      · rcases this with h' | h' <;> rw [h']
        · exact ⟨l1, hl1, h1⟩
        · exact ⟨l2, hl2, h2'⟩
      · rcases hc with h' | h' <;> rw [h']
        · exact ⟨l1, hl1, h1⟩
        · exact ⟨l2, hl2, h2'⟩
    · push_neg at hc
      obtain ⟨l, hl, hm⟩ := hT.col j h2 hj
      refine ⟨l, hl, ?_⟩
      rw [kempeSwap_eq_of_ne hc.1 hc.2, misses_kempeSwap_of_ne_iff hC _ hc.1 hc.2]
      exact hm
theorem IsTT.kempeSwap_of_unused {α β : Fin k} {C : Set V} (hC : KempeClosed ends s c α β C)
    (hT : IsTT ends s c e y f p) (hun : ∀ j, 2 ≤ j → j ≤ p → c (f j) ≠ α ∧ c (f j) ≠ β) :
    IsTT ends s (ShannonColouring.kempeSwap ends c α β C) e y f p :=
  hT.kempeSwap hC fun j h2 hj hc => by
    have := hun j h2 hj
    rcases hc with h' | h' <;> tauto
theorem IsTT.lt_of_col_misses (hT : IsTT ends s c e y f p) {r : ℕ} (hel : ElemUpTo ends s c y r)
    {j m : ℕ} (h2 : 2 ≤ j) (hjp : j ≤ p) (hjr : j ≤ r + 1) (hmr : m ≤ r)
    (hm : Misses ends s c (y m) (c (f j))) : m < j := by
  obtain ⟨l, hl, hml⟩ := hT.col j h2 hjp
  have := hel.eq_of_misses (by omega) hmr hml hm
  omega
theorem IsTT.prefix_update (hT : IsTT ends s c e y f p) (hp : 2 ≤ p)
    (hj : Joins ends (f p) (y p) (y (p - 1))) (δ : Fin k) :
    IsTT ends s (Function.update c (f p) δ) e y f (p - 1) := by
  have hT' := hT.initialSegment (r := p - 1) (by omega) (by omega)
  have hnot : ∀ l, l ≤ p - 2 → ¬ Incident ends (f p) (y l) := by
    intro l hl hinc
    rcases hj.eq_or_eq_of_incident hinc with h | h
    · have := hT.inj l (by omega) p le_rfl h; omega
    · have := hT.inj l (by omega) (p - 1) (by omega) h; omega
  have hne : ∀ j, 2 ≤ j → j ≤ p - 1 → f j ≠ f p := by
    intro j h2 hjp heq
    obtain ⟨r, hr, hjr⟩ := hT.joins j h2 (by omega)
    have hinc : Incident ends (f j) (y p) := by rw [heq]; exact hj.incident_left
    rcases hjr.eq_or_eq_of_incident hinc with h | h
    · have := hT.inj p le_rfl j (by omega) h; omega
    · have := hT.inj p le_rfl r (by omega) h; omega
  exact
    { one_le := hT'.one_le
      inj := hT'.inj
      first := hT'.first
      first_joins := hT'.first_joins
      mem := hT'.mem
      joins := hT'.joins
      col := fun j h2 hjp => by
        obtain ⟨l, hl, hm⟩ := hT'.col j h2 hjp
        refine ⟨l, hl, ?_⟩
        rw [Function.update_of_ne (hne j h2 hjp), misses_update_iff (hnot l (by omega))]
        exact hm }
theorem IsTT.recolour {c' : ι → Fin k} (hT : IsTT ends s c e y f p)
    (hcol : ∀ j, 2 ≤ j → j ≤ p → ∃ l < j, Misses ends s c' (y l) (c' (f j))) :
    IsTT ends s c' e y f p :=
  { hT with col := hcol }
theorem PathFrom.self : PathFrom ends y f p p := fun _ hj hjp => absurd hjp (by omega)
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}
theorem three_in_two {X : Type*} {γ β a b d : X} (ha : a = γ ∨ a = β) (hb : b = γ ∨ b = β)
    (hd : d = γ ∨ d = β) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) : False := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;>
    simp_all
def pathSet (x : ℕ → V) (m : ℕ) : Set V := {v | ∃ l ≤ m, x l = v}
theorem mem_pathSet {x : ℕ → V} {m : ℕ} {v : V} : v ∈ pathSet x m ↔ ∃ l ≤ m, x l = v :=
  Iff.rfl
theorem IsChainPath.eq_of_incident (hc : ProperOn ends s c) {γ β : Fin k} {x : ℕ → V}
    {g : ℕ → ι} {m : ℕ} (hP : IsChainPath ends s c γ β x g m) (hm1 : 1 ≤ m)
    (h0 : MissAB ends s c γ β (x 0)) (hm : MissAB ends s c γ β (x m)) {i : ι} (hi : i ∈ s)
    (hcol : c i = γ ∨ c i = β) {l : ℕ} (hl : l ≤ m) (hix : Incident ends i (x l)) :
    (1 ≤ l ∧ i = g l) ∨ (l + 1 ≤ m ∧ i = g (l + 1)) := by
  have hin1 : 1 ≤ l → Incident ends (g l) (x l) := fun h => (hP.joins l h hl).incident_left
  have hin2 : l + 1 ≤ m → Incident ends (g (l + 1)) (x l) := fun h => by
    have := (hP.joins (l + 1) (by omega) h).incident_right
    simpa using this
  have same : ∀ j, j ∈ s → Incident ends j (x l) → c i = c j → i = j := by
    intro j hj hjx hcij
    by_contra hne
    exact hc i hi j hj hne ⟨x l, hix, hjx⟩ hcij
  by_cases hA : 1 ≤ l ∧ c i = c (g l)
  · exact Or.inl ⟨hA.1, same _ (hP.mem l hA.1 hl) (hin1 hA.1) hA.2⟩
  by_cases hB : l + 1 ≤ m ∧ c i = c (g (l + 1))
  · exact Or.inr ⟨hB.1, same _ (hP.mem (l + 1) (by omega) hB.1) (hin2 hB.1) hB.2⟩
  exfalso
  have hnm : ∀ μ, Misses ends s c (x l) μ → c i ≠ μ := fun μ h => h i hi hix
  by_cases hl0 : l = 0
  · subst hl0
    have hg := hP.col 1 le_rfl hm1
    have hgx : Incident ends (g 1) (x 0) := by simpa using hin2 hm1
    have hgm : ∀ μ, Misses ends s c (x 0) μ → c (g 1) ≠ μ := fun μ h =>
      h (g 1) (hP.mem 1 le_rfl hm1) hgx
    have hne : c i ≠ c (g 1) := fun h => hB ⟨hm1, by simpa using h⟩
    rcases h0 with h | h
    · exact three_in_two hcol hg (Or.inl rfl) hne (hnm _ h) (hgm _ h)
    · exact three_in_two hcol hg (Or.inr rfl) hne (hnm _ h) (hgm _ h)
  by_cases hlm : l = m
  · subst hlm
    have hg := hP.col l (by omega) le_rfl
    have hgm : ∀ μ, Misses ends s c (x l) μ → c (g l) ≠ μ := fun μ h =>
      h (g l) (hP.mem l (by omega) le_rfl) (hin1 (by omega))
    have hne : c i ≠ c (g l) := fun h => hA ⟨by omega, h⟩
    rcases hm with h | h
    · exact three_in_two hcol hg (Or.inl rfl) hne (hnm _ h) (hgm _ h)
    · exact three_in_two hcol hg (Or.inr rfl) hne (hnm _ h) (hgm _ h)
  · have h1 := hP.col l (by omega) hl
    have h2 := hP.col (l + 1) (by omega) (by omega)
    have hne12 : c (g l) ≠ c (g (l + 1)) := by
      intro heq
      have hgg : g l ≠ g (l + 1) := by
        intro hgg
        have hJ1 := hP.joins l (by omega) hl
        have hJ2 := hP.joins (l + 1) (by omega) (by omega)
        rw [hgg] at hJ1
        have hinc : Incident ends (g (l + 1)) (x (l - 1)) := hJ1.incident_right
        rcases hJ2.eq_or_eq_of_incident hinc with h | h
        · have := hP.inj (l - 1) (by omega) (l + 1) (by omega) h; omega
        · have := hP.inj (l - 1) (by omega) (l + 1 - 1) (by omega) h; omega
      exact hc _ (hP.mem l (by omega) hl) _ (hP.mem (l + 1) (by omega) (by omega)) hgg
        ⟨x l, hin1 (by omega), hin2 (by omega)⟩ heq
    exact three_in_two hcol h1 h2 (fun h => hA ⟨by omega, h⟩) (fun h => hB ⟨by omega, h⟩) hne12
theorem IsChainPath.kempeClosed (hc : ProperOn ends s c) {γ β : Fin k} {x : ℕ → V}
    {g : ℕ → ι} {m : ℕ} (hP : IsChainPath ends s c γ β x g m) (hm1 : 1 ≤ m)
    (h0 : MissAB ends s c γ β (x 0)) (hm : MissAB ends s c γ β (x m)) :
    KempeClosed ends s c γ β (pathSet x m) := by
  have key : ∀ i ∈ s, (c i = γ ∨ c i = β) → ∀ v, Incident ends i v → v ∈ pathSet x m →
      (ends i).1 ∈ pathSet x m ∧ (ends i).2 ∈ pathSet x m := by
    intro i hi hcol v hv hvP
    obtain ⟨l, hl, rfl⟩ := mem_pathSet.mp hvP
    rcases hP.eq_of_incident hc hm1 h0 hm hi hcol hl hv with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · rcases hP.joins l h1 hl with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact ⟨mem_pathSet.mpr ⟨l, hl, e1.symm⟩, mem_pathSet.mpr ⟨l - 1, by omega, e2.symm⟩⟩
      · exact ⟨mem_pathSet.mpr ⟨l - 1, by omega, e1.symm⟩, mem_pathSet.mpr ⟨l, hl, e2.symm⟩⟩
    · rcases hP.joins (l + 1) (by omega) h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact ⟨mem_pathSet.mpr ⟨l + 1, h1, e1.symm⟩,
          mem_pathSet.mpr ⟨l + 1 - 1, by omega, e2.symm⟩⟩
      · exact ⟨mem_pathSet.mpr ⟨l + 1 - 1, by omega, e1.symm⟩,
          mem_pathSet.mpr ⟨l + 1, h1, e2.symm⟩⟩
  intro i hi hcol
  constructor
  · intro h1
    exact (key i hi hcol _ (Or.inl rfl) h1).2
  · intro h2
    exact (key i hi hcol _ (Or.inr rfl) h2).1
theorem IsChainPath.mem_iff_of_closed {γ β : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c γ β x g m) {C : Set V} (hC : KempeClosed ends s c γ β C) :
    ∀ l ≤ m, (x l ∈ C ↔ x 0 ∈ C) := by
  intro l
  induction l with
  | zero => intro _; exact Iff.rfl
  | succ l ih =>
    intro hl
    have hJ := hP.joins (l + 1) (by omega) hl
    have hcl := hC (g (l + 1)) (hP.mem (l + 1) (by omega) hl) (hP.col (l + 1) (by omega) hl)
    rw [Nat.add_sub_cancel] at hJ
    rw [← ih (by omega)]
    rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [← e1, ← e2]; exact hcl
    · rw [← e1, ← e2]; exact hcl.symm
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ} {e : ι}
theorem exists_common_of_not_elemUpTo {c : ι → Fin k} {y : ℕ → V} {p : ℕ}
    (hel : ElemUpTo ends s c y (p - 1)) (hne : ¬ ElemUpTo ends s c y p) :
    ∃ i < p, ∃ α, Misses ends s c (y i) α ∧ Misses ends s c (y p) α := by
  unfold ElemUpTo at hne
  push_neg at hne
  obtain ⟨a, ha, b, hb, hab, β, hma, hmb⟩ := hne
  by_cases hap : a = p
  · subst hap; exact ⟨b, by omega, β, hmb, hma⟩
  · by_cases hbp : b = p
    · subst hbp; exact ⟨a, by omega, β, hma, hmb⟩
    · exact absurd hmb (hel a (by omega) b (by omega) hab β hma)
def KStmt (ends : ι → V × V) (s : Finset ι) (e : ι) (k : ℕ) (q p : ℕ) : Prop :=
  ∀ (c : ι → Fin k) (y : ℕ → V) (f : ℕ → ι), ProperOn ends s c → IsTT ends s c e y f p →
    PathFrom ends y f q p → ElemUpTo ends s c y (p - 1) → ElemUpTo ends s c y p
variable [Fintype V] [Fintype ι]
theorem kierstead_step (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (hno : NoExt ends s e k) (he : e ∉ s) {q p : ℕ} (IH : ∀ p' < p, KStmt ends s e k q p')
    (y : ℕ → V) (f : ℕ → ι) (d : ℕ) :
    ∀ (c : ι → Fin k) (i : ℕ) (α : Fin k), ProperOn ends s c → IsTT ends s c e y f p →
      PathFrom ends y f q p → ElemUpTo ends s c y (p - 1) → q ≤ i → i + 1 + d = p →
      Misses ends s c (y i) α → Misses ends s c (y p) α → False := by
  induction d with
  | zero =>
    intro c i α hc hT hP hel hqi hid hmi hmp
    by_cases hp1 : p = 1
    · subst hp1
      have hi : i = 0 := by omega
      subst hi
      exact hT.elemUpTo_one hno hc he 0 (by omega) 1 le_rfl (by omega) α hmi hmp
    have hp2 : 2 ≤ p := by have := hT.one_le; omega
    have hip : i = p - 1 := by omega
    subst hip
    have hPp : Joins ends (f p) (y p) (y (p - 1)) := hP p (by omega) le_rfl
    have hfp : f p ∈ s := hT.mem p hp2 le_rfl
    obtain ⟨l, hl, hml⟩ := hT.col p hp2 le_rfl
    have hαβ : c (f p) ≠ α := hmp (f p) hfp hPp.incident_left
    have hl' : l ≠ p - 1 := by
      rintro rfl
      exact hml (f p) hfp hPp.incident_right rfl
    have hnot : ∀ a, a ≤ p - 2 → ¬ Incident ends (f p) (y a) := by
      intro a ha hinc
      rcases hPp.eq_or_eq_of_incident hinc with h | h
      · have := hT.inj a (by omega) p le_rfl h; omega
      · have := hT.inj a (by omega) (p - 1) (by omega) h; omega
    let c' := Function.update c (f p) α
    have hc' : ProperOn ends s c' := hc.recolour hfp (fun x hx => by
      rcases hPp.eq_or_eq_of_incident hx with rfl | rfl
      · exact hmp
      · exact hmi)
    have hT' := hT.prefix_update hp2 hPp α
    have hel' : ElemUpTo ends s c' y (p - 1 - 1) := by
      intro a ha b hb hab δ hma hmb
      rw [misses_update_iff (hnot a (by omega))] at hma
      rw [misses_update_iff (hnot b (by omega))] at hmb
      exact hel a (by omega) b (by omega) hab δ hma hmb
    have hE := IH (p - 1) (by omega) c' y f hc' hT' (hP.initialSegment (by omega)) hel'
    have h1 : Misses ends s c' (y l) (c (f p)) :=
      (misses_update_iff (hnot l (by omega)) _).mpr hml
    have h2 : Misses ends s c' (y (p - 1)) (c (f p)) := by
      intro j hj hjx
      by_cases hjf : j = f p
      · subst hjf
        simp only [c', Function.update_self]
        exact Ne.symm hαβ
      · simp only [c', Function.update_of_ne hjf]
        exact hc.ne_of_incident hj hfp hjf hjx hPp.incident_right
    exact hE l (by omega) (p - 1) le_rfl hl' _ h1 h2
  | succ d IH' =>
    intro c i α hc hT hP hel hqi hid hmi hmp
    obtain ⟨β, hβ⟩ := exists_misses hdeg s c (y (i + 1))
    have hαβ : α ≠ β := by
      rintro rfl
      exact hel i (by omega) (i + 1) (by omega) (by omega) α hmi hβ
    have hcolj : ∀ j, 2 ≤ j → j ≤ p → (c (f j) = α ∨ c (f j) = β) → i + 2 ≤ j := by
      intro j h2 hjp hcj
      obtain ⟨l, hl, hml⟩ := hT.col j h2 hjp
      rcases hcj with h | h
      · rw [h] at hml
        have hli := hel.eq_of_misses (by omega) (by omega) hml hmi
        subst hli
        by_contra hj
        have hj' : j = l + 1 := by omega
        subst hj'
        have hJ := hP (l + 1) (by omega) hjp
        rw [Nat.add_sub_cancel] at hJ
        exact hmi (f (l + 1)) (hT.mem _ h2 hjp) hJ.incident_right h
      · rw [h] at hml
        have := hel.eq_of_misses (by omega) (by omega) hml hβ
        omega
    let C := chain ends s c α β (y (i + 1))
    have hC : KempeClosed ends s c α β C := chain_closed hloop s c α β (y (i + 1))
    have hc1 := hc.kempeSwap hC
    have hβC : y (i + 1) ∈ C := mem_chain_self s c α β (y (i + 1))
    have hc1α : Misses ends s (kempeSwap ends c α β C) (y (i + 1)) α :=
      (misses_kempeSwap_of_mem_iff hC hβC α).mpr (by rw [Equiv.swap_apply_left]; exact hβ)
    have hne : ∀ a b, a ≤ p → b ≤ p → a ≠ b → y a ≠ y b := fun a b ha hb hab h =>
      hab (hT.inj a ha b hb h)
    by_cases hiC : y i ∈ C
    · have hpC : y p ∉ C := fun hpC =>
        not_three_missing_in_chain hc (hne (i + 1) i (by omega) (by omega) (by omega))
          (hne (i + 1) p (by omega) le_rfl (by omega)) (hne i p (by omega) le_rfl (by omega))
          (Or.inr hβ) (Or.inl hmi) (Or.inl hmp) hiC hpC
      have hc1p : Misses ends s (kempeSwap ends c α β C) (y p) α :=
        (misses_kempeSwap_of_notMem_iff hC hpC α).mpr hmp
      have hc1i : Misses ends s (kempeSwap ends c α β C) (y i) β :=
        (misses_kempeSwap_of_mem_iff hC hiC β).mpr (by rw [Equiv.swap_apply_right]; exact hmi)
      have hT1 := hT.kempeSwap hC (fun j h2 hjp hcj => by
        have := hcolj j h2 hjp hcj
        exact ⟨⟨i + 1, by omega, hc1α⟩, ⟨i, by omega, hc1i⟩⟩)
      have hmem : ∀ a ≤ p - 1, MissAB ends s c α β (y a) → y a ∈ C := by
        intro a ha hA
        rcases hA with h | h
        · have := hel.eq_of_misses ha (by omega) h hmi
          subst this; exact hiC
        · have := hel.eq_of_misses ha (by omega) h hβ
          subst this; exact hβC
      have hel1 := hel.kempeSwap hC (fun a ha b hb hA hB =>
        iff_of_true (hmem a ha hA) (hmem b hb hB))
      exact IH' _ (i + 1) α hc1 hT1 hP hel1 (by omega) (by omega) hc1α hc1p
    · have hc1i : Misses ends s (kempeSwap ends c α β C) (y i) α :=
        (misses_kempeSwap_of_notMem_iff hC hiC α).mpr hmi
      have hT1 := (hT.initialSegment (r := i + 1) (by omega) (by omega)).kempeSwap_of_unused hC
        (fun j h2 hj => by
          constructor
          · intro h; have := hcolj j h2 (by omega) (Or.inl h); omega
          · intro h; have := hcolj j h2 (by omega) (Or.inr h); omega)
      have hside : ∀ a ≤ i, MissAB ends s c α β (y a) → a = i := by
        intro a ha hA
        rcases hA with h | h
        · exact hel.eq_of_misses (by omega) (by omega) h hmi
        · have := hel.eq_of_misses (by omega) (by omega) h hβ
          omega
      have hel1 := (hel.mono (r' := i) (by omega)).kempeSwap hC (fun a ha b hb hA hB => by
        rw [hside a ha hA, hside b hb hB])
      have hE := IH (i + 1) (by omega) _ y f hc1 hT1 (hP.initialSegment (by omega))
        (by simpa using hel1)
      exact hE i (by omega) (i + 1) le_rfl (by omega) α hc1i hc1α
theorem kierstead (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (hno : NoExt ends s e k) (he : e ∉ s) (p : ℕ) : KStmt ends s e k 0 p := by
  induction p using Nat.strong_induction_on with
  | _ p IH =>
    intro c y f hc hT hP hel
    by_contra hne
    obtain ⟨i, hi, α, hmi, hmp⟩ := exists_common_of_not_elemUpTo hel hne
    exact kierstead_step hloop hdeg hno he IH y f (p - 1 - i) c i α hc hT hP hel (Nat.zero_le _)
      (by omega) hmi hmp
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype ι] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {y : ℕ → V} {f : ℕ → ι} {p : ℕ}
theorem two_le_card_misses_of_incident (hdeg : ∀ v, degree ends v + 1 ≤ k) (he : e ∉ s)
    {x : V} (hx : Incident ends e x) : 2 ≤ (univ.filter (Misses ends s c x)).card := by
  have h := card_misses_ge_of_incident (ends := ends) (Δ := k - 1)
    (fun v => by have := hdeg v; omega) he c hx
  have hk : 1 ≤ k := by have := hdeg x; omega
  omega
theorem one_le_card_misses (hdeg : ∀ v, degree ends v + 1 ≤ k) (x : V) :
    1 ≤ (univ.filter (Misses ends s c x)).card := by
  have h := card_misses_ge (ends := ends) (Δ := k - 1)
    (fun v => by have := hdeg v; omega) s c x
  have hk : 1 ≤ k := by have := hdeg x; omega
  omega
theorem sum_ge_aux (f : ℕ → ℕ) (h : ∀ j, 1 ≤ f j) (h0 : 2 ≤ f 0) (h1 : 2 ≤ f 1) :
    ∀ n, n + 4 ≤ ∑ j ∈ range (n + 2), f j
  | 0 => by rw [sum_range_succ, sum_range_succ, sum_range_zero]; omega
  | n + 1 => by
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, sum_range_succ]
    have := sum_ge_aux f h h0 h1 n
    have := h (n + 2)
    omega
theorem card_missing_prefix (hdeg : ∀ v, degree ends v + 1 ≤ k) (he : e ∉ s)
    (hT : IsTT ends s c e y f p) {r : ℕ} (hr1 : 1 ≤ r) (hel : ElemUpTo ends s c y r) :
    r + 3 ≤ (univ.filter fun γ => ∃ j ≤ r, Misses ends s c (y j) γ).card := by
  let M : ℕ → Finset (Fin k) := fun j => univ.filter (Misses ends s c (y j))
  have hdisj : ((range (r + 1)) : Set ℕ).PairwiseDisjoint M := by
    intro a ha b hb hab
    rw [Function.onFun, Finset.disjoint_left]
    intro γ hγa hγb
    simp only [M, mem_filter, mem_univ, true_and] at hγa hγb
    simp only [coe_range, Set.mem_Iio] at ha hb
    exact hel a (by omega) b (by omega) hab γ hγa hγb
  have hsub : (range (r + 1)).biUnion M ⊆
      univ.filter fun γ => ∃ j ≤ r, Misses ends s c (y j) γ := by
    intro γ hγ
    simp only [mem_biUnion, mem_range, M, mem_filter, mem_univ, true_and] at hγ
    obtain ⟨j, hj, hm⟩ := hγ
    exact mem_filter.mpr ⟨mem_univ _, j, by omega, hm⟩
  have hcard := card_le_card hsub
  rw [card_biUnion hdisj] at hcard
  have hinc0 : Incident ends e (y 0) := by
    unfold Incident; rcases hT.first_joins with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  have hinc1 : Incident ends e (y 1) := by
    unfold Incident; rcases hT.first_joins with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Or.inr h2
    · exact Or.inl h1
  have h0 : 2 ≤ (M 0).card := two_le_card_misses_of_incident hdeg he hinc0
  have h1 : 2 ≤ (M 1).card := two_le_card_misses_of_incident hdeg he hinc1
  have h2 : r + 3 ≤ ∑ j ∈ range (r + 1), (M j).card := by
    have := sum_ge_aux (fun j => (M j).card) (fun j => one_le_card_misses hdeg (y j)) h0 h1
      (r - 1)
    rw [show r - 1 + 2 = r + 1 by omega] at this
    exact le_trans (by omega) this
  omega
theorem exists_free_colour (hdeg : ∀ v, degree ends v + 1 ≤ k) (he : e ∉ s)
    (hT : IsTT ends s c e y f p) {r R : ℕ} (hr1 : 1 ≤ r) (hel : ElemUpTo ends s c y r)
    (F : Finset (Fin k)) (hcount : R + F.card ≤ r + 3) (hR1 : 1 ≤ R) :
    ∃ γ, ∃ j ≤ r, Misses ends s c (y j) γ ∧ ¬ Used c f R γ ∧ γ ∉ F := by
  have hM := card_missing_prefix hdeg he hT hr1 hel
  let U : Finset (Fin k) := (Icc 2 R).image fun h => c (f h)
  have hU : U.card ≤ R - 1 := by
    refine card_image_le.trans ?_
    rw [Nat.card_Icc]; omega
  have hlt : (U ∪ F).card < (univ.filter fun γ => ∃ j ≤ r, Misses ends s c (y j) γ).card := by
    have := card_union_le U F
    omega
  obtain ⟨γ, hγ, hγn⟩ := exists_mem_notMem_of_card_lt_card hlt
  simp only [mem_filter, mem_univ, true_and] at hγ
  obtain ⟨j, hj, hm⟩ := hγ
  refine ⟨γ, j, hj, hm, ?_, fun h => hγn (mem_union_right _ h)⟩
  rintro ⟨h, h2, hR, hc⟩
  exact hγn (mem_union_left _ (mem_image.mpr ⟨h, mem_Icc.mpr ⟨h2, hR⟩, hc⟩))
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ} {e : ι}
def TQ (ends : ι → V × V) (s : Finset ι) (e : ι) (k : ℕ) (q p : ℕ) : Prop :=
  ∀ (c : ι → Fin k) (y : ℕ → V) (f : ℕ → ι), ProperOn ends s c → IsTT ends s c e y f p →
    PathFrom ends y f q p → ElemUpTo ends s c y p
variable [Fintype V] [Fintype ι] {q p : ℕ} {y : ℕ → V} {f : ℕ → ι}
theorem case2a (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (hno : NoExt ends s e k) (he : e ∉ s) (hIn : ∀ p' < p, TQ ends s e k q p')
    (hP : PathFrom ends y f q p) {c : ι → Fin k} (hc : ProperOn ends s c)
    (hT : IsTT ends s c e y f p) (hel : ElemUpTo ends s c y (p - 1)) {i : ℕ} {α : Fin k}
    (hqi : q ≤ i) (hip : i < p) (hmi : Misses ends s c (y i) α)
    (hmp : Misses ends s c (y p) α) : False :=
  kierstead_step hloop hdeg hno he (fun p' hp' c y f hc hT hP _ => hIn p' hp' c y f hc hT hP)
    y f (p - 1 - i) c i α hc hT hP hel hqi (by omega) hmi hmp
theorem case2b (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (hno : NoExt ends s e k) (he : e ∉ s) (hIn : ∀ p' < p, TQ ends s e k q p')
    (hP : PathFrom ends y f q p) (hqp : q < p) {c : ι → Fin k} (hc : ProperOn ends s c)
    (hT : IsTT ends s c e y f p) (hel : ElemUpTo ends s c y (p - 1)) {i : ℕ} {α : Fin k}
    (hiq : i < q) (hmi : Misses ends s c (y i) α) (hmp : Misses ends s c (y p) α)
    (hun : ¬ Used c f q α) : False := by
  obtain ⟨β, hβ⟩ := exists_misses hdeg s c (y q)
  have hunβ : ¬ Used c f q β := by
    rintro ⟨h, h2, hh, hcol⟩
    have := hT.lt_of_col_misses hel h2 (by omega) (by omega) (by omega : q ≤ p - 1)
      (by rw [hcol]; exact hβ)
    omega
  have hne : ∀ a b, a ≤ p → b ≤ p → a ≠ b → y a ≠ y b := fun a b ha hb hab h =>
    hab (hT.inj a ha b hb h)
  let C := chain ends s c α β (y q)
  have hC : KempeClosed ends s c α β C := chain_closed hloop s c α β (y q)
  have hc1 := hc.kempeSwap hC
  have hqC : y q ∈ C := mem_chain_self s c α β (y q)
  have hc1q : Misses ends s (kempeSwap ends c α β C) (y q) α :=
    (misses_kempeSwap_of_mem_iff hC hqC α).mpr (by rw [Equiv.swap_apply_left]; exact hβ)
  by_cases hiC : y i ∈ C
  · have hpC : y p ∉ C := fun hpC =>
      not_three_missing_in_chain hc (hne q i (by omega) (by omega) (by omega))
        (hne q p (by omega) le_rfl (by omega)) (hne i p (by omega) le_rfl (by omega))
        (Or.inr hβ) (Or.inl hmi) (Or.inl hmp) hiC hpC
    have hc1i : Misses ends s (kempeSwap ends c α β C) (y i) β :=
      (misses_kempeSwap_of_mem_iff hC hiC β).mpr (by rw [Equiv.swap_apply_right]; exact hmi)
    have hc1p : Misses ends s (kempeSwap ends c α β C) (y p) α :=
      (misses_kempeSwap_of_notMem_iff hC hpC α).mpr hmp
    have hT1 := hT.kempeSwap hC (fun j h2 hjp hcj => by
      have hqj : q < j := by
        by_contra hjq
        rcases hcj with h | h
        · exact hun ⟨j, h2, by omega, h⟩
        · exact hunβ ⟨j, h2, by omega, h⟩
      exact ⟨⟨q, hqj, hc1q⟩, ⟨i, by omega, hc1i⟩⟩)
    have hmem : ∀ a ≤ p - 1, MissAB ends s c α β (y a) → y a ∈ C := by
      intro a ha hA
      rcases hA with h | h
      · have := hel.eq_of_misses ha (by omega) h hmi
        subst this; exact hiC
      · have := hel.eq_of_misses ha (by omega) h hβ
        subst this; exact hqC
    have hel1 := hel.kempeSwap hC (fun a ha b hb hA hB =>
      iff_of_true (hmem a ha hA) (hmem b hb hB))
    exact case2a hloop hdeg hno he hIn hP hc1 hT1 hel1 le_rfl hqp hc1q hc1p
  · have hc1i : Misses ends s (kempeSwap ends c α β C) (y i) α :=
      (misses_kempeSwap_of_notMem_iff hC hiC α).mpr hmi
    have hT1 := (hT.initialSegment (r := q) (by omega) (by omega)).kempeSwap_of_unused hC
      (fun j h2 hj => ⟨fun h => hun ⟨j, h2, hj, h⟩, fun h => hunβ ⟨j, h2, hj, h⟩⟩)
    have hE := hIn q hqp _ y f hc1 hT1 PathFrom.self
    exact hE i (by omega) q le_rfl (by omega) α hc1i hc1q
theorem case2c (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (hno : NoExt ends s e k) (he : e ∉ s) (hOut : ∀ q' < q, ∀ p', TQ ends s e k q' p')
    (hIn : ∀ p' < p, TQ ends s e k q p') (hP : PathFrom ends y f q p) (hq3 : 3 ≤ q)
    (hqp : q < p) {c : ι → Fin k} (hc : ProperOn ends s c) (hT : IsTT ends s c e y f p)
    (hel : ElemUpTo ends s c y (p - 1)) {i : ℕ} {α : Fin k} (hiq : i ≤ q - 2)
    (hmi : Misses ends s c (y i) α) (hmp : Misses ends s c (y p) α) : False := by
  by_cases hun : Used c f q α
  swap
  · exact case2b hloop hdeg hno he hIn hP hqp hc hT hel (by omega) hmi hmp hun
  obtain ⟨γ, j, hj, hmj, hγun, hγα⟩ := exists_free_colour hdeg he hT (r := q - 2) (R := q)
    (by omega) (hel.mono (by omega)) {α} (by rw [card_singleton]; omega) (by omega)
  rw [mem_singleton] at hγα
  by_cases hγp : Misses ends s c (y p) γ
  · exact case2b hloop hdeg hno he hIn hP hqp hc hT hel (by omega) hmj hγp hγun
  let C := chain ends s c α γ (y p)
  have hC : KempeClosed ends s c α γ C := chain_closed hloop s c α γ (y p)
  have hpC : y p ∈ C := mem_chain_self s c α γ (y p)
  by_cases hint : ∃ n ≤ q - 1, y n ∈ C
  · obtain ⟨n, hn, hnC⟩ := hint
    obtain ⟨W⟩ := hnC
    obtain ⟨x, g, m, hm1, hCP, hx0, hxm, hout⟩ :=
      exists_chainPath {v | ∃ n ≤ q - 1, y n = v} W ⟨n, hn, rfl⟩ (by
        rintro ⟨n', hn', h⟩
        have := hT.inj n' (by omega) p le_rfl h
        omega)
    obtain ⟨i₀, hi₀, hx0'⟩ := hx0
    have hmp' : Misses ends s c (x m) α := by rw [hxm]; exact hmp
    by_cases hi₀r : i₀ ≤ q - 2
    · obtain ⟨hTT, hPF, -⟩ := hT.graft (r := q - 2) (by omega) (by omega) hiq hj hmi hmj hCP
        hi₀r hx0'.symm (fun l h1 h2 n hn h => hout l h1 h2 ⟨n, by omega, h.symm⟩)
      have hE := hOut (q - 1) (by omega) (q - 2 + m) c _ _ hc hTT
        (by rw [show q - 1 = q - 2 + 1 by omega]; exact hPF)
      exact hE i (by omega) (q - 2 + m) le_rfl (by omega) α
        (by rw [graftV_of_le hiq]; exact hmi)
        (by rw [graftV_of_gt (by omega), Nat.add_sub_cancel_left]; exact hmp')
    · have hi₀' : i₀ = q - 1 := by omega
      obtain ⟨hTT, -, hPF⟩ := hT.graft (r := q - 1) (by omega) (by omega)
        (show i ≤ q - 1 by omega) (show j ≤ q - 1 by omega) hmi hmj hCP (le_of_eq hi₀')
        hx0'.symm (fun l h1 h2 n hn h => hout l h1 h2 ⟨n, hn, h.symm⟩)
      have hE := hOut (q - 1) (by omega) (q - 1 + m) c _ _ hc hTT (hPF hi₀')
      exact hE i (by omega) (q - 1 + m) le_rfl (by omega) α
        (by rw [graftV_of_le (by omega)]; exact hmi)
        (by rw [graftV_of_gt (by omega), Nat.add_sub_cancel_left]; exact hmp')
  · push_neg at hint
    have hc1 := hc.kempeSwap hC
    have hfix : ∀ h, 2 ≤ h → h ≤ q → kempeSwap ends c α γ C (f h) = c (f h) := by
      intro h h2 hh
      by_cases hcol : c (f h) = α ∨ c (f h) = γ
      · obtain ⟨r, hr, hJ⟩ := hT.joins h h2 (by omega)
        rw [kempeSwap_mem_or hcol, if_neg]
        intro h1C
        exact hint r (by omega)
          ((hC.mem_of_incident (hT.mem h h2 (by omega)) hcol hJ.incident_right).mpr h1C)
      · exact kempeSwap_of_not hcol
    have hT1 := hT.recolour (c' := kempeSwap ends c α γ C) (fun h h2 hh => by
      by_cases hhq : h ≤ q
      · obtain ⟨l, hl, hm⟩ := hT.col h h2 hh
        refine ⟨l, hl, ?_⟩
        rw [hfix h h2 hhq, misses_kempeSwap_of_notMem_iff hC (hint l (by omega))]
        exact hm
      · by_cases hcol : c (f h) = α ∨ c (f h) = γ
        · have h' : kempeSwap ends c α γ C (f h) = α ∨ kempeSwap ends c α γ C (f h) = γ := by
            rcases kempeSwap_mem_pair (ends := ends) (c := c) (α := α) (β := γ) (C := C)
              (i := f h) with h' | h' <;> rw [h']
            · exact hcol
            · exact swap_mem_or hcol
          rcases h' with h' | h' <;> rw [h']
          · exact ⟨i, by omega, (misses_kempeSwap_of_notMem_iff hC (hint i (by omega)) α).mpr hmi⟩
          · exact ⟨j, by omega, (misses_kempeSwap_of_notMem_iff hC (hint j (by omega)) γ).mpr hmj⟩
        · push_neg at hcol
          obtain ⟨l, hl, hm⟩ := hT.col h h2 hh
          refine ⟨l, hl, ?_⟩
          rw [kempeSwap_eq_of_ne hcol.1 hcol.2, misses_kempeSwap_of_ne_iff hC _ hcol.1 hcol.2]
          exact hm)
    have hnot : ∀ a ≤ p - 1, MissAB ends s c α γ (y a) → y a ∉ C := by
      intro a ha hA
      rcases hA with h | h
      · have := hel.eq_of_misses ha (by omega) h hmi
        subst this; exact hint a (by omega)
      · have := hel.eq_of_misses ha (by omega) h hmj
        subst this; exact hint a (by omega)
    have hel1 := hel.kempeSwap hC (fun a ha b hb hA hB =>
      iff_of_false (hnot a ha hA) (hnot b hb hB))
    have hγp1 : Misses ends s (kempeSwap ends c α γ C) (y p) γ :=
      (misses_kempeSwap_of_mem_iff hC hpC γ).mpr (by rw [Equiv.swap_apply_right]; exact hmp)
    have hγj1 : Misses ends s (kempeSwap ends c α γ C) (y j) γ :=
      (misses_kempeSwap_of_notMem_iff hC (hint j (by omega)) γ).mpr hmj
    have hγun1 : ¬ Used (kempeSwap ends c α γ C) f q γ := by
      rintro ⟨h, h2, hh, hcol⟩
      exact hγun ⟨h, h2, hh, by rw [← hfix h h2 hh]; exact hcol⟩
    exact case2b hloop hdeg hno he hIn hP hqp hc1 hT1 hel1 (by omega) hγj1 hγp1 hγun1
theorem case2d (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (hno : NoExt ends s e k) (he : e ∉ s) (hOut : ∀ q' < q, ∀ p', TQ ends s e k q' p')
    (hIn : ∀ p' < p, TQ ends s e k q p') (hP : PathFrom ends y f q p) (hq3 : 3 ≤ q)
    (hqp : q < p) {c : ι → Fin k} (hc : ProperOn ends s c) (hT : IsTT ends s c e y f p)
    (hel : ElemUpTo ends s c y (p - 1)) {α : Fin k} (hm1 : Misses ends s c (y (q - 1)) α)
    (hmp : Misses ends s c (y p) α) : False := by
  obtain ⟨γ, j, hj, hmj, hγun, -⟩ := exists_free_colour hdeg he hT (r := q - 2) (R := q)
    (by omega) (hel.mono (by omega)) ∅ (by rw [card_empty]; omega) (by omega)
  have hne : ∀ a b, a ≤ p → b ≤ p → a ≠ b → y a ≠ y b := fun a b ha hb hab h =>
    hab (hT.inj a ha b hb h)
  have hαidx : ∀ h, 2 ≤ h → h ≤ p → c (f h) = α → q ≤ h := by
    intro h h2 hh hcol
    have := hT.lt_of_col_misses hel h2 hh (by omega) (by omega : q - 1 ≤ p - 1)
      (by rw [hcol]; exact hm1)
    omega
  let C := chain ends s c α γ (y (q - 1))
  have hC : KempeClosed ends s c α γ C := chain_closed hloop s c α γ (y (q - 1))
  have hc1 := hc.kempeSwap hC
  have h1C : y (q - 1) ∈ C := mem_chain_self s c α γ (y (q - 1))
  by_cases hjC : y j ∈ C
  · have hpC : y p ∉ C := fun hpC =>
      not_three_missing_in_chain hc (hne (q - 1) j (by omega) (by omega) (by omega))
        (hne (q - 1) p (by omega) le_rfl (by omega)) (hne j p (by omega) le_rfl (by omega))
        (Or.inl hm1) (Or.inr hmj) (Or.inl hmp) hjC hpC
    have hc1j : Misses ends s (kempeSwap ends c α γ C) (y j) α :=
      (misses_kempeSwap_of_mem_iff hC hjC α).mpr (by rw [Equiv.swap_apply_left]; exact hmj)
    have hc1q : Misses ends s (kempeSwap ends c α γ C) (y (q - 1)) γ :=
      (misses_kempeSwap_of_mem_iff hC h1C γ).mpr (by rw [Equiv.swap_apply_right]; exact hm1)
    have hc1p : Misses ends s (kempeSwap ends c α γ C) (y p) α :=
      (misses_kempeSwap_of_notMem_iff hC hpC α).mpr hmp
    have hT1 := hT.kempeSwap hC (fun h h2 hh hcol => by
      have hqh : q ≤ h := by
        rcases hcol with hcol | hcol
        · exact hαidx h h2 hh hcol
        · by_contra hlt; exact hγun ⟨h, h2, by omega, hcol⟩
      exact ⟨⟨j, by omega, hc1j⟩, ⟨q - 1, by omega, hc1q⟩⟩)
    have hmem : ∀ a ≤ p - 1, MissAB ends s c α γ (y a) → y a ∈ C := by
      intro a ha hA
      rcases hA with h | h
      · have := hel.eq_of_misses ha (by omega) h hm1
        subst this; exact h1C
      · have := hel.eq_of_misses ha (by omega) h hmj
        subst this; exact hjC
    have hel1 := hel.kempeSwap hC (fun a ha b hb hA hB =>
      iff_of_true (hmem a ha hA) (hmem b hb hB))
    exact case2c hloop hdeg hno he hOut hIn hP hq3 hqp hc1 hT1 hel1 hj hc1j hc1p
  · have hc1j : Misses ends s (kempeSwap ends c α γ C) (y j) γ :=
      (misses_kempeSwap_of_notMem_iff hC hjC γ).mpr hmj
    have hc1q : Misses ends s (kempeSwap ends c α γ C) (y (q - 1)) γ :=
      (misses_kempeSwap_of_mem_iff hC h1C γ).mpr (by rw [Equiv.swap_apply_right]; exact hm1)
    have hT1 := (hT.initialSegment (r := q - 1) (by omega) (by omega)).kempeSwap_of_unused hC
      (fun h h2 hh => ⟨fun hcol => by have := hαidx h h2 (by omega) hcol; omega,
        fun hcol => hγun ⟨h, h2, by omega, hcol⟩⟩)
    have hE := hIn (q - 1) (by omega) _ y f hc1 hT1 (hP.initialSegment (by omega))
    exact hE j (by omega) (q - 1) le_rfl (by omega) γ hc1j hc1q
theorem case2 (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (hno : NoExt ends s e k) (he : e ∉ s) (hOut : ∀ q' < q, ∀ p', TQ ends s e k q' p')
    (hIn : ∀ p' < p, TQ ends s e k q p') (hP : PathFrom ends y f q p) (hq3 : 3 ≤ q)
    (hqp : q < p) {c : ι → Fin k} (hc : ProperOn ends s c) (hT : IsTT ends s c e y f p)
    (hel : ElemUpTo ends s c y (p - 1)) {i : ℕ} {α : Fin k} (hip : i < p)
    (hmi : Misses ends s c (y i) α) (hmp : Misses ends s c (y p) α) : False := by
  by_cases hqi : q ≤ i
  · exact case2a hloop hdeg hno he hIn hP hc hT hel hqi hip hmi hmp
  by_cases hiq : i ≤ q - 2
  · exact case2c hloop hdeg hno he hOut hIn hP hq3 hqp hc hT hel hiq hmi hmp
  have : i = q - 1 := by omega
  subst this
  exact case2d hloop hdeg hno he hOut hIn hP hq3 hqp hc hT hel hmi hmp
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ} {e : ι}
  [Fintype V] [Fintype ι] {p h : ℕ} {y : ℕ → V} {f : ℕ → ι}
theorem case1a (hOut : ∀ q' < p, ∀ p', TQ ends s e k q' p') (hp3 : 3 ≤ p) {c : ι → Fin k}
    (hc : ProperOn ends s c) (hT : IsTT ends s c e y f p) (hel : ElemUpTo ends s c y (p - 1))
    (hJp : Joins ends (f p) (y p) (y h)) (hh : h ≤ p - 2)
    (hβ : ¬ Misses ends s c (y (p - 1)) (c (f p))) {i : ℕ} {α : Fin k} (hi : i ≤ p - 2)
    (hmi : Misses ends s c (y i) α) (hmp : Misses ends s c (y p) α) : False := by
  obtain ⟨l, hl, hml⟩ := hT.col p (by omega) le_rfl
  have hl' : l ≤ p - 2 := by
    by_contra hlt
    have : l = p - 1 := by omega
    subst this; exact hβ hml
  let x : ℕ → V := fun n => if n = 0 then y h else y p
  have hCP : IsChainPath ends s c (c (f p)) (c (f p)) x (fun _ => f p) 1 :=
    { inj := by
        intro a ha b hb hab
        have ha' : a = 0 ∨ a = 1 := by omega
        have hb' : b = 0 ∨ b = 1 := by omega
        rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
        · rfl
        · have := hT.inj h (by omega) p le_rfl hab; omega
        · have := hT.inj p le_rfl h (by omega) hab; omega
        · rfl
      mem := fun _ _ _ => hT.mem p (by omega) le_rfl
      col := fun _ _ _ => Or.inl rfl
      joins := by
        intro l h1 h2
        have : l = 1 := by omega
        subst this; simpa [x] using hJp }
  obtain ⟨hTT, hPF, -⟩ := hT.graft (r := p - 2) (by omega) (by omega) hl' hl' hml hml hCP hh
    (by simp [x]) (by
      intro l h1 h2 n hn hxn
      have : l = 1 := by omega
      subst this
      have := hT.inj p le_rfl n (by omega) (by simpa [x] using hxn)
      omega)
  have hE := hOut (p - 1) (by omega) (p - 2 + 1) c _ _ hc hTT
    (by rw [show p - 1 = p - 2 + 1 by omega]; exact hPF)
  exact hE i (by omega) (p - 2 + 1) le_rfl (by omega) α (by rw [graftV_of_le hi]; exact hmi)
    (by rw [graftV_of_gt (by omega), Nat.add_sub_cancel_left]; simpa [x] using hmp)
theorem case1b (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (he : e ∉ s) (hOut : ∀ q' < p, ∀ p', TQ ends s e k q' p') (hp3 : 3 ≤ p) {c : ι → Fin k}
    (hc : ProperOn ends s c) (hT : IsTT ends s c e y f p) (hel : ElemUpTo ends s c y (p - 1))
    (hJp : Joins ends (f p) (y p) (y h)) (hh : h ≤ p - 2)
    (hβ : ¬ Misses ends s c (y (p - 1)) (c (f p))) {α : Fin k}
    (hm1 : Misses ends s c (y (p - 1)) α) (hmp : Misses ends s c (y p) α) : False := by
  obtain ⟨γ, j, hj, hmj, hγun, -⟩ := exists_free_colour hdeg he hT (r := p - 2) (R := p)
    (by omega) (hel.mono (by omega)) ∅ (by rw [card_empty]; omega) (by omega)
  have hne : ∀ a b, a ≤ p → b ≤ p → a ≠ b → y a ≠ y b := fun a b ha hb hab h' =>
    hab (hT.inj a ha b hb h')
  have hfα : c (f p) ≠ α := hmp (f p) (hT.mem p (by omega) le_rfl) hJp.incident_left
  have hfγ : c (f p) ≠ γ := fun h' => hγun ⟨p, by omega, le_rfl, h'⟩
  have hnoα : ∀ j', 2 ≤ j' → j' ≤ p → c (f j') ≠ α := by
    intro j' h2 hj' hcol
    have := hT.lt_of_col_misses hel h2 hj' (by omega) le_rfl (by rw [hcol]; exact hm1)
    have hj'p : j' = p := by omega
    subst hj'p; exact hfα hcol
  have hun : ∀ j', 2 ≤ j' → j' ≤ p → c (f j') ≠ α ∧ c (f j') ≠ γ := fun j' h2 hj' =>
    ⟨hnoα j' h2 hj', fun h' => hγun ⟨j', h2, hj', h'⟩⟩
  let C := chain ends s c α γ (y (p - 1))
  have hC : KempeClosed ends s c α γ C := chain_closed hloop s c α γ (y (p - 1))
  have hc1 := hc.kempeSwap hC
  have h1C : y (p - 1) ∈ C := mem_chain_self s c α γ (y (p - 1))
  by_cases hjC : y j ∈ C
  · have hpC : y p ∉ C := fun hpC =>
      not_three_missing_in_chain hc (hne (p - 1) j (by omega) (by omega) (by omega))
        (hne (p - 1) p (by omega) le_rfl (by omega)) (hne j p (by omega) le_rfl (by omega))
        (Or.inl hm1) (Or.inr hmj) (Or.inl hmp) hjC hpC
    have hT1 := hT.kempeSwap_of_unused hC hun
    have hmem : ∀ a ≤ p - 1, MissAB ends s c α γ (y a) → y a ∈ C := by
      intro a ha hA
      rcases hA with h' | h'
      · have := hel.eq_of_misses ha (by omega) h' hm1
        subst this; exact h1C
      · have := hel.eq_of_misses ha (by omega) h' hmj
        subst this; exact hjC
    have hel1 := hel.kempeSwap hC (fun a ha b hb hA hB =>
      iff_of_true (hmem a ha hA) (hmem b hb hB))
    have hc1j : Misses ends s (kempeSwap ends c α γ C) (y j) α :=
      (misses_kempeSwap_of_mem_iff hC hjC α).mpr (by rw [Equiv.swap_apply_left]; exact hmj)
    have hc1p : Misses ends s (kempeSwap ends c α γ C) (y p) α :=
      (misses_kempeSwap_of_notMem_iff hC hpC α).mpr hmp
    have hβ1 : ¬ Misses ends s (kempeSwap ends c α γ C) (y (p - 1))
        (kempeSwap ends c α γ C (f p)) := by
      rw [kempeSwap_eq_of_ne hfα hfγ, misses_kempeSwap_of_ne_iff hC _ hfα hfγ]; exact hβ
    exact case1a hOut hp3 hc1 hT1 hel1 hJp hh hβ1 hj hc1j hc1p
  · have hT1 := (hT.initialSegment (r := p - 1) (by omega) (by omega)).kempeSwap_of_unused hC
      (fun j' h2 hj' => hun j' h2 (by omega))
    have hE := hOut (p - 1) (by omega) (p - 1) _ y f hc1 hT1 PathFrom.self
    exact hE j (by omega) (p - 1) le_rfl (by omega) γ
      ((misses_kempeSwap_of_notMem_iff hC hjC γ).mpr hmj)
      ((misses_kempeSwap_of_mem_iff hC h1C γ).mpr (by rw [Equiv.swap_apply_right]; exact hm1))
theorem case1ab (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (he : e ∉ s) (hOut : ∀ q' < p, ∀ p', TQ ends s e k q' p') (hp3 : 3 ≤ p) {c : ι → Fin k}
    (hc : ProperOn ends s c) (hT : IsTT ends s c e y f p) (hel : ElemUpTo ends s c y (p - 1))
    (hJp : Joins ends (f p) (y p) (y h)) (hh : h ≤ p - 2)
    (hβ : ¬ Misses ends s c (y (p - 1)) (c (f p))) {i : ℕ} {α : Fin k} (hip : i < p)
    (hmi : Misses ends s c (y i) α) (hmp : Misses ends s c (y p) α) : False := by
  by_cases hi : i ≤ p - 2
  · exact case1a hOut hp3 hc hT hel hJp hh hβ hi hmi hmp
  · have : i = p - 1 := by omega
    subst this
    exact case1b hloop hdeg he hOut hp3 hc hT hel hJp hh hβ hmi hmp
theorem case1c (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (he : e ∉ s) (hOut : ∀ q' < p, ∀ p', TQ ends s e k q' p') (hp3 : 3 ≤ p) {c : ι → Fin k}
    (hc : ProperOn ends s c) (hT : IsTT ends s c e y f p) (hel : ElemUpTo ends s c y (p - 1))
    (hJp : Joins ends (f p) (y p) (y h)) (hh : h ≤ p - 2)
    (hβ : Misses ends s c (y (p - 1)) (c (f p))) {i : ℕ} {α : Fin k} (hi : i ≤ p - 2)
    (hmi : Misses ends s c (y i) α) (hmp : Misses ends s c (y p) α) (hun : ¬ Used c f p α) :
    False := by
  have hfp : f p ∈ s := hT.mem p (by omega) le_rfl
  have hfα : c (f p) ≠ α := hmp (f p) hfp hJp.incident_left
  have hne : ∀ a b, a ≤ p → b ≤ p → a ≠ b → y a ≠ y b := fun a b ha hb hab h' =>
    hab (hT.inj a ha b hb h')
  have hβidx : ∀ j', 2 ≤ j' → j' ≤ p → c (f j') = c (f p) → p ≤ j' := by
    intro j' h2 hj' hcol
    have := hT.lt_of_col_misses hel h2 hj' (by omega) le_rfl (by rw [hcol]; exact hβ)
    omega
  let C := chain ends s c α (c (f p)) (y (p - 1))
  have hC : KempeClosed ends s c α (c (f p)) C := chain_closed hloop s c α _ (y (p - 1))
  have hc1 := hc.kempeSwap hC
  have h1C : y (p - 1) ∈ C := mem_chain_self s c α _ (y (p - 1))
  have hc1q : Misses ends s (kempeSwap ends c α (c (f p)) C) (y (p - 1)) α :=
    (misses_kempeSwap_of_mem_iff hC h1C α).mpr (by rw [Equiv.swap_apply_left]; exact hβ)
  by_cases hiC : y i ∈ C
  · have hpC : y p ∉ C := fun hpC =>
      not_three_missing_in_chain hc (hne (p - 1) i (by omega) (by omega) (by omega))
        (hne (p - 1) p (by omega) le_rfl (by omega)) (hne i p (by omega) le_rfl (by omega))
        (Or.inr hβ) (Or.inl hmi) (Or.inl hmp) hiC hpC
    have hc1i : Misses ends s (kempeSwap ends c α (c (f p)) C) (y i) (c (f p)) :=
      (misses_kempeSwap_of_mem_iff hC hiC _).mpr (by rw [Equiv.swap_apply_right]; exact hmi)
    have hc1p : Misses ends s (kempeSwap ends c α (c (f p)) C) (y p) α :=
      (misses_kempeSwap_of_notMem_iff hC hpC α).mpr hmp
    have hT1 := hT.kempeSwap hC (fun j' h2 hj' hcol => by
      have hpj : p ≤ j' := by
        rcases hcol with hcol | hcol
        · exact absurd ⟨j', h2, hj', hcol⟩ hun
        · exact hβidx j' h2 hj' hcol
      exact ⟨⟨p - 1, by omega, hc1q⟩, ⟨i, by omega, hc1i⟩⟩)
    have hmem : ∀ a ≤ p - 1, MissAB ends s c α (c (f p)) (y a) → y a ∈ C := by
      intro a ha hA
      rcases hA with h' | h'
      · have := hel.eq_of_misses ha (by omega) h' hmi
        subst this; exact hiC
      · have := hel.eq_of_misses ha (by omega) h' hβ
        subst this; exact h1C
    have hel1 := hel.kempeSwap hC (fun a ha b hb hA hB =>
      iff_of_true (hmem a ha hA) (hmem b hb hB))
    have hfix : kempeSwap ends c α (c (f p)) C (f p) = c (f p) := by
      have hcol : c (f p) = α ∨ c (f p) = c (f p) := Or.inr rfl
      rw [kempeSwap_mem_or hcol, if_neg]
      intro h1
      exact hpC ((hC.mem_of_incident hfp hcol hJp.incident_left).mpr h1)
    have hβ1 : ¬ Misses ends s (kempeSwap ends c α (c (f p)) C) (y (p - 1))
        (kempeSwap ends c α (c (f p)) C (f p)) := by
      rw [hfix, misses_kempeSwap_of_mem_iff hC h1C, Equiv.swap_apply_right]
      intro h'
      have := hel.eq_of_misses (by omega) (by omega) h' hmi
      omega
    exact case1ab hloop hdeg he hOut hp3 hc1 hT1 hel1 hJp hh hβ1 (by omega) hc1q hc1p
  · have hT1 := (hT.initialSegment (r := p - 1) (by omega) (by omega)).kempeSwap_of_unused hC
      (fun j' h2 hj' => ⟨fun h' => hun ⟨j', h2, by omega, h'⟩,
        fun h' => by have := hβidx j' h2 (by omega) h'; omega⟩)
    have hE := hOut (p - 1) (by omega) (p - 1) _ y f hc1 hT1 PathFrom.self
    exact hE i (by omega) (p - 1) le_rfl (by omega) α
      ((misses_kempeSwap_of_notMem_iff hC hiC α).mpr hmi) hc1q
theorem case1d (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (he : e ∉ s) (hOut : ∀ q' < p, ∀ p', TQ ends s e k q' p') (hp3 : 3 ≤ p) {c : ι → Fin k}
    (hc : ProperOn ends s c) (hT : IsTT ends s c e y f p) (hel : ElemUpTo ends s c y (p - 1))
    (hJp : Joins ends (f p) (y p) (y h)) (hh : h ≤ p - 2)
    (hβ : Misses ends s c (y (p - 1)) (c (f p))) {i : ℕ} {α : Fin k} (hi : i ≤ p - 2)
    (hmi : Misses ends s c (y i) α) (hmp : Misses ends s c (y p) α) : False := by
  by_cases hun : Used c f p α
  swap
  · exact case1c hloop hdeg he hOut hp3 hc hT hel hJp hh hβ hi hmi hmp hun
  obtain ⟨γ, j, hj, hmj, hγun, hγα⟩ := exists_free_colour hdeg he hT (r := p - 2) (R := p)
    (by omega) (hel.mono (by omega)) {α} (by rw [card_singleton]; omega) (by omega)
  rw [mem_singleton] at hγα
  by_cases hγp : Misses ends s c (y p) γ
  · exact case1c hloop hdeg he hOut hp3 hc hT hel hJp hh hβ hj hmj hγp hγun
  let C := chain ends s c α γ (y p)
  have hC : KempeClosed ends s c α γ C := chain_closed hloop s c α γ (y p)
  have hpC : y p ∈ C := mem_chain_self s c α γ (y p)
  by_cases hint : ∃ n ≤ p - 1, y n ∈ C
  · obtain ⟨n, hn, hnC⟩ := hint
    obtain ⟨W⟩ := hnC
    obtain ⟨x, g, m, hm1, hCP, hx0, hxm, hout⟩ :=
      exists_chainPath {v | ∃ n ≤ p - 1, y n = v} W ⟨n, hn, rfl⟩ (by
        rintro ⟨n', hn', h'⟩
        have := hT.inj n' (by omega) p le_rfl h'
        omega)
    obtain ⟨i₀, hi₀, hx0'⟩ := hx0
    have hmp' : Misses ends s c (x m) α := by rw [hxm]; exact hmp
    by_cases hi₀r : i₀ ≤ p - 2
    · obtain ⟨hTT, hPF, -⟩ := hT.graft (r := p - 2) (by omega) (by omega) hi hj hmi hmj hCP
        hi₀r hx0'.symm (fun l h1 h2 n hn h' => hout l h1 h2 ⟨n, by omega, h'.symm⟩)
      have hE := hOut (p - 1) (by omega) (p - 2 + m) c _ _ hc hTT
        (by rw [show p - 1 = p - 2 + 1 by omega]; exact hPF)
      exact hE i (by omega) (p - 2 + m) le_rfl (by omega) α
        (by rw [graftV_of_le hi]; exact hmi)
        (by rw [graftV_of_gt (by omega), Nat.add_sub_cancel_left]; exact hmp')
    · have hi₀' : i₀ = p - 1 := by omega
      obtain ⟨hTT, -, hPF⟩ := hT.graft (r := p - 1) (by omega) (by omega)
        (show i ≤ p - 1 by omega) (show j ≤ p - 1 by omega) hmi hmj hCP (le_of_eq hi₀')
        hx0'.symm (fun l h1 h2 n hn h' => hout l h1 h2 ⟨n, hn, h'.symm⟩)
      have hE := hOut (p - 1) (by omega) (p - 1 + m) c _ _ hc hTT (hPF hi₀')
      exact hE i (by omega) (p - 1 + m) le_rfl (by omega) α
        (by rw [graftV_of_le (by omega)]; exact hmi)
        (by rw [graftV_of_gt (by omega), Nat.add_sub_cancel_left]; exact hmp')
  · push_neg at hint
    have hc1 := hc.kempeSwap hC
    have hfix : ∀ h', 2 ≤ h' → h' ≤ p → kempeSwap ends c α γ C (f h') = c (f h') := by
      intro h' h2 hh'
      by_cases hcol : c (f h') = α ∨ c (f h') = γ
      · obtain ⟨r, hr, hJ⟩ := hT.joins h' h2 hh'
        rw [kempeSwap_mem_or hcol, if_neg]
        intro h1C
        exact hint r (by omega)
          ((hC.mem_of_incident (hT.mem h' h2 hh') hcol hJ.incident_right).mpr h1C)
      · exact kempeSwap_of_not hcol
    have hT1 := hT.recolour (c' := kempeSwap ends c α γ C) (fun h' h2 hh' => by
      obtain ⟨l, hl, hm⟩ := hT.col h' h2 hh'
      refine ⟨l, hl, ?_⟩
      rw [hfix h' h2 hh', misses_kempeSwap_of_notMem_iff hC (hint l (by omega))]
      exact hm)
    have hel1 := hel.kempeSwap hC (fun a ha b hb _ _ =>
      iff_of_false (hint a ha) (hint b hb))
    have hγp1 : Misses ends s (kempeSwap ends c α γ C) (y p) γ :=
      (misses_kempeSwap_of_mem_iff hC hpC γ).mpr (by rw [Equiv.swap_apply_right]; exact hmp)
    have hγj1 : Misses ends s (kempeSwap ends c α γ C) (y j) γ :=
      (misses_kempeSwap_of_notMem_iff hC (hint j (by omega)) γ).mpr hmj
    have hγun1 : ¬ Used (kempeSwap ends c α γ C) f p γ := by
      rintro ⟨h', h2, hh', hcol⟩
      exact hγun ⟨h', h2, hh', by rw [← hfix h' h2 hh']; exact hcol⟩
    have hβ1 : Misses ends s (kempeSwap ends c α γ C) (y (p - 1))
        (kempeSwap ends c α γ C (f p)) := by
      rw [hfix p (by omega) le_rfl, misses_kempeSwap_of_notMem_iff hC (hint (p - 1) le_rfl)]
      exact hβ
    exact case1c hloop hdeg he hOut hp3 hc1 hT1 hel1 hJp hh hβ1 hj hγj1 hγp1 hγun1
theorem case1e (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (he : e ∉ s) (hOut : ∀ q' < p, ∀ p', TQ ends s e k q' p') (hp3 : 3 ≤ p) {c : ι → Fin k}
    (hc : ProperOn ends s c) (hT : IsTT ends s c e y f p) (hel : ElemUpTo ends s c y (p - 1))
    (hJp : Joins ends (f p) (y p) (y h)) (hh : h ≤ p - 2)
    (hβ : Misses ends s c (y (p - 1)) (c (f p))) {α : Fin k}
    (hm1 : Misses ends s c (y (p - 1)) α) (hmp : Misses ends s c (y p) α) : False := by
  obtain ⟨γ, j, hj, hmj, hγun, -⟩ := exists_free_colour hdeg he hT (r := p - 2) (R := p)
    (by omega) (hel.mono (by omega)) ∅ (by rw [card_empty]; omega) (by omega)
  have hne : ∀ a b, a ≤ p → b ≤ p → a ≠ b → y a ≠ y b := fun a b ha hb hab h' =>
    hab (hT.inj a ha b hb h')
  have hfα : c (f p) ≠ α := hmp (f p) (hT.mem p (by omega) le_rfl) hJp.incident_left
  have hfγ : c (f p) ≠ γ := fun h' => hγun ⟨p, by omega, le_rfl, h'⟩
  have hun : ∀ j', 2 ≤ j' → j' ≤ p → c (f j') ≠ α ∧ c (f j') ≠ γ := by
    intro j' h2 hj'
    refine ⟨fun hcol => ?_, fun h' => hγun ⟨j', h2, hj', h'⟩⟩
    have := hT.lt_of_col_misses hel h2 hj' (by omega) le_rfl (by rw [hcol]; exact hm1)
    have hj'p : j' = p := by omega
    subst hj'p; exact hfα hcol
  let C := chain ends s c α γ (y (p - 1))
  have hC : KempeClosed ends s c α γ C := chain_closed hloop s c α γ (y (p - 1))
  have hc1 := hc.kempeSwap hC
  have h1C : y (p - 1) ∈ C := mem_chain_self s c α γ (y (p - 1))
  by_cases hjC : y j ∈ C
  · have hpC : y p ∉ C := fun hpC =>
      not_three_missing_in_chain hc (hne (p - 1) j (by omega) (by omega) (by omega))
        (hne (p - 1) p (by omega) le_rfl (by omega)) (hne j p (by omega) le_rfl (by omega))
        (Or.inl hm1) (Or.inr hmj) (Or.inl hmp) hjC hpC
    have hT1 := hT.kempeSwap_of_unused hC hun
    have hmem : ∀ a ≤ p - 1, MissAB ends s c α γ (y a) → y a ∈ C := by
      intro a ha hA
      rcases hA with h' | h'
      · have := hel.eq_of_misses ha (by omega) h' hm1
        subst this; exact h1C
      · have := hel.eq_of_misses ha (by omega) h' hmj
        subst this; exact hjC
    have hel1 := hel.kempeSwap hC (fun a ha b hb hA hB =>
      iff_of_true (hmem a ha hA) (hmem b hb hB))
    have hc1j : Misses ends s (kempeSwap ends c α γ C) (y j) α :=
      (misses_kempeSwap_of_mem_iff hC hjC α).mpr (by rw [Equiv.swap_apply_left]; exact hmj)
    have hc1p : Misses ends s (kempeSwap ends c α γ C) (y p) α :=
      (misses_kempeSwap_of_notMem_iff hC hpC α).mpr hmp
    have hβ1 : Misses ends s (kempeSwap ends c α γ C) (y (p - 1))
        (kempeSwap ends c α γ C (f p)) := by
      rw [kempeSwap_eq_of_ne hfα hfγ, misses_kempeSwap_of_ne_iff hC _ hfα hfγ]; exact hβ
    exact case1d hloop hdeg he hOut hp3 hc1 hT1 hel1 hJp hh hβ1 hj hc1j hc1p
  · have hT1 := (hT.initialSegment (r := p - 1) (by omega) (by omega)).kempeSwap_of_unused hC
      (fun j' h2 hj' => hun j' h2 (by omega))
    have hE := hOut (p - 1) (by omega) (p - 1) _ y f hc1 hT1 PathFrom.self
    exact hE j (by omega) (p - 1) le_rfl (by omega) γ
      ((misses_kempeSwap_of_notMem_iff hC hjC γ).mpr hmj)
      ((misses_kempeSwap_of_mem_iff hC h1C γ).mpr (by rw [Equiv.swap_apply_right]; exact hm1))
theorem case1 (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (he : e ∉ s) (hOut : ∀ q' < p, ∀ p', TQ ends s e k q' p') (hp3 : 3 ≤ p) {c : ι → Fin k}
    (hc : ProperOn ends s c) (hT : IsTT ends s c e y f p) (hel : ElemUpTo ends s c y (p - 1))
    (hJp : Joins ends (f p) (y p) (y h)) (hh : h ≤ p - 2) {i : ℕ} {α : Fin k} (hip : i < p)
    (hmi : Misses ends s c (y i) α) (hmp : Misses ends s c (y p) α) : False := by
  by_cases hβ : Misses ends s c (y (p - 1)) (c (f p))
  · by_cases hi : i ≤ p - 2
    · exact case1d hloop hdeg he hOut hp3 hc hT hel hJp hh hβ hi hmi hmp
    · have : i = p - 1 := by omega
      subst this
      exact case1e hloop hdeg he hOut hp3 hc hT hel hJp hh hβ hmi hmp
  · exact case1ab hloop hdeg he hOut hp3 hc hT hel hJp hh hβ hip hmi hmp
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ} {e : ι}
def sw01 (n : ℕ) : ℕ := if n = 0 then 1 else if n = 1 then 0 else n
theorem sw01_sw01 (n : ℕ) : sw01 (sw01 n) = n := by
  rcases n with _ | _ | n <;> simp [sw01]
theorem sw01_le {n p : ℕ} (hp : 1 ≤ p) : sw01 n ≤ p ↔ n ≤ p := by
  rcases n with _ | _ | n <;> simp [sw01] <;> omega
theorem sw01_lt {n j : ℕ} (hj : 2 ≤ j) : sw01 n < j ↔ n < j := by
  rcases n with _ | _ | n <;> simp [sw01] <;> omega
theorem sw01_of_two_le {n : ℕ} (hn : 2 ≤ n) : sw01 n = n := by
  rcases n with _ | _ | n
  · omega
  · omega
  · simp [sw01]
theorem IsTT.swap01 {c : ι → Fin k} {y : ℕ → V} {f : ℕ → ι} {p : ℕ}
    (hT : IsTT ends s c e y f p) : IsTT ends s c e (y ∘ sw01) f p where
  one_le := hT.one_le
  inj a ha b hb hab := by
    have := hT.inj (sw01 a) ((sw01_le hT.one_le).mpr ha) (sw01 b)
      ((sw01_le hT.one_le).mpr hb) hab
    rw [← sw01_sw01 a, this, sw01_sw01]
  first := hT.first
  first_joins := by
    show Joins ends e (y 1) (y 0)
    exact hT.first_joins.symm
  mem := hT.mem
  joins j h2 hj := by
    obtain ⟨r, hr, hJ⟩ := hT.joins j h2 hj
    refine ⟨sw01 r, (sw01_lt h2).mpr hr, ?_⟩
    simp only [Function.comp, sw01_sw01, sw01_of_two_le h2]
    exact hJ
  col j h2 hj := by
    obtain ⟨l, hl, hm⟩ := hT.col j h2 hj
    refine ⟨sw01 l, (sw01_lt h2).mpr hl, ?_⟩
    simp only [Function.comp, sw01_sw01]
    exact hm
theorem ElemUpTo.of_swap01 {c : ι → Fin k} {y : ℕ → V} {p : ℕ} (hp : 1 ≤ p)
    (h : ElemUpTo ends s c (y ∘ sw01) p) : ElemUpTo ends s c y p := by
  intro a ha b hb hab β hma hmb
  apply h (sw01 a) ((sw01_le hp).mpr ha) (sw01 b) ((sw01_le hp).mpr hb)
    (fun h' => hab (by rw [← sw01_sw01 a, h', sw01_sw01])) β
  · simpa [Function.comp, sw01_sw01] using hma
  · simpa [Function.comp, sw01_sw01] using hmb
theorem elemUpTo_zero {c : ι → Fin k} {y : ℕ → V} : ElemUpTo ends s c y 0 :=
  fun a ha b hb hab => absurd (by omega : a = b) hab
variable [Fintype V] [Fintype ι]
theorem tq_zero (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (hno : NoExt ends s e k) (he : e ∉ s) (p : ℕ) : TQ ends s e k 0 p := by
  induction p using Nat.strong_induction_on with
  | _ p IH =>
    intro c y f hc hT hP
    have hel : ElemUpTo ends s c y (p - 1) := by
      by_cases hp1 : p = 1
      · subst hp1; exact elemUpTo_zero
      · exact IH (p - 1) (by have := hT.one_le; omega) c y f hc
          (hT.initialSegment (by have := hT.one_le; omega) (by omega)) (hP.initialSegment (by omega))
    exact kierstead hloop hdeg hno he p c y f hc hT hP hel
theorem tq_le_two (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (hno : NoExt ends s e k) (he : e ∉ s) {q : ℕ} (hq : q ≤ 2) (p : ℕ) :
    TQ ends s e k q p := by
  intro c y f hc hT hP
  by_cases hq1 : q ≤ 1
  · exact tq_zero hloop hdeg hno he p c y f hc hT (hP.zero_of_le_one hT hq1)
  by_cases hp1 : p = 1
  · subst hp1
    exact tq_zero hloop hdeg hno he 1 c y f hc hT (PathFrom.zero_of_le_one hT (q := 1)
      (fun j hj hj1 => absurd hj1 (by omega)) le_rfl)
  have hp2 : 2 ≤ p := by have := hT.one_le; omega
  have hP2 : PathFrom ends y f 2 p := hP.mono (by omega)
  obtain ⟨r, hr, hJ⟩ := hT.joins 2 le_rfl hp2
  by_cases hr1 : r = 1
  · subst hr1
    refine tq_zero hloop hdeg hno he p c y f hc hT (fun j hj hjp => ?_)
    by_cases hj1 : j = 1
    · subst hj1; rw [hT.first]; exact hT.first_joins.symm
    by_cases hj2 : j = 2
    · subst hj2; exact hJ
    · exact hP2 j (by omega) hjp
  · have hr0 : r = 0 := by omega
    subst hr0
    refine ElemUpTo.of_swap01 hT.one_le
      (tq_zero hloop hdeg hno he p c (y ∘ sw01) f hc hT.swap01 (fun j hj hjp => ?_))
    by_cases hj1 : j = 1
    · subst hj1
      show Joins ends (f 1) (y 0) (y 1)
      rw [hT.first]; exact hT.first_joins
    by_cases hj2 : j = 2
    · subst hj2
      show Joins ends (f 2) (y 2) (y 0)
      exact hJ
    · have h1 := hP2 j (by omega) hjp
      simp only [Function.comp, sw01_of_two_le (show 2 ≤ j by omega),
        sw01_of_two_le (show 2 ≤ j - 1 by omega)]
      exact h1
theorem tq_step (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (hno : NoExt ends s e k) (he : e ∉ s) {q : ℕ} (hq3 : 3 ≤ q)
    (hOut : ∀ q' < q, ∀ p', TQ ends s e k q' p') (p : ℕ) : TQ ends s e k q p := by
  induction p using Nat.strong_induction_on with
  | _ p hIn =>
    intro c y f hc hT hP
    by_contra hne
    have hel : ElemUpTo ends s c y (p - 1) := by
      by_cases hp1 : p = 1
      · subst hp1; exact elemUpTo_zero
      · exact hIn (p - 1) (by have := hT.one_le; omega) c y f hc
          (hT.initialSegment (by have := hT.one_le; omega) (by omega)) (hP.initialSegment (by omega))
    obtain ⟨i, hip, α, hmi, hmp⟩ := exists_common_of_not_elemUpTo hel hne
    rcases lt_trichotomy q p with hqp | hqp | hpq
    · exact case2 hloop hdeg hno he hOut hIn hP hq3 hqp hc hT hel hip hmi hmp
    · subst hqp
      obtain ⟨r, hr, hJ⟩ := hT.joins q (by omega) le_rfl
      by_cases hr1 : r = q - 1
      · subst hr1
        exact hne (hOut (q - 1) (by omega) q c y f hc hT (fun j hj hjq => by
          have : j = q := by omega
          subst this; exact hJ))
      · exact case1 hloop hdeg he hOut hq3 hc hT hel hJ (show r ≤ q - 2 by omega) hip hmi hmp
    · exact hne (hOut p hpq p c y f hc hT PathFrom.self)
theorem tashkinov (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (hno : NoExt ends s e k) (he : e ∉ s) {c : ι → Fin k} (hc : ProperOn ends s c)
    {y : ℕ → V} {f : ℕ → ι} {p : ℕ} (hT : IsTT ends s c e y f p) : ElemUpTo ends s c y p := by
  have key : ∀ q p', TQ ends s e k q p' := by
    intro q
    induction q using Nat.strong_induction_on with
    | _ q hOut =>
      by_cases hq : q ≤ 2
      · exact tq_le_two hloop hdeg hno he hq
      · exact tq_step hloop hdeg hno he (by omega) hOut
  exact key p p c y f hc hT PathFrom.self
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ} {e : ι}
def vertsOf (y : ℕ → V) (p : ℕ) : Finset V := (range (p + 1)).image y
theorem mem_vertsOf {y : ℕ → V} {p : ℕ} {x : V} : x ∈ vertsOf y p ↔ ∃ a ≤ p, y a = x := by
  simp only [vertsOf, mem_image, mem_range]
  exact ⟨fun ⟨a, ha, h⟩ => ⟨a, by omega, h⟩, fun ⟨a, ha, h⟩ => ⟨a, by omega, h⟩⟩
theorem ElemUpTo.elementary {c : ι → Fin k} {y : ℕ → V} {p : ℕ} (h : ElemUpTo ends s c y p) :
    Elementary ends s c (vertsOf y p) := by
  intro x hx z hz hxz β hmx hmz
  obtain ⟨a, ha, rfl⟩ := mem_vertsOf.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_vertsOf.mp hz
  exact h a ha b hb (fun hab => hxz (hab ▸ rfl)) β hmx hmz
theorem IsTT.card_vertsOf {c : ι → Fin k} {y : ℕ → V} {f : ℕ → ι} {p : ℕ}
    (hT : IsTT ends s c e y f p) : (vertsOf y p).card = p + 1 := by
  rw [vertsOf, card_image_of_injOn, card_range]
  intro a ha b hb hab
  simp only [coe_range, Set.mem_Iio] at ha hb
  exact hT.inj a (by omega) b (by omega) hab
theorem isTT_one (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (he : e ∉ s) (c : ι → Fin k) :
    IsTT ends s c e (fun n => if n = 0 then (ends e).1 else (ends e).2) (fun _ => e) 1 where
  one_le := le_rfl
  inj a ha b hb hab := by
    have ha' : a = 0 ∨ a = 1 := by omega
    have hb' : b = 0 ∨ b = 1 := by omega
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · rfl
    · exact absurd hab (by simpa using hloop e)
    · exact absurd hab.symm (by simpa using hloop e)
    · rfl
  first := rfl
  first_joins := Or.inl ⟨by simp, by simp⟩
  mem j h2 hj := absurd hj (by omega)
  joins j h2 hj := absurd hj (by omega)
  col j h2 hj := absurd hj (by omega)
theorem IsTT.grow {c : ι → Fin k} {y : ℕ → V} {f : ℕ → ι} {p : ℕ}
    (hT : IsTT ends s c e y f p) {i : ι} (hi : i ∈ s) {a l : ℕ} (ha : a ≤ p) (hl : l ≤ p)
    {z : V} (hz : ∀ b ≤ p, y b ≠ z) (hJ : Joins ends i z (y a))
    (hm : Misses ends s c (y l) (c i)) :
    IsTT ends s c e (fun n => if n ≤ p then y n else z) (fun n => if n ≤ p then f n else i)
      (p + 1) where
  one_le := by omega
  inj u hu v hv huv := by
    by_cases hup : u ≤ p <;> by_cases hvp : v ≤ p
    · simp only [hup, hvp, if_true] at huv; exact hT.inj u hup v hvp huv
    · simp only [hup, hvp, if_true, if_false] at huv; exact absurd huv (hz u hup)
    · simp only [hup, hvp, if_true, if_false] at huv; exact absurd huv.symm (hz v hvp)
    · omega
  first := by simp only [show 1 ≤ p from hT.one_le, if_true]; exact hT.first
  first_joins := by
    simp only [show 0 ≤ p from Nat.zero_le p, show 1 ≤ p from hT.one_le, if_true]
    exact hT.first_joins
  mem j h2 hj := by
    by_cases hjp : j ≤ p
    · simp only [hjp, if_true]; exact hT.mem j h2 hjp
    · simp only [hjp, if_false]; exact hi
  joins j h2 hj := by
    by_cases hjp : j ≤ p
    · obtain ⟨r, hr, hJ'⟩ := hT.joins j h2 hjp
      exact ⟨r, hr, by simp only [hjp, show r ≤ p by omega, if_true]; exact hJ'⟩
    · refine ⟨a, by omega, ?_⟩
      simp only [hjp, ha, if_true, if_false]; exact hJ
  col j h2 hj := by
    by_cases hjp : j ≤ p
    · obtain ⟨l', hl', hm'⟩ := hT.col j h2 hjp
      exact ⟨l', hl', by simp only [hjp, show l' ≤ p by omega, if_true]; exact hm'⟩
    · refine ⟨l, by omega, ?_⟩
      simp only [hjp, hl, if_true, if_false]; exact hm
theorem exists_closed_tt_aux {c : ι → Fin k} [Fintype V] (m : ℕ) :
    ∀ (y : ℕ → V) (f : ℕ → ι) (p : ℕ), IsTT ends s c e y f p → Fintype.card V ≤ p + m →
      ∃ (y' : ℕ → V) (f' : ℕ → ι) (p' : ℕ), IsTT ends s c e y' f' p' ∧
        Closed ends s c (vertsOf y' p') ∧ p ≤ p' ∧ ∀ n ≤ p, y' n = y n ∧ f' n = f n := by
  induction m with
  | zero =>
    intro y f p hT hcard
    have := card_le_univ (vertsOf y p)
    rw [hT.card_vertsOf] at this
    omega
  | succ m ih =>
    intro y f p hT hcard
    by_cases hcl : Closed ends s c (vertsOf y p)
    · exact ⟨y, f, p, hT, hcl, le_rfl, fun n _ => ⟨rfl, rfl⟩⟩
    · unfold Closed at hcl
      push_neg at hcl
      obtain ⟨i, hi, hb, x, hx, hm⟩ := hcl
      obtain ⟨l, hl, rfl⟩ := mem_vertsOf.mp hx
      have key : ∃ z, (∀ b ≤ p, y b ≠ z) ∧ ∃ a ≤ p, Joins ends i z (y a) := by
        unfold IsBoundary at hb
        rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain ⟨a, ha, hya⟩ := mem_vertsOf.mp h1
          refine ⟨(ends i).2, fun b hb' h => h2 (mem_vertsOf.mpr ⟨b, hb', h⟩), a, ha, ?_⟩
          exact Or.inr ⟨hya.symm, rfl⟩
        · obtain ⟨a, ha, hya⟩ := mem_vertsOf.mp h2
          refine ⟨(ends i).1, fun b hb' h => h1 (mem_vertsOf.mpr ⟨b, hb', h⟩), a, ha, ?_⟩
          exact Or.inl ⟨rfl, hya.symm⟩
      obtain ⟨z, hz, a, ha, hJ⟩ := key
      obtain ⟨y', f', p', hT', hcl', hpp, hagree⟩ :=
        ih _ _ (p + 1) (hT.grow hi ha hl hz hJ hm) (by omega)
      refine ⟨y', f', p', hT', hcl', by omega, fun n hn => ?_⟩
      obtain ⟨h1, h2⟩ := hagree n (by omega)
      simp only [hn, if_true] at h1 h2
      exact ⟨h1, h2⟩
theorem exists_closed_tt [Fintype V] (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (he : e ∉ s)
    (c : ι → Fin k) :
    ∃ (y : ℕ → V) (f : ℕ → ι) (p : ℕ), IsTT ends s c e y f p ∧ Closed ends s c (vertsOf y p) := by
  obtain ⟨y, f, p, hT, hcl, -⟩ :=
    exists_closed_tt_aux (Fintype.card V) _ _ 1 (isTT_one hloop he c) (by omega)
  exact ⟨y, f, p, hT, hcl⟩
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}
structure IsExit (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (α β : Fin k) (X : Finset V)
    (x : ℕ → V) (g : ℕ → ι) (m : ℕ) : Prop where
  one_le : 1 ≤ m
  path : IsChainPath ends s c α β x g m
  start : x 0 ∈ X
  out : ∀ l, 1 ≤ l → l ≤ m → x l ∉ X
  last : MissAB ends s c α β (x m)
theorem Joins.eq_right {i : ι} {a b b' : V} (h : Joins ends i a b) (h' : Joins ends i a b') :
    b = b' := by
  unfold Joins at h h'
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
  · exact h2.symm.trans h2'
  · exact h2.symm.trans (h2'.trans (h1.symm.trans h1'))
  · exact h1.symm.trans (h1'.trans (h2.symm.trans h2'))
  · exact h1.symm.trans h1'
theorem IsChainPath.ne_succ {α β : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c α β x g m) {l : ℕ} (hl1 : 1 ≤ l) (hlm : l + 1 ≤ m) :
    g l ≠ g (l + 1) := by
  intro heq
  have h1 := hP.joins l hl1 (by omega)
  have h2 := hP.joins (l + 1) (by omega) hlm
  rw [Nat.add_sub_cancel] at h2
  rw [heq] at h1
  have := h1.eq_right h2.symm
  have := hP.inj (l - 1) (by omega) (l + 1) (by omega) this
  omega
theorem IsChainPath.col_ne_succ (hc : ProperOn ends s c) {α β : Fin k} {x : ℕ → V}
    {g : ℕ → ι} {m : ℕ} (hP : IsChainPath ends s c α β x g m) {l : ℕ} (hl1 : 1 ≤ l)
    (hlm : l + 1 ≤ m) : c (g l) ≠ c (g (l + 1)) := by
  have h1 := hP.joins l hl1 (by omega)
  have h2 := hP.joins (l + 1) (by omega) hlm
  rw [Nat.add_sub_cancel] at h2
  exact hc _ (hP.mem l hl1 (by omega)) _ (hP.mem (l + 1) (by omega) hlm) (hP.ne_succ hl1 hlm)
    ⟨x l, h1.incident_left, h2.incident_right⟩
theorem IsChainPath.not_missAB (hc : ProperOn ends s c) {α β : Fin k} {x : ℕ → V}
    {g : ℕ → ι} {m : ℕ} (hP : IsChainPath ends s c α β x g m) {l : ℕ} (hl1 : 1 ≤ l)
    (hlm : l + 1 ≤ m) : ¬ MissAB ends s c α β (x l) := by
  have h1 := hP.joins l hl1 (by omega)
  have h2 := hP.joins (l + 1) (by omega) hlm
  rw [Nat.add_sub_cancel] at h2
  have m1 : ∀ μ, Misses ends s c (x l) μ → c (g l) ≠ μ := fun μ h =>
    h _ (hP.mem l hl1 (by omega)) h1.incident_left
  have m2 : ∀ μ, Misses ends s c (x l) μ → c (g (l + 1)) ≠ μ := fun μ h =>
    h _ (hP.mem (l + 1) (by omega) hlm) h2.incident_right
  have hne := hP.col_ne_succ hc hl1 hlm
  rintro (h | h)
  · exact three_in_two (hP.col l hl1 (by omega)) (hP.col (l + 1) (by omega) hlm) (Or.inl rfl)
      hne (m1 _ h) (m2 _ h)
  · exact three_in_two (hP.col l hl1 (by omega)) (hP.col (l + 1) (by omega) hlm) (Or.inr rfl)
      hne (m1 _ h) (m2 _ h)
theorem IsExit.first_colour {α β : Fin k} {X : Finset V} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hE : IsExit ends s c α β X x g m) (hcl : Closed ends s c X)
    (hα : ∃ v ∈ X, Misses ends s c v α) : c (g 1) = β := by
  have hJ := hE.path.joins 1 le_rfl hE.one_le
  have hb : IsBoundary ends X (g 1) := by
    have h1 : x 1 ∉ X := hE.out 1 le_rfl hE.one_le
    have h0 : x 0 ∈ X := hE.start
    unfold IsBoundary
    rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · right; rw [e1, e2]; exact ⟨h1, h0⟩
    · left; rw [e1, e2]; exact ⟨h0, h1⟩
  rcases hE.path.col 1 le_rfl hE.one_le with h | h
  · obtain ⟨v, hv, hm⟩ := hα
    exact absurd (h ▸ hm) (hcl _ (hE.path.mem 1 le_rfl hE.one_le) hb v hv)
  · exact h
theorem IsExit.eq_end_of_eq_start (hc : ProperOn ends s c) {α β : Fin k} {X : Finset V}
    (hcl : Closed ends s c X) (hα : ∃ v ∈ X, Misses ends s c v α) {x x' : ℕ → V}
    {g g' : ℕ → ι} {m m' : ℕ} (hE : IsExit ends s c α β X x g m)
    (hE' : IsExit ends s c α β X x' g' m') (h0 : x 0 = x' 0) : x m = x' m' := by
  have agree : ∀ n, n ≤ m → n ≤ m' → x n = x' n ∧ (1 ≤ n → g n = g' n) := by
    intro n
    induction n with
    | zero => intro _ _; exact ⟨h0, fun h => absurd h (by omega)⟩
    | succ n ih =>
      intro hn hn'
      obtain ⟨hx, hg⟩ := ih (by omega) (by omega)
      have hJ := hE.path.joins (n + 1) (by omega) hn
      have hJ' := hE'.path.joins (n + 1) (by omega) hn'
      rw [Nat.add_sub_cancel] at hJ hJ'
      have hmem := hE.path.mem (n + 1) (by omega) hn
      have hmem' := hE'.path.mem (n + 1) (by omega) hn'
      have hcol : c (g (n + 1)) = c (g' (n + 1)) := by
        by_cases hn0 : n = 0
        · subst hn0
          rw [hE.first_colour hcl hα, hE'.first_colour hcl hα]
        · have hgn := hg (by omega)
          have hA := hE.path.col_ne_succ hc (l := n) (by omega) hn
          have hB := hE'.path.col_ne_succ hc (l := n) (by omega) hn'
          rw [← hgn] at hB
          by_contra hab
          exact three_in_two (hE.path.col (n + 1) (by omega) hn)
            (hE'.path.col (n + 1) (by omega) hn') (hE.path.col n (by omega) (by omega)) hab
            (Ne.symm hA) (Ne.symm hB)
      have hgeq : g (n + 1) = g' (n + 1) := by
        by_contra hne
        exact hc _ hmem _ hmem' hne ⟨x n, hJ.incident_right, by rw [hx]; exact hJ'.incident_right⟩
          hcol
      refine ⟨?_, fun _ => hgeq⟩
      rw [hgeq] at hJ
      exact hJ.symm.eq_right (b' := x' (n + 1)) (by rw [hx]; exact hJ'.symm)
  rcases lt_trichotomy m m' with hlt | heq | hgt
  · have := (agree m le_rfl hlt.le).1
    exact absurd (this ▸ hE.last) (hE'.path.not_missAB hc hE.one_le hlt)
  · subst heq; exact (agree m le_rfl le_rfl).1
  · have := (agree m' hgt.le le_rfl).1
    exact absurd (this.symm ▸ hE'.last) (hE.path.not_missAB hc hE'.one_le hgt)
theorem MissAB.symm {α β : Fin k} {v : V} (h : MissAB ends s c α β v) : MissAB ends s c β α v :=
  Or.symm h
theorem IsChainPath.symm {α β : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c α β x g m) : IsChainPath ends s c β α x g m :=
  ⟨hP.inj, hP.mem, fun l h1 h2 => (hP.col l h1 h2).symm, hP.joins⟩
theorem IsChainPath.kempeSwap_same {γ β : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c γ β x g m) (C : Set V) :
    IsChainPath ends s (kempeSwap ends c γ β C) γ β x g m := by
  refine ⟨hP.inj, hP.mem, fun l h1 h2 => ?_, hP.joins⟩
  have hcol := hP.col l h1 h2
  rcases kempeSwap_mem_pair (ends := ends) (c := c) (α := γ) (β := β) (C := C) (i := g l)
    with h | h <;> rw [h]
  · exact hcol
  · exact swap_mem_or hcol
theorem MissAB.kempeSwap {γ β : Fin k} {C : Set V} (hC : KempeClosed ends s c γ β C) {v : V}
    (h : MissAB ends s c γ β v) : MissAB ends s (ShannonColouring.kempeSwap ends c γ β C) γ β v := by
  unfold MissAB
  rw [misses_kempeSwap_iff hC, misses_kempeSwap_iff hC]
  by_cases hv : v ∈ C
  · rw [if_pos hv, if_pos hv, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact h.symm
  · rw [if_neg hv, if_neg hv]; exact h
theorem kempeSwap_of_first_notMem {α β : Fin k} {C : Set V} {i : ι} (h : (ends i).1 ∉ C) :
    kempeSwap ends c α β C i = c i := by
  simp [kempeSwap, h]
theorem IsChainPath.shift {α β : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c α β x g m) {l : ℕ} (hl : l ≤ m) :
    IsChainPath ends s c α β (fun n => x (l + n)) (fun n => g (l + n)) (m - l) where
  inj a ha b hb hab := by
    have := hP.inj (l + a) (by omega) (l + b) (by omega) hab
    omega
  mem n h1 h2 := hP.mem (l + n) (by omega) (by omega)
  col n h1 h2 := hP.col (l + n) (by omega) (by omega)
  joins n h1 h2 := by
    have := hP.joins (l + n) (by omega) (by omega)
    rwa [show l + n - 1 = l + (n - 1) by omega] at this
theorem Closed.kempeClosed {X : Finset V} (hcl : Closed ends s c X) {α β : Fin k}
    {u v : V} (hu : u ∈ X) (hv : v ∈ X) (hmu : Misses ends s c u α)
    (hmv : Misses ends s c v β) : KempeClosed ends s c α β {w | w ∈ X} := by
  intro i hi hcol
  have hnb : ¬ IsBoundary ends X i := by
    intro hb
    rcases hcol with h | h
    · exact hcl i hi hb u hu (h ▸ hmu)
    · exact hcl i hi hb v hv (h ▸ hmv)
  unfold IsBoundary at hnb
  show (ends i).1 ∈ X ↔ (ends i).2 ∈ X
  tauto
theorem Closed.kempeClosed_compl {X : Finset V} (hcl : Closed ends s c X) {α β : Fin k}
    {u v : V} (hu : u ∈ X) (hv : v ∈ X) (hmu : Misses ends s c u α)
    (hmv : Misses ends s c v β) : KempeClosed ends s c α β {w | w ∉ X} := by
  intro i hi hcol
  have := hcl.kempeClosed hu hv hmu hmv i hi hcol
  show (ends i).1 ∉ X ↔ (ends i).2 ∉ X
  exact not_congr this
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ} {e : ι}
theorem mem_vertsOf_self {y : ℕ → V} {p t : ℕ} (ht : t ≤ p) : y t ∈ vertsOf y p :=
  mem_vertsOf.mpr ⟨t, ht, rfl⟩
theorem exists_last_in {x : ℕ → V} {m : ℕ} {X : Finset V} (h0 : x 0 ∈ X) :
    ∃ l ≤ m, x l ∈ X ∧ ∀ n, l < n → n ≤ m → x n ∉ X :=
  ⟨Nat.findGreatest (fun l => x l ∈ X) m, Nat.findGreatest_le m,
    Nat.findGreatest_spec (P := fun l => x l ∈ X) (Nat.zero_le m) h0,
    fun n hn hnm => Nat.findGreatest_is_greatest hn hnm⟩
variable [Fintype V] [Fintype ι]
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ} {e : ι}
  {c : ι → Fin k}
theorem IsChainPath.length_lt [Fintype V] {α β : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c α β x g m) : m < Fintype.card V := by
  have h := card_le_univ ((range (m + 1)).image x)
  rw [card_image_of_injOn, card_range] at h
  · omega
  · intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    exact hP.inj a (by omega) b (by omega) hab
theorem exists_maxChainPath [Fintype V] (hloop : ∀ i, (ends i).1 ≠ (ends i).2) {α β : Fin k}
    {z : V} {i₀ : ι} (hi₀ : i₀ ∈ s) (hz : Incident ends i₀ z) (hcol₀ : c i₀ = α ∨ c i₀ = β) :
    ∃ (x : ℕ → V) (g : ℕ → ι) (m : ℕ), 1 ≤ m ∧ IsChainPath ends s c α β x g m ∧ x 0 = z ∧
      ∀ i ∈ s, (c i = α ∨ c i = β) → ∀ u, Joins ends i (x m) u → ∃ t ≤ m, x t = u := by
  let P : ℕ → Prop := fun m => ∃ (x : ℕ → V) (g : ℕ → ι), IsChainPath ends s c α β x g m ∧ x 0 = z
  have hu : ∃ u, u ≠ z ∧ Joins ends i₀ u z := by
    unfold Incident at hz
    rcases hz with h | h
    · exact ⟨(ends i₀).2, fun h' => hloop i₀ (h.trans h'.symm), Or.inr ⟨h, rfl⟩⟩
    · exact ⟨(ends i₀).1, fun h' => hloop i₀ (h'.trans h.symm), Or.inl ⟨rfl, h⟩⟩
  obtain ⟨u, huz, hJu⟩ := hu
  have P1 : P 1 := by
    refine ⟨fun n => if n = 0 then z else u, fun _ => i₀, ⟨?_, fun _ _ _ => hi₀,
      fun _ _ _ => hcol₀, ?_⟩, by simp⟩
    · intro a ha b hb hab
      have ha' : a = 0 ∨ a = 1 := by omega
      have hb' : b = 0 ∨ b = 1 := by omega
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp_all
    · intro l h1 h2
      have : l = 1 := by omega
      subst this; simpa using hJu
  have hbound : ∀ m, P m → m < Fintype.card V := fun m ⟨x, g, hP, _⟩ => hP.length_lt
  let M := Nat.findGreatest P (Fintype.card V)
  have hM : P M := Nat.findGreatest_spec (P := P) (m := 1) (by have := hbound 1 P1; omega) P1
  have hM1 : 1 ≤ M := Nat.le_findGreatest (P := P) (by have := hbound 1 P1; omega) P1
  have hmax : ¬ P (M + 1) := by
    intro h
    have := hbound _ h
    exact Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self _) (by omega) h
  obtain ⟨x, g, hP, hx0⟩ := hM
  refine ⟨x, g, M, hM1, hP, hx0, fun i hi hcol u hJ => ?_⟩
  by_contra hnot
  push_neg at hnot
  apply hmax
  refine ⟨fun n => if n ≤ M then x n else u, fun n => if n ≤ M then g n else i, ⟨?_, ?_, ?_, ?_⟩,
    by simpa using hx0⟩
  · intro a ha b hb hab
    by_cases ham : a ≤ M <;> by_cases hbm : b ≤ M
    · simp only [ham, hbm, if_true] at hab; exact hP.inj a ham b hbm hab
    · simp only [ham, hbm, if_true, if_false] at hab; exact absurd hab (hnot a ham)
    · simp only [ham, hbm, if_true, if_false] at hab; exact absurd hab.symm (hnot b hbm)
    · omega
  · intro l h1 h2
    by_cases hl : l ≤ M
    · simp only [hl, if_true]; exact hP.mem l h1 hl
    · simp only [hl, if_false]; exact hi
  · intro l h1 h2
    by_cases hl : l ≤ M
    · simp only [hl, if_true]; exact hP.col l h1 hl
    · simp only [hl, if_false]; exact hcol
  · intro l h1 h2
    by_cases hl : l ≤ M
    · have : l - 1 ≤ M := by omega
      simp only [hl, this, if_true]; exact hP.joins l h1 hl
    · have hlM : l = M + 1 := by omega
      subst hlM
      simp only [show ¬ (M + 1 ≤ M) by omega, if_false, Nat.add_sub_cancel, le_refl, if_true]
      exact hJ.symm
theorem IsChainPath.end_missAB (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {α β : Fin k} (hαβ : α ≠ β) {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c α β x g m) (hm1 : 1 ≤ m) (h0 : MissAB ends s c α β (x 0))
    (hmax : ∀ i ∈ s, (c i = α ∨ c i = β) → ∀ u, Joins ends i (x m) u → ∃ t ≤ m, x t = u) :
    MissAB ends s c α β (x m) := by
  by_contra hno
  have hother : ∃ ν, (ν = α ∨ ν = β) ∧ ν ≠ c (g m) ∧ ¬ Misses ends s c (x m) ν := by
    rcases hP.col m (by omega) le_rfl with h | h
    · exact ⟨β, Or.inr rfl, by rw [h]; exact hαβ.symm, fun hm => hno (Or.inr hm)⟩
    · exact ⟨α, Or.inl rfl, by rw [h]; exact hαβ, fun hm => hno (Or.inl hm)⟩
  obtain ⟨ν, hν, hνμ, hνp⟩ := hother
  unfold Misses at hνp
  push_neg at hνp
  obtain ⟨i, hi, hix, hci⟩ := hνp
  have hu : ∃ u, u ≠ x m ∧ Joins ends i (x m) u := by
    unfold Incident at hix
    rcases hix with h | h
    · exact ⟨(ends i).2, fun h' => hloop i (h.trans h'.symm), Or.inl ⟨h, rfl⟩⟩
    · exact ⟨(ends i).1, fun h' => hloop i (h'.trans h.symm), Or.inr ⟨rfl, h⟩⟩
  obtain ⟨u, hum, hJi⟩ := hu
  obtain ⟨t, htm, hxt⟩ := hmax i hi (by rw [hci]; exact hν) u hJi
  subst hxt
  have htm' : t < m := by
    by_contra hge
    have htm2 : t = m := by omega
    subst htm2
    exact hum rfl
  have hJt : Joins ends i (x t) (x m) := hJi.symm
  have hcolI : c i = α ∨ c i = β := by rw [hci]; exact hν
  have hJ1 := hP.joins (t + 1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at hJ1
  have hne1 : i ≠ g (t + 1) := by
    intro heq
    by_cases ht1 : t + 1 = m
    · subst ht1; rw [heq] at hci; exact hνμ hci.symm
    · rw [heq] at hJt
      have := hJt.eq_right hJ1.symm
      have := hP.inj m le_rfl (t + 1) (by omega) this
      omega
  have hp1 : c i ≠ c (g (t + 1)) := hc i hi _ (hP.mem (t + 1) (by omega) (by omega)) hne1
    ⟨x t, hJt.incident_left, hJ1.incident_right⟩
  by_cases ht0 : t = 0
  · subst ht0
    rcases h0 with h | h
    · exact three_in_two hcolI (hP.col 1 le_rfl hm1) (Or.inl rfl) hp1 (h i hi hJt.incident_left)
        (h _ (hP.mem 1 le_rfl hm1) (by simpa using hJ1.incident_right))
    · exact three_in_two hcolI (hP.col 1 le_rfl hm1) (Or.inr rfl) hp1 (h i hi hJt.incident_left)
        (h _ (hP.mem 1 le_rfl hm1) (by simpa using hJ1.incident_right))
  · have hJ0 := hP.joins t (by omega) (by omega)
    have hne0 : i ≠ g t := by
      intro heq
      rw [heq] at hJt
      have := hJt.eq_right hJ0
      have := hP.inj m le_rfl (t - 1) (by omega) this
      omega
    have hp0 : c i ≠ c (g t) := hc i hi _ (hP.mem t (by omega) (by omega)) hne0
      ⟨x t, hJt.incident_left, hJ0.incident_left⟩
    exact three_in_two hcolI (hP.col t (by omega) (by omega))
      (hP.col (t + 1) (by omega) (by omega)) hp0 hp1 (hP.col_ne_succ hc (by omega) (by omega))
variable [Fintype V] [Fintype ι]
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ} {e : ι}
  {c : ι → Fin k}
theorem KempeClosed.mem_of_reachable {α β : Fin k} {T : Set V} (hT : KempeClosed ends s c α β T)
    {z w : V} (hz : z ∈ T) (hr : (kempeGraph ends s c α β).Reachable z w) : w ∈ T := by
  obtain ⟨W⟩ := hr
  revert hz
  induction W with
  | nil => exact id
  | cons h _ ih =>
    intro hz
    apply ih
    obtain ⟨-, i, hi, hcol, hJ⟩ := h
    have h3 := hT i hi hcol
    rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2] at h3; exact h3.mp hz
    · rw [e1, e2] at h3; exact h3.mpr hz
theorem exists_misses_ne [Fintype ι] (hdeg : ∀ v, degree ends v + 1 ≤ k) (he : e ∉ s)
    (c : ι → Fin k) {x : V} (hx : Incident ends e x) (a : Fin k) :
    ∃ γ, Misses ends s c x γ ∧ γ ≠ a := by
  have h := card_misses_ge_of_incident (Δ := k - 1) (fun v => by have := hdeg v; omega) he c hx
  have hk : 1 ≤ k := by have := hdeg x; omega
  have h2 : 1 < (univ.filter (Misses ends s c x)).card := by omega
  obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hne⟩ := one_lt_card.mp h2
  by_cases h1 : γ₁ = a
  · exact ⟨γ₂, (mem_filter.mp hγ₂).2, fun h => hne (h1.trans h.symm)⟩
  · exact ⟨γ₁, (mem_filter.mp hγ₁).2, h1⟩
theorem IsTT.grow_boundary {y : ℕ → V} {f : ℕ → ι} {p : ℕ} (hT : IsTT ends s c e y f p)
    {i : ι} (hi : i ∈ s) (hb : IsBoundary ends (vertsOf y p) i) {l : ℕ} (hl : l ≤ p)
    (hm : Misses ends s c (y l) (c i)) :
    ∃ (y' : ℕ → V) (f' : ℕ → ι), IsTT ends s c e y' f' (p + 1) := by
  have key : ∃ z, (∀ b ≤ p, y b ≠ z) ∧ ∃ a ≤ p, Joins ends i z (y a) := by
    unfold IsBoundary at hb
    rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨a, ha, hya⟩ := mem_vertsOf.mp h1
      refine ⟨(ends i).2, fun b hb' h => h2 (mem_vertsOf.mpr ⟨b, hb', h⟩), a, ha, ?_⟩
      exact Or.inr ⟨hya.symm, rfl⟩
    · obtain ⟨a, ha, hya⟩ := mem_vertsOf.mp h2
      refine ⟨(ends i).1, fun b hb' h => h1 (mem_vertsOf.mpr ⟨b, hb', h⟩), a, ha, ?_⟩
      exact Or.inl ⟨rfl, hya.symm⟩
  obtain ⟨z, hz, a, ha, hJ⟩ := key
  exact ⟨_, _, hT.grow hi ha hl hz hJ hm⟩
def MaxOrder (ends : ι → V × V) (s : Finset ι) (e : ι) (k : ℕ) (M : ℕ) : Prop :=
  ∀ (c : ι → Fin k) (y : ℕ → V) (f : ℕ → ι) (p : ℕ), ProperOn ends s c → IsTT ends s c e y f p →
    p ≤ M
theorem closed_of_max {y : ℕ → V} {f : ℕ → ι} {p : ℕ} (hmax : MaxOrder ends s e k p)
    (hc : ProperOn ends s c) (hT : IsTT ends s c e y f p) : Closed ends s c (vertsOf y p) := by
  intro i hi hb x hx hm
  obtain ⟨l, hl, rfl⟩ := mem_vertsOf.mp hx
  obtain ⟨y', f', hT'⟩ := hT.grow_boundary hi hb hl hm
  have := hmax c y' f' (p + 1) hc hT'
  omega
theorem chain_contains_defective (hloop : ∀ i, (ends i).1 ≠ (ends i).2) {y : ℕ → V}
    {f : ℕ → ι} {p : ℕ} (hmax : MaxOrder ends s e k p) (hc : ProperOn ends s c)
    (hT : IsTT ends s c e y f p) {l : ℕ} (hl : l ≤ p) {γ δ : Fin k}
    (hγ : Misses ends s c (y l) γ) (hγun : ∀ j, 2 ≤ j → j ≤ p → c (f j) ≠ γ)
    (hδX : ∀ v ∈ vertsOf y p, ¬ Misses ends s c v δ) {i : ι} (hi : i ∈ s)
    (hb : IsBoundary ends (vertsOf y p) i) (hiδ : c i = δ) :
    (ends i).1 ∈ chain ends s c γ δ (y l) := by
  by_contra hnot
  have hC := chain_closed hloop s c γ δ (y l)
  have hδun : ∀ j, 2 ≤ j → j ≤ p → c (f j) ≠ δ := by
    intro j h2 hj h
    obtain ⟨r, hr, hm⟩ := hT.col j h2 hj
    exact hδX _ (mem_vertsOf.mpr ⟨r, by omega, rfl⟩) (by rw [← h]; exact hm)
  have hT' := hT.kempeSwap_of_unused hC (fun j h2 hj => ⟨hγun j h2 hj, hδun j h2 hj⟩)
  have hc' := hc.kempeSwap hC
  have hci : kempeSwap ends c γ δ (chain ends s c γ δ (y l)) i = δ := by
    rw [kempeSwap_of_first_notMem hnot]; exact hiδ
  have hm : Misses ends s (kempeSwap ends c γ δ (chain ends s c γ δ (y l))) (y l)
      (kempeSwap ends c γ δ (chain ends s c γ δ (y l)) i) := by
    rw [hci, misses_kempeSwap_of_mem_iff hC (mem_chain_self s c γ δ (y l)),
      Equiv.swap_apply_right]
    exact hγ
  obtain ⟨y', f', hT''⟩ := hT'.grow_boundary hi hb hl hm
  have := hmax _ y' f' (p + 1) hc' hT''
  omega
theorem incident_start_of_boundary {X : Finset V} {x : ℕ → V} {m : ℕ} {i : ι}
    (hb : IsBoundary ends X i) (h1 : (ends i).1 ∈ pathSet x m) (h2 : (ends i).2 ∈ pathSet x m)
    (hout : ∀ n, 1 ≤ n → n ≤ m → x n ∉ X) : Incident ends i (x 0) := by
  rcases hb with ⟨hX, -⟩ | ⟨-, hX⟩
  · obtain ⟨n, hn, hxn⟩ := mem_pathSet.mp h1
    have h0 : n = 0 := by
      by_contra h0
      exact hout n (by omega) hn (by rw [hxn]; exact hX)
    subst h0
    exact Or.inl hxn.symm
  · obtain ⟨n, hn, hxn⟩ := mem_pathSet.mp h2
    have h0 : n = 0 := by
      by_contra h0
      exact hout n (by omega) hn (by rw [hxn]; exact hX)
    subst h0
    exact Or.inr hxn.symm
variable [Fintype V] [Fintype ι]
theorem no_two_colour_max_tree (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hρ : DensityLe ends k) (hno : NoExt ends s e k)
    (he : e ∉ s) {y : ℕ → V} {f : ℕ → ι} {p : ℕ} (hc : ProperOn ends s c)
    (hT : IsTT ends s c e y f p) (hmax : MaxOrder ends s e k p) {a b : Fin k}
    (ha : Misses ends s c (y 0) a) (hb : Misses ends s c (y 1) b)
    (hused : ∀ j, 2 ≤ j → j ≤ p → c (f j) = a ∨ c (f j) = b) : False := by
  have hcl : Closed ends s c (vertsOf y p) := closed_of_max hmax hc hT
  have hel : Elementary ends s c (vertsOf y p) :=
    (tashkinov hloop hdeg hno he hc hT).elementary
  have hy0 : y 0 ∈ vertsOf y p := mem_vertsOf_self (Nat.zero_le _)
  have hy1 : y 1 ∈ vertsOf y p := mem_vertsOf_self hT.one_le
  have h01 : y 0 ≠ y 1 := fun h => by
    have := hT.inj 0 (Nat.zero_le _) 1 hT.one_le h
    omega
  have hdef : ∃ δ, 1 < (s.filter fun i => IsBoundary ends (vertsOf y p) i ∧ c i = δ).card := by
    by_contra hno2
    push Not at hno2
    have heX : (ends e).1 ∈ vertsOf y p ∧ (ends e).2 ∈ vertsOf y p := by
      rcases hT.first_joins with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact ⟨h0 ▸ hy0, h1 ▸ hy1⟩
      · exact ⟨h0 ▸ hy1, h1 ▸ hy0⟩
    obtain ⟨β₀, hβ₀⟩ := exists_misses hdeg s c (ends e).1
    exact not_elementary_stronglyClosed hloop hρ hc he heX hβ₀ hel ⟨hcl, hno2⟩
  obtain ⟨δ, hδ⟩ := hdef
  obtain ⟨i₁, hi₁, i₂, hi₂, h12⟩ := one_lt_card.mp hδ
  simp only [mem_filter] at hi₁ hi₂
  obtain ⟨hi₁s, hb₁, hc₁⟩ := hi₁
  obtain ⟨hi₂s, hb₂, hc₂⟩ := hi₂
  have hδX : ∀ v ∈ vertsOf y p, ¬ Misses ends s c v δ := fun v hv hm =>
    hcl i₁ hi₁s hb₁ v hv (by rw [hc₁]; exact hm)
  obtain ⟨γ, hγ, hγa⟩ := exists_misses_ne hdeg he c hT.first_joins.incident_left a
  have hγb : γ ≠ b := fun h => hel _ hy0 _ hy1 h01 γ hγ (by rw [h]; exact hb)
  have hγδ : γ ≠ δ := fun h => hδX _ hy0 (by rw [← h]; exact hγ)
  have hγun : ∀ j, 2 ≤ j → j ≤ p → c (f j) ≠ γ := by
    intro j h2 hj h
    rcases hused j h2 hj with h' | h'
    · exact hγa (h.symm.trans h')
    · exact hγb (h.symm.trans h')
  have hδ0 : ∃ i₀ ∈ s, Incident ends i₀ (y 0) ∧ c i₀ = δ := by
    have := hδX _ hy0
    unfold Misses at this
    push Not at this
    exact this
  obtain ⟨i₀, hi₀, hinc, hcol⟩ := hδ0
  obtain ⟨x, g, m, hm1, hP, hx0, hmaxP⟩ :=
    exists_maxChainPath (α := γ) (β := δ) hloop hi₀ hinc (Or.inr hcol)
  have hstart : MissAB ends s c γ δ (x 0) := by rw [hx0]; exact Or.inl hγ
  have hend := hP.end_missAB hc hloop hγδ hm1 hstart hmaxP
  have hxm : x m ∉ vertsOf y p := by
    intro hin
    rcases hend with h | h
    · have hxy : x m = y 0 := by
        by_contra hne
        exact hel _ hin _ hy0 hne γ h hγ
      have := hP.inj m le_rfl 0 (Nat.zero_le _) (hxy.trans hx0.symm)
      omega
    · exact hδX _ hin h
  have hPC := hP.kempeClosed hc hm1 hstart hend
  have hx0P : y 0 ∈ pathSet x m := mem_pathSet.mpr ⟨0, Nat.zero_le _, hx0⟩
  have onPath : ∀ i ∈ s, IsBoundary ends (vertsOf y p) i → c i = δ →
      (ends i).1 ∈ pathSet x m ∧ (ends i).2 ∈ pathSet x m := by
    intro i hi hbi hci
    have h1 := KempeClosed.mem_of_reachable hPC hx0P
      (chain_contains_defective hloop hmax hc hT (Nat.zero_le _) hγ hγun hδX hi hbi hci)
    exact ⟨h1, (hPC i hi (Or.inr hci)).mp h1⟩
  obtain ⟨l, hlm, hlX, hlout⟩ := exists_last_in (x := x) (m := m) (X := vertsOf y p)
    (by rw [hx0]; exact hy0)
  by_cases hl0 : l = 0
  ·
    subst hl0
    have hout : ∀ n, 1 ≤ n → n ≤ m → x n ∉ vertsOf y p := fun n h1 h2 => hlout n (by omega) h2
    obtain ⟨p₁, q₁⟩ := onPath i₁ hi₁s hb₁ hc₁
    obtain ⟨p₂, q₂⟩ := onPath i₂ hi₂s hb₂ hc₂
    exact hc i₁ hi₁s i₂ hi₂s h12 ⟨x 0, incident_start_of_boundary hb₁ p₁ q₁ hout,
      incident_start_of_boundary hb₂ p₂ q₂ hout⟩ (hc₁.trans hc₂.symm)
  have hlm' : l < m := by
    rcases Nat.lt_or_ge l m with h | h
    · exact h
    · exfalso; exact hxm (by rw [show m = l by omega]; exact hlX)
  have hne0 : y 0 ≠ x l := fun h => by
    have := hP.inj l hlm 0 (Nat.zero_le _) (h.symm.trans hx0.symm)
    omega
  have hfree : ∃ γ₂, Misses ends s c (x l) γ₂ ∧ γ₂ ≠ a ∧ γ₂ ≠ b := by
    by_cases hv1 : x l = y 1
    · obtain ⟨γ₂, h1, h2⟩ := exists_misses_ne hdeg he c hT.first_joins.incident_right b
      exact ⟨γ₂, by rw [hv1]; exact h1,
        fun h => hel _ hy0 _ hy1 h01 a ha (by rw [← h]; exact h1), h2⟩
    · obtain ⟨γ₂, h1⟩ := exists_misses hdeg s c (x l)
      exact ⟨γ₂, h1, fun h => hel _ hy0 _ hlX hne0 a ha (by rw [← h]; exact h1),
        fun h => hel _ hy1 _ hlX (Ne.symm hv1) b hb (by rw [← h]; exact h1)⟩
  obtain ⟨γ₂, hγ₂, hγ₂a, hγ₂b⟩ := hfree
  have hγ₂γ : γ₂ ≠ γ := fun h => hel _ hlX _ hy0 (Ne.symm hne0) γ₂ hγ₂ (by rw [h]; exact hγ)
  have hγ₂δ : γ₂ ≠ δ := fun h => hδX _ hlX (by rw [← h]; exact hγ₂)
  have hC₁ : KempeClosed ends s c γ γ₂ {w | w ∉ vertsOf y p} :=
    hcl.kempeClosed_compl hy0 hlX hγ hγ₂
  have hc1 := hc.kempeSwap hC₁
  have fixX : ∀ i, (ends i).1 ∈ vertsOf y p →
      kempeSwap ends c γ γ₂ {w | w ∉ vertsOf y p} i = c i := fun i h =>
    kempeSwap_of_first_notMem (by simpa using h)
  have missX : ∀ v ∈ vertsOf y p, ∀ μ,
      Misses ends s (kempeSwap ends c γ γ₂ {w | w ∉ vertsOf y p}) v μ ↔
        Misses ends s c v μ := fun v hv μ =>
    misses_kempeSwap_of_notMem_iff hC₁ (by simpa using hv) μ
  have treeFirst : ∀ j, 2 ≤ j → j ≤ p → (ends (f j)).1 ∈ vertsOf y p := by
    intro j h2 hj
    obtain ⟨r, hr, hJ⟩ := hT.joins j h2 hj
    rcases hJ with ⟨e1, _⟩ | ⟨e1, _⟩
    · rw [e1]; exact mem_vertsOf_self hj
    · rw [e1]; exact mem_vertsOf_self (by omega)
  have hT1 : IsTT ends s (kempeSwap ends c γ γ₂ {w | w ∉ vertsOf y p}) e y f p :=
    hT.recolour (fun j h2 hj => by
      obtain ⟨r, hr, hm⟩ := hT.col j h2 hj
      exact ⟨r, hr, by
        rw [fixX _ (treeFirst j h2 hj), missX _ (mem_vertsOf_self (by omega))]; exact hm⟩)
  obtain ⟨r, hr, hyr⟩ := mem_vertsOf.mp hlX
  have hδX1 : ∀ v ∈ vertsOf y p,
      ¬ Misses ends s (kempeSwap ends c γ γ₂ {w | w ∉ vertsOf y p}) v δ := fun v hv hm =>
    hδX v hv ((missX v hv δ).mp hm)
  have hcδ : ∀ {i}, c i = δ → kempeSwap ends c γ γ₂ {w | w ∉ vertsOf y p} i = δ := by
    intro i h
    rw [kempeSwap_eq_of_ne (by rw [h]; exact hγδ.symm) (by rw [h]; exact hγ₂δ.symm), h]
  have hs := hP.shift hlm
  have hP1 : IsChainPath ends s (kempeSwap ends c γ γ₂ {w | w ∉ vertsOf y p}) γ₂ δ
      (fun n => x (l + n)) (fun n => g (l + n)) (m - l) := by
    refine ⟨hs.inj, hs.mem, fun n h1 h2 => ?_, hs.joins⟩
    have hj1 : 1 ≤ l + n := by omega
    have hj2 : l + n ≤ m := by omega
    have hcolj := hP.col (l + n) hj1 hj2
    by_cases hfirst : (ends (g (l + n))).1 ∈ vertsOf y p
    ·
      have hJ := hP.joins (l + n) hj1 hj2
      have hout : x (l + n) ∉ vertsOf y p := hlout (l + n) (by omega) hj2
      have hn1 : n = 1 := by
        rcases hJ with ⟨e1, _⟩ | ⟨e1, e2⟩
        · exact absurd (e1 ▸ hfirst) hout
        · by_contra hn
          exact hlout (l + n - 1) (by omega) (by omega) (e1 ▸ hfirst)
      subst hn1
      have hbd : IsBoundary ends (vertsOf y p) (g (l + 1)) := by
        rcases hJ with ⟨e1, _⟩ | ⟨e1, e2⟩
        · exact absurd (e1 ▸ hfirst) hout
        · left; exact ⟨hfirst, by rw [e2]; exact hout⟩
      have hnγ : c (g (l + 1)) ≠ γ := fun h =>
        hcl _ (hP.mem (l + 1) hj1 hj2) hbd (y 0) hy0 (by rw [h]; exact hγ)
      right
      rw [fixX _ hfirst]
      rcases hcolj with h | h
      · exact absurd h hnγ
      · exact h
    · rcases hcolj with h | h
      · left
        rw [show kempeSwap ends c γ γ₂ {w | w ∉ vertsOf y p} (g (l + n)) = _ from
          kempeSwap_mem_or (Or.inl h), if_pos (show (ends (g (l + n))).1 ∈
            {w | w ∉ vertsOf y p} from hfirst), h, Equiv.swap_apply_left]
      · right
        exact hcδ h
  have hstart1 : MissAB ends s (kempeSwap ends c γ γ₂ {w | w ∉ vertsOf y p}) γ₂ δ (x (l + 0)) := by
    left; rw [Nat.add_zero, missX _ hlX]; exact hγ₂
  have hend1 : MissAB ends s (kempeSwap ends c γ γ₂ {w | w ∉ vertsOf y p}) γ₂ δ
      (x (l + (m - l))) := by
    rw [show l + (m - l) = m by omega]
    have hxm' : x m ∈ {w | w ∉ vertsOf y p} := hxm
    unfold MissAB
    rw [misses_kempeSwap_of_mem_iff hC₁ hxm', misses_kempeSwap_of_mem_iff hC₁ hxm',
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hγδ.symm hγ₂δ.symm]
    exact hend
  have hPC1 := hP1.kempeClosed hc1 (by omega) hstart1 hend1
  have hstartP : y r ∈ pathSet (fun n => x (l + n)) (m - l) :=
    mem_pathSet.mpr ⟨0, Nat.zero_le _, by rw [Nat.add_zero, hyr]⟩
  have onPath1 : ∀ i ∈ s, IsBoundary ends (vertsOf y p) i → c i = δ →
      Incident ends i (x (l + 0)) := by
    intro i hi hbi hci
    have h1 := KempeClosed.mem_of_reachable hPC1 hstartP
      (chain_contains_defective hloop hmax hc1 hT1 hr (by rw [hyr]; exact (missX _ hlX γ₂).mpr hγ₂)
        (fun j h2 hj h => by
          rw [fixX _ (treeFirst j h2 hj)] at h
          rcases hused j h2 hj with h' | h'
          · exact hγ₂a (h.symm.trans h')
          · exact hγ₂b (h.symm.trans h'))
        hδX1 hi hbi (hcδ hci))
    have h2 := (hPC1 i hi (Or.inr (hcδ hci))).mp h1
    exact incident_start_of_boundary hbi h1 h2 (fun n h1 h2 => hlout (l + n) (by omega) (by omega))
  exact hc1 i₁ hi₁s i₂ hi₂s h12 ⟨_, onPath1 i₁ hi₁s hb₁ hc₁, onPath1 i₂ hi₂s hb₂ hc₂⟩
    ((hcδ hc₁).trans (hcδ hc₂).symm)
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ} {e : ι}
  {c : ι → Fin k}
def path5V (v0 v1 v2 v3 v4 : V) : ℕ → V := fun n =>
  if n = 0 then v0 else if n = 1 then v1 else if n = 2 then v2 else if n = 3 then v3 else v4
def path5E (e j2 j3 j4 : ι) : ℕ → ι := fun n =>
  if n ≤ 1 then e else if n = 2 then j2 else if n = 3 then j3 else j4
theorem isTT_path5 {v0 v1 v2 v3 v4 : V} {j2 j3 j4 : ι} {A B : Fin k}
    (hd : [v0, v1, v2, v3, v4].Nodup) (he : Joins ends e v0 v1)
    (h2 : j2 ∈ s) (h3 : j3 ∈ s) (h4 : j4 ∈ s)
    (J2 : Joins ends j2 v2 v1) (J3 : Joins ends j3 v3 v2) (J4 : Joins ends j4 v4 v3)
    (c2 : c j2 = A) (c3 : c j3 = B) (c4 : c j4 = A)
    (hA : Misses ends s c v0 A) (hB : Misses ends s c v1 B) :
    IsTT ends s c e (path5V v0 v1 v2 v3 v4) (path5E e j2 j3 j4) 4 where
  one_le := by norm_num
  inj a ha b hb h := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false, not_or, List.nodup_nil, and_true] at hd
    obtain ⟨⟨d01, d02, d03, d04⟩, ⟨d12, d13, d14⟩, ⟨d23, d24⟩, d34⟩ := hd
    interval_cases a <;> interval_cases b <;> simp [path5V] at h <;>
      first | rfl | (exfalso; tauto) | (exfalso; exact absurd h.symm (by tauto))
  first := by simp [path5E]
  first_joins := by simpa [path5V] using he
  mem j h2' hj := by
    interval_cases j <;> simp [path5E, h2, h3, h4]
  joins j h2' hj := by
    interval_cases j
    · exact ⟨1, by norm_num, by simpa [path5V, path5E] using J2⟩
    · exact ⟨2, by norm_num, by simpa [path5V, path5E] using J3⟩
    · exact ⟨3, by norm_num, by simpa [path5V, path5E] using J4⟩
  col j h2' hj := by
    interval_cases j
    · exact ⟨0, by norm_num, by simpa [path5V, path5E, c2] using hA⟩
    · exact ⟨1, by norm_num, by simpa [path5V, path5E, c3] using hB⟩
    · exact ⟨0, by norm_num, by simpa [path5V, path5E, c4] using hA⟩
theorem isTT_path3 {v0 v1 v2 : V} {j2 : ι} (hd : [v0, v1, v2].Nodup)
    (he : Joins ends e v0 v1) (h2 : j2 ∈ s) (J2 : Joins ends j2 v2 v1)
    (hA : Misses ends s c v0 (c j2)) :
    IsTT ends s c e (path5V v0 v1 v2 v2 v2) (path5E e j2 j2 j2) 2 where
  one_le := by norm_num
  inj a ha b hb h := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false, not_or, List.nodup_nil, and_true] at hd
    obtain ⟨⟨d01, d02⟩, d12⟩ := hd
    interval_cases a <;> interval_cases b <;> simp [path5V] at h <;>
      first | rfl | (exfalso; tauto) | (exfalso; exact absurd h.symm (by tauto))
  first := by simp [path5E]
  first_joins := by simpa [path5V] using he
  mem j h2' hj := by
    interval_cases j; simp [path5E, h2]
  joins j h2' hj := by
    interval_cases j
    exact ⟨1, by norm_num, by simpa [path5V, path5E] using J2⟩
  col j h2' hj := by
    interval_cases j
    exact ⟨0, by norm_num, by simpa [path5V, path5E] using hA⟩
theorem joins_eq_of_col (hc : ProperOn ends s c) {i i' : ι} (hi : i ∈ s) (hi' : i' ∈ s)
    (hcol : c i = c i') {v w w' : V} (hJ : Joins ends i v w) (hJ' : Joins ends i' v w') :
    i = i' ∧ w = w' := by
  by_cases h : i = i'
  · subst h; exact ⟨rfl, hJ.eq_right hJ'⟩
  · exact absurd hcol (hc i hi i' hi' h ⟨v, hJ.incident_left, hJ'.incident_left⟩)
theorem exists_partner (hloop : ∀ i, (ends i).1 ≠ (ends i).2) {X : Finset V}
    (hcl : Closed ends s c X) {a : Fin k} {x0 v : V} (hx0 : x0 ∈ X)
    (ha : Misses ends s c x0 a) (hv : v ∈ X) (hva : ¬ Misses ends s c v a) :
    ∃ i ∈ s, c i = a ∧ ∃ w ∈ X, Joins ends i v w ∧ w ≠ v ∧ w ≠ x0 := by
  unfold Misses at hva
  push Not at hva
  obtain ⟨i, hi, hiv, hca⟩ := hva
  have key : ∃ w, Joins ends i v w := by
    rcases hiv with h | h
    · exact ⟨(ends i).2, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨(ends i).1, Or.inr ⟨rfl, h⟩⟩
  obtain ⟨w, hJ⟩ := key
  have hwX : w ∈ X := by
    by_contra hw
    have hb : IsBoundary ends X i := by
      rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · left; exact ⟨e1 ▸ hv, e2 ▸ hw⟩
      · right; exact ⟨e1 ▸ hw, e2 ▸ hv⟩
    exact hcl i hi hb x0 hx0 (by rw [hca]; exact ha)
  refine ⟨i, hi, hca, w, hwX, hJ, fun h => ?_, fun h => ?_⟩
  · subst h
    rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> exact hloop i (e1.trans e2.symm)
  · subst h
    exact ha i hi hJ.incident_right hca
theorem IsTT.subset_of_closed {y y' : ℕ → V} {f f' : ℕ → ι} {p p' : ℕ}
    (hT : IsTT ends s c e y f p) (hcl : Closed ends s c (vertsOf y p))
    (hT' : IsTT ends s c e y' f' p') : ∀ n ≤ p', y' n ∈ vertsOf y p := by
  have hends : (ends e).1 ∈ vertsOf y p ∧ (ends e).2 ∈ vertsOf y p := by
    rcases hT.first_joins with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨h0 ▸ mem_vertsOf_self (Nat.zero_le _), h1 ▸ mem_vertsOf_self hT.one_le⟩
    · exact ⟨h0 ▸ mem_vertsOf_self hT.one_le, h1 ▸ mem_vertsOf_self (Nat.zero_le _)⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hn2 : n ≤ 1
    · have hinc : Incident ends e (y' n) := by
        interval_cases n
        · exact hT'.first_joins.incident_left
        · exact hT'.first_joins.incident_right
      rcases hinc with h | h
      · exact h ▸ hends.1
      · exact h ▸ hends.2
    · by_contra hout
      obtain ⟨r, hr, hJ⟩ := hT'.joins n (by omega) hn
      obtain ⟨l, hl, hm⟩ := hT'.col n (by omega) hn
      have hb : IsBoundary ends (vertsOf y p) (f' n) := by
        rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · right; exact ⟨e1 ▸ hout, e2 ▸ ih r hr (by omega)⟩
        · left; exact ⟨e1 ▸ ih r hr (by omega), e2 ▸ hout⟩
      exact hcl _ (hT'.mem n (by omega) hn) hb _ (ih l hl (by omega)) hm
theorem eq_of_card_five {X : Finset V} (hX : X.card = 5) {d0 d1 d2 d3 d4 z : V}
    (hd : [d0, d1, d2, d3, d4].Nodup) (h0 : d0 ∈ X) (h1 : d1 ∈ X) (h2 : d2 ∈ X) (h3 : d3 ∈ X)
    (h4 : d4 ∈ X) (hz : z ∈ X) : z = d0 ∨ z = d1 ∨ z = d2 ∨ z = d3 ∨ z = d4 := by
  by_contra hne
  have hl : [z, d0, d1, d2, d3, d4].Nodup := by
    refine List.nodup_cons.mpr ⟨?_, hd⟩
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    exact hne
  have hsub : [z, d0, d1, d2, d3, d4].toFinset ⊆ X := by
    intro w hw
    simp only [List.mem_toFinset, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have := card_le_card hsub
  rw [List.toFinset_card_of_nodup hl] at this
  simp at this
  omega
theorem odd_card_of_closed (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hc : ProperOn ends s c)
    {X : Finset V} (hcl : Closed ends s c X) (hel : Elementary ends s c X) {x0 : V}
    (hx0 : x0 ∈ X) {a : Fin k} (ha : Misses ends s c x0 a) : Odd X.card := by
  have h := card_eq_colour hloop hc X a
  have hM : (X.filter fun x => Misses ends s c x a) = {x0} := by
    ext x
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hx, hm⟩
      by_contra hne
      exact hel x hx x0 hx0 hne a hm ha
    · rintro rfl; exact ⟨hx0, ha⟩
  have hB : (s.filter fun i => IsBoundary ends X i ∧ c i = a) = ∅ := by
    rw [filter_eq_empty_iff]
    rintro i hi ⟨hb, hca⟩
    exact hcl i hi hb x0 hx0 (by rw [hca]; exact ha)
  rw [hM, hB, card_singleton, card_empty] at h
  exact ⟨((edgesIn ends s X).filter fun i => c i = a).card, by omega⟩
variable [Fintype V] [Fintype ι]
theorem no_path5_tree (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hρ : DensityLe ends k) (hno : NoExt ends s e k)
    (he : e ∉ s) (hc : ProperOn ends s c) (hmax : MaxOrder ends s e k 4)
    {v0 v1 v2 v3 v4 : V} {j2 j3 j4 : ι} {A B : Fin k}
    (hd : [v0, v1, v2, v3, v4].Nodup) (hJe : Joins ends e v0 v1)
    (h2 : j2 ∈ s) (h3 : j3 ∈ s) (h4 : j4 ∈ s)
    (J2 : Joins ends j2 v2 v1) (J3 : Joins ends j3 v3 v2) (J4 : Joins ends j4 v4 v3)
    (c2 : c j2 = A) (c3 : c j3 = B) (c4 : c j4 = A)
    (hA : Misses ends s c v0 A) (hB : Misses ends s c v1 B) : False := by
  have hT := isTT_path5 hd hJe h2 h3 h4 J2 J3 J4 c2 c3 c4 hA hB
  refine no_two_colour_max_tree hloop hdeg hρ hno he hc hT hmax (a := A) (b := B)
    (by simpa [path5V] using hA) (by simpa [path5V] using hB) (fun j h2' hj => ?_)
  interval_cases j
  · left; simpa [path5E] using c2
  · right; simpa [path5E] using c3
  · left; simpa [path5E] using c4
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ} {e : ι}
  {c : ι → Fin k}
theorem nodup5 {d0 d1 d2 d3 d4 : V} (h01 : d0 ≠ d1) (h02 : d0 ≠ d2) (h03 : d0 ≠ d3)
    (h04 : d0 ≠ d4) (h12 : d1 ≠ d2) (h13 : d1 ≠ d3) (h14 : d1 ≠ d4) (h23 : d2 ≠ d3)
    (h24 : d2 ≠ d4) (h34 : d3 ≠ d4) : [d0, d1, d2, d3, d4].Nodup := by
  simp [h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]
theorem nodup3 {d0 d1 d2 : V} (h01 : d0 ≠ d1) (h02 : d0 ≠ d2) (h12 : d1 ≠ d2) :
    [d0, d1, d2].Nodup := by
  simp [h01, h02, h12]
noncomputable def rotCol (c : ι → Fin k) (e i2 : ι) (a b : Fin k) : ι → Fin k :=
  Function.update (Function.update c e b) i2 a
theorem rotCol_e {i2 : ι} {a b : Fin k} (h : e ≠ i2) : rotCol c e i2 a b e = b := by
  simp [rotCol, h]
theorem rotCol_i2 {i2 : ι} {a b : Fin k} : rotCol c e i2 a b i2 = a := by
  simp [rotCol]
theorem rotCol_other {i2 j : ι} {a b : Fin k} (h1 : j ≠ e) (h2 : j ≠ i2) :
    rotCol c e i2 a b j = c j := by
  simp [rotCol, h1, h2]
theorem noExt_erase (hno : NoExt ends s e k) {e' : ι} (he' : e' ∈ insert e s) :
    NoExt ends ((insert e s).erase e') e' k := by
  unfold NoExt at *
  rwa [insert_erase he']
theorem mem_rot' {i1 j : ι} (hj : j ∈ (insert e s).erase i1) : j ≠ i1 ∧ (j = e ∨ j ∈ s) := by
  simp only [mem_erase, mem_insert] at hj
  exact hj
section rotation
variable (hc : ProperOn ends s c) (he : e ∉ s) {i1 i2 : ι} (hi1 : i1 ∈ s) (hi2 : i2 ∈ s)
  {y0 y1 w : V} {a b : Fin k} (hJe : Joins ends e y0 y1) (hJ1 : Joins ends i1 y1 w)
  (hJ2 : Joins ends i2 w y0) (hc1 : c i1 = a) (hc2 : c i2 = b) (ha : Misses ends s c y0 a)
  (hb : Misses ends s c y1 b)
include hc he hi1 hi2 hJe hJ1 hJ2 hc1 hc2 ha hb
theorem rot_side (hab : a ≠ b) {j j' : ι} (hj : j = e ∨ j = i2) (hj's : j' ∈ s) (hj'1 : j' ≠ i1)
    (hj'2 : j' ≠ i2) {v : V} (hjv : Incident ends j v) (hj'v : Incident ends j' v) :
    rotCol c e i2 a b j ≠ c j' := by
  have he2 : e ≠ i2 := fun h => he (h ▸ hi2)
  rcases hj with rfl | rfl
  · rw [rotCol_e he2]
    rcases hJe.eq_or_eq_of_incident hjv with rfl | rfl
    · intro h
      exact hc j' hj's i2 hi2 hj'2 ⟨_, hj'v, hJ2.incident_right⟩ (h.symm.trans hc2.symm)
    · exact fun h => hb j' hj's hj'v h.symm
  · rw [rotCol_i2]
    rcases hJ2.eq_or_eq_of_incident hjv with rfl | rfl
    · intro h
      exact hc j' hj's i1 hi1 hj'1 ⟨_, hj'v, hJ1.incident_right⟩ (h.symm.trans hc1.symm)
    · exact fun h => ha j' hj's hj'v h.symm
theorem rot_proper (hab : a ≠ b) : ProperOn ends ((insert e s).erase i1) (rotCol c e i2 a b) := by
  have he2 : e ≠ i2 := fun h => he (h ▸ hi2)
  intro j hj j' hj' hne ⟨v, hjv, hj'v⟩
  obtain ⟨hj1, hjs⟩ := mem_rot' hj
  obtain ⟨hj'1, hj's⟩ := mem_rot' hj'
  by_cases hA : j = e ∨ j = i2 <;> by_cases hB : j' = e ∨ j' = i2
  · rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact absurd rfl hne
    · rw [rotCol_e he2, rotCol_i2]; exact hab.symm
    · rw [rotCol_e he2, rotCol_i2]; exact hab
    · exact absurd rfl hne
  · push Not at hB
    have hj's' : j' ∈ s := hj's.resolve_left hB.1
    rw [rotCol_other hB.1 hB.2]
    exact rot_side hc he hi1 hi2 hJe hJ1 hJ2 hc1 hc2 ha hb hab hA hj's' hj'1 hB.2 hjv hj'v
  · push Not at hA
    have hjs' : j ∈ s := hjs.resolve_left hA.1
    rw [rotCol_other hA.1 hA.2]
    exact fun h => rot_side hc he hi1 hi2 hJe hJ1 hJ2 hc1 hc2 ha hb hab hB hjs' hj1 hA.2 hj'v hjv
      h.symm
  · push Not at hA hB
    rw [rotCol_other hA.1 hA.2, rotCol_other hB.1 hB.2]
    exact hc j (hjs.resolve_left hA.1) j' (hj's.resolve_left hB.1) hne ⟨v, hjv, hj'v⟩
theorem rot_misses_ne {v : V} {μ : Fin k} (hm : Misses ends s c v μ) (hμa : μ ≠ a)
    (hμb : μ ≠ b) : Misses ends ((insert e s).erase i1) (rotCol c e i2 a b) v μ := by
  have he2 : e ≠ i2 := fun h => he (h ▸ hi2)
  intro j hj hjv
  obtain ⟨-, hjs⟩ := mem_rot' hj
  by_cases h1 : j = e
  · subst h1; rw [rotCol_e he2]; exact hμb.symm
  by_cases h2 : j = i2
  · subst h2; rw [rotCol_i2]; exact hμa.symm
  rw [rotCol_other h1 h2]
  exact hm j (hjs.resolve_left h1) hjv
theorem rot_misses_y1 (hab : a ≠ b) (hy1w : y1 ≠ w) (hy10 : y1 ≠ y0) :
    Misses ends ((insert e s).erase i1) (rotCol c e i2 a b) y1 a := by
  have he2 : e ≠ i2 := fun h => he (h ▸ hi2)
  intro j hj hjv
  obtain ⟨hj1, hjs⟩ := mem_rot' hj
  by_cases h1 : j = e
  · subst h1; rw [rotCol_e he2]; exact hab.symm
  by_cases h2 : j = i2
  · subst h2
    rcases hJ2.eq_or_eq_of_incident hjv with h | h
    · exact absurd h hy1w
    · exact absurd h hy10
  rw [rotCol_other h1 h2]
  intro h
  exact hc j (hjs.resolve_left h1) i1 hi1 hj1 ⟨y1, hjv, hJ1.incident_left⟩ (h.trans hc1.symm)
end rotation
variable [Fintype V] [Fintype ι]
theorem gamma_pairs (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hc : ProperOn ends s c)
    {X : Finset V} (hcl : Closed ends s c X) (hel : Elementary ends s c X) {t0 p q u : V}
    {i : ι} (hi : i ∈ s) (ht0 : t0 ∈ X) (hp : p ∈ X) (hq : q ∈ X) (hpt : p ≠ t0)
    (hqt : q ≠ t0) (hpq : p ≠ q) (hγ : Misses ends s c t0 (c i))
    (hJ : Joins ends i p u ∨ Joins ends i q u) (hup : u ≠ p) (huq : u ≠ q) :
    ∃ iP ∈ s, c iP = c i ∧ ∃ uP ∈ X, Joins ends iP p uP ∧
      ∃ iQ ∈ s, c iQ = c i ∧ ∃ uQ ∈ X, Joins ends iQ q uQ ∧
        uP ≠ t0 ∧ uP ≠ p ∧ uP ≠ q ∧ uQ ≠ t0 ∧ uQ ≠ p ∧ uQ ≠ q ∧ uP ≠ uQ := by
  obtain ⟨iP, hiP, hcP, uP, huP, hJP, hPp, hPt⟩ :=
    exists_partner hloop hcl ht0 hγ hp (fun h => hel _ ht0 _ hp (Ne.symm hpt) _ hγ h)
  obtain ⟨iQ, hiQ, hcQ, uQ, huQ, hJQ, hQq, hQt⟩ :=
    exists_partner hloop hcl ht0 hγ hq (fun h => hel _ ht0 _ hq (Ne.symm hqt) _ hγ h)
  have hPq : uP ≠ q := by
    intro h
    subst h
    rcases hJ with h | h
    · exact huq (joins_eq_of_col hc hiP hi hcP hJP h).2.symm
    · exact hup (joins_eq_of_col hc hiP hi hcP hJP.symm h).2.symm
  have hQp : uQ ≠ p := by
    intro h
    have hJQ' : Joins ends iQ q p := h ▸ hJQ
    rcases hJ with h' | h'
    · exact huq (joins_eq_of_col hc hiQ hi hcQ hJQ'.symm h').2.symm
    · exact hup (joins_eq_of_col hc hiQ hi hcQ hJQ' h').2.symm
  have hPQ : uP ≠ uQ := by
    intro h
    subst h
    exact hpq (joins_eq_of_col hc hiP hiQ (hcP.trans hcQ.symm) hJP.symm hJQ.symm).2
  exact ⟨iP, hiP, hcP, uP, huP, hJP, iQ, hiQ, hcQ, uQ, huQ, hJQ, hPt, hPp, hPq, hQt, hQp, hQq,
    hPQ⟩
theorem no_max_tree_four (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hρ : DensityLe ends k) (hno : NoExt ends s e k)
    (he : e ∉ s) (hc : ProperOn ends s c) {y : ℕ → V} {f : ℕ → ι}
    (hT : IsTT ends s c e y f 4)
    (hmaxAll : ∀ e' ∈ insert e s, MaxOrder ends ((insert e s).erase e') e' k 4) : False := by
  have hmax : MaxOrder ends s e k 4 := by
    have := hmaxAll e (mem_insert_self e s)
    rwa [erase_insert he] at this
  have hcl := closed_of_max hmax hc hT
  have hel := (tashkinov hloop hdeg hno he hc hT).elementary
  have hcard : (vertsOf y 4).card = 5 := hT.card_vertsOf
  have hy0 : y 0 ∈ vertsOf y 4 := mem_vertsOf_self (Nat.zero_le _)
  have hy1 : y 1 ∈ vertsOf y 4 := mem_vertsOf_self (by norm_num)
  have h01 : y 0 ≠ y 1 := fun h => by
    have := hT.inj 0 (by norm_num) 1 (by norm_num) h
    omega
  have hJe : Joins ends e (y 0) (y 1) := hT.first_joins
  obtain ⟨a, ha⟩ := exists_misses hdeg s c (y 0)
  obtain ⟨b, hb⟩ := exists_misses hdeg s c (y 1)
  have hab : a ≠ b := fun h => hel _ hy0 _ hy1 h01 a ha (by rw [h]; exact hb)
  have nm : ∀ {x0 v : V} {μ : Fin k}, x0 ∈ vertsOf y 4 → v ∈ vertsOf y 4 → v ≠ x0 →
      Misses ends s c x0 μ → ¬ Misses ends s c v μ :=
    fun hx0 hv hne hm hm' => hel _ hx0 _ hv (Ne.symm hne) _ hm hm'
  obtain ⟨i1, hi1, hc1, v1, hv1, hJ1, hv1y1, hv1y0⟩ :=
    exists_partner hloop hcl hy0 ha hy1 (nm hy0 hy1 h01.symm ha)
  obtain ⟨i2, hi2, hc2, v2, hv2, hJ2, hv2v1, hv2y1⟩ :=
    exists_partner hloop hcl hy1 hb hv1 (nm hy1 hv1 hv1y1 hb)
  by_cases hv2y0 : v2 ≠ y 0
  ·
    obtain ⟨i3, hi3, hc3, v3, hv3, hJ3, hv3v2, hv3y0⟩ :=
      exists_partner hloop hcl hy0 ha hv2 (nm hy0 hv2 hv2y0 ha)
    have hv3y1 : v3 ≠ y 1 := fun h => hv2v1
      (joins_eq_of_col (v := y 1) hc hi3 hi1 (hc3.trans hc1.symm)
        (by rw [← h]; exact hJ3.symm) hJ1).2
    have hv3v1 : v3 ≠ v1 := fun h => hv2y1
      (joins_eq_of_col (v := v1) hc hi3 hi1 (hc3.trans hc1.symm)
        (by rw [← h]; exact hJ3.symm) hJ1.symm).2
    exact no_path5_tree hloop hdeg hρ hno he hc hmax
      (nodup5 h01 (Ne.symm hv1y0) (Ne.symm hv2y0) (Ne.symm hv3y0) (Ne.symm hv1y1)
        (Ne.symm hv2y1) (Ne.symm hv3y1) (Ne.symm hv2v1) (Ne.symm hv3v1) (Ne.symm hv3v2))
      hJe hi1 hi2 hi3 hJ1.symm hJ2.symm hJ3.symm hc1 hc2 hc3 ha hb
  push Not at hv2y0
  subst hv2y0
  set w := v1 with hw
  have hT3 := isTT_path3 (c := c) (nodup3 h01 (Ne.symm hv1y0) (Ne.symm hv1y1)) hJe hi1 hJ1.symm
    (by rw [hc1]; exact ha)
  have mem3 : ∀ x, x ∈ vertsOf (path5V (y 0) (y 1) w w w) 2 ↔ x = y 0 ∨ x = y 1 ∨ x = w := by
    intro x
    rw [mem_vertsOf]
    constructor
    · rintro ⟨n, hn, rfl⟩
      interval_cases n <;> simp [path5V]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by norm_num, rfl⟩
      · exact ⟨1, by norm_num, rfl⟩
      · exact ⟨2, by norm_num, rfl⟩
  have hncl : ¬ Closed ends s c (vertsOf (path5V (y 0) (y 1) w w w) 2) := by
    intro h3
    have hsub := hT3.subset_of_closed h3 hT
    have : vertsOf y 4 ⊆ vertsOf (path5V (y 0) (y 1) w w w) 2 := fun x hx => by
      obtain ⟨n, hn, rfl⟩ := mem_vertsOf.mp hx
      exact hsub n hn
    have := card_le_card this
    rw [hcard, hT3.card_vertsOf] at this
    omega
  unfold Closed at hncl
  push Not at hncl
  obtain ⟨i, hi, hbi, t0, ht0, hγ⟩ := hncl
  have key : ∃ t1 u, Joins ends i t1 u ∧ (t1 = y 0 ∨ t1 = y 1 ∨ t1 = w) ∧
      ¬ (u = y 0 ∨ u = y 1 ∨ u = w) := by
    rcases hbi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, (mem3 _).mp h1, fun h => h2 ((mem3 _).mpr h)⟩
    · exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, (mem3 _).mp h2, fun h => h1 ((mem3 _).mpr h)⟩
  obtain ⟨t1, u, hJi, ht1, hu⟩ := key
  push Not at hu
  obtain ⟨hu0, hu1, huw⟩ := hu
  have hwX : w ∈ vertsOf y 4 := hv1
  have ht1X : t1 ∈ vertsOf y 4 := by
    rcases ht1 with rfl | rfl | rfl <;> assumption
  have ht0' := (mem3 _).mp ht0
  have ht0X : t0 ∈ vertsOf y 4 := by
    rcases ht0' with rfl | rfl | rfl <;> assumption
  have huX : u ∈ vertsOf y 4 := by
    by_contra huX
    have hb' : IsBoundary ends (vertsOf y 4) i := by
      rcases hJi with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · left; exact ⟨e1 ▸ ht1X, e2 ▸ huX⟩
      · right; exact ⟨e1 ▸ huX, e2 ▸ ht1X⟩
    exact hcl i hi hb' t0 ht0X hγ
  have ht1t0 : t1 ≠ t0 := fun h => hγ i hi (h ▸ hJi.incident_left) rfl
  have hw0 : w ≠ y 0 := hv1y0
  have hw1 : w ≠ y 1 := hv1y1
  have five : ∀ {uA uB : V}, uA ∈ vertsOf y 4 → uB ∈ vertsOf y 4 →
      [y 0, y 1, w, uA, uB].Nodup → ∀ z ∈ vertsOf y 4, z ≠ y 0 → z ≠ y 1 → z ≠ w → z ≠ uA →
        z = uB := by
    intro uA uB hA hB hd z hz h0 h1 h2 h3
    rcases eq_of_card_five hcard hd hy0 hy1 hwX hA hB hz with h | h | h | h | h
    · exact absurd h h0
    · exact absurd h h1
    · exact absurd h h2
    · exact absurd h h3
    · exact h
  rcases ht0' with rfl | rfl | rfl
  ·
    have hJ : Joins ends i (y 1) u ∨ Joins ends i w u := by
      rcases ht1 with rfl | rfl | rfl
      · exact absurd rfl ht1t0
      · exact Or.inl hJi
      · exact Or.inr hJi
    obtain ⟨iP, hiP, hcP, uA, huA, hJP, iQ, hiQ, hcQ, uB, huB, hJQ, hA0, hA1, hAw, hB0, hB1,
      hBw, hAB⟩ := gamma_pairs hloop hc hcl hel hi ht0X hy1 hwX h01.symm hw0 hw1.symm hγ hJ
        hu1 huw
    obtain ⟨ib, hib, hcb, z, hz, hJb, hzA, hz1⟩ :=
      exists_partner hloop hcl hy1 hb huA (nm hy1 huA hA1 hb)
    have hz0 : z ≠ y 0 := fun h => by
      subst h
      exact hAw (joins_eq_of_col hc hib hi2 (hcb.trans hc2.symm) hJb.symm hJ2.symm).2
    have hzw : z ≠ w := fun h => by
      subst h
      exact hA0 (joins_eq_of_col hc hib hi2 (hcb.trans hc2.symm) hJb.symm hJ2).2
    have hd : [y 0, y 1, w, uA, uB].Nodup :=
      nodup5 h01 hw0.symm hA0.symm hB0.symm hw1.symm hA1.symm hB1.symm hAw.symm hBw.symm hAB
    have hzB := five huA huB hd z hz hz0 hz1 hzw hzA
    subst hzB
    exact no_path5_tree hloop hdeg hρ hno he hc hmax
      (nodup5 h01 hA0.symm hB0.symm hw0.symm hA1.symm hB1.symm hw1.symm hAB hAw hBw)
      hJe hiP hib hiQ hJP.symm hJb.symm hJQ hcP hcb hcQ hγ hb
  ·
    have hJ : Joins ends i (y 0) u ∨ Joins ends i w u := by
      rcases ht1 with rfl | rfl | rfl
      · exact Or.inl hJi
      · exact absurd rfl ht1t0
      · exact Or.inr hJi
    obtain ⟨iP, hiP, hcP, uA, huA, hJP, iQ, hiQ, hcQ, uB, huB, hJQ, hA1, hA0, hAw, hB1, hB0,
      hBw, hAB⟩ := gamma_pairs hloop hc hcl hel hi ht0X hy0 hwX h01 hw1 hw0.symm hγ hJ
        hu0 huw
    obtain ⟨ia, hia, hca, z, hz, hJa, hzB, hz0⟩ :=
      exists_partner hloop hcl hy0 ha huB (nm hy0 huB hB0 ha)
    have hz1 : z ≠ y 1 := fun h => by
      subst h
      exact hBw (joins_eq_of_col hc hia hi1 (hca.trans hc1.symm) hJa.symm hJ1).2
    have hzw : z ≠ w := fun h => by
      subst h
      exact hB1 (joins_eq_of_col hc hia hi1 (hca.trans hc1.symm) hJa.symm hJ1.symm).2
    have hd : [y 0, y 1, w, uB, uA].Nodup :=
      nodup5 h01 hw0.symm hB0.symm hA0.symm hw1.symm hB1.symm hA1.symm hBw.symm hAw.symm hAB.symm
    have hzA := five huB huA hd z hz hz0 hz1 hzw hzB
    subst hzA
    exact no_path5_tree hloop hdeg hρ hno he hc hmax
      (nodup5 h01 hw0.symm hB0.symm hA0.symm hw1.symm hB1.symm hA1.symm hBw.symm hAw.symm
        hAB.symm)
      hJe hi1 hiQ hia hJ1.symm hJQ.symm hJa.symm hc1 hcQ hca ha hγ
  ·
    have hJ : Joins ends i (y 0) u ∨ Joins ends i (y 1) u := by
      rcases ht1 with rfl | rfl | rfl
      · exact Or.inl hJi
      · exact Or.inr hJi
      · exact absurd rfl ht1t0
    obtain ⟨iP, hiP, hcP, uA, huA, hJP, iQ, hiQ, hcQ, uB, huB, hJQ, hAw, hA0, hA1, hBw, hB0,
      hB1, hAB⟩ := gamma_pairs hloop hc hcl hel hi ht0X hy0 hy1 hw0.symm hw1.symm h01 hγ hJ
        hu0 hu1
    obtain ⟨ia, hia, hca, z, hz, hJa, hzB, hz0⟩ :=
      exists_partner hloop hcl hy0 ha huB (nm hy0 huB hB0 ha)
    have hz1 : z ≠ y 1 := fun h => by
      subst h
      exact hBw (joins_eq_of_col hc hia hi1 (hca.trans hc1.symm) hJa.symm hJ1).2
    have hzw : z ≠ w := fun h => by
      subst h
      exact hB1 (joins_eq_of_col hc hia hi1 (hca.trans hc1.symm) hJa.symm hJ1.symm).2
    have hd : [y 0, y 1, w, uB, uA].Nodup :=
      nodup5 h01 hw0.symm hB0.symm hA0.symm hw1.symm hB1.symm hA1.symm hBw.symm hAw.symm hAB.symm
    have hzA := five huB huA hd z hz hz0 hz1 hzw hzB
    subst hzA
    have hγa : c i ≠ a := fun h => hel _ hwX _ hy0 hw0 a (by rw [← h]; exact hγ) ha
    have hγb : c i ≠ b := fun h => hel _ hwX _ hy1 hw1 b (by rw [← h]; exact hγ) hb
    have he2 : e ≠ i2 := fun h => he (h ▸ hi2)
    have hi1E : i1 ∈ insert e s := mem_insert_of_mem hi1
    have hc' := rot_proper hc he hi1 hi2 hJe hJ1 hJ2 hc1 hc2 ha hb hab
    have hno' := noExt_erase hno hi1E
    have hi1' : i1 ∉ (insert e s).erase i1 := notMem_erase i1 _
    have hmax' := hmaxAll i1 hi1E
    have memS : ∀ {j}, j ∈ s → j ≠ i1 → j ∈ (insert e s).erase i1 := fun hj h1 =>
      mem_erase.mpr ⟨h1, mem_insert_of_mem hj⟩
    have neE : ∀ {j}, j ∈ s → j ≠ e := fun hj h => he (h ▸ hj)
    have hQ1 : iQ ≠ i1 := fun h => hγa (by rw [← hcQ, h, hc1])
    have hP1 : iP ≠ i1 := fun h => hγa (by rw [← hcP, h, hc1])
    have ha1 : ia ≠ i1 := by
      intro h
      subst h
      rcases hJ1.eq_or_eq_of_incident hJa.incident_left with h | h
      · exact hB1 h
      · exact hBw h
    have hQ2 : iQ ≠ i2 := fun h => hγb (by rw [← hcQ, h, hc2])
    have hP2 : iP ≠ i2 := fun h => hγb (by rw [← hcP, h, hc2])
    have ha2 : ia ≠ i2 := fun h => hab (by rw [← hca, h, hc2])
    exact no_path5_tree (s := (insert e s).erase i1) (e := i1) (c := rotCol c e i2 a b)
      hloop hdeg hρ hno' hi1' hc' hmax'
      (nodup5 hw1 hBw.symm hAw.symm hw0 hB1.symm hA1.symm h01.symm hAB.symm hB0 hA0)
      hJ1.symm (memS hiQ hQ1) (memS hia ha1) (memS hiP hP1) hJQ.symm hJa.symm hJP
      (by rw [rotCol_other (neE hiQ) hQ2]; exact hcQ)
      (by rw [rotCol_other (neE hia) ha2]; exact hca)
      (by rw [rotCol_other (neE hiP) hP2]; exact hcP)
      (rot_misses_ne hc he hi1 hi2 hJe hJ1 hJ2 hc1 hc2 ha hb hγ hγa hγb)
      (rot_misses_y1 hc he hi1 hi2 hJe hJ1 hJ2 hc1 hc2 ha hb hab hw1.symm h01.symm)
theorem exists_tt_ge_six (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hρ : DensityLe ends k) (hno : NoExt ends s e k)
    (he : e ∉ s) (hc : ProperOn ends s c) :
    ∃ e' ∈ insert e s, ∃ c' : ι → Fin k, ProperOn ends ((insert e s).erase e') c' ∧
      ∃ (y : ℕ → V) (f : ℕ → ι) (p : ℕ), IsTT ends ((insert e s).erase e') c' e' y f p ∧
        6 ≤ p := by
  set E := insert e s with hE
  let Q : ℕ → Prop := fun p => ∃ e' ∈ E, ∃ c' : ι → Fin k, ProperOn ends (E.erase e') c' ∧
    ∃ (y : ℕ → V) (f : ℕ → ι), IsTT ends (E.erase e') c' e' y f p
  have hbound : ∀ p, Q p → p < Fintype.card V := by
    rintro p ⟨e', -, c', -, y, f, hT⟩
    have := card_le_univ (vertsOf y p)
    rw [hT.card_vertsOf] at this
    omega
  have hQ1 : Q 1 := ⟨e, mem_insert_self e s, c, by rw [hE, erase_insert he]; exact hc, _, _,
    by rw [hE, erase_insert he]; exact isTT_one hloop he c⟩
  have hV : 1 ≤ Fintype.card V := by have := hbound 1 hQ1; omega
  set M := Nat.findGreatest Q (Fintype.card V) with hMdef
  have hM : Q M := Nat.findGreatest_spec (P := Q) hV hQ1
  have hMmax : ∀ p, Q p → p ≤ M := fun p hp =>
    Nat.le_findGreatest (P := Q) (hbound p hp).le hp
  by_contra hlt
  have hM6 : M < 6 := by
    by_contra h6
    obtain ⟨e', he', c', hc', y, f, hT⟩ := hM
    exact hlt ⟨e', he', c', hc', y, f, M, hT, by omega⟩
  have maxOf : ∀ e' ∈ E, MaxOrder ends (E.erase e') e' k M := by
    intro e' he' c' y f p hc' hT
    exact hMmax p ⟨e', he', c', hc', y, f, hT⟩
  obtain ⟨e', he', c', hc', y, f, hT⟩ := hM
  have hno' := noExt_erase hno he'
  have he'' : e' ∉ E.erase e' := notMem_erase e' E
  have hcl := closed_of_max (maxOf e' he') hc' hT
  have hel := (tashkinov hloop hdeg hno' he'' hc' hT).elementary
  obtain ⟨a, ha⟩ := exists_misses hdeg (E.erase e') c' (y 0)
  have hodd := odd_card_of_closed hloop hc' hcl hel (mem_vertsOf_self (Nat.zero_le _)) ha
  rw [hT.card_vertsOf] at hodd
  have hM1 := hT.one_le
  have hEE : insert e' (E.erase e') = E := insert_erase he'
  have hM24 : M = 2 ∨ M = 4 := by
    obtain ⟨r, hr⟩ := hodd
    omega
  rcases hM24 with h2 | h4
  ·
    rw [h2] at hT
    have hmax2 : MaxOrder ends (E.erase e') e' k 2 := h2 ▸ maxOf e' he'
    obtain ⟨l, hl, hm⟩ := hT.col 2 le_rfl le_rfl
    obtain ⟨b, hb⟩ := exists_misses hdeg (E.erase e') c' (y 1)
    interval_cases l
    · exact no_two_colour_max_tree hloop hdeg hρ hno' he'' hc' hT hmax2 hm hb
        (fun j h2' hj => by interval_cases j; left; rfl)
    · exact no_two_colour_max_tree hloop hdeg hρ hno' he'' hc' hT hmax2 ha hm
        (fun j h2' hj => by interval_cases j; right; rfl)
  · rw [h4] at hT
    refine no_max_tree_four hloop hdeg hρ hno' he'' hc' hT (fun e'' he''' => ?_)
    rw [hEE] at he''' ⊢
    exact h4 ▸ maxOf e'' he'''
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {e : ι} {c : ι → Fin k}
noncomputable def grow (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (X : Finset V) :
    Finset V :=
  X ∪ univ.filter fun v => ∃ i ∈ s, ∃ u ∈ X, Joins ends i v u ∧ ∃ w ∈ X, Misses ends s c w (c i)
noncomputable def layer (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (U : Finset V) :
    ℕ → Finset V
  | 0 => U
  | m + 1 => grow ends s c (layer ends s c U m)
noncomputable def clo (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (U : Finset V) :
    Finset V :=
  layer ends s c U (Fintype.card V)
theorem mem_grow {X : Finset V} {v : V} :
    v ∈ grow ends s c X ↔
      v ∈ X ∨ ∃ i ∈ s, ∃ u ∈ X, Joins ends i v u ∧ ∃ w ∈ X, Misses ends s c w (c i) := by
  simp [grow]
theorem subset_grow (X : Finset V) : X ⊆ grow ends s c X := fun _ h => mem_grow.mpr (Or.inl h)
theorem grow_mono {X Y : Finset V} (h : X ⊆ Y) : grow ends s c X ⊆ grow ends s c Y := by
  intro v hv
  rcases mem_grow.mp hv with hv | ⟨i, hi, u, hu, hJ, w, hw, hm⟩
  · exact mem_grow.mpr (Or.inl (h hv))
  · exact mem_grow.mpr (Or.inr ⟨i, hi, u, h hu, hJ, w, h hw, hm⟩)
theorem grow_subset_of_closed {X : Finset V} (hX : Closed ends s c X) : grow ends s c X ⊆ X := by
  intro v hv
  rcases mem_grow.mp hv with hv | ⟨i, hi, u, hu, hJ, w, hw, hm⟩
  · exact hv
  · by_contra hvX
    have hb : IsBoundary ends X i := by
      unfold IsBoundary
      rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; rw [h1, h2]; exact ⟨hvX, hu⟩
      · left; rw [h1, h2]; exact ⟨hu, hvX⟩
    exact hX i hi hb w hw hm
theorem closed_of_grow_subset {X : Finset V} (h : grow ends s c X ⊆ X) : Closed ends s c X := by
  intro i hi hb w hw hm
  unfold IsBoundary at hb
  rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 (h (mem_grow.mpr (Or.inr ⟨i, hi, _, h1, Or.inr ⟨rfl, rfl⟩, w, hw, hm⟩)))
  · exact h1 (h (mem_grow.mpr (Or.inr ⟨i, hi, _, h2, Or.inl ⟨rfl, rfl⟩, w, hw, hm⟩)))
theorem layer_succ (U : Finset V) (m : ℕ) :
    layer ends s c U (m + 1) = grow ends s c (layer ends s c U m) := rfl
theorem layer_mono (U : Finset V) {m m' : ℕ} (h : m ≤ m') :
    layer ends s c U m ⊆ layer ends s c U m' := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (subset_grow _)
theorem subset_layer (U : Finset V) (m : ℕ) : U ⊆ layer ends s c U m :=
  layer_mono U (Nat.zero_le m)
theorem layer_subset_of_closed {U W : Finset V} (hW : Closed ends s c W) (hUW : U ⊆ W) (m : ℕ) :
    layer ends s c U m ⊆ W := by
  induction m with
  | zero => exact hUW
  | succ m ih => exact (grow_mono ih).trans (grow_subset_of_closed hW)
theorem layer_stable {U : Finset V} {m : ℕ} (h : layer ends s c U (m + 1) = layer ends s c U m) :
    ∀ m' ≥ m, layer ends s c U m' = layer ends s c U m := by
  intro m' hm'
  induction hm' with
  | refl => rfl
  | step _ ih => rw [layer_succ, ih, ← layer_succ, h]
theorem card_layer_ge {U : Finset V} {m : ℕ}
    (h : ∀ m' < m, layer ends s c U m' ⊂ layer ends s c U (m' + 1)) :
    m ≤ (layer ends s c U m).card := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have := card_lt_card (h m (Nat.lt_succ_self m))
    have := ih fun m' hm' => h m' (by omega)
    omega
theorem clo_closed (U : Finset V) : Closed ends s c (clo ends s c U) := by
  apply closed_of_grow_subset
  by_contra hne
  have hss : clo ends s c U ⊂ grow ends s c (clo ends s c U) :=
    ssubset_of_subset_of_ne (subset_grow _) (fun h => hne (h ▸ Subset.rfl))
  have hall : ∀ m' < Fintype.card V + 1, layer ends s c U m' ⊂ layer ends s c U (m' + 1) := by
    intro m' hm'
    refine ssubset_of_subset_of_ne (subset_grow _) fun heq => ?_
    have hst := layer_stable heq.symm (Fintype.card V) (by omega)
    have hst' := layer_stable heq.symm (Fintype.card V + 1) (by omega)
    apply hss.ne
    change layer ends s c U (Fintype.card V) = layer ends s c U (Fintype.card V + 1)
    rw [hst, hst']
  have := card_layer_ge hall
  have := card_le_univ (layer ends s c U (Fintype.card V + 1))
  omega
theorem subset_clo (U : Finset V) : U ⊆ clo ends s c U := subset_layer U _
theorem clo_subset_of_closed {U W : Finset V} (hW : Closed ends s c W) (hUW : U ⊆ W) :
    clo ends s c U ⊆ W :=
  layer_subset_of_closed hW hUW _
theorem layer_subset_clo (U : Finset V) (m : ℕ) : layer ends s c U m ⊆ clo ends s c U :=
  layer_subset_of_closed (clo_closed U) (subset_clo U) m
theorem grow_clo (U : Finset V) : grow ends s c (clo ends s c U) ⊆ clo ends s c U :=
  grow_subset_of_closed (clo_closed U)
theorem clo_eq_of {U W : Finset V} (hW : Closed ends s c W) (hUW : U ⊆ W)
    (hWU : W ⊆ clo ends s c U) : clo ends s c U = W :=
  Subset.antisymm (clo_subset_of_closed hW hUW) hWU
def AgreeAt (ends : ι → V × V) (s : Finset ι) (c c' : ι → Fin k) (W : Finset V) : Prop :=
  ∀ i ∈ s, ∀ v ∈ W, Incident ends i v → c i = c' i
theorem AgreeAt.mono {c' : ι → Fin k} {W W' : Finset V} (h : AgreeAt ends s c c' W)
    (hW : W' ⊆ W) : AgreeAt ends s c c' W' :=
  fun i hi v hv hI => h i hi v (hW hv) hI
theorem AgreeAt.misses_iff {c' : ι → Fin k} {W : Finset V} (h : AgreeAt ends s c c' W) {v : V}
    (hv : v ∈ W) (β : Fin k) : Misses ends s c v β ↔ Misses ends s c' v β := by
  constructor
  · intro hm i hi hI; rw [← h i hi v hv hI]; exact hm i hi hI
  · intro hm i hi hI; rw [h i hi v hv hI]; exact hm i hi hI
theorem AgreeAt.grow_eq {c' : ι → Fin k} {W X : Finset V} (h : AgreeAt ends s c c' W)
    (hX : X ⊆ W) : grow ends s c X = grow ends s c' X := by
  ext v
  simp only [mem_grow]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨i, hi, u, hu, hJ, w, hw, hm⟩
    have hci : c i = c' i := h i hi u (hX hu) hJ.symm.incident_left
    exact ⟨i, hi, u, hu, hJ, w, hw, by rw [← hci]; exact (h.misses_iff (hX hw) _).mp hm⟩
  · rintro ⟨i, hi, u, hu, hJ, w, hw, hm⟩
    have hci : c i = c' i := h i hi u (hX hu) hJ.symm.incident_left
    exact ⟨i, hi, u, hu, hJ, w, hw, by rw [hci]; exact (h.misses_iff (hX hw) _).mpr hm⟩
theorem clo_congr {c' : ι → Fin k} {U W : Finset V} (hW : Closed ends s c W) (hUW : U ⊆ W)
    (h : AgreeAt ends s c c' W) : clo ends s c' U = clo ends s c U := by
  have key : ∀ m, layer ends s c' U m = layer ends s c U m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [layer_succ, layer_succ, ih]
      exact (h.grow_eq (layer_subset_of_closed hW hUW m)).symm
  exact key _
def endsSet (ends : ι → V × V) (e : ι) : Finset V := {(ends e).1, (ends e).2}
theorem IsTT.mem_clo {y : ℕ → V} {f : ℕ → ι} {p : ℕ} (hT : IsTT ends s c e y f p) :
    ∀ n ≤ p, y n ∈ clo ends s c (endsSet ends e) := by
  have h01 : y 0 ∈ clo ends s c (endsSet ends e) ∧ y 1 ∈ clo ends s c (endsSet ends e) := by
    have hs := subset_clo (ends := ends) (s := s) (c := c) (endsSet ends e)
    unfold endsSet at hs
    rcases hT.first_joins with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨hs (by rw [← h0]; simp), hs (by rw [← h1]; simp)⟩
    · exact ⟨hs (by rw [← h1]; simp), hs (by rw [← h0]; simp)⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · interval_cases n
      · exact h01.1
      · exact h01.2
    obtain ⟨r, hr, hJ⟩ := hT.joins n h2 hn
    obtain ⟨l, hl, hm⟩ := hT.col n h2 hn
    exact grow_clo _ (mem_grow.mpr (Or.inr ⟨f n, hT.mem n h2 hn, y r, ih r hr (by omega), hJ,
      y l, ih l hl (by omega), hm⟩))
theorem IsTT.vertsOf_eq_clo {y : ℕ → V} {f : ℕ → ι} {p : ℕ} (hT : IsTT ends s c e y f p)
    (hcl : Closed ends s c (vertsOf y p)) : clo ends s c (endsSet ends e) = vertsOf y p := by
  apply clo_eq_of hcl
  · intro v hv
    unfold endsSet at hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hT.first_joins with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rcases hv with rfl | rfl
      · rw [h0]; exact mem_vertsOf_self (Nat.zero_le _)
      · rw [h1]; exact mem_vertsOf_self hT.one_le
    · rcases hv with rfl | rfl
      · rw [h0]; exact mem_vertsOf_self hT.one_le
      · rw [h1]; exact mem_vertsOf_self (Nat.zero_le _)
  · intro v hv
    obtain ⟨a, ha, rfl⟩ := mem_vertsOf.mp hv
    exact hT.mem_clo a ha
theorem elementary_clo_ends [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s)
    (hc : ProperOn ends s c) : Elementary ends s c (clo ends s c (endsSet ends e)) := by
  obtain ⟨y, f, p, hT, hcl⟩ := exists_closed_tt hloop he c
  rw [hT.vertsOf_eq_clo hcl]
  exact (tashkinov hloop hdeg hno he hc hT).elementary
def InnerPath (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (α δ : Fin k) (X : Finset V)
    (v : V) : Prop :=
  ∃ (x : ℕ → V) (g : ℕ → ι) (m : ℕ), IsChainPath ends s c α δ x g m ∧ x 0 ∈ X ∧ x m ∈ X ∧
    (∀ l, 0 < l → l < m → x l ∉ X) ∧ ∃ l, 0 < l ∧ l < m ∧ x l = v
noncomputable def plus (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (α δ : Fin k)
    (X : Finset V) : Finset V :=
  X ∪ univ.filter (InnerPath ends s c α δ X)
theorem mem_plus {α δ : Fin k} {X : Finset V} {v : V} :
    v ∈ plus ends s c α δ X ↔ v ∈ X ∨ InnerPath ends s c α δ X v := by
  simp [plus]
theorem subset_plus (α δ : Fin k) (X : Finset V) : X ⊆ plus ends s c α δ X :=
  fun _ h => mem_plus.mpr (Or.inl h)
noncomputable def stage (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (e : ι) (α₀ : Fin k)
    (δ : ℕ → Fin k) : ℕ → Finset V
  | 0 => clo ends s c (endsSet ends e)
  | n + 1 => clo ends s c (plus ends s c α₀ (δ n) (stage ends s c e α₀ δ n))
variable {α₀ : Fin k} {δ : ℕ → Fin k}
theorem stage_succ (n : ℕ) :
    stage ends s c e α₀ δ (n + 1) = clo ends s c (plus ends s c α₀ (δ n) (stage ends s c e α₀ δ n)) :=
  rfl
theorem stage_closed (n : ℕ) : Closed ends s c (stage ends s c e α₀ δ n) := by
  cases n <;> exact clo_closed _
theorem stage_subset_succ (n : ℕ) : stage ends s c e α₀ δ n ⊆ stage ends s c e α₀ δ (n + 1) :=
  (subset_plus _ _ _).trans (subset_clo _)
theorem stage_mono {n n' : ℕ} (h : n ≤ n') : stage ends s c e α₀ δ n ⊆ stage ends s c e α₀ δ n' := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (stage_subset_succ _)
theorem endsSet_subset_stage (n : ℕ) : endsSet ends e ⊆ stage ends s c e α₀ δ n :=
  (subset_clo _).trans (stage_mono (Nat.zero_le n))
theorem plus_subset_stage_succ (n : ℕ) :
    plus ends s c α₀ (δ n) (stage ends s c e α₀ δ n) ⊆ stage ends s c e α₀ δ (n + 1) :=
  subset_clo _
def MissEnd (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (e : ι) (α : Fin k) : Prop :=
  Misses ends s c (ends e).1 α ∨ Misses ends s c (ends e).2 α
theorem MissEnd.exists_mem {α : Fin k} (h : MissEnd ends s c e α) (n : ℕ) :
    ∃ z ∈ stage ends s c e α₀ δ n, Misses ends s c z α := by
  have hs := endsSet_subset_stage (ends := ends) (s := s) (c := c) (e := e) (α₀ := α₀) (δ := δ) n
  unfold endsSet at hs
  rcases h with h | h
  · exact ⟨_, hs (by simp), h⟩
  · exact ⟨_, hs (by simp), h⟩
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}
theorem IsChainPath.col_succ_ne (hc : ProperOn ends s c) {α β : Fin k} {x : ℕ → V} {g : ℕ → ι}
    {m : ℕ} (hP : IsChainPath ends s c α β x g m) {l : ℕ} (h1 : 1 ≤ l) (h2 : l + 1 ≤ m) :
    c (g l) ≠ c (g (l + 1)) := by
  intro heq
  have hJ1 := hP.joins l h1 (by omega)
  have hJ2 := hP.joins (l + 1) (by omega) h2
  rw [Nat.add_sub_cancel] at hJ2
  have hgg : g l ≠ g (l + 1) := by
    intro hgg
    rw [hgg] at hJ1
    rcases hJ2.eq_or_eq_of_incident hJ1.incident_right with h | h
    · have := hP.inj (l - 1) (by omega) (l + 1) (by omega) h; omega
    · have := hP.inj (l - 1) (by omega) l (by omega) h; omega
  exact hc _ (hP.mem l h1 (by omega)) _ (hP.mem (l + 1) (by omega) h2) hgg
    ⟨x l, hJ1.incident_left, hJ2.incident_right⟩ heq
theorem col_eq_of_ne {α β a b : Fin k} (ha : a = α ∨ a = β) (hb : b = α ∨ b = β) (ha' : a' = α ∨ a' = β)
    (hab : a ≠ b) (hab' : a ≠ a') : b = a' := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases ha' with rfl | rfl <;>
    first | rfl | exact absurd rfl hab | exact absurd rfl hab'
theorem IsChainPath.agree (hc : ProperOn ends s c) {α β : Fin k} {x x' : ℕ → V}
    {g g' : ℕ → ι} {m m' : ℕ} (hP : IsChainPath ends s c α β x g m)
    (hP' : IsChainPath ends s c α β x' g' m') (h0 : x 0 = x' 0)
    (hmiss : MissAB ends s c α β (x 0)) :
    ∀ l, l ≤ m → l ≤ m' → x l = x' l ∧ (1 ≤ l → g l = g' l) := by
  intro l
  induction l with
  | zero => intro _ _; exact ⟨h0, fun h => absurd h (by omega)⟩
  | succ l ih =>
    intro hl hl'
    obtain ⟨hxl, hgl⟩ := ih (by omega) (by omega)
    have hJ := hP.joins (l + 1) (by omega) hl
    have hJ' := hP'.joins (l + 1) (by omega) hl'
    rw [Nat.add_sub_cancel] at hJ hJ'
    have hi := hP.mem (l + 1) (by omega) hl
    have hi' := hP'.mem (l + 1) (by omega) hl'
    have hinc : Incident ends (g (l + 1)) (x l) := hJ.incident_right
    have hinc' : Incident ends (g' (l + 1)) (x l) := by rw [hxl]; exact hJ'.incident_right
    have hcol : c (g (l + 1)) = c (g' (l + 1)) := by
      rcases Nat.eq_zero_or_pos l with hl0 | hl0
      · subst hl0
        have ha := hP.col 1 le_rfl hl
        have hb := hP'.col 1 le_rfl hl'
        rcases hmiss with hm | hm
        · have hne : c (g 1) ≠ α := hm _ hi hinc
          have hne' : c (g' 1) ≠ α := hm _ hi' hinc'
          rcases ha with ha | ha
          · exact absurd ha hne
          rcases hb with hb | hb
          · exact absurd hb hne'
          rw [ha, hb]
        · have hne : c (g 1) ≠ β := hm _ hi hinc
          have hne' : c (g' 1) ≠ β := hm _ hi' hinc'
          rcases ha with ha | ha
          · rcases hb with hb | hb
            · rw [ha, hb]
            · exact absurd hb hne'
          · exact absurd ha hne
      · have hd := hP.col_succ_ne hc hl0 hl
        have hd' := hP'.col_succ_ne hc hl0 hl'
        rw [← hgl hl0] at hd'
        exact col_eq_of_ne (hP.col l hl0 (by omega)) (hP.col (l + 1) (by omega) hl)
          (hP'.col (l + 1) (by omega) hl') hd hd'
    have hgeq : g (l + 1) = g' (l + 1) := by
      by_contra hne
      exact hc _ hi _ hi' hne ⟨x l, hinc, hinc'⟩ hcol
    refine ⟨?_, fun _ => hgeq⟩
    rw [hgeq] at hJ
    rw [← hxl] at hJ'
    rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hJ' with ⟨f1, f2⟩ | ⟨f1, f2⟩
    · exact e1.symm.trans f1
    · have := hP.inj (l + 1) hl l (by omega) (e1.symm.trans f1); omega
    · have := hP.inj (l + 1) hl l (by omega) (e2.symm.trans f2); omega
    · exact e2.symm.trans f2
theorem IsChainPath.reverse {α β : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c α β x g m) :
    IsChainPath ends s c α β (fun n => x (m - n)) (fun n => g (m + 1 - n)) m where
  inj a ha b hb hab := by
    have := hP.inj (m - a) (by omega) (m - b) (by omega) hab
    omega
  mem n h1 h2 := hP.mem (m + 1 - n) (by omega) (by omega)
  col n h1 h2 := hP.col (m + 1 - n) (by omega) (by omega)
  joins n h1 h2 := by
    have := hP.joins (m + 1 - n) (by omega) (by omega)
    rw [show m + 1 - n - 1 = m - n by omega, show m - (n - 1) = m + 1 - n by omega] at *
    exact this.symm
theorem IsExit.eq_of_eq_end (hc : ProperOn ends s c) {α β : Fin k} {X : Finset V}
    {x₁ x₂ : ℕ → V} {g₁ g₂ : ℕ → ι} {m₁ m₂ : ℕ} (hE₁ : IsExit ends s c α β X x₁ g₁ m₁)
    (hE₂ : IsExit ends s c α β X x₂ g₂ m₂) (h : x₁ m₁ = x₂ m₂) :
    m₁ = m₂ ∧ ∀ l ≤ m₁, x₁ l = x₂ l ∧ (1 ≤ l → g₁ l = g₂ l) := by
  have hR₁ := hE₁.path.reverse
  have hR₂ := hE₂.path.reverse
  have h0 : x₁ (m₁ - 0) = x₂ (m₂ - 0) := by simpa using h
  have hmiss : MissAB ends s c α β (x₁ (m₁ - 0)) := by simpa using hE₁.last
  have hag := hR₁.agree hc hR₂ h0 hmiss
  have hm : m₁ = m₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := (hag m₁ le_rfl hlt.le).1
      simp only [Nat.sub_self] at this
      exact hE₂.out (m₂ - m₁) (by omega) (by omega) (this ▸ hE₁.start)
    · have := (hag m₂ hlt.le le_rfl).1
      simp only [Nat.sub_self] at this
      exact hE₁.out (m₁ - m₂) (by omega) (by omega) (this.symm ▸ hE₂.start)
  subst hm
  refine ⟨rfl, fun l hl => ⟨?_, fun h1 => ?_⟩⟩
  · have := (hag (m₁ - l) (by omega) (by omega)).1
    rwa [show m₁ - (m₁ - l) = l by omega] at this
  · have := (hag (m₁ + 1 - l) (by omega) (by omega)).2 (by omega)
    rwa [show m₁ + 1 - (m₁ + 1 - l) = l by omega] at this
theorem exists_exit_suffix {α β : Fin k} {X : Finset V} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c α β x g m) (h0 : x 0 ∈ X) (hm : x m ∉ X)
    (hmiss : MissAB ends s c α β (x m)) :
    ∃ l < m, x l ∈ X ∧ (∀ n, l < n → n ≤ m → x n ∉ X) ∧
      IsExit ends s c α β X (fun n => x (l + n)) (fun n => g (l + n)) (m - l) := by
  obtain ⟨l, hl, hlX, hlast⟩ := exists_last_in (m := m) h0
  have hlm : l < m := by
    rcases Nat.eq_or_lt_of_le hl with rfl | h
    · exact absurd hlX hm
    · exact h
  refine ⟨l, hlm, hlX, hlast, ⟨by omega, hP.shift hl, hlX, fun n h1 h2 => hlast _ (by omega) (by omega),
    ?_⟩⟩
  rwa [show l + (m - l) = m by omega]
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}
theorem IsChainPath.mono {α β : Fin k} {x : ℕ → V} {g : ℕ → ι} {m m' : ℕ}
    (hP : IsChainPath ends s c α β x g m) (h : m' ≤ m) : IsChainPath ends s c α β x g m' where
  inj a ha b hb hab := hP.inj a (by omega) b (by omega) hab
  mem l h1 h2 := hP.mem l h1 (by omega)
  col l h1 h2 := hP.col l h1 (by omega)
  joins l h1 h2 := hP.joins l h1 (by omega)
theorem exists_maxChainPath_from [Fintype V] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {α β : Fin k} {z : V} {i₀ : ι} (hi₀ : i₀ ∈ s) (hz : Incident ends i₀ z)
    (hcol₀ : c i₀ = α ∨ c i₀ = β) :
    ∃ (x : ℕ → V) (g : ℕ → ι) (m : ℕ), 1 ≤ m ∧ IsChainPath ends s c α β x g m ∧ x 0 = z ∧
      g 1 = i₀ ∧
      ∀ i ∈ s, (c i = α ∨ c i = β) → ∀ u, Joins ends i (x m) u → ∃ t ≤ m, x t = u := by
  let P : ℕ → Prop := fun m => ∃ (x : ℕ → V) (g : ℕ → ι), IsChainPath ends s c α β x g m ∧
    x 0 = z ∧ g 1 = i₀
  have hu : ∃ u, u ≠ z ∧ Joins ends i₀ u z := by
    unfold Incident at hz
    rcases hz with h | h
    · exact ⟨(ends i₀).2, fun h' => hloop i₀ (h.trans h'.symm), Or.inr ⟨h, rfl⟩⟩
    · exact ⟨(ends i₀).1, fun h' => hloop i₀ (h'.trans h.symm), Or.inl ⟨rfl, h⟩⟩
  obtain ⟨u, huz, hJu⟩ := hu
  have P1 : P 1 := by
    refine ⟨fun n => if n = 0 then z else u, fun _ => i₀, ⟨?_, fun _ _ _ => hi₀,
      fun _ _ _ => hcol₀, ?_⟩, by simp, rfl⟩
    · intro a ha b hb hab
      have ha' : a = 0 ∨ a = 1 := by omega
      have hb' : b = 0 ∨ b = 1 := by omega
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp_all
    · intro l h1 h2
      have : l = 1 := by omega
      subst this; simpa using hJu
  have hbound : ∀ m, P m → m < Fintype.card V := fun m ⟨x, g, hP, _⟩ => hP.length_lt
  let M := Nat.findGreatest P (Fintype.card V)
  have hM : P M := Nat.findGreatest_spec (P := P) (m := 1) (by have := hbound 1 P1; omega) P1
  have hM1 : 1 ≤ M := Nat.le_findGreatest (P := P) (by have := hbound 1 P1; omega) P1
  have hmax : ¬ P (M + 1) := by
    intro h
    have := hbound _ h
    exact Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self _) (by omega) h
  obtain ⟨x, g, hP, hx0, hg1⟩ := hM
  refine ⟨x, g, M, hM1, hP, hx0, hg1, fun i hi hcol u hJ => ?_⟩
  by_contra hnot
  push Not at hnot
  apply hmax
  refine ⟨fun n => if n ≤ M then x n else u, fun n => if n ≤ M then g n else i, ⟨?_, ?_, ?_, ?_⟩,
    by simpa using hx0, by simpa [show (1 : ℕ) ≤ M from hM1] using hg1⟩
  · intro a ha b hb hab
    by_cases ham : a ≤ M <;> by_cases hbm : b ≤ M
    · simp only [ham, hbm, if_true] at hab; exact hP.inj a ham b hbm hab
    · simp only [ham, hbm, if_true, if_false] at hab; exact absurd hab (hnot a ham)
    · simp only [ham, hbm, if_true, if_false] at hab; exact absurd hab.symm (hnot b hbm)
    · omega
  · intro l h1 h2
    by_cases hl : l ≤ M
    · simp only [hl, if_true]; exact hP.mem l h1 hl
    · simp only [hl, if_false]; exact hi
  · intro l h1 h2
    by_cases hl : l ≤ M
    · simp only [hl, if_true]; exact hP.col l h1 hl
    · simp only [hl, if_false]; exact hcol
  · intro l h1 h2
    by_cases hl : l ≤ M
    · have : l - 1 ≤ M := by omega
      simp only [hl, this, if_true]; exact hP.joins l h1 hl
    · have hlM : l = M + 1 := by omega
      subst hlM
      simp only [show ¬ (M + 1 ≤ M) by omega, if_false, Nat.add_sub_cancel, le_refl, if_true]
      exact hJ.symm
theorem IsChainPath.end_missAB_of (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {α β : Fin k} (hαβ : α ≠ β) {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c α β x g m) (hm1 : 1 ≤ m)
    (h0 : ∀ i ∈ s, (c i = α ∨ c i = β) → Joins ends i (x 0) (x m) → c i ≠ c (g 1) → False)
    (hmax : ∀ i ∈ s, (c i = α ∨ c i = β) → ∀ u, Joins ends i (x m) u → ∃ t ≤ m, x t = u) :
    MissAB ends s c α β (x m) := by
  by_contra hno
  have hother : ∃ ν, (ν = α ∨ ν = β) ∧ ν ≠ c (g m) ∧ ¬ Misses ends s c (x m) ν := by
    rcases hP.col m (by omega) le_rfl with h | h
    · exact ⟨β, Or.inr rfl, by rw [h]; exact hαβ.symm, fun hm => hno (Or.inr hm)⟩
    · exact ⟨α, Or.inl rfl, by rw [h]; exact hαβ, fun hm => hno (Or.inl hm)⟩
  obtain ⟨ν, hν, hνμ, hνp⟩ := hother
  unfold Misses at hνp
  push Not at hνp
  obtain ⟨i, hi, hix, hci⟩ := hνp
  have hu : ∃ u, u ≠ x m ∧ Joins ends i (x m) u := by
    unfold Incident at hix
    rcases hix with h | h
    · exact ⟨(ends i).2, fun h' => hloop i (h.trans h'.symm), Or.inl ⟨h, rfl⟩⟩
    · exact ⟨(ends i).1, fun h' => hloop i (h'.trans h.symm), Or.inr ⟨rfl, h⟩⟩
  obtain ⟨u, hum, hJi⟩ := hu
  obtain ⟨t, htm, hxt⟩ := hmax i hi (by rw [hci]; exact hν) u hJi
  subst hxt
  have htm' : t < m := by
    by_contra hge
    have htm2 : t = m := by omega
    subst htm2
    exact hum rfl
  have hJt : Joins ends i (x t) (x m) := hJi.symm
  have hcolI : c i = α ∨ c i = β := by rw [hci]; exact hν
  have hJ1 := hP.joins (t + 1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at hJ1
  have hne1 : i ≠ g (t + 1) := by
    intro heq
    by_cases ht1 : t + 1 = m
    · subst ht1; rw [heq] at hci; exact hνμ hci.symm
    · rw [heq] at hJt
      have := hJt.eq_right hJ1.symm
      have := hP.inj m le_rfl (t + 1) (by omega) this
      omega
  have hp1 : c i ≠ c (g (t + 1)) := hc i hi _ (hP.mem (t + 1) (by omega) (by omega)) hne1
    ⟨x t, hJt.incident_left, hJ1.incident_right⟩
  by_cases ht0 : t = 0
  · subst ht0
    exact h0 i hi hcolI hJt hp1
  · have hJ0 := hP.joins t (by omega) (by omega)
    have hne0 : i ≠ g t := by
      intro heq
      rw [heq] at hJt
      have := hJt.eq_right hJ0
      have := hP.inj m le_rfl (t - 1) (by omega) this
      omega
    have hp0 : c i ≠ c (g t) := hc i hi _ (hP.mem t (by omega) (by omega)) hne0
      ⟨x t, hJt.incident_left, hJ0.incident_left⟩
    exact three_in_two hcolI (hP.col t (by omega) (by omega))
      (hP.col (t + 1) (by omega) (by omega)) hp0 hp1 (hP.col_ne_succ hc (by omega) (by omega))
theorem exit_or_return [Fintype V] (hc : ProperOn ends s c)
    (hloop : ∀ i, (ends i).1 ≠ (ends i).2) {α δ : Fin k} (hαδ : α ≠ δ) {X : Finset V}
    (hαX : ∀ i ∈ s, IsBoundary ends X i → c i ≠ α) {a : V} (ha : a ∈ X) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hb : IsBoundary ends X i₀) (hinc : Incident ends i₀ a) (hcol : c i₀ = δ) :
    ∃ (x : ℕ → V) (g : ℕ → ι) (m : ℕ), IsChainPath ends s c α δ x g m ∧ 1 ≤ m ∧ x 0 = a ∧
      g 1 = i₀ ∧ ((x m ∈ X ∧ ∀ l, 0 < l → l < m → x l ∉ X) ∨ IsExit ends s c α δ X x g m) := by
  obtain ⟨x, g, M, hM1, hP, hx0, hg1, hmax⟩ :=
    exists_maxChainPath_from (c := c) (α := α) hloop hi₀ hinc (Or.inr hcol)
  have hx1 : x 1 ∉ X := by
    have hJ := hP.joins 1 le_rfl hM1
    rw [hg1] at hJ
    simp only [Nat.sub_self] at hJ
    rw [hx0] at hJ
    unfold IsBoundary at hb
    rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2] at hb; tauto
    · rw [e1, e2] at hb; tauto
  by_cases hret : ∃ r, 1 ≤ r ∧ r ≤ M ∧ x r ∈ X
  · let r := Nat.find hret
    obtain ⟨hr1, hrM, hrX⟩ := Nat.find_spec hret
    refine ⟨x, g, r, hP.mono hrM, hr1, hx0, hg1, Or.inl ⟨hrX, fun l hl0 hlr hlX => ?_⟩⟩
    exact Nat.find_min hret hlr ⟨hl0, by omega, hlX⟩
  · push Not at hret
    refine ⟨x, g, M, hP, hM1, hx0, hg1, Or.inr ⟨hM1, hP, hx0 ▸ ha, fun l h1 h2 => hret l h1 h2, ?_⟩⟩
    apply hP.end_missAB_of hc hloop hαδ hM1 _ hmax
    intro i hi hcolI hJ hne
    have hbi : IsBoundary ends X i := by
      have hxM : x M ∉ X := hret M hM1 le_rfl
      rw [hx0] at hJ
      unfold IsBoundary
      rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · left; rw [e1, e2]; exact ⟨ha, hxM⟩
      · right; rw [e1, e2]; exact ⟨hxM, ha⟩
    have hci : c i = δ := by
      rcases hcolI with h | h
      · exact absurd h (hαX i hi hbi)
      · exact h
    rw [hg1, hci, hcol] at hne
    exact hne rfl
theorem layer_transfer [Fintype V] {c' : ι → Fin k} {W W' : Finset V} (hWW : W ⊆ W') {r : ℕ}
    (hAg : ∀ m < r, AgreeAt ends s c c' (layer ends s c W m)) :
    ∀ m ≤ r, layer ends s c W m ⊆ layer ends s c' W' m := by
  intro m
  induction m with
  | zero => intro _; exact hWW
  | succ m ih =>
    intro hm
    rw [layer_succ, layer_succ, (hAg m (by omega)).grow_eq Subset.rfl]
    exact grow_mono (ih (by omega))
def AgreeIn (ends : ι → V × V) (s : Finset ι) (c c' : ι → Fin k) (Z : Finset V) : Prop :=
  ∀ i ∈ s, (ends i).1 ∈ Z → (ends i).2 ∈ Z → c i = c' i
theorem IsChainPath.of_agreeIn {c' : ι → Fin k} {Z : Finset V} (hAg : AgreeIn ends s c c' Z)
    {α β : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ} (hP : IsChainPath ends s c α β x g m)
    (hZ : ∀ l ≤ m, x l ∈ Z) : IsChainPath ends s c' α β x g m where
  inj := hP.inj
  mem := hP.mem
  col l h1 h2 := by
    have hJ := hP.joins l h1 h2
    have hci : c (g l) = c' (g l) := by
      rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact hAg _ (hP.mem l h1 h2) (e1 ▸ hZ l h2) (e2 ▸ hZ (l - 1) (by omega))
      · exact hAg _ (hP.mem l h1 h2) (e1 ▸ hZ (l - 1) (by omega)) (e2 ▸ hZ l h2)
    rw [← hci]; exact hP.col l h1 h2
  joins := hP.joins
theorem not_three_missAB {X : Finset V} (hel : Elementary ends s c X) {α β : Fin k}
    {u v w : V} (hu : u ∈ X) (hv : v ∈ X) (hw : w ∈ X) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (mu : MissAB ends s c α β u) (mv : MissAB ends s c α β v) (mw : MissAB ends s c α β w) :
    False := by
  rcases mu with mu | mu <;> rcases mv with mv | mv
  · exact hel u hu v hv huv _ mu mv
  · rcases mw with mw | mw
    · exact hel u hu w hw huw _ mu mw
    · exact hel v hv w hw hvw _ mv mw
  · rcases mw with mw | mw
    · exact hel v hv w hw hvw _ mv mw
    · exact hel u hu w hw huw _ mu mw
  · exact hel u hu v hv huv _ mu mv
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}
theorem IsChainPath.agree_of_first (hc : ProperOn ends s c) {α β : Fin k} {x x' : ℕ → V}
    {g g' : ℕ → ι} {m m' : ℕ} (hP : IsChainPath ends s c α β x g m)
    (hP' : IsChainPath ends s c α β x' g' m') (h0 : x 0 = x' 0)
    (h1 : 1 ≤ m → 1 ≤ m' → g 1 = g' 1) :
    ∀ l, l ≤ m → l ≤ m' → x l = x' l ∧ (1 ≤ l → g l = g' l) := by
  intro l
  induction l with
  | zero => intro _ _; exact ⟨h0, fun h => absurd h (by omega)⟩
  | succ l ih =>
    intro hl hl'
    obtain ⟨hxl, hgl⟩ := ih (by omega) (by omega)
    have hJ := hP.joins (l + 1) (by omega) hl
    have hJ' := hP'.joins (l + 1) (by omega) hl'
    rw [Nat.add_sub_cancel] at hJ hJ'
    have hi := hP.mem (l + 1) (by omega) hl
    have hi' := hP'.mem (l + 1) (by omega) hl'
    have hinc : Incident ends (g (l + 1)) (x l) := hJ.incident_right
    have hinc' : Incident ends (g' (l + 1)) (x l) := by rw [hxl]; exact hJ'.incident_right
    have hgeq : g (l + 1) = g' (l + 1) := by
      rcases Nat.eq_zero_or_pos l with hl0 | hl0
      · subst hl0; exact h1 hl hl'
      · have hcol : c (g (l + 1)) = c (g' (l + 1)) := by
          have hd := hP.col_succ_ne hc hl0 hl
          have hd' := hP'.col_succ_ne hc hl0 hl'
          rw [← hgl hl0] at hd'
          exact col_eq_of_ne (hP.col l hl0 (by omega)) (hP.col (l + 1) (by omega) hl)
            (hP'.col (l + 1) (by omega) hl') hd hd'
        by_contra hne
        exact hc _ hi _ hi' hne ⟨x l, hinc, hinc'⟩ hcol
    refine ⟨?_, fun _ => hgeq⟩
    rw [hgeq] at hJ
    rw [← hxl] at hJ'
    rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hJ' with ⟨f1, f2⟩ | ⟨f1, f2⟩
    · exact e1.symm.trans f1
    · have := hP.inj (l + 1) hl l (by omega) (e1.symm.trans f1); omega
    · have := hP.inj (l + 1) hl l (by omega) (e2.symm.trans f2); omega
    · exact e2.symm.trans f2
theorem IsChainPath.of_agreeAt {c' : ι → Fin k} {Z : Finset V} (hAg : AgreeAt ends s c c' Z)
    {α β : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ} (hP : IsChainPath ends s c α β x g m)
    (hZ : ∀ l ≤ m, x l ∈ Z) : IsChainPath ends s c' α β x g m where
  inj := hP.inj
  mem := hP.mem
  col l h1 h2 := by
    have hci : c (g l) = c' (g l) :=
      hAg _ (hP.mem l h1 h2) _ (hZ l h2) (hP.joins l h1 h2).incident_left
    rw [← hci]; exact hP.col l h1 h2
  joins := hP.joins
theorem IsChainPath.of_eq {c' : ι → Fin k} {α β : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c α β x g m) (h : ∀ l, 1 ≤ l → l ≤ m → c (g l) = c' (g l)) :
    IsChainPath ends s c' α β x g m where
  inj := hP.inj
  mem := hP.mem
  col l h1 h2 := by rw [← h l h1 h2]; exact hP.col l h1 h2
  joins := hP.joins
variable [Fintype V]
theorem mem_plus_of_path {α δ : Fin k} {X : Finset V} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c α δ x g m) (h0 : x 0 ∈ X) (hm : x m ∈ X)
    (hint : ∀ l, 0 < l → l < m → x l ∉ X) : ∀ l ≤ m, x l ∈ plus ends s c α δ X := by
  intro l hl
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · exact subset_plus _ _ _ h0
  rcases Nat.eq_or_lt_of_le hl with rfl | hlm
  · exact subset_plus _ _ _ hm
  exact mem_plus.mpr (Or.inr ⟨x, g, m, hP, h0, hm, hint, l, hl0, hlm, rfl⟩)
theorem exit_of_new_path (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {c' : ι → Fin k} {α₀ δ : Fin k} {X Y : Finset V} (hXcl : Closed ends s c X)
    (hα : ∃ z ∈ X, Misses ends s c z α₀) (hY : AgreeAt ends s c c' Y) (hXY : X ⊆ Y)
    (hplus : plus ends s c α₀ δ X ⊆ Y) {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hQ : IsChainPath ends s c' α₀ δ x g m) (hm : 2 ≤ m) (h0 : x 0 ∈ X)
    (hint : ∀ l, 0 < l → l < m → x l ∉ X) (hdiff : ∃ l, 1 ≤ l ∧ l ≤ m ∧ c (g l) ≠ c' (g l)) :
    ∃ (y : ℕ → V) (h : ℕ → ι) (r : ℕ), IsExit ends s c α₀ δ X y h r ∧ y 0 = x 0 ∧ h 1 = g 1 := by
  obtain ⟨z, hz, hzα⟩ := hα
  have hg1 := hQ.mem 1 le_rfl (by omega)
  have hJ1 := hQ.joins 1 le_rfl (by omega)
  simp only [Nat.sub_self] at hJ1
  have hc1 : c (g 1) = c' (g 1) := hY _ hg1 _ (hXY h0) hJ1.incident_right
  have hx1 : x 1 ∉ X := hint 1 (by omega) (by omega)
  have hb1 : IsBoundary ends X (g 1) := by
    unfold IsBoundary
    rcases hJ1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · right; rw [e1, e2]; exact ⟨hx1, h0⟩
    · left; rw [e1, e2]; exact ⟨h0, hx1⟩
  have hαX : ∀ i ∈ s, IsBoundary ends X i → c i ≠ α₀ := fun i hi hb h =>
    hXcl i hi hb z hz (h ▸ hzα)
  have hcol1 : c (g 1) = δ := by
    rcases hQ.col 1 le_rfl (by omega) with h | h
    · exact absurd (hc1.trans h) (hαX _ hg1 hb1)
    · exact hc1.trans h
  have hαδ : α₀ ≠ δ := fun h => hαX _ hg1 hb1 (hcol1.trans h.symm)
  obtain ⟨y, h, r, hR, hr1, hy0, hh1, hret | hex⟩ :=
    exit_or_return hc hloop hαδ hαX h0 hg1 hb1 hJ1.incident_right hcol1
  · exfalso
    obtain ⟨hrX, hrint⟩ := hret
    let l₁ := Nat.find hdiff
    obtain ⟨hl1, hl1m, hl1d⟩ := Nat.find_spec hdiff
    have hbefore : ∀ l, 1 ≤ l → l < l₁ → c (g l) = c' (g l) := by
      intro l h1 hl
      by_contra hne
      exact Nat.find_min hdiff hl ⟨h1, by omega, hne⟩
    have hQc : IsChainPath ends s c α₀ δ x g (l₁ - 1) :=
      (hQ.mono (by omega)).of_eq fun l h1 h2 => (hbefore l h1 (by omega)).symm
    have hag := hQc.agree_of_first hc hR hy0.symm (fun _ _ => hh1.symm)
    have hle : l₁ - 1 ≤ r := by
      by_contra hlt
      push Not at hlt
      have := (hag r (by omega) le_rfl).1
      exact hint r (by omega) (by omega) (this ▸ hrX)
    have hxY : x (l₁ - 1) ∈ Y := by
      rw [(hag (l₁ - 1) le_rfl hle).1]
      exact hplus (mem_plus_of_path hR (hy0 ▸ h0) hrX hrint _ hle)
    have hJl := hQ.joins l₁ hl1 hl1m
    exact hl1d (hY _ (hQ.mem l₁ hl1 hl1m) _ hxY hJl.incident_right)
  · exact ⟨y, h, r, hex, hy0, hh1⟩
theorem innerPath_iff (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {c' : ι → Fin k} {α₀ δ : Fin k} {X Y : Finset V} (hXcl : Closed ends s c X)
    (hα : ∃ z ∈ X, Misses ends s c z α₀) (hY : AgreeAt ends s c c' Y) (hXY : X ⊆ Y)
    (hplus : plus ends s c α₀ δ X ⊆ Y)
    (hEU : ∀ (x₁ x₂ : ℕ → V) (g₁ g₂ : ℕ → ι) (m₁ m₂ : ℕ),
      IsExit ends s c α₀ δ X x₁ g₁ m₁ → IsExit ends s c α₀ δ X x₂ g₂ m₂ → x₁ m₁ = x₂ m₂)
    (v : V) : InnerPath ends s c' α₀ δ X v ↔ InnerPath ends s c α₀ δ X v := by
  constructor
  · rintro ⟨x, g, m, hQ, h0, hm, hint, l, hl0, hlm, rfl⟩
    by_cases hall : ∀ l, 1 ≤ l → l ≤ m → c (g l) = c' (g l)
    · exact ⟨x, g, m, hQ.of_eq fun l h1 h2 => (hall l h1 h2).symm, h0, hm, hint, l, hl0, hlm, rfl⟩
    exfalso
    push Not at hall
    obtain ⟨l', hl'1, hl'm, hl'd⟩ := hall
    obtain ⟨y₁, h₁, r₁, hE₁, hy₁, -⟩ :=
      exit_of_new_path hc hloop hXcl hα hY hXY hplus hQ (by omega) h0 hint ⟨l', hl'1, hl'm, hl'd⟩
    have hQr := hQ.reverse
    obtain ⟨y₂, h₂, r₂, hE₂, hy₂, -⟩ :=
      exit_of_new_path hc hloop hXcl hα hY hXY hplus hQr (by omega) (by simpa using hm)
        (fun l h1 h2 => hint (m - l) (by omega) (by omega))
        ⟨m + 1 - l', by omega, by omega, by rwa [show m + 1 - (m + 1 - l') = l' by omega]⟩
    have hend := hEU _ _ _ _ _ _ hE₁ hE₂
    obtain ⟨-, hall⟩ := hE₁.eq_of_eq_end hc hE₂ hend
    have h00 := (hall 0 (Nat.zero_le _)).1
    rw [hy₁, hy₂] at h00
    simp only [Nat.sub_zero] at h00
    have := hQ.inj 0 (Nat.zero_le _) m le_rfl h00
    omega
  · rintro ⟨x, g, m, hR, h0, hm, hint, l, hl0, hlm, rfl⟩
    refine ⟨x, g, m, hR.of_agreeAt hY fun l hl => hplus (mem_plus_of_path hR h0 hm hint l hl),
      h0, hm, hint, l, hl0, hlm, rfl⟩
def Adm (ends : ι → V × V) (s : Finset ι) (e : ι) (c : ι → Fin k) (α₀ : Fin k) (j : ℕ) :
    Prop :=
  j = 0 ∨ (MissEnd ends s c e α₀ ∧ 7 ≤ (clo ends s c (endsSet ends e)).card)
def ExitUniq (ends : ι → V × V) (s : Finset ι) (e : ι) (k : ℕ) (i : ℕ) : Prop :=
  ∀ (c : ι → Fin k) (α₀ : Fin k) (δ : ℕ → Fin k), ProperOn ends s c → Adm ends s e c α₀ i →
    ∀ α β : Fin k, (∃ z ∈ stage ends s c e α₀ δ i, Misses ends s c z α) →
    ∀ (x₁ x₂ : ℕ → V) (g₁ g₂ : ℕ → ι) (m₁ m₂ : ℕ),
      IsExit ends s c α β (stage ends s c e α₀ δ i) x₁ g₁ m₁ →
      IsExit ends s c α β (stage ends s c e α₀ δ i) x₂ g₂ m₂ → x₁ m₁ = x₂ m₂
variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
theorem Adm.of_pos {j : ℕ} (hα : MissEnd ends s c e α₀)
    (h7 : 7 ≤ (clo ends s c (endsSet ends e)).card) : Adm ends s e c α₀ j :=
  Or.inr ⟨hα, h7⟩
theorem stage_eq_of_agree (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {c' : ι → Fin k} (hα : MissEnd ends s c e α₀) (h7 : 7 ≤ (clo ends s c (endsSet ends e)).card)
    {J : ℕ} (hEU : ∀ i < J, ExitUniq ends s e k i)
    (hY : AgreeAt ends s c c' (stage ends s c e α₀ δ J)) :
    ∀ i ≤ J, stage ends s c' e α₀ δ i = stage ends s c e α₀ δ i := by
  intro i
  induction i with
  | zero =>
    intro _
    exact clo_congr (stage_closed 0) (subset_clo _) (hY.mono (stage_mono (Nat.zero_le J)))
  | succ i ih =>
    intro hi
    have hXY : stage ends s c e α₀ δ (i + 1) ⊆ stage ends s c e α₀ δ J := stage_mono hi
    have hplus_eq : plus ends s c' α₀ (δ i) (stage ends s c e α₀ δ i) =
        plus ends s c α₀ (δ i) (stage ends s c e α₀ δ i) := by
      ext v
      rw [mem_plus, mem_plus]
      apply or_congr Iff.rfl
      exact innerPath_iff hc hloop (stage_closed i) (hα.exists_mem i) hY
        ((stage_subset_succ i).trans hXY) ((plus_subset_stage_succ i).trans hXY)
        (fun x₁ x₂ g₁ g₂ m₁ m₂ h₁ h₂ => hEU i (by omega) c α₀ δ hc (Adm.of_pos hα h7) α₀ (δ i)
          (hα.exists_mem i) x₁ x₂ g₁ g₂ m₁ m₂ h₁ h₂) v
    rw [stage_succ, stage_succ, ih (by omega), hplus_eq]
    exact clo_congr (stage_closed (i + 1)) (plus_subset_stage_succ i) (hY.mono hXY)
theorem plus_subset_of_agreeIn {c' : ι → Fin k} {X Z : Finset V} {α δ' : Fin k}
    (hAg : AgreeIn ends s c c' Z) (hZ : plus ends s c α δ' X ⊆ Z) :
    plus ends s c α δ' X ⊆ plus ends s c' α δ' X := by
  intro v hv
  rcases mem_plus.mp hv with hv | ⟨x, g, m, hR, h0, hm, hint, l, hl0, hlm, rfl⟩
  · exact subset_plus _ _ _ hv
  · exact mem_plus.mpr (Or.inr ⟨x, g, m, hR.of_agreeIn hAg fun l hl =>
      hZ (mem_plus_of_path hR h0 hm hint l hl), h0, hm, hint, l, hl0, hlm, rfl⟩)
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {e : ι} {c : ι → Fin k} {α₀ : Fin k} {δ : ℕ → Fin k}
noncomputable def Wset (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (e : ι) (α₀ : Fin k)
    (δ : ℕ → Fin k) : ℕ → Finset V
  | 0 => endsSet ends e
  | j + 1 => plus ends s c α₀ (δ j) (stage ends s c e α₀ δ j)
theorem stage_eq_clo_Wset (j : ℕ) :
    stage ends s c e α₀ δ j = clo ends s c (Wset ends s c e α₀ δ j) := by
  cases j <;> rfl
theorem stage_pred_subset_Wset {j : ℕ} (hj : 1 ≤ j) :
    stage ends s c e α₀ δ (j - 1) ⊆ Wset ends s c e α₀ δ j := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  exact subset_plus _ _ _
theorem layer_Wset_subset_stage (j m : ℕ) :
    layer ends s c (Wset ends s c e α₀ δ j) m ⊆ stage ends s c e α₀ δ j := by
  rw [stage_eq_clo_Wset]; exact layer_subset_clo _ m
theorem exists_pos {j : ℕ} {v : V} (hv : v ∈ stage ends s c e α₀ δ j) :
    ∃ jv ≤ j, ∃ rv, v ∈ layer ends s c (Wset ends s c e α₀ δ jv) rv ∧
      (1 ≤ jv → v ∉ stage ends s c e α₀ δ (jv - 1)) ∧
      ∀ r' < rv, v ∉ layer ends s c (Wset ends s c e α₀ δ jv) r' := by
  have hex : ∃ j', v ∈ stage ends s c e α₀ δ j' := ⟨j, hv⟩
  let jv := Nat.find hex
  have hjv : v ∈ stage ends s c e α₀ δ jv := Nat.find_spec hex
  have hex' : ∃ r, v ∈ layer ends s c (Wset ends s c e α₀ δ jv) r := by
    rw [stage_eq_clo_Wset] at hjv; exact ⟨_, hjv⟩
  refine ⟨jv, Nat.find_min' hex hv, Nat.find hex', Nat.find_spec hex', fun h1 hmem => ?_,
    fun r' hr' => Nat.find_min hex' hr'⟩
  exact Nat.find_min hex (show jv - 1 < jv by omega) hmem
def NoBad (ends : ι → V × V) (s : Finset ι) (e : ι) (k : ℕ) (n : ℕ) : Prop :=
  ∀ (c : ι → Fin k) (α₀ : Fin k) (δ : ℕ → Fin k), ProperOn ends s c → ∀ j, 1 ≤ j → j ≤ n →
    MissEnd ends s c e α₀ → 7 ≤ (clo ends s c (endsSet ends e)).card →
    Elementary ends s c (stage ends s c e α₀ δ j)
theorem NoBad.mono {n m : ℕ} (h : NoBad ends s e k n) (hmn : m ≤ n) : NoBad ends s e k m :=
  fun c α₀ δ hc j h1 hj => h c α₀ δ hc j h1 (hj.trans hmn)
theorem elementary_stage [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hc : ProperOn ends s c) {j : ℕ} (hadm : Adm ends s e c α₀ j)
    (hj : j ≤ n) : Elementary ends s c (stage ends s c e α₀ δ j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · exact elementary_clo_ends hloop hdeg hno he hc
  · rcases hadm with h | ⟨hα, h7⟩
    · omega
    · exact hNB c α₀ δ hc j hj1 hj hα h7
theorem AgreeAt.trans {c₁ c₂ : ι → Fin k} {W W' : Finset V} (h₁ : AgreeAt ends s c c₁ W)
    (h₂ : AgreeAt ends s c₁ c₂ W') (Z : Finset V) (hZ : Z ⊆ W) (hZ' : Z ⊆ W') :
    AgreeAt ends s c c₂ Z :=
  fun i hi v hv hI => (h₁ i hi v (hZ hv) hI).trans (h₂ i hi v (hZ' hv) hI)
theorem IsExit.swap_out {X : Finset V} (hcl : Closed ends s c X) {α β μ : Fin k} {z w : V}
    (hz : z ∈ X) (hzα : Misses ends s c z α) (hw : w ∈ X) (hwμ : Misses ends s c w μ)
    (hαβ : α ≠ β) (hμβ : μ ≠ β) {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hE : IsExit ends s c α β X x g m) :
    IsExit ends s (kempeSwap ends c α μ {u | u ∉ X}) μ β X x g m := by
  have hC₁ : KempeClosed ends s c α μ {u | u ∉ X} := hcl.kempeClosed_compl hz hw hzα hwμ
  have hfirst := hE.first_colour hcl ⟨z, hz, hzα⟩
  refine ⟨hE.one_le, ⟨hE.path.inj, hE.path.mem, fun l h1 h2 => ?_, hE.path.joins⟩, hE.start,
    hE.out, ?_⟩
  · by_cases hl1 : l = 1
    · subst hl1
      right
      rw [kempeSwap_eq_of_ne (by rw [hfirst]; exact hαβ.symm) (by rw [hfirst]; exact hμβ.symm),
        hfirst]
    · have hJ := hE.path.joins l h1 h2
      have hout : (ends (g l)).1 ∈ {u | u ∉ X} := by
        rcases hJ with ⟨e1, _⟩ | ⟨e1, _⟩
        · rw [e1]; exact hE.out l h1 h2
        · rw [e1]; exact hE.out (l - 1) (by omega) (by omega)
      rcases hE.path.col l h1 h2 with h | h
      · left
        rw [show kempeSwap ends c α μ {u | u ∉ X} (g l) = _ from kempeSwap_mem_or (Or.inl h),
          if_pos hout, h, Equiv.swap_apply_left]
      · right
        rw [kempeSwap_eq_of_ne (by rw [h]; exact hαβ.symm) (by rw [h]; exact hμβ.symm), h]
  · have hxm : x m ∈ {u | u ∉ X} := hE.out m hE.one_le le_rfl
    unfold MissAB
    rw [misses_kempeSwap_of_mem_iff hC₁ hxm, misses_kempeSwap_of_mem_iff hC₁ hxm,
      Equiv.swap_apply_right]
    by_cases hαμ : α = μ
    · subst hαμ
      rw [Equiv.swap_self, Equiv.refl_apply]
      exact hE.last
    · rw [Equiv.swap_apply_of_ne_of_ne hαβ.symm hμβ.symm]
      exact hE.last
def ExitInner (ends : ι → V × V) (s : Finset ι) (e : ι) (k : ℕ) (n N : ℕ) : Prop :=
  ∀ j ≤ n, ∀ (c : ι → Fin k) (α₀ : Fin k) (δ : ℕ → Fin k), ProperOn ends s c →
    Adm ends s e c α₀ j → ∀ α β : Fin k, ∀ z ∈ stage ends s c e α₀ δ j, Misses ends s c z α →
    ∀ (x₁ x₂ : ℕ → V) (g₁ g₂ : ℕ → ι) (m₁ m₂ : ℕ),
      IsExit ends s c α β (stage ends s c e α₀ δ j) x₁ g₁ m₁ →
      IsExit ends s c α β (stage ends s c e α₀ δ j) x₂ g₂ m₂ → x₁ m₁ ≠ x₂ m₂ → m₁ + m₂ ≤ N →
      False
variable [Fintype ι]
theorem exit_stage_core (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < n, ExitUniq ends s e k i) {N : ℕ}
    (IH : ∀ N' < N, ExitInner ends s e k n N') {j : ℕ} (hjn : j ≤ n) (hc : ProperOn ends s c)
    (hadm : Adm ends s e c α₀ j) {α β : Fin k} {z : V} (hz : z ∈ stage ends s c e α₀ δ j)
    (hzα : Misses ends s c z α) {x₁ x₂ : ℕ → V} {g₁ g₂ : ℕ → ι} {m₁ m₂ : ℕ}
    (hE₁ : IsExit ends s c α β (stage ends s c e α₀ δ j) x₁ g₁ m₁)
    (hE₂ : IsExit ends s c α β (stage ends s c e α₀ δ j) x₂ g₂ m₂) (hne : x₁ m₁ ≠ x₂ m₂)
    (hN : m₁ + m₂ ≤ N) {jx rx : ℕ} (hjx : jx ≤ j)
    (hxL : x₁ 0 ∈ layer ends s c (Wset ends s c e α₀ δ jx) rx)
    (hxmin : ∀ r' < rx, x₁ 0 ∉ layer ends s c (Wset ends s c e α₀ δ jx) r')
    (hxj : 1 ≤ jx → x₁ 0 ∉ stage ends s c e α₀ δ (jx - 1))
    (hyL : x₂ 0 ∈ layer ends s c (Wset ends s c e α₀ δ jx) rx) : False := by
  set X := stage ends s c e α₀ δ j with hXdef
  have hcl : Closed ends s c X := stage_closed j
  have hα : ∃ v ∈ X, Misses ends s c v α := ⟨z, hz, hzα⟩
  have hb₁ := hE₁.first_colour hcl hα
  have hb₂ := hE₂.first_colour hcl hα
  have hβX : ∀ v ∈ X, ¬ Misses ends s c v β := by
    intro v hv hm
    have hJ := hE₁.path.joins 1 le_rfl hE₁.one_le
    have hb : IsBoundary ends X (g₁ 1) := by
      have h1 : x₁ 1 ∉ X := hE₁.out 1 le_rfl hE₁.one_le
      unfold IsBoundary
      rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · right; rw [e1, e2]; exact ⟨h1, hE₁.start⟩
      · left; rw [e1, e2]; exact ⟨hE₁.start, h1⟩
    exact hcl _ (hE₁.path.mem 1 le_rfl hE₁.one_le) hb v hv (by rw [hb₁]; exact hm)
  have hαβ : α ≠ β := fun h => hβX z hz (h ▸ hzα)
  have hxX : x₁ 0 ∈ X := hE₁.start
  have hyX : x₂ 0 ∈ X := hE₂.start
  have hxy : x₁ 0 ≠ x₂ 0 := fun h => hne (hE₁.eq_end_of_eq_start hc hcl hα hE₂ h)
  obtain ⟨μ, hμ⟩ := exists_misses hdeg s c (x₁ 0)
  have hμβ : μ ≠ β := fun h => hβX _ hxX (h ▸ hμ)
  have hC₁ : KempeClosed ends s c α μ {w | w ∉ X} := hcl.kempeClosed_compl hz hxX hzα hμ
  set σ₁ := kempeSwap ends c α μ {w | w ∉ X} with hσ₁def
  have hσ₁ : ProperOn ends s σ₁ := hc.kempeSwap hC₁
  have ag₁ : AgreeAt ends s c σ₁ X := by
    intro i hi v hv hI
    by_cases h1 : (ends i).1 ∈ X
    · exact (kempeSwap_of_first_notMem (by simpa using h1)).symm
    · have hb : IsBoundary ends X i := by
        unfold IsBoundary
        rcases hI with h | h
        · exact absurd (h ▸ hv) h1
        · right; exact ⟨h1, h ▸ hv⟩
      exact (kempeSwap_eq_of_ne (fun h => hcl i hi hb z hz (by rw [h]; exact hzα))
        (fun h => hcl i hi hb _ hxX (by rw [h]; exact hμ))).symm
  have hE₁' := hE₁.swap_out hcl hz hzα hxX hμ hαβ hμβ
  have hE₂' := hE₂.swap_out hcl hz hzα hxX hμ hαβ hμβ
  have hxμ₁ : Misses ends s σ₁ (x₁ 0) μ := (ag₁.misses_iff hxX μ).mp hμ
  have hC₂ : KempeClosed ends s σ₁ μ β (pathSet x₁ m₁) :=
    hE₁'.path.kempeClosed hσ₁ hE₁'.one_le (Or.inl hxμ₁) hE₁'.last
  set σ₂ := kempeSwap ends σ₁ μ β (pathSet x₁ m₁) with hσ₂def
  have hσ₂ : ProperOn ends s σ₂ := hσ₁.kempeSwap hC₂
  have pathX : ∀ v ∈ X, v ∈ pathSet x₁ m₁ → v = x₁ 0 := by
    intro v hv hvP
    obtain ⟨l, hl, rfl⟩ := mem_pathSet.mp hvP
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · rfl
    · exact absurd hv (hE₁.out l hl0 hl)
  have hx0P : x₁ 0 ∈ pathSet x₁ m₁ := mem_pathSet.mpr ⟨0, Nat.zero_le _, rfl⟩
  have ag₁₂ : AgreeAt ends s σ₁ σ₂ (X.erase (x₁ 0)) := by
    intro i hi v hv hI
    obtain ⟨hvx, hvX⟩ := mem_erase.mp hv
    by_cases hcol : σ₁ i = μ ∨ σ₁ i = β
    · by_cases h1 : (ends i).1 ∈ pathSet x₁ m₁
      · exfalso
        have h2 := (hC₂ i hi hcol).mp h1
        have hvP : v ∈ pathSet x₁ m₁ := by
          rcases hI with h | h
          · exact h ▸ h1
          · exact h ▸ h2
        exact hvx (pathX v hvX hvP)
      · exact (kempeSwap_of_first_notMem h1).symm
    · push Not at hcol
      exact (kempeSwap_eq_of_ne hcol.1 hcol.2).symm
  have agE : ∀ Z : Finset V, Z ⊆ X → x₁ 0 ∉ Z → AgreeAt ends s c σ₂ Z := fun Z hZ hxZ =>
    ag₁.trans ag₁₂ Z hZ (fun v hv => mem_erase.mpr ⟨fun h => hxZ (h ▸ hv), hZ hv⟩)
  have agIn : AgreeIn ends s c σ₂ X := by
    intro i hi h1 h2
    rw [ag₁ i hi _ h1 (Or.inl rfl)]
    by_cases hcol : σ₁ i = μ ∨ σ₁ i = β
    · by_cases hP1 : (ends i).1 ∈ pathSet x₁ m₁
      · exfalso
        have hP2 := (hC₂ i hi hcol).mp hP1
        exact hloop i ((pathX _ h1 hP1).trans (pathX _ h2 hP2).symm)
      · exact (kempeSwap_of_first_notMem hP1).symm
    · push Not at hcol
      exact (kempeSwap_eq_of_ne hcol.1 hcol.2).symm
  have hyP : ∀ l ≤ m₂, x₂ l ∉ pathSet x₁ m₁ := by
    intro l hl hP
    have h0P := (hE₂'.path.mem_iff_of_closed hC₂ l hl).mp hP
    exact hxy (pathX _ hyX h0P).symm
  have hPx : IsChainPath ends s σ₂ μ β x₁ g₁ m₁ := hE₁'.path.kempeSwap_same _
  have hPy : IsChainPath ends s σ₂ μ β x₂ g₂ m₂ := hE₂'.path.kempeSwap_same _
  have hxβ : Misses ends s σ₂ (x₁ 0) β := by
    rw [misses_kempeSwap_of_mem_iff hC₂ hx0P, Equiv.swap_apply_right]; exact hxμ₁
  have hxend : MissAB ends s σ₂ μ β (x₁ m₁) := hE₁'.last.kempeSwap hC₂
  have hyend : MissAB ends s σ₂ μ β (x₂ m₂) := hE₂'.last.kempeSwap hC₂
  have hJy := hE₂.path.joins 1 le_rfl hE₂.one_le
  simp only [Nat.sub_self] at hJy
  have hy1col : σ₂ (g₂ 1) = β := by
    have hfirst : (ends (g₂ 1)).1 ∉ pathSet x₁ m₁ := by
      rcases hJy with ⟨e1, _⟩ | ⟨e1, _⟩
      · rw [e1]; exact hyP 1 hE₂.one_le
      · rw [e1]; exact hyP 0 (Nat.zero_le _)
    rw [hσ₂def, kempeSwap_of_first_notMem hfirst, ← ag₁ _ (hE₂.path.mem 1 le_rfl hE₂.one_le) _ hyX
      hJy.incident_right, hb₂]
  set T0 := stage ends s σ₂ e α₀ δ jx with hT0def
  have hT0cl : Closed ends s σ₂ T0 := stage_closed jx
  have hstX : ∀ i ≤ jx, stage ends s c e α₀ δ i ⊆ X := fun i hi => stage_mono (hi.trans hjx)
  have hadm₂ : Adm ends s e σ₂ α₀ jx := by
    rcases Nat.eq_zero_or_pos jx with h0 | hjx1
    · exact Or.inl h0
    rcases hadm with h | ⟨hαe, h7⟩
    · omega
    have hx0 : x₁ 0 ∉ stage ends s c e α₀ δ 0 := fun h =>
      hxj hjx1 (stage_mono (Nat.zero_le _) h)
    have hag0 := agE _ (hstX 0 (Nat.zero_le _)) hx0
    have hends := endsSet_subset_stage (ends := ends) (s := s) (c := c) (e := e) (α₀ := α₀)
      (δ := δ) 0
    unfold endsSet at hends
    refine Or.inr ⟨?_, ?_⟩
    · rcases hαe with h | h
      · exact Or.inl ((hag0.misses_iff (hends (by simp)) _).mp h)
      · exact Or.inr ((hag0.misses_iff (hends (by simp)) _).mp h)
    · rw [clo_congr (stage_closed 0) (subset_clo _) hag0]; exact h7
  have hel₂ : Elementary ends s σ₂ T0 :=
    elementary_stage hloop hdeg hno he hNB hσ₂ hadm₂ (hjx.trans hjn)
  have hWW : Wset ends s c e α₀ δ jx ⊆ Wset ends s σ₂ e α₀ δ jx := by
    rcases Nat.eq_zero_or_pos jx with h0 | hjx1
    · rw [h0]; exact Subset.rfl
    obtain ⟨J, hJ⟩ : ∃ J, jx = J + 1 := ⟨jx - 1, by omega⟩
    rcases hadm with h | ⟨hαe, h7⟩
    · omega
    have hxJ : x₁ 0 ∉ stage ends s c e α₀ δ J := by
      have := hxj hjx1; rwa [hJ, Nat.add_sub_cancel] at this
    have hagJ := agE _ (hstX J (by omega)) hxJ
    have heq := stage_eq_of_agree (δ := δ) hc hloop hαe h7
      (fun i hi => hEU i (by omega)) hagJ J le_rfl
    rw [hJ]
    show plus ends s c α₀ (δ J) (stage ends s c e α₀ δ J) ⊆
      plus ends s σ₂ α₀ (δ J) (stage ends s σ₂ e α₀ δ J)
    rw [heq]
    exact plus_subset_of_agreeIn agIn ((plus_subset_stage_succ J).trans (hstX (J + 1) (by omega)))
  have htrans := layer_transfer (c := c) (c' := σ₂) hWW (r := rx) (fun m hm =>
    agE _ ((layer_Wset_subset_stage jx m).trans (hstX jx le_rfl)) (hxmin m hm))
  have hxT0 : x₁ 0 ∈ T0 := by
    rw [hT0def, stage_eq_clo_Wset]; exact layer_subset_clo _ _ (htrans rx le_rfl hxL)
  have hyT0 : x₂ 0 ∈ T0 := by
    rw [hT0def, stage_eq_clo_Wset]; exact layer_subset_clo _ _ (htrans rx le_rfl hyL)
  have hy1T0 : x₂ 1 ∈ T0 := by
    by_contra hout
    have hb : IsBoundary ends T0 (g₂ 1) := by
      unfold IsBoundary
      rcases hJy with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · right; rw [e1, e2]; exact ⟨hout, hyT0⟩
      · left; rw [e1, e2]; exact ⟨hyT0, hout⟩
    exact hT0cl _ (hE₂.path.mem 1 le_rfl hE₂.one_le) hb _ hxT0 (by rw [hy1col]; exact hxβ)
  have hx_xm : x₁ 0 ≠ x₁ m₁ := fun h => by
    have := hE₁.path.inj 0 (Nat.zero_le _) m₁ le_rfl h; have := hE₁.one_le; omega
  have hx_ym : x₁ 0 ≠ x₂ m₂ := fun h => hE₂.out m₂ hE₂.one_le le_rfl (h ▸ hxX)
  by_cases hin : x₁ m₁ ∈ T0 ∨ x₂ m₂ ∈ T0
  ·
    have key : ∀ w, w ∈ T0 → w ≠ x₁ 0 → MissAB ends s σ₂ μ β w →
        (x₁ m₁ ∈ T0 ∧ x₂ m₂ ∈ T0) := by
      intro w hw hwx hwm
      rcases hwm with hwμ | hwβ
      · have hK : KempeClosed ends s σ₂ μ β {u | u ∈ T0} := hT0cl.kempeClosed hw hxT0 hwμ hxβ
        exact ⟨(hPx.mem_iff_of_closed hK m₁ le_rfl).mpr hxT0,
          (hPy.mem_iff_of_closed hK m₂ le_rfl).mpr hyT0⟩
      · exact absurd hwβ (fun h => hel₂ _ hxT0 _ hw hwx.symm _ hxβ h)
    have hboth : x₁ m₁ ∈ T0 ∧ x₂ m₂ ∈ T0 := by
      rcases hin with h | h
      · exact key _ h hx_xm.symm hxend
      · exact key _ h hx_ym.symm hyend
    exact not_three_missAB hel₂ hxT0 hboth.1 hboth.2 hx_xm hx_ym hne (Or.inr hxβ) hxend hyend
  ·
    push Not at hin
    obtain ⟨l₁, hl₁, -, -, hF₁⟩ := exists_exit_suffix hPx hxT0 hin.1 hxend
    obtain ⟨l₂, hl₂, -, hlast₂, hF₂⟩ := exists_exit_suffix hPy hyT0 hin.2 hyend
    have hl₂1 : 1 ≤ l₂ := by
      by_contra h0
      exact hlast₂ 1 (by omega) hE₂.one_le hy1T0
    have sw : ∀ {x : ℕ → V} {g : ℕ → ι} {m : ℕ}, IsExit ends s σ₂ μ β T0 x g m →
        IsExit ends s σ₂ β μ T0 x g m := fun hF =>
      ⟨hF.one_le, hF.path.symm, hF.start, hF.out, hF.last.symm⟩
    have e₁ : x₁ (l₁ + (m₁ - l₁)) = x₁ m₁ := by rw [show l₁ + (m₁ - l₁) = m₁ by omega]
    have e₂ : x₂ (l₂ + (m₂ - l₂)) = x₂ m₂ := by rw [show l₂ + (m₂ - l₂) = m₂ by omega]
    exact IH (m₁ - l₁ + (m₂ - l₂)) (by omega) jx (hjx.trans hjn) σ₂ α₀ δ hσ₂ hadm₂ β μ (x₁ 0)
      hxT0 hxβ _ _ _ _ _ _ (sw hF₁) (sw hF₂) (by rw [e₁, e₂]; exact hne) le_rfl
theorem exitInner_step (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < n, ExitUniq ends s e k i) {N : ℕ}
    (IH : ∀ N' < N, ExitInner ends s e k n N') : ExitInner ends s e k n N := by
  intro j hjn c α₀ δ hc hadm α β z hz hzα x₁ x₂ g₁ g₂ m₁ m₂ hE₁ hE₂ hne hN
  obtain ⟨j₁, hj₁, r₁, hL₁, hS₁, hM₁⟩ := exists_pos hE₁.start
  obtain ⟨j₂, hj₂, r₂, hL₂, hS₂, hM₂⟩ := exists_pos hE₂.start
  have up : ∀ {ja jb ra rb : ℕ} {v : V}, v ∈ layer ends s c (Wset ends s c e α₀ δ jb) rb →
      (jb < ja ∨ (jb = ja ∧ rb ≤ ra)) → v ∈ layer ends s c (Wset ends s c e α₀ δ ja) ra := by
    intro ja jb ra rb v hv hlt
    rcases hlt with hlt | ⟨rfl, hle⟩
    · have h1 := layer_Wset_subset_stage jb rb hv
      exact subset_layer _ _ (stage_pred_subset_Wset (by omega) (stage_mono (by omega) h1))
    · exact layer_mono _ hle hv
  by_cases h : j₂ < j₁ ∨ (j₂ = j₁ ∧ r₂ ≤ r₁)
  · exact exit_stage_core hloop hdeg hno he hNB hEU IH hjn hc hadm hz hzα hE₁ hE₂ hne hN hj₁ hL₁
      hM₁ hS₁ (up hL₂ h)
  · have h' : j₁ < j₂ ∨ (j₁ = j₂ ∧ r₁ ≤ r₂) := by omega
    exact exit_stage_core hloop hdeg hno he hNB hEU IH hjn hc hadm hz hzα hE₂ hE₁ (Ne.symm hne)
      (by omega) hj₂ hL₂ hM₂ hS₂ (up hL₁ h')
theorem exitUniq_of_noBad (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) :
    ∀ n, NoBad ends s e k n → ExitUniq ends s e k n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
    intro hNB
    have hEU : ∀ i < n, ExitUniq ends s e k i := fun i hi => ihn i hi (hNB.mono hi.le)
    have inner : ∀ N, ExitInner ends s e k n N := by
      intro N
      induction N using Nat.strong_induction_on with
      | _ N ih => exact exitInner_step hloop hdeg hno he hNB hEU ih
    intro c α₀ δ hc hadm α β hz x₁ x₂ g₁ g₂ m₁ m₂ hE₁ hE₂
    obtain ⟨z, hz, hzα⟩ := hz
    by_contra hne
    exact inner (m₁ + m₂) n le_rfl c α₀ δ hc hadm α β z hz hzα x₁ x₂ g₁ g₂ m₁ m₂ hE₁ hE₂ hne
      le_rfl
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}
variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {j : ℕ} {z : V} {π : Fin k} {F₁ F₂ : Finset ι}
  {a₁ a₂ u v : V}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {j : ℕ} {z : V} {π : Fin k} {F₁ F₂ : Finset ι}
  {a₁ a₂ u v : V}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}
variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {j : ℕ} {z : V} {π : Fin k}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {j : ℕ} {z : V} {π : Fin k}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {T : Finset V} {p q : Fin k}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
variable {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
variable {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {e : ι} {c c' : ι → Fin k} {α₀ : Fin k} {δ : ℕ → Fin k}
variable {W : Finset V} {C : Set (Fin k)}
variable {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
theorem stage_congr_delta {δ' : ℕ → Fin k} :
    ∀ j, (∀ i < j, δ i = δ' i) → stage ends s c e α₀ δ j = stage ends s c e α₀ δ' j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro h
    rw [stage_succ, stage_succ, ih (fun i hi => h i (by omega)), h j (by omega)]
variable {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {B : Finset V} {y : ℕ → V} {f : ℕ → ι}
variable {Dn : Finset (Fin k)} {G : Fin k → Finset (Fin k)} {X Y : Finset V} {d x : Fin k}
variable {α₀ γ : Fin k} {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c c' : ι → Fin k} {B : Finset V} {y : ℕ → V} {f : ℕ → ι} {Dn : Finset (Fin k)}
  {G : Fin k → Finset (Fin k)} {X : Finset V} {α₀ γ : Fin k} {pb : ℕ → ℕ}
  {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
variable {c' : ι → Fin k} {a b : Fin k}
variable {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {T : Finset V} {p q : Fin k}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c c' : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {T : Finset V} {p q : Fin k}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
variable {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {α₀ : Fin k}
variable {e : ι} {δ : ℕ → Fin k} {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {n : ℕ} {L : ℕ → Finset V}
  {w : ℕ → V} {m : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {n : ℕ} {L : ℕ → Finset V}
  {w : ℕ → V} {m : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {α₀ : Fin k}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {j : ℕ}
  {z : V} {π : Fin k} {F₁ F₂ : Finset ι} {a₁ a₂ u v : V}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {j : ℕ}
  {z : V} {π : Fin k} {F₁ F₂ : Finset ι} {a₁ a₂ u v : V}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {n : ℕ} {L : ℕ → Finset V}
  {w : ℕ → V} {m : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {j : ℕ}
  {z : V} {π : Fin k} {H F₁ F₂ : Finset ι} {a₁ a₂ u v ω : V} {ε : Fin k} {Fm : Finset (Fin k)} {Ω : Prop}
  {c₀ : ι → Fin k}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {j : ℕ}
  {z : V} {π : Fin k} {H F₁ F₂ : Finset ι} {a₁ a₂ u v ω : V} {ε : Fin k} {Fm : Finset (Fin k)}
  {Ω : Prop} {c₀ : ι → Fin k}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {j : ℕ}
  {z : V} {π : Fin k} {H F₁ F₂ : Finset ι} {a₁ a₂ u v ω : V} {ε τ : Fin k}
  {Fm : Finset (Fin k)} {c₀ : ι → Fin k} {p₁ : ℕ → V} {q₁ : ℕ → ι} {M₁ lw : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {j : ℕ}
  {z : V} {π : Fin k} {H F₁ F₂ G₁ G₂ : Finset ι} {a₁ a₂ b₁ b₂ u v ω : V} {ε τ : Fin k}
  {Fm : Finset (Fin k)} {Ω : Prop} {c₀ : ι → Fin k} {p₁ : ℕ → V} {q₁ : ℕ → ι} {M₁ lw : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {j : ℕ}
  {z : V} {π : Fin k} {H : Finset ι} {a₁ a₂ u v ω : V} {ε : Fin k}
  {Fm : Finset (Fin k)} {Ω : Prop} {c₀ : ι → Fin k}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {j : ℕ}
  {z : V} {π τ η : Fin k} {H F₁ F₂ : Finset ι} {a₁ a₂ u v ω : V}
  {Fm : Finset (Fin k)} {c₀ : ι → Fin k} {p₁ : ℕ → V} {q₁ : ℕ → ι} {M₁ lw : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {j : ℕ} {z : V} {π : Fin k} {H : Finset ι}
  {a₁ a₂ u v ω : V} {ε : Fin k} {Fm : Finset (Fin k)}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {j : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
variable {c : ι → Fin k} {X : Finset V} {α β : Fin k} {x₁ x₂ x₃ : ℕ → V} {g₁ g₂ g₃ : ℕ → ι}
  {m₁ m₂ m₃ : ℕ}
variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c c' : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {B : Finset V} {y : ℕ → V} {f : ℕ → ι}
  {Dn : Finset (Fin k)} {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {B : Finset V} {y y' : ℕ → V} {f f' : ℕ → ι} {Dn : Finset (Fin k)}
  {G : Fin k → Finset (Fin k)} {α₀ γ : Fin k}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {B : Finset V} {y y' : ℕ → V} {f f' : ℕ → ι} {Dn : Finset (Fin k)}
  {G : Fin k → Finset (Fin k)} {α₀ γ : Fin k} {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)}
  {q P : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {B : Finset V} {y : ℕ → V} {f : ℕ → ι} {Dn : Finset (Fin k)}
  {α₀ γ : Fin k} {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)}
variable {j : ℕ} {α β η : Fin k} {x₁ x₂ : ℕ → V} {g₁ g₂ : ℕ → ι} {m₁ m₂ t₂ : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {j : ℕ} {α β : Fin k}
variable {x₁ x₂ : ℕ → V} {g₁ g₂ : ℕ → ι} {m₁ m₂ t₂ : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι}
variable {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c c' : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {P : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {Dn : Finset (Fin k)} {B : Finset V} {y : ℕ → V} {f : ℕ → ι}
  {α₀ γ : Fin k} {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ : Fin k}
omit [Fintype ι] in
theorem IsBoundary.exists_inner {X : Finset V} {i : ι} (h : IsBoundary ends X i) :
    ∃ a ∈ X, Incident ends i a := by
  rcases h with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact ⟨_, h1, Or.inl rfl⟩
  · exact ⟨_, h2, Or.inr rfl⟩
theorem stage_grows (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (hno : NoExt ends s e k) (he : e ∉ s) (hc : ProperOn ends s c) (hα : MissEnd ends s c e α₀)
    (h7 : 7 ≤ (clo ends s c (endsSet ends e)).card)
    (hNB : ∀ n, NoBad ends s e k n) (δ : ℕ → Fin k) (n : ℕ)
    (hsc : ¬ StronglyClosed ends s c (stage ends s c e α₀ δ n)) :
    ∃ β, ∃ v, v ∉ stage ends s c e α₀ δ n ∧ v ∈ plus ends s c α₀ β (stage ends s c e α₀ δ n) := by
  set X := stage ends s c e α₀ δ n with hX
  have hcl : Closed ends s c X := stage_closed n
  have hEU : ExitUniq ends s e k n := exitUniq_of_noBad hloop hdeg hno he n (hNB n)
  obtain ⟨z, hz, hzα⟩ := hα.exists_mem (α₀ := α₀) (δ := δ) n
  have hαX : ∀ i ∈ s, IsBoundary ends X i → c i ≠ α₀ := fun i hi hb h =>
    hcl i hi hb z hz (h ▸ hzα)
  obtain ⟨β, hβ⟩ : ∃ β, 1 < (s.filter fun i => IsBoundary ends X i ∧ c i = β).card := by
    by_contra h
    push Not at h
    exact hsc ⟨hcl, h⟩
  obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp hβ
  simp only [mem_filter] at hi₁ hi₂
  obtain ⟨hi₁s, hb₁, hc₁⟩ := hi₁
  obtain ⟨hi₂s, hb₂, hc₂⟩ := hi₂
  have hαβ : α₀ ≠ β := fun h => hαX i₁ hi₁s hb₁ (hc₁.trans h.symm)
  have step : ∀ i, i ∈ s → IsBoundary ends X i → c i = β →
      (∃ v, v ∉ X ∧ v ∈ plus ends s c α₀ β X) ∨
      ∃ (x : ℕ → V) (g : ℕ → ι) (m : ℕ), IsExit ends s c α₀ β X x g m ∧ g 1 = i := by
    intro i his hb hci
    obtain ⟨a, ha, hia⟩ := hb.exists_inner
    obtain ⟨x, g, m, hP, hm1, hx0, hg1, hret | hE⟩ :=
      exit_or_return hc hloop hαβ hαX ha his hb hia hci
    · left
      obtain ⟨hxm, hint⟩ := hret
      have hm2 : 2 ≤ m := by
        by_contra hlt
        obtain rfl : m = 1 := by omega
        have hJ := hP.joins 1 le_rfl le_rfl
        rw [hg1] at hJ
        simp only [Nat.sub_self] at hJ
        rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact h2 (e2 ▸ hx0 ▸ ha)
        · exact h2 (e2 ▸ hxm)
        · exact h1 (e1 ▸ hxm)
        · exact h1 (e1 ▸ hx0 ▸ ha)
      refine ⟨x 1, hint 1 (by omega) (by omega), mem_plus.mpr (Or.inr ?_)⟩
      exact ⟨x, g, m, hP, hx0 ▸ ha, hxm, hint, 1, by omega, by omega, rfl⟩
    · exact Or.inr ⟨x, g, m, hE, hg1⟩
  rcases step i₁ hi₁s hb₁ hc₁ with h | ⟨x₁, g₁, m₁, hE₁, hg₁⟩
  · obtain ⟨v, hv1, hv2⟩ := h
    exact ⟨β, v, hv1, hv2⟩
  rcases step i₂ hi₂s hb₂ hc₂ with h | ⟨x₂, g₂, m₂, hE₂, hg₂⟩
  · obtain ⟨v, hv1, hv2⟩ := h
    exact ⟨β, v, hv1, hv2⟩
  exfalso
  have hend := hEU c α₀ δ hc (Adm.of_pos hα h7) α₀ β ⟨z, hz, hzα⟩ x₁ x₂ g₁ g₂ m₁ m₂ hE₁ hE₂
  obtain ⟨-, hall⟩ := hE₁.eq_of_eq_end hc hE₂ hend
  exact hne (hg₁.symm.trans (((hall 1 hE₁.one_le).2 le_rfl).trans hg₂))
theorem exists_stronglyClosed_stage
    (hgrow : ∀ (δ : ℕ → Fin k) (n : ℕ), ¬ StronglyClosed ends s c (stage ends s c e α₀ δ n) →
      ∃ β, ∃ v, v ∉ stage ends s c e α₀ δ n ∧ v ∈ plus ends s c α₀ β (stage ends s c e α₀ δ n)) :
    ∃ (δ : ℕ → Fin k) (n : ℕ), StronglyClosed ends s c (stage ends s c e α₀ δ n) := by
  by_contra hno
  push Not at hno
  have big : ∀ N, ∃ δ : ℕ → Fin k, N ≤ (stage ends s c e α₀ δ N).card := by
    intro N
    induction N with
    | zero => exact ⟨fun _ => α₀, Nat.zero_le _⟩
    | succ N ih =>
      obtain ⟨δ, hδ⟩ := ih
      obtain ⟨β, v, hv1, hv2⟩ := hgrow δ N (hno δ N)
      refine ⟨Function.update δ N β, ?_⟩
      have hst : stage ends s c e α₀ (Function.update δ N β) N = stage ends s c e α₀ δ N :=
        stage_congr_delta N (fun i hi => Function.update_of_ne (Nat.ne_of_lt hi) β δ)
      have hsub : insert v (stage ends s c e α₀ δ N) ⊆
          stage ends s c e α₀ (Function.update δ N β) (N + 1) := by
        rw [stage_succ, hst, Function.update_self]
        refine (insert_subset hv2 ?_).trans (subset_clo _)
        intro u hu
        exact mem_plus.mpr (Or.inl hu)
      have := card_le_card hsub
      rw [card_insert_of_notMem hv1] at this
      omega
  obtain ⟨δ, hδ⟩ := big (Fintype.card V + 1)
  have := card_le_univ (stage ends s c e α₀ δ (Fintype.card V + 1))
  omega
theorem colourable (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (hρ : DensityLe ends k)
    (hElem : ∀ (s : Finset ι) e, NoExt ends s e k → e ∉ s → ∀ n, NoBad ends s e k n) :
    ∀ s : Finset ι, ∃ c : ι → Fin k, ProperOn ends s c := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    by_cases hk : 0 < k
    · exact ⟨fun _ => ⟨0, hk⟩, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    · have : IsEmpty ι := ⟨fun i => by have := hdeg (ends i).1; omega⟩
      exact ⟨fun i => isEmptyElim i, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert e s₀ he ih =>
    obtain ⟨c₀, hc₀⟩ := ih
    by_contra hno'
    have hno : NoExt ends s₀ e k := hno'
    obtain ⟨e', he', c', hc', y, f, p, hT, hp⟩ := exists_tt_ge_six hloop hdeg hρ hno he hc₀
    have he's : e' ∉ (insert e s₀).erase e' := Finset.notMem_erase e' _
    have hno₁ : NoExt ends ((insert e s₀).erase e') e' k := noExt_erase hno he'
    have h7 : 7 ≤ (clo ends ((insert e s₀).erase e') c' (endsSet ends e')).card := by
      have hsub : vertsOf y p ⊆ clo ends ((insert e s₀).erase e') c' (endsSet ends e') := by
        intro v hv
        obtain ⟨a, ha, rfl⟩ := mem_vertsOf.mp hv
        exact hT.mem_clo a ha
      have := card_le_card hsub
      rw [hT.card_vertsOf] at this
      omega
    obtain ⟨α₀, hα₀⟩ := exists_misses hdeg ((insert e s₀).erase e') c' (ends e').1
    have hα : MissEnd ends ((insert e s₀).erase e') c' e' α₀ := Or.inl hα₀
    have hNB := hElem _ _ hno₁ he's
    obtain ⟨δ, n, hsc⟩ := exists_stronglyClosed_stage (α₀ := α₀)
      (stage_grows hloop hdeg hno₁ he's hc' hα h7 hNB)
    have hel := elementary_stage hloop hdeg hno₁ he's (hNB n) hc' (Adm.of_pos hα h7) le_rfl
      (δ := δ)
    have hends := endsSet_subset_stage (ends := ends) (s := (insert e s₀).erase e') (c := c')
      (e := e') (α₀ := α₀) (δ := δ) n
    exact not_elementary_stronglyClosed hloop hρ hc' he's
      ⟨hends (by simp [endsSet]), hends (by simp [endsSet])⟩ hα₀ hel hsc
end GoldbergSeymour
end
open scoped Sym2

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_opg_seymours_r_graph_conjecture_R2.H2 := by
  intro V E _ _ _ p k I J P M C A T B hl hd
  have close_eq (s : Finset E) (c : E → Fin k) (X : Finset V) :
      C s c X = GoldbergSeymour.clo p s c X := by
    unfold C GoldbergSeymour.clo
    generalize Fintype.card V = n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [GoldbergSeymour.layer, ← ih]
      ext v
      simp only [GoldbergSeymour.mem_grow, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rfl
  have extend_eq (s : Finset E) (c : E → Fin k) (a b : Fin k) (X : Finset V) :
      A s c a b X = GoldbergSeymour.plus p s c a b X := by
    ext v
    simp only [A, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      GoldbergSeymour.mem_plus, GoldbergSeymour.InnerPath]
    constructor
    · rintro (h | ⟨x, g, m, hi, hd, h0, hm, hb, hl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨x, g, m, ⟨hi, fun l hle hge => (hd l hle hge).1,
          fun l hle hge => (hd l hle hge).2.1, fun l hle hge => (hd l hle hge).2.2⟩,
          h0, hm, hb, hl⟩
    · rintro (h | ⟨x, g, m, hp, h0, hm, hb, hl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨x, g, m, hp.inj,
          fun l hle hge => ⟨hp.mem l hle hge, hp.col l hle hge, hp.joins l hle hge⟩,
          h0, hm, hb, hl⟩
  have stage_eq (s : Finset E) (c : E → Fin k) (e : E) (a : Fin k) (d : ℕ → Fin k)
      (n : ℕ) : T s c e a d n = GoldbergSeymour.stage p s c e a d n := by
    induction n with
    | zero => exact close_eq _ _ _
    | succ n ih =>
      change C s c (A s c a (d n) (T s c e a d n)) = _
      rw [GoldbergSeymour.stage_succ, ih, extend_eq, close_eq]
  intro hden hel
  have hNB : ∀ (s : Finset E) e, GoldbergSeymour.NoExt p s e k → e ∉ s →
      ∀ n, GoldbergSeymour.NoBad p s e k n := by
    intro s e hno he n c a d hc j hj _
    intro hm h7
    have hc7 := h7
    change 7 ≤ (GoldbergSeymour.stage p s c e a d 0).card at hc7
    rw [← stage_eq] at hc7
    rw [← stage_eq]
    exact hel s e he hno c a d j hc hj hm hc7
  exact GoldbergSeymour.colourable hl hd hden hNB Finset.univ
