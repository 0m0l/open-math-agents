import OMAReductions.R_opg_seymours_r_graph_conjecture_R2

-- Copyright (c) 2026 Juan Pablo Traverso Gianini. SPDX-License-Identifier: Apache-2.0.
-- Adapted from jtraverso/goldberg-seymour @ 76b97d2 (GoldbergSeymour/HierFinal.lean: noBad_all and
-- everything it uses) and jtraverso/shannon-edge-colouring @ d590cfe. Changes: modules flattened into
-- one file, comments and declarations unused by the proof removed, the lemmas named prefix renamed
-- initialSegment; the final theorem connects noBad_all to the statement below.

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
theorem IsChainPath.reachable {α β : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c α β x g m) :
    ∀ l ≤ m, (kempeGraph ends s c α β).Reachable (x 0) (x l) := by
  intro l
  induction l with
  | zero => intro _; exact SimpleGraph.Reachable.refl _
  | succ l ih =>
    intro hl
    have hJ := hP.joins (l + 1) (by omega) hl
    rw [Nat.add_sub_cancel] at hJ
    have hne : x l ≠ x (l + 1) := fun h => by
      have := hP.inj l (by omega) (l + 1) hl h; omega
    have hadj : (kempeGraph ends s c α β).Adj (x l) (x (l + 1)) :=
      ⟨hne, g (l + 1), hP.mem (l + 1) (by omega) hl, hP.col (l + 1) (by omega) hl, hJ.symm⟩
    exact (ih (by omega)).trans hadj.reachable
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
theorem exists_other_end (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {α β : Fin k} (hαβ : α ≠ β) {z : V} (hz : MissAB ends s c α β z) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hiz : Incident ends i₀ z) (hcol₀ : c i₀ = α ∨ c i₀ = β) :
    ∃ w, w ≠ z ∧ MissAB ends s c α β w ∧ (kempeGraph ends s c α β).Reachable z w := by
  obtain ⟨x, g, m, hm1, hP, hx0, hmax⟩ := exists_maxChainPath hloop hi₀ hiz hcol₀
  refine ⟨x m, fun h => ?_, hP.end_missAB hc hloop hαβ hm1 (hx0 ▸ hz) hmax, ?_⟩
  · have := hP.inj m le_rfl 0 (Nat.zero_le _) (h.trans hx0.symm)
    omega
  · have := hP.reachable m le_rfl
    rwa [hx0] at this
theorem exists_exit_of_reachable {α β : Fin k} {X : Finset V} {w v : V}
    (hr : (kempeGraph ends s c α β).Reachable w v) (hv : v ∈ X) (hw : w ∉ X)
    (hwm : MissAB ends s c α β w) :
    ∃ (x : ℕ → V) (g : ℕ → ι) (m : ℕ), IsExit ends s c α β X x g m ∧ x m = w := by
  obtain ⟨W⟩ := hr
  obtain ⟨x, g, m, hm1, hP, hx0, hxm, hout⟩ := exists_chainPath {u | u ∈ X} W hv hw
  exact ⟨x, g, m, ⟨hm1, hP, hx0, hout, by rw [hxm]; exact hwm⟩, hxm⟩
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
variable [Fintype V] [Fintype ι]
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ} {e : ι}
  {c : ι → Fin k}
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
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ} {e : ι}
  {c : ι → Fin k}
section rotation
variable (hc : ProperOn ends s c) (he : e ∉ s) {i1 i2 : ι} (hi1 : i1 ∈ s) (hi2 : i2 ∈ s)
  {y0 y1 w : V} {a b : Fin k} (hJe : Joins ends e y0 y1) (hJ1 : Joins ends i1 y1 w)
  (hJ2 : Joins ends i2 w y0) (hc1 : c i1 = a) (hc2 : c i2 = b) (ha : Misses ends s c y0 a)
  (hb : Misses ends s c y1 b)
include hc he hi1 hi2 hJe hJ1 hJ2 hc1 hc2 ha hb
end rotation
variable [Fintype V] [Fintype ι]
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
theorem AgreeAt.symm {c' : ι → Fin k} {W : Finset V} (h : AgreeAt ends s c c' W) :
    AgreeAt ends s c' c W :=
  fun i hi v hv hI => (h i hi v hv hI).symm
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
theorem AgreeAt.closed_iff {c' : ι → Fin k} {W : Finset V} (h : AgreeAt ends s c c' W) :
    Closed ends s c W ↔ Closed ends s c' W := by
  constructor
  · intro hW i hi hb x hx hm
    have hci : c i = c' i := by
      unfold IsBoundary at hb
      rcases hb with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact h i hi _ h1 (Or.inl rfl)
      · exact h i hi _ h2 (Or.inr rfl)
    exact hW i hi hb x hx (by rw [hci]; exact (h.misses_iff hx _).mpr hm)
  · intro hW i hi hb x hx hm
    have hci : c i = c' i := by
      unfold IsBoundary at hb
      rcases hb with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact h i hi _ h1 (Or.inl rfl)
      · exact h i hi _ h2 (Or.inr rfl)
    exact hW i hi hb x hx (by rw [← hci]; exact (h.misses_iff hx _).mp hm)
theorem AgreeAt.elementary_iff {c' : ι → Fin k} {W : Finset V} (h : AgreeAt ends s c c' W) :
    Elementary ends s c W ↔ Elementary ends s c' W := by
  constructor
  · intro hel x hx y hy hxy β h1 h2
    exact hel x hx y hy hxy β ((h.misses_iff hx β).mpr h1) ((h.misses_iff hy β).mpr h2)
  · intro hel x hx y hy hxy β h1 h2
    exact hel x hx y hy hxy β ((h.misses_iff hx β).mp h1) ((h.misses_iff hy β).mp h2)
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
theorem layer_congr {c' : ι → Fin k} {U : Finset V} {r : ℕ}
    (h : AgreeAt ends s c c' (layer ends s c U r)) :
    ∀ m ≤ r + 1, layer ends s c' U m = layer ends s c U m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    rw [layer_succ, layer_succ, ih (by omega)]
    exact (h.grow_eq (layer_mono U (by omega))).symm
theorem agreeAt_kempeSwap_of_disjoint {α β : Fin k} {C : Set V}
    (hC : KempeClosed ends s c α β C) {W : Finset V} (hW : ∀ v ∈ W, v ∉ C) :
    AgreeAt ends s c (kempeSwap ends c α β C) W := by
  intro i hi v hv hI
  by_cases hc : c i = α ∨ c i = β
  · rw [kempeSwap_mem_or hc, if_neg]
    intro h1
    exact hW v hv ((hC.mem_of_incident hi hc hI).mpr h1)
  · rw [kempeSwap_of_not hc]
theorem exit_of_new_path_in (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {c' : ι → Fin k} (hc' : ProperOn ends s c') {α₀ δ : Fin k} {X Z : Finset V}
    (hXcl : Closed ends s c X) (hα : ∃ z ∈ X, Misses ends s c z α₀)
    (hX : AgreeAt ends s c c' X) (hZ : AgreeIn ends s c c' Z)
    (hplus : plus ends s c α₀ δ X ⊆ Z) {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hQ : IsChainPath ends s c' α₀ δ x g m) (hm : 2 ≤ m) (h0 : x 0 ∈ X) (hmX : x m ∈ X)
    (hint : ∀ l, 0 < l → l < m → x l ∉ X) (hdiff : ∃ l, 1 ≤ l ∧ l ≤ m ∧ c (g l) ≠ c' (g l)) :
    ∃ (y : ℕ → V) (h : ℕ → ι) (r : ℕ), IsExit ends s c α₀ δ X y h r ∧ y 0 = x 0 ∧ h 1 = g 1 := by
  obtain ⟨z, hz, hzα⟩ := hα
  have hg1 := hQ.mem 1 le_rfl (by omega)
  have hJ1 := hQ.joins 1 le_rfl (by omega)
  simp only [Nat.sub_self] at hJ1
  have hc1 : c (g 1) = c' (g 1) := hX _ hg1 _ h0 hJ1.incident_right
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
    have hRZ : ∀ l ≤ r, y l ∈ Z := fun l hl =>
      hplus (mem_plus_of_path hR (hy0 ▸ h0) hrX hrint l hl)
    have hRc' : IsChainPath ends s c' α₀ δ y h r := hR.of_agreeIn hZ hRZ
    have hag := hQ.agree_of_first hc' hRc' hy0.symm (fun _ _ => hh1.symm)
    have hmr : m = r := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have := (hag m le_rfl hlt.le).1
        exact hrint m (by omega) hlt (this ▸ hmX)
      · have := (hag r hlt.le le_rfl).1
        exact hint r (by omega) hlt (this ▸ hrX)
    subst hmr
    obtain ⟨l, hl1, hlm, hld⟩ := hdiff
    have hgl : g l = h l := (hag l hlm hlm).2 hl1
    rw [hgl] at hld
    have hJ := hR.joins l hl1 hlm
    apply hld
    rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact hZ _ (hR.mem l hl1 hlm) (e1 ▸ hRZ l hlm) (e2 ▸ hRZ (l - 1) (by omega))
    · exact hZ _ (hR.mem l hl1 hlm) (e1 ▸ hRZ (l - 1) (by omega)) (e2 ▸ hRZ l hlm)
  · exact ⟨y, h, r, hex, hy0, hh1⟩
theorem innerPath_iff_in (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {c' : ι → Fin k} (hc' : ProperOn ends s c') {α₀ δ : Fin k} {X Z : Finset V}
    (hXcl : Closed ends s c X) (hα : ∃ z ∈ X, Misses ends s c z α₀)
    (hX : AgreeAt ends s c c' X) (hZ : AgreeIn ends s c c' Z)
    (hplus : plus ends s c α₀ δ X ⊆ Z)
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
      exit_of_new_path_in hc hloop hc' hXcl hα hX hZ hplus hQ (by omega) h0 hm hint
        ⟨l', hl'1, hl'm, hl'd⟩
    have hQr := hQ.reverse
    obtain ⟨y₂, h₂, r₂, hE₂, hy₂, -⟩ :=
      exit_of_new_path_in hc hloop hc' hXcl hα hX hZ hplus hQr (by omega) (by simpa using hm)
        (by simpa using h0) (fun l h1 h2 => hint (m - l) (by omega) (by omega))
        ⟨m + 1 - l', by omega, by omega, by rwa [show m + 1 - (m + 1 - l') = l' by omega]⟩
    have hend := hEU _ _ _ _ _ _ hE₁ hE₂
    obtain ⟨-, hall⟩ := hE₁.eq_of_eq_end hc hE₂ hend
    have h00 := (hall 0 (Nat.zero_le _)).1
    rw [hy₁, hy₂] at h00
    simp only [Nat.sub_zero] at h00
    have := hQ.inj 0 (Nat.zero_le _) m le_rfl h00
    omega
  · rintro ⟨x, g, m, hR, h0, hm, hint, l, hl0, hlm, rfl⟩
    exact ⟨x, g, m, hR.of_agreeIn hZ fun l hl => hplus (mem_plus_of_path hR h0 hm hint l hl),
      h0, hm, hint, l, hl0, hlm, rfl⟩
theorem plus_eq_of_agreeIn (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {c' : ι → Fin k} (hc' : ProperOn ends s c') {α₀ δ : Fin k} {X Z : Finset V}
    (hXcl : Closed ends s c X) (hα : ∃ z ∈ X, Misses ends s c z α₀)
    (hX : AgreeAt ends s c c' X) (hZ : AgreeIn ends s c c' Z)
    (hplus : plus ends s c α₀ δ X ⊆ Z)
    (hEU : ∀ (x₁ x₂ : ℕ → V) (g₁ g₂ : ℕ → ι) (m₁ m₂ : ℕ),
      IsExit ends s c α₀ δ X x₁ g₁ m₁ → IsExit ends s c α₀ δ X x₂ g₂ m₂ → x₁ m₁ = x₂ m₂) :
    plus ends s c' α₀ δ X = plus ends s c α₀ δ X := by
  ext v
  rw [mem_plus, mem_plus]
  exact or_congr Iff.rfl (innerPath_iff_in hc hloop hc' hXcl hα hX hZ hplus hEU v)
variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
theorem wset_eq_of_agree (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {c' : ι → Fin k} (hc' : ProperOn ends s c') (hα : MissEnd ends s c e α₀)
    (h7 : 7 ≤ (clo ends s c (endsSet ends e)).card) {j : ℕ} (hEU : ∀ i < j, ExitUniq ends s e k i)
    {Y : Finset V} (hYsub : stage ends s c e α₀ δ (j - 1) ⊆ Y) (hY : AgreeAt ends s c c' Y)
    (hZ : AgreeIn ends s c c' (stage ends s c e α₀ δ j)) :
    Wset ends s c' e α₀ δ j = Wset ends s c e α₀ δ j := by
  cases j with
  | zero => rfl
  | succ j =>
    simp only [Nat.add_sub_cancel] at hYsub
    have hst : stage ends s c' e α₀ δ j = stage ends s c e α₀ δ j :=
      stage_eq_of_agree hc hloop hα h7 (fun i hi => hEU i (by omega)) (hY.mono hYsub) j le_rfl
    show plus ends s c' α₀ (δ j) (stage ends s c' e α₀ δ j) =
      plus ends s c α₀ (δ j) (stage ends s c e α₀ δ j)
    rw [hst]
    exact plus_eq_of_agreeIn hc hloop hc' (stage_closed j) (hα.exists_mem j) (hY.mono hYsub) hZ
      (plus_subset_stage_succ j)
      (fun x₁ x₂ g₁ g₂ m₁ m₂ h₁ h₂ => hEU j (by omega) c α₀ δ hc (Adm.of_pos hα h7) α₀ (δ j)
        (hα.exists_mem j) x₁ x₂ g₁ g₂ m₁ m₂ h₁ h₂)
theorem layer_wset_eq_of_agree (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {c' : ι → Fin k} (hc' : ProperOn ends s c') (hα : MissEnd ends s c e α₀)
    (h7 : 7 ≤ (clo ends s c (endsSet ends e)).card) {j : ℕ} (hEU : ∀ i < j, ExitUniq ends s e k i)
    {Y : Finset V} (hYsub : stage ends s c e α₀ δ (j - 1) ⊆ Y) (hY : AgreeAt ends s c c' Y)
    (hZ : AgreeIn ends s c c' (stage ends s c e α₀ δ j)) {r : ℕ}
    (hr : AgreeAt ends s c c' (layer ends s c (Wset ends s c e α₀ δ j) r)) :
    ∀ m ≤ r + 1, layer ends s c' (Wset ends s c' e α₀ δ j) m =
      layer ends s c (Wset ends s c e α₀ δ j) m := by
  rw [wset_eq_of_agree hc hloop hc' hα h7 hEU hYsub hY hZ]
  exact layer_congr hr
def Reaches (ends : ι → V × V) (s : Finset ι) (F : Finset ι) (a u : V) : Prop :=
  ∀ X : Finset V, a ∈ X → u ∉ X → ∃ i ∈ F, i ∈ s ∧ IsBoundary ends X i
def Allowed (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (S : Finset V) (α b : Fin k) :
    Prop :=
  b = α ∨ ∃ w ∈ S, Misses ends s c w b
theorem Allowed.misses_alpha {T S : Finset V} (hel : Elementary ends s c T) (hST : S ⊆ T)
    {α b : Fin k} (hb : Allowed ends s c S α b) {u : V} (hu : u ∈ T) (huS : u ∉ S)
    (hub : Misses ends s c u b) : Misses ends s c u α := by
  rcases hb with rfl | ⟨w, hw, hwb⟩
  · exact hub
  · exact absurd (hel u hu w (hST hw) (fun h => huS (h ▸ hw)) b hub hwb) id
theorem Allowed.eq_of_boundary {T S : Finset V} (hcl : Closed ends s c T) (hST : S ⊆ T)
    {α : Fin k} {i : ι} (hi : i ∈ s) (hb : IsBoundary ends T i)
    (ha : Allowed ends s c S α (c i)) : c i = α := by
  rcases ha with h | ⟨w, hw, hwb⟩
  · exact h
  · exact absurd (hcl i hi hb w (hST hw) hwb) id
theorem ends_allowed_false {T S : Finset V} (hel : Elementary ends s c T) (hST : S ⊆ T)
    {α a b : Fin k} {u v : V} (huT : u ∈ T) (hvT : v ∈ T) (huS : u ∉ S) (hvS : v ∉ S)
    (huv : u ≠ v) (ha : Allowed ends s c S α a) (hb : Allowed ends s c S α b)
    (hua : Misses ends s c u a) (hvb : Misses ends s c v b) : False :=
  hel u huT v hvT huv α (ha.misses_alpha hel hST huT huS hua) (hb.misses_alpha hel hST hvT hvS hvb)
theorem two_alpha_boundary {T S : Finset V} (hcl : Closed ends s c T) (hel : Elementary ends s c T)
    (hST : S ⊆ T) {α a b : Fin k} {F₁ F₂ : Finset ι} {a₁ a₂ u v : V} (ha₁ : a₁ ∈ S) (ha₂ : a₂ ∈ S)
    (hR₁ : Reaches ends s F₁ a₁ u) (hR₂ : Reaches ends s F₂ a₂ v)
    (hcol : ∀ i ∈ F₁ ∪ F₂, i ∈ s → Allowed ends s c S α (c i))
    (huS : u ∉ S) (hvS : v ∉ S) (huv : u ≠ v) (ha : Allowed ends s c S α a)
    (hb : Allowed ends s c S α b) (hua : Misses ends s c u a) (hvb : Misses ends s c v b) :
    u ∉ T ∧ v ∉ T ∧ (∀ w ∈ T, ¬ Misses ends s c w α) ∧
      (∃ i ∈ F₁, i ∈ s ∧ IsBoundary ends T i ∧ c i = α) ∧
      (∃ i ∈ F₂, i ∈ s ∧ IsBoundary ends T i ∧ c i = α) := by
  have hbd : ∀ i ∈ F₁ ∪ F₂, i ∈ s → IsBoundary ends T i → c i = α := fun i hiF hi hb =>
    Allowed.eq_of_boundary hcl hST hi hb (hcol i hiF hi)
  have hnob : (∃ w ∈ T, Misses ends s c w α) → ∀ i ∈ F₁ ∪ F₂, i ∈ s → ¬ IsBoundary ends T i := by
    rintro ⟨w, hw, hwα⟩ i hiF hi hb
    exact hcl i hi hb w hw (by rw [hbd i hiF hi hb]; exact hwα)
  have hin₁ : (∃ w ∈ T, Misses ends s c w α) → u ∈ T := by
    intro h
    by_contra huT
    obtain ⟨i, hiF, hi, hb⟩ := hR₁ T (hST ha₁) huT
    exact hnob h i (mem_union_left _ hiF) hi hb
  have hin₂ : (∃ w ∈ T, Misses ends s c w α) → v ∈ T := by
    intro h
    by_contra hvT
    obtain ⟨i, hiF, hi, hb⟩ := hR₂ T (hST ha₂) hvT
    exact hnob h i (mem_union_right _ hiF) hi hb
  have hnoα : ∀ w ∈ T, ¬ Misses ends s c w α := by
    intro w hw hwα
    have hu := hin₁ ⟨w, hw, hwα⟩
    have hv := hin₂ ⟨w, hw, hwα⟩
    exact ends_allowed_false hel hST hu hv huS hvS huv ha hb hua hvb
  have huT : u ∉ T := fun hu =>
    hnoα u hu (ha.misses_alpha hel hST hu huS hua)
  have hvT : v ∉ T := fun hv =>
    hnoα v hv (hb.misses_alpha hel hST hv hvS hvb)
  obtain ⟨i₁, hiF₁, hi₁, hb₁⟩ := hR₁ T (hST ha₁) huT
  obtain ⟨i₂, hiF₂, hi₂, hb₂⟩ := hR₂ T (hST ha₂) hvT
  exact ⟨huT, hvT, hnoα, ⟨i₁, hiF₁, hi₁, hb₁, hbd i₁ (mem_union_left _ hiF₁) hi₁ hb₁⟩,
    ⟨i₂, hiF₂, hi₂, hb₂, hbd i₂ (mem_union_right _ hiF₂) hi₂ hb₂⟩⟩
theorem exists_exit_after {T : Finset V} (hel : Elementary ends s c T) {π α : Fin k}
    {p : ℕ → V} {q : ℕ → ι} {M : ℕ} (hP : IsChainPath ends s c π α p q M) (hM : 1 ≤ M)
    (hz : p 0 ∈ T) (hzπ : Misses ends s c (p 0) π) (hend : MissAB ends s c π α (p M))
    (hnoα : ∀ w ∈ T, ¬ Misses ends s c w α) {lx l₁ l₂ : ℕ} (h₁ : lx < l₁) (h₁M : l₁ ≤ M)
    (h₂ : lx < l₂) (h₂M : l₂ ≤ M) (hb₁ : IsBoundary ends T (q l₁))
    (hb₂ : IsBoundary ends T (q l₂)) (hne : q l₁ ≠ q l₂) :
    ∃ l, lx < l ∧ l < M ∧ p l ∈ T ∧ (∀ n, l < n → n ≤ M → p n ∉ T) ∧
      IsExit ends s c π α T (fun n => p (l + n)) (fun n => q (l + n)) (M - l) := by
  have hMT : p M ∉ T := by
    intro hMT
    rcases hend with h | h
    · have hne' : p M ≠ p 0 := fun h' => by have := hP.inj M le_rfl 0 (Nat.zero_le _) h'; omega
      exact hel _ hMT _ hz hne' π h hzπ
    · exact hnoα _ hMT h
  obtain ⟨l, hlM, hlT, hlast, hex⟩ := exists_exit_suffix hP hz hMT hend
  refine ⟨l, ?_, hlM, hlT, hlast, hex⟩
  by_contra hle
  push Not at hle
  have hl₁₂ : l₁ ≠ l₂ := fun h => hne (by rw [h])
  have key : ∀ L, lx + 2 ≤ L → L ≤ M → IsBoundary ends T (q L) → False := by
    intro L hL hLM hb
    have hA := hlast L (by omega) hLM
    have hB := hlast (L - 1) (by omega) (by omega)
    unfold IsBoundary at hb
    rcases hP.joins L (by omega) hLM with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] at hb <;> tauto
  rcases Nat.lt_or_gt_of_ne hl₁₂ with h | h
  · exact key l₂ (by omega) h₂M hb₂
  · exact key l₁ (by omega) h₁M hb₁
theorem IsChainPath.edge_inj {a b : Fin k} {p : ℕ → V} {q : ℕ → ι} {M : ℕ}
    (hP : IsChainPath ends s c a b p q M) {l n : ℕ} (hl1 : 1 ≤ l) (hlM : l ≤ M) (hn1 : 1 ≤ n)
    (hnM : n ≤ M) (h : q l = q n) : l = n := by
  have hJl := hP.joins l hl1 hlM
  have hJn := hP.joins n hn1 hnM
  rw [h] at hJl
  rcases hJl with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hJn with ⟨f1, f2⟩ | ⟨f1, f2⟩
  · exact hP.inj l hlM n hnM (e1.symm.trans f1)
  · have := hP.inj l hlM (n - 1) (by omega) (e1.symm.trans f1)
    have := hP.inj (l - 1) (by omega) n hnM (e2.symm.trans f2)
    omega
  · have := hP.inj (l - 1) (by omega) n hnM (e1.symm.trans f1)
    have := hP.inj l hlM (n - 1) (by omega) (e2.symm.trans f2)
    omega
  · exact hP.inj l hlM n hnM (e2.symm.trans f2)
theorem IsChainPath.single_crossing {T : Finset V} {a b : Fin k} {p : ℕ → V} {q : ℕ → ι} {M : ℕ}
    (hP : IsChainPath ends s c a b p q M) (h0 : p 0 ∈ T) (hMT : p M ∉ T) {e₀ : ι}
    (huniq : ∀ i ∈ s, IsBoundary ends T i → (c i = a ∨ c i = b) → i = e₀) :
    ∃ l, 1 ≤ l ∧ l ≤ M ∧ q l = e₀ ∧ (∀ n < l, p n ∈ T) ∧ (∀ n, l ≤ n → n ≤ M → p n ∉ T) := by
  have hbd : ∀ n, 1 ≤ n → n ≤ M → p (n - 1) ∈ T → p n ∉ T ∨ p (n - 1) ∉ T → p n ∈ T →
      q n = e₀ := by
    intro n h1 h2 hA hB hC
    rcases hB with hB | hB
    · exact absurd hC hB
    · exact absurd hA hB
  have hb : ∀ n, 1 ≤ n → n ≤ M → (p n ∈ T ↔ p (n - 1) ∉ T) → q n = e₀ := by
    intro n h1 h2 hiff
    apply huniq _ (hP.mem n h1 h2) _ (hP.col n h1 h2)
    unfold IsBoundary
    rcases hP.joins n h1 h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> tauto
  clear hbd
  have hex : ∃ n, n ≤ M ∧ p n ∉ T := ⟨M, le_rfl, hMT⟩
  obtain ⟨l, ⟨hlM, hlT⟩, hmin⟩ : ∃ l, (l ≤ M ∧ p l ∉ T) ∧ ∀ n < l, ¬ (n ≤ M ∧ p n ∉ T) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun n hn => Nat.find_min hex hn⟩
  have hbefore : ∀ n < l, p n ∈ T := fun n hn => by
    by_contra h
    exact hmin n hn ⟨by omega, h⟩
  have hl1 : 1 ≤ l := by
    rcases Nat.eq_zero_or_pos l with h | h
    · subst h; exact absurd h0 hlT
    · exact h
  have hql : q l = e₀ := hb l hl1 hlM (by
    have := hbefore (l - 1) (by omega); tauto)
  refine ⟨l, hl1, hlM, hql, hbefore, ?_⟩
  by_contra hback
  push Not at hback
  have hex' : ∃ n, l < n ∧ n ≤ M ∧ p n ∈ T := by
    obtain ⟨n, hln, hnM, hnT⟩ := hback
    refine ⟨n, ?_, hnM, hnT⟩
    rcases Nat.eq_or_lt_of_le hln with rfl | h
    · exact absurd hnT hlT
    · exact h
  obtain ⟨n₀, ⟨hln₀, hn₀M, hn₀T⟩, hmin'⟩ : ∃ n₀, (l < n₀ ∧ n₀ ≤ M ∧ p n₀ ∈ T) ∧
      ∀ n < n₀, ¬ (l < n ∧ n ≤ M ∧ p n ∈ T) :=
    ⟨Nat.find hex', Nat.find_spec hex', fun n hn => Nat.find_min hex' hn⟩
  have hprev : p (n₀ - 1) ∉ T := by
    rcases Nat.eq_or_lt_of_le (show l ≤ n₀ - 1 by omega) with h | h
    · rw [← h]; exact hlT
    · intro hT
      exact hmin' (n₀ - 1) (by omega) ⟨h, by omega, hT⟩
  have hqn : q n₀ = e₀ := hb n₀ (by omega) hn₀M (by tauto)
  have := hP.edge_inj hl1 hlM (by omega) hn₀M (hql.trans hqn.symm)
  omega
theorem chain_subset_of_kempeClosed {a b : Fin k} {C : Set V} (hC : KempeClosed ends s c a b C)
    {z : V} (hz : z ∈ C) : chain ends s c a b z ⊆ C := by
  intro x hx
  obtain ⟨w⟩ := hx
  suffices h : ∀ (u v : V) (w : (kempeGraph ends s c a b).Walk u v), u ∈ C → v ∈ C from h _ _ w hz
  intro u v w
  induction w with
  | nil => exact id
  | cons hadj _ ih =>
    intro hu
    apply ih
    obtain ⟨-, i, hi, hcol, h⟩ := hadj
    rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [← e2]; exact (hC i hi hcol).mp (e1 ▸ hu)
    · rw [← e1]; exact (hC i hi hcol).mpr (e2 ▸ hu)
theorem IsChainPath.mem_chain (hloop : ∀ i, (ends i).1 ≠ (ends i).2) {a b : Fin k} {p : ℕ → V}
    {q : ℕ → ι} {M : ℕ} (hP : IsChainPath ends s c a b p q M) :
    ∀ l ≤ M, p l ∈ chain ends s c a b (p 0) := fun l hl =>
  ((hP.mem_iff_of_closed (chain_closed hloop s c a b (p 0))) l hl).mpr (mem_chain_self s c a b _)
theorem Misses.kempeSwap_image {a b : Fin k} {C : Set V} (hC : KempeClosed ends s c a b C)
    {x : V} {d : Fin k} (h : Misses ends s c x d) :
    Misses ends s (kempeSwap ends c a b C) x (if x ∈ C then Equiv.swap a b d else d) := by
  rw [misses_kempeSwap_iff hC]
  split_ifs <;> simpa using h
theorem kempeSwap_col_cases {a b : Fin k} {C : Set V} (i : ι) :
    kempeSwap ends c a b C i = c i ∨ kempeSwap ends c a b C i = a ∨
      kempeSwap ends c a b C i = b := by
  by_cases hc : c i = a ∨ c i = b
  · rw [kempeSwap_mem_or hc]
    split_ifs
    · exact Or.inr (swap_mem_or hc)
    · exact Or.inl rfl
  · exact Or.inl (kempeSwap_of_not hc)
theorem AgreeAt.agreeIn {c' : ι → Fin k} {W : Finset V} (h : AgreeAt ends s c c' W) :
    AgreeIn ends s c c' W := fun i hi h1 _ => h i hi _ h1 (Or.inl rfl)
theorem AgreeIn.trans {c₁ c₂ : ι → Fin k} {W : Finset V} (h₁ : AgreeIn ends s c c₁ W)
    (h₂ : AgreeIn ends s c₁ c₂ W) : AgreeIn ends s c c₂ W :=
  fun i hi a b => (h₁ i hi a b).trans (h₂ i hi a b)
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}
theorem swap_ite_cases {a b d : Fin k} (P : Prop) [Decidable P] :
    (if P then Equiv.swap a b d else d) = d ∨ (if P then Equiv.swap a b d else d) = a ∨
      (if P then Equiv.swap a b d else d) = b := by
  split_ifs
  · rw [Equiv.swap_apply_def]
    split_ifs <;> simp
  · exact Or.inl rfl
theorem Misses.kempeSwap_exists {a b : Fin k} {C : Set V} (hC : KempeClosed ends s c a b C)
    {x : V} {d : Fin k} (h : Misses ends s c x d) :
    ∃ d', (d' = d ∨ d' = a ∨ d' = b) ∧ Misses ends s (kempeSwap ends c a b C) x d' :=
  ⟨_, swap_ite_cases _, Misses.kempeSwap_image hC h⟩
theorem kempeSwap_ne_cases {a b : Fin k} {C : Set V} {i : ι}
    (h : kempeSwap ends c a b C i ≠ c i) :
    (c i = a ∨ c i = b) ∧ (kempeSwap ends c a b C i = a ∨ kempeSwap ends c a b C i = b) ∧
      (ends i).1 ∈ C := by
  by_cases hcol : c i = a ∨ c i = b
  · by_cases hC : (ends i).1 ∈ C
    · refine ⟨hcol, ?_, hC⟩
      rw [kempeSwap_mem_or hcol, if_pos hC]
      rcases hcol with h' | h'
      · right; rw [h', Equiv.swap_apply_left]
      · left; rw [h', Equiv.swap_apply_right]
    · exact absurd (kempeSwap_of_first_notMem hC) h
  · exact absurd (kempeSwap_of_not hcol) h
theorem exit_swap_two (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {T : Finset V} (hcl : Closed ends s c T) (hel : Elementary ends s c T) {π α α' : Fin k}
    {z : V} (hzT : z ∈ T) (hzπ : Misses ends s c z π) (hπα : π ≠ α) (hα'α : α' ≠ α) (hα'π : α' ≠ π)
    (hnoα : ∀ w ∈ T, ¬ Misses ends s c w α) {E : ℕ → V} {Eg : ℕ → ι} {ME : ℕ}
    (hE : IsExit ends s c π α T E Eg ME) (hα' : Misses ends s c (E 0) α') :
    ∃ c₂ : ι → Fin k, ProperOn ends s c₂ ∧ AgreeAt ends s c c₂ (T.erase (E 0)) ∧
      AgreeIn ends s c c₂ T ∧ Misses ends s c₂ (E 0) α ∧ (∀ w ∈ T, ¬ Misses ends s c₂ w α') ∧
      (∀ i ∈ s, IsBoundary ends T i → (c₂ i = π ∨ c₂ i = α') → i = Eg 1) ∧
      Eg 1 ∈ s ∧ Joins ends (Eg 1) (E 1) (E 0) ∧ E 1 ∉ T ∧
      (∀ i, c₂ i = c i ∨ c₂ i = π ∨ c₂ i = α' ∨ c₂ i = α) ∧
      (∀ i ∈ s, c₂ i = π → (ends i).1 ∉ T → c i = α') ∧
      (∀ x d, Misses ends s c x d →
        ∃ d', (d' = d ∨ d' = π ∨ d' = α' ∨ d' = α) ∧ Misses ends s c₂ x d') ∧
      (∀ d, d ≠ α' → d ≠ α → (Misses ends s c₂ (E 0) d ↔ Misses ends s c (E 0) d)) ∧
      (∀ i ∈ s, c₂ i ≠ c i → (c i = π ∨ c i = α' ∨ c i = α) ∧
        (c₂ i = π ∨ c₂ i = α' ∨ c₂ i = α) ∧
        (c i = π ∨ c i = α' ∨ ((ends i).1 ∈ pathSet E ME ∧ (ends i).2 ∈ pathSet E ME))) := by
  have hx'T : E 0 ∈ T := hE.start
  have hK₁ : KempeClosed ends s c π α' {w | w ∉ T} := hcl.kempeClosed_compl hzT hx'T hzπ hα'
  set c₁ := kempeSwap ends c π α' {w | w ∉ T} with hc₁def
  have hc₁ : ProperOn ends s c₁ := hc.kempeSwap hK₁
  have hA₁ : AgreeAt ends s c c₁ T := agreeAt_kempeSwap_of_disjoint hK₁ (fun v hv h => h hv)
  have hE₁ : IsExit ends s c₁ α' α T E Eg ME := hE.swap_out hcl hzT hzπ hx'T hα' hπα hα'α
  have hs₁ : Misses ends s c₁ (E 0) α' := (hA₁.misses_iff hx'T α').mp hα'
  have hK₂ : KempeClosed ends s c₁ α' α (pathSet E ME) :=
    hE₁.path.kempeClosed hc₁ hE₁.one_le (Or.inl hs₁) hE₁.last
  set c₂ := kempeSwap ends c₁ α' α (pathSet E ME) with hc₂def
  have hc₂ : ProperOn ends s c₂ := hc₁.kempeSwap hK₂
  have hx'E : E 0 ∈ pathSet E ME := mem_pathSet.mpr ⟨0, Nat.zero_le _, rfl⟩
  have hET : ∀ v ∈ pathSet E ME, v ∈ T → v = E 0 := by
    intro v hv hvT
    obtain ⟨l, hl, rfl⟩ := mem_pathSet.mp hv
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · rfl
    · exact absurd hvT (hE₁.out l hl0 hl)
  have hA₂ : AgreeAt ends s c₁ c₂ (T.erase (E 0)) :=
    agreeAt_kempeSwap_of_disjoint hK₂ (fun v hv hvE =>
      (mem_erase.mp hv).1 (hET v hvE (mem_erase.mp hv).2))
  have hI₂ : AgreeIn ends s c₁ c₂ T := by
    intro i hi h1 h2
    by_cases hcol : c₁ i = α' ∨ c₁ i = α
    · show c₁ i = kempeSwap ends c₁ α' α (pathSet E ME) i
      rw [kempeSwap_mem_or hcol, if_neg]
      intro hmem
      have hmem2 := (hK₂ i hi hcol).mp hmem
      exact hloop i ((hET _ hmem h1).trans (hET _ hmem2 h2).symm)
    · exact (kempeSwap_of_not hcol).symm
  have hAt : AgreeAt ends s c c₂ (T.erase (E 0)) :=
    hA₁.trans hA₂ _ (erase_subset _ _) Subset.rfl
  have hIn : AgreeIn ends s c c₂ T := hA₁.agreeIn.trans hI₂
  have hx'α : Misses ends s c₂ (E 0) α := by
    rw [misses_kempeSwap_iff hK₂, if_pos hx'E, Equiv.swap_apply_right]
    exact hs₁
  have hnoα' : ∀ w ∈ T, ¬ Misses ends s c₂ w α' := by
    intro w hw hwα'
    by_cases hwx : w = E 0
    · subst hwx
      rw [misses_kempeSwap_iff hK₂, if_pos hx'E, Equiv.swap_apply_left] at hwα'
      exact hnoα _ hw ((hA₁.misses_iff hw α).mpr hwα')
    · have hw' : w ∈ T.erase (E 0) := mem_erase.mpr ⟨hwx, hw⟩
      exact hel w hw (E 0) hx'T hwx α' ((hAt.misses_iff hw' α').mpr hwα') hα'
  have hEg1 : Eg 1 ∈ s := hE₁.path.mem 1 le_rfl hE₁.one_le
  have hJ1 : Joins ends (Eg 1) (E 1) (E 0) := by
    simpa using hE₁.path.joins 1 le_rfl hE₁.one_le
  have hE1T : E 1 ∉ T := hE₁.out 1 le_rfl hE₁.one_le
  have huniq : ∀ i ∈ s, IsBoundary ends T i → (c₂ i = π ∨ c₂ i = α') → i = Eg 1 := by
    intro i hi hb hcol₂
    by_cases hcase : (ends i).1 ∈ pathSet E ME ∧ (c₁ i = α' ∨ c₁ i = α)
    · obtain ⟨h1E, hcol⟩ := hcase
      have h2E := (hK₂ i hi hcol).mp h1E
      have hinc : Incident ends i (E 0) := by
        unfold IsBoundary at hb
        rcases hb with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact Or.inl (hET _ h1E h1)
        · exact Or.inr (hET _ h2E h2)
      rcases hE₁.path.eq_of_incident hc₁ hE₁.one_le (Or.inl hs₁) hE₁.last hi hcol
        (Nat.zero_le _) hinc with ⟨h, -⟩ | ⟨-, h⟩
      · omega
      · exact h
    · exfalso
      have h21 : c₂ i = c₁ i := by
        rw [not_and_or] at hcase
        rcases hcase with h | h
        · exact kempeSwap_of_first_notMem h
        · exact kempeSwap_of_not h
      have hvT : ∃ v ∈ T, Incident ends i v := by
        unfold IsBoundary at hb
        rcases hb with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact ⟨_, h1, Or.inl rfl⟩
        · exact ⟨_, h2, Or.inr rfl⟩
      obtain ⟨v, hv, hiv⟩ := hvT
      have h10 : c i = c₁ i := hA₁ i hi v hv hiv
      rw [h21, ← h10] at hcol₂
      rcases hcol₂ with h | h
      · exact hcl i hi hb z hzT (h ▸ hzπ)
      · exact hcl i hi hb _ hx'T (h ▸ hα')
  refine ⟨c₂, hc₂, hAt, hIn, hx'α, hnoα', huniq, hEg1, hJ1, hE1T, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rcases kempeSwap_col_cases (ends := ends) (c := c₁) (a := α') (b := α) (C := pathSet E ME) i
      with h | h | h
    · rcases kempeSwap_col_cases (ends := ends) (c := c) (a := π) (b := α') (C := {w | w ∉ T}) i
        with h' | h' | h'
      · exact Or.inl (h.trans h')
      · exact Or.inr (Or.inl (h.trans h'))
      · exact Or.inr (Or.inr (Or.inl (h.trans h')))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · intro i hi hπ h1
    have hc₁π : c₁ i = π := by
      rcases kempeSwap_col_cases (ends := ends) (c := c₁) (a := α') (b := α)
        (C := pathSet E ME) i with h | h | h
      · exact h.symm.trans hπ
      · exact absurd (h.symm.trans hπ) hα'π
      · exact absurd (h.symm.trans hπ) hπα.symm
    by_cases hcol : c i = π ∨ c i = α'
    · rw [hc₁def, kempeSwap_mem_or hcol, if_pos (show (ends i).1 ∈ {w | w ∉ T} from h1), Equiv.swap_apply_eq_iff,
        Equiv.swap_apply_left] at hc₁π
      exact hc₁π
    · rw [hc₁def, kempeSwap_of_not hcol] at hc₁π
      exact absurd (Or.inl hc₁π) hcol
  · intro x d hxd
    obtain ⟨d₁, hd₁, h₁⟩ := Misses.kempeSwap_exists hK₁ hxd
    obtain ⟨d₂, hd₂, h₂⟩ := Misses.kempeSwap_exists hK₂ h₁
    refine ⟨d₂, ?_, h₂⟩
    rcases hd₂ with rfl | rfl | rfl
    · rcases hd₁ with rfl | rfl | rfl <;> tauto
    · tauto
    · tauto
  · intro d h1 h2
    rw [misses_kempeSwap_iff hK₂, if_pos hx'E, Equiv.swap_apply_of_ne_of_ne h1 h2]
    exact (hA₁.misses_iff hx'T d).symm
  · intro i hi hne
    by_cases h1 : c₁ i = c i
    · have h2 : kempeSwap ends c₁ α' α (pathSet E ME) i ≠ c₁ i := by
        intro h; exact hne (h.trans h1)
      obtain ⟨hc1, hc2, hC⟩ := kempeSwap_ne_cases h2
      refine ⟨?_, ?_, Or.inr (Or.inr ⟨hC, (hK₂ i hi hc1).mp hC⟩)⟩
      · rw [← h1]
        rcases hc1 with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rcases hc2 with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    · have h1' : kempeSwap ends c π α' {w | w ∉ T} i ≠ c i := h1
      obtain ⟨hc1, hc2, -⟩ := kempeSwap_ne_cases h1'
      refine ⟨?_, ?_, ?_⟩
      · rcases hc1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · by_cases h2 : kempeSwap ends c₁ α' α (pathSet E ME) i = c₁ i
        · rcases hc2 with h | h
          · exact Or.inl (h2.trans h)
          · exact Or.inr (Or.inl (h2.trans h))
        · obtain ⟨-, hc2', -⟩ := kempeSwap_ne_cases h2
          rcases hc2' with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
      · rcases hc1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
theorem new_chain_swap (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {T : Finset V} {π α' : Fin k} (hπα' : π ≠ α') {z x' y₁ : V} (hzT : z ∈ T)
    (hzπ : Misses ends s c z π) (hπuniq : ∀ w ∈ T, Misses ends s c w π → w = z)
    (hnoα' : ∀ w ∈ T, ¬ Misses ends s c w α') {e₀ : ι}
    (huniq : ∀ i ∈ s, IsBoundary ends T i → (c i = π ∨ c i = α') → i = e₀)
    (hJ0 : Joins ends e₀ y₁ x') (hx'T : x' ∈ T) (hy₁T : y₁ ∉ T) :
    ∃ (c₃ : ι → Fin k) (p : ℕ → V) (q : ℕ → ι) (M L : ℕ), ProperOn ends s c₃ ∧
      AgreeAt ends s c c₃ T ∧ IsChainPath ends s c₃ π α' p q M ∧ 1 ≤ M ∧ p 0 = z ∧
      MissAB ends s c₃ π α' (p M) ∧ 1 ≤ L ∧ L ≤ M ∧ p (L - 1) = x' ∧
      (∀ n < L, p n ∈ T) ∧ (∀ n, L ≤ n → n ≤ M → p n ∉ T) ∧
      (∀ i, c₃ i = c i ∨ c₃ i = π ∨ c₃ i = α') ∧
      (∀ x d, Misses ends s c x d →
        ∃ d', (d' = d ∨ d' = π ∨ d' = α') ∧ Misses ends s c₃ x d') ∧
      (∀ i ∈ s, c₃ i = α' → (c i = π → (ends i).1 ∈ T) →
        ¬ ((ends i).1 ∈ T ∧ (ends i).2 ∈ T) → ∃ l, L ≤ l ∧ l ≤ M ∧ q l = i) ∧
      (∀ i ∈ s, c₃ i ≠ c i → (c i = π ∨ c i = α') ∧ (c₃ i = π ∨ c₃ i = α')) := by
  obtain ⟨i₀, hi₀, hinc₀, hcol₀⟩ : ∃ i₀ ∈ s, Incident ends i₀ z ∧ c i₀ = α' := by
    have := hnoα' z hzT
    unfold Misses at this
    push Not at this
    exact this
  obtain ⟨p, q, M, hM, hP, hp0, hq1, hmax⟩ :=
    exists_maxChainPath_from (c := c) (α := π) (β := α') hloop hi₀ hinc₀ (Or.inr hcol₀)
  have hend : MissAB ends s c π α' (p M) := by
    apply hP.end_missAB_of hc hloop hπα' hM _ hmax
    intro i hi hcol hJ hne
    rw [hq1, hcol₀] at hne
    rcases hcol with h | h
    · rw [hp0] at hJ
      exact hzπ i hi hJ.incident_left h
    · exact hne h
  have hMT : p M ∉ T := by
    intro hMT
    rcases hend with h | h
    · have h' := hπuniq _ hMT h
      have := hP.inj M le_rfl 0 (Nat.zero_le _) (h'.trans hp0.symm)
      omega
    · exact hnoα' _ hMT h
  obtain ⟨L, hL1, hLM, hqL, hbefore, hafter⟩ :=
    hP.single_crossing (hp0 ▸ hzT) hMT huniq
  have hpL : p (L - 1) = x' := by
    have hJ := hP.joins L hL1 hLM
    rw [hqL] at hJ
    have hA := hbefore (L - 1) (by omega)
    have hB := hafter L le_rfl hLM
    unfold Joins at hJ hJ0
    rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hJ0 with ⟨f1, f2⟩ | ⟨f1, f2⟩
    · exact e2.symm.trans f2
    · rw [e1.symm.trans f1] at hB; exact absurd hx'T hB
    · rw [e2.symm.trans f2] at hB; exact absurd hx'T hB
    · exact e1.symm.trans f1
  have hch : ∀ l ≤ M, p l ∈ chain ends s c π α' z := fun l hl => hp0 ▸ hP.mem_chain hloop l hl
  have he₀ch : (ends e₀).1 ∈ chain ends s c π α' z ∧ (ends e₀).2 ∈ chain ends s c π α' z := by
    have hJ := hP.joins L hL1 hLM
    rw [hqL] at hJ
    rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]; exact ⟨hch L hLM, hch (L - 1) (by omega)⟩
    · rw [e1, e2]; exact ⟨hch (L - 1) (by omega), hch L hLM⟩
  set C₃ : Set V := {w | w ∉ chain ends s c π α' z ∧ w ∉ T} with hC₃def
  have hK₃ : KempeClosed ends s c π α' C₃ := by
    intro i hi hcol
    have hchi := chain_closed hloop s c π α' z i hi hcol
    by_cases hb : IsBoundary ends T i
    · have he := huniq i hi hb hcol
      subst he
      simp only [hC₃def, Set.mem_setOf_eq]
      constructor
      · intro h; exact absurd he₀ch.1 h.1
      · intro h; exact absurd he₀ch.2 h.1
    · have hT : (ends i).1 ∈ T ↔ (ends i).2 ∈ T := by unfold IsBoundary at hb; tauto
      simp only [hC₃def, Set.mem_setOf_eq]
      rw [hchi, hT]
  set c₃ := kempeSwap ends c π α' C₃ with hc₃def
  have hc₃ : ProperOn ends s c₃ := hc.kempeSwap hK₃
  have hA₃ : AgreeAt ends s c c₃ T :=
    agreeAt_kempeSwap_of_disjoint hK₃ (fun v hv h => h.2 hv)
  have hnotC : ∀ l ≤ M, p l ∉ C₃ := fun l hl h => h.1 (hch l hl)
  have hP₃ : IsChainPath ends s c₃ π α' p q M := by
    refine hP.of_eq fun l h1 h2 => (kempeSwap_of_first_notMem ?_).symm
    rcases hP.joins l h1 h2 with ⟨e1, -⟩ | ⟨e1, -⟩
    · rw [e1]; exact hnotC l h2
    · rw [e1]; exact hnotC (l - 1) (by omega)
  have hend₃ : MissAB ends s c₃ π α' (p M) := by
    unfold MissAB
    rw [misses_kempeSwap_of_notMem_iff hK₃ (hnotC M le_rfl),
      misses_kempeSwap_of_notMem_iff hK₃ (hnotC M le_rfl)]
    exact hend
  refine ⟨c₃, p, q, M, L, hc₃, hA₃, hP₃, hM, hp0, hend₃, hL1, hLM, hpL, hbefore, hafter,
    fun i => ?_, fun x d hxd => ?_, ?_,
    fun i _ hne => ⟨(kempeSwap_ne_cases hne).1, (kempeSwap_ne_cases hne).2.1⟩⟩
  · rcases kempeSwap_col_cases (ends := ends) (c := c) (a := π) (b := α') (C := C₃) i
      with h | h | h <;> tauto
  · obtain ⟨d', hd', h'⟩ := Misses.kempeSwap_exists hK₃ hxd
    exact ⟨d', hd', h'⟩
  · intro i hi hc3 hπT hnin
    have h1C : (ends i).1 ∉ C₃ := by
      intro h1C
      by_cases hcol : c i = π ∨ c i = α'
      · rw [hc₃def, kempeSwap_mem_or hcol, if_pos h1C, Equiv.swap_apply_eq_iff,
          Equiv.swap_apply_right] at hc3
        exact h1C.2 (hπT hc3)
      · rw [hc₃def, kempeSwap_of_not hcol] at hc3
        exact hcol (Or.inr hc3)
    have hci : c i = α' := by
      rw [hc₃def, kempeSwap_of_first_notMem h1C] at hc3
      exact hc3
    have h1ch : (ends i).1 ∈ chain ends s c π α' z := by
      by_contra hn
      have h1T : (ends i).1 ∈ T := by
        by_contra h1T
        exact h1C ⟨hn, h1T⟩
      have hchi := chain_closed hloop s c π α' z i hi (Or.inr hci)
      have h2ch : (ends i).2 ∉ chain ends s c π α' z := fun h => hn (hchi.mpr h)
      have h2T : (ends i).2 ∉ T := fun h => hnin ⟨h1T, h⟩
      have he := huniq i hi (Or.inl ⟨h1T, h2T⟩) (Or.inr hci)
      rw [he] at hn
      exact hn he₀ch.1
    have hKP : KempeClosed ends s c π α' (pathSet p M) :=
      hP.kempeClosed hc hM (Or.inl (hp0 ▸ hzπ)) hend
    have h1P : (ends i).1 ∈ pathSet p M :=
      chain_subset_of_kempeClosed hKP (mem_pathSet.mpr ⟨0, Nat.zero_le _, hp0⟩) h1ch
    obtain ⟨l₀, hl₀, hpl₀⟩ := mem_pathSet.mp h1P
    have hinc : Incident ends i (p l₀) := Or.inl hpl₀.symm
    obtain ⟨l, hl1, hlM, hql⟩ : ∃ l, 1 ≤ l ∧ l ≤ M ∧ q l = i := by
      rcases hP.eq_of_incident hc hM (Or.inl (hp0 ▸ hzπ)) hend hi (Or.inr hci) hl₀ hinc with
        ⟨h1, h⟩ | ⟨h1, h⟩
      · exact ⟨l₀, h1, hl₀, h.symm⟩
      · exact ⟨l₀ + 1, by omega, h1, h.symm⟩
    refine ⟨l, ?_, hlM, hql⟩
    by_contra hlt
    push Not at hlt
    apply hnin
    have hA := hbefore l hlt
    have hB := hbefore (l - 1) (by omega)
    rw [← hql]
    rcases hP.joins l hl1 hlM with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]; exact ⟨hA, hB⟩
    · rw [e1, e2]; exact ⟨hB, hA⟩
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
structure A3State (ends : ι → V × V) (s : Finset ι) (e : ι) (α₀ : Fin k) (δ : ℕ → Fin k)
    (j : ℕ) (z : V) (π : Fin k) (F₁ F₂ : Finset ι) (a₁ a₂ u v : V) (c : ι → Fin k)
    (S : Finset V) (α : Fin k) : Prop where
  proper : ProperOn ends s c
  adm : Adm ends s e c α₀ j
  pre : ∃ r, S = layer ends s c (Wset ends s c e α₀ δ j) r
  zS : z ∈ S
  zπ : Misses ends s c z π
  πα : π ≠ α
  a₁S : a₁ ∈ S
  a₂S : a₂ ∈ S
  uS : u ∉ S
  vS : v ∉ S
  col : ∀ i ∈ F₁ ∪ F₂, i ∈ s → Allowed ends s c S α (c i)
  uMiss : ∃ a, Allowed ends s c S α a ∧ Misses ends s c u a
  vMiss : ∃ b, Allowed ends s c S α b ∧ Misses ends s c v b
  chainE : ∃ (p : ℕ → V) (q : ℕ → ι) (M lx : ℕ), IsChainPath ends s c π α p q M ∧ 1 ≤ M ∧
    p 0 = z ∧ MissAB ends s c π α (p M) ∧ (∀ l, lx < l → l ≤ M → p l ∉ S) ∧
    ∀ i ∈ F₁ ∪ F₂, i ∈ s → c i = α → ∃ l, lx < l ∧ l ≤ M ∧ q l = i
variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {j : ℕ} {z : V} {π : Fin k} {F₁ F₂ : Finset ι}
  {a₁ a₂ u v : V}
set_option maxHeartbeats 1000000 in
theorem A3State.step [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjn : j ≤ n)
    (huv : u ≠ v) (hR₁ : Reaches ends s F₁ a₁ u) (hR₂ : Reaches ends s F₂ a₂ v)
    (hdisj : Disjoint F₁ F₂) {c : ι → Fin k} {S : Finset V} {α : Fin k}
    (h : A3State ends s e α₀ δ j z π F₁ F₂ a₁ a₂ u v c S α) :
    ∃ (c' : ι → Fin k) (S' : Finset V) (α' : Fin k),
      A3State ends s e α₀ δ j z π F₁ F₂ a₁ a₂ u v c' S' α' ∧ S ⊂ S' := by
  obtain ⟨hc, hadm, ⟨r, hSeq⟩, hzS, hzπ, hπα, ha₁, ha₂, huS, hvS, hcol, ⟨a, ha, hua⟩,
    ⟨b, hb, hvb⟩, ⟨p, q, M, lx, hP, hM, hp0, hpM, havoid, hFe⟩⟩ := h
  set W := Wset ends s c e α₀ δ j with hWdef
  set T := stage ends s c e α₀ δ j with hTdef
  have hST : S ⊆ T := hSeq ▸ layer_Wset_subset_stage j r
  have hcl : Closed ends s c T := stage_closed j
  have hel : Elementary ends s c T :=
    elementary_stage hloop hdeg hno he hNB hc hadm hjn
  have hzT : z ∈ T := hST hzS
  obtain ⟨huT, hvT, hnoα, ⟨i₁, hi₁F, hi₁s, hb₁, hc₁⟩, ⟨i₂, hi₂F, hi₂s, hb₂, hc₂⟩⟩ :=
    two_alpha_boundary hcl hel hST ha₁ ha₂ hR₁ hR₂ hcol huS hvS huv ha hb hua hvb
  have hne12 : i₁ ≠ i₂ := fun h12 =>
    Finset.disjoint_left.mp hdisj hi₁F (h12 ▸ hi₂F)
  obtain ⟨l₁, hl₁, hl₁M, hq₁⟩ := hFe i₁ (mem_union_left _ hi₁F) hi₁s hc₁
  obtain ⟨l₂, hl₂, hl₂M, hq₂⟩ := hFe i₂ (mem_union_right _ hi₂F) hi₂s hc₂
  obtain ⟨L, hlxL, hLM, hpLT, -, hE⟩ :=
    exists_exit_after hel hP hM (hp0 ▸ hzT) (hp0 ▸ hzπ) hpM hnoα hl₁ hl₁M hl₂ hl₂M
      (hq₁ ▸ hb₁) (hq₂ ▸ hb₂) (by rw [hq₁, hq₂]; exact hne12)
  have hx'S : p L ∉ S := havoid L hlxL hLM.le
  have hzx' : z ≠ p L := fun h' => hx'S (h' ▸ hzS)
  obtain ⟨α', hα'⟩ := exists_misses hdeg s c (p L)
  have hα'π : α' ≠ π := fun h' => hel _ hpLT z hzT hzx'.symm α' hα' (h' ▸ hzπ)
  have hα'α : α' ≠ α := fun h' => hnoα _ hpLT (h' ▸ hα')
  obtain ⟨c₂, hc₂p, hAt₂, hIn₂, hx'α₂, hnoα'₂, huniq₂, -, hJ1, hE1T, hcol₂, hπout₂, hmiss₂,
    hx'same₂, -⟩ := exit_swap_two hc hloop hcl hel hzT hzπ hπα hα'α hα'π hnoα hE hα'
  have hAt₂' : AgreeAt ends s c c₂ (T.erase (p L)) := hAt₂
  have hzE : z ∈ T.erase (p L) := mem_erase.mpr ⟨hzx', hzT⟩
  have hzπ₂ : Misses ends s c₂ z π := (hAt₂'.misses_iff hzE π).mp hzπ
  have hπuniq₂ : ∀ w ∈ T, Misses ends s c₂ w π → w = z := by
    intro w hw hwπ
    by_cases hwx : w = p L
    · subst hwx
      have := (hx'same₂ π hα'π.symm hπα).mp hwπ
      exact absurd (hel _ hpLT z hzT hzx'.symm π this hzπ) id
    · have hwπ' := (hAt₂'.misses_iff (mem_erase.mpr ⟨hwx, hw⟩) π).mpr hwπ
      by_contra hwz
      exact hel w hw z hzT hwz π hwπ' hzπ
  obtain ⟨c₃, p₂, q₂, M₂, L₂, hc₃p, hA₃, hP₂, hM₂, hp₂0, hend₂, hL₂1, hL₂M, -, -, haft₂,
    hcol₃, hmiss₃, he₃, -⟩ :=
    new_chain_swap hc₂p hloop hα'π.symm hzT hzπ₂ hπuniq₂ hnoα'₂ huniq₂ hJ1 hpLT hE1T
  have hAt : AgreeAt ends s c c₃ (T.erase (p L)) :=
    hAt₂'.trans hA₃ _ Subset.rfl (erase_subset _ _)
  have hIn : AgreeIn ends s c c₃ T := hIn₂.trans hA₃.agreeIn
  have hx'α₃ : Misses ends s c₃ (p L) α := (hA₃.misses_iff hpLT α).mp hx'α₂
  have hexr : ∃ m, p L ∈ layer ends s c W m := by
    have := hpLT
    rw [hTdef, stage_eq_clo_Wset] at this
    exact ⟨_, this⟩
  obtain ⟨r', hr', hmin⟩ : ∃ r', p L ∈ layer ends s c W r' ∧ ∀ m < r', p L ∉ layer ends s c W m :=
    ⟨Nat.find hexr, Nat.find_spec hexr, fun m hm => Nat.find_min hexr hm⟩
  have hrr' : r < r' := by
    by_contra hle
    push Not at hle
    exact hx'S (hSeq ▸ layer_mono W hle hr')
  have hWS : W ⊆ S := hSeq ▸ subset_layer W r
  have hYsub : 1 ≤ j → stage ends s c e α₀ δ (j - 1) ⊆ T.erase (p L) := by
    intro hj1 w hw
    have hwS : w ∈ S := hWS (stage_pred_subset_Wset hj1 hw)
    exact mem_erase.mpr ⟨fun h' => hx'S (h' ▸ hwS), hST hwS⟩
  have hr : AgreeAt ends s c c₃ (layer ends s c W (r' - 1)) := hAt.mono fun w hw =>
    mem_erase.mpr ⟨fun h' => hmin (r' - 1) (by omega) (h' ▸ hw),
      layer_Wset_subset_stage j (r' - 1) hw⟩
  set S' := layer ends s c₃ (Wset ends s c₃ e α₀ δ j) r' with hS'def
  have hS' : S' = layer ends s c W r' := by
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · subst hj0
      exact layer_congr hr r' (by omega)
    · obtain ⟨hαE, h7⟩ := hadm.resolve_left (by omega)
      exact layer_wset_eq_of_agree hc hloop hc₃p hαE h7 hEU (hYsub hj1) hAt hIn hr r' (by omega)
  have hSS' : S ⊆ S' := hS' ▸ hSeq ▸ layer_mono W hrr'.le
  have hS'T : S' ⊆ T := hS' ▸ layer_Wset_subset_stage j r'
  have hx'S' : p L ∈ S' := hS' ▸ hr'
  have hallowed : ∀ d, (Allowed ends s c S α d ∨ d = π ∨ d = α' ∨ d = α) →
      Allowed ends s c₃ S' α' d := by
    rintro d (hA | rfl | rfl | rfl)
    · rcases hA with rfl | ⟨w, hw, hwd⟩
      · exact Or.inr ⟨p L, hx'S', hx'α₃⟩
      · have hwE : w ∈ T.erase (p L) := mem_erase.mpr ⟨fun h' => hx'S (h' ▸ hw), hST hw⟩
        exact Or.inr ⟨w, hSS' hw, (hAt.misses_iff hwE d).mp hwd⟩
    · exact Or.inr ⟨z, hSS' hzS, (hAt.misses_iff hzE _).mp hzπ⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨p L, hx'S', hx'α₃⟩
  have hcolF : ∀ i ∈ F₁ ∪ F₂, i ∈ s → c i ≠ α' := by
    intro i hiF hi hci
    rcases hcol i hiF hi with h' | ⟨w, hw, hwd⟩
    · exact hα'α (hci.symm.trans h')
    · exact hel w (hST hw) (p L) hpLT (fun h' => hx'S (h' ▸ hw)) α' (hci ▸ hwd) hα'
  have hmissT : ∀ x d, Misses ends s c x d → Allowed ends s c S α d →
      ∃ d', Allowed ends s c₃ S' α' d' ∧ Misses ends s c₃ x d' := by
    intro x d hxd hd
    obtain ⟨d₁, hd₁, hx₁⟩ := hmiss₂ x d hxd
    obtain ⟨d₂, hd₂, hx₂⟩ := hmiss₃ x d₁ hx₁
    refine ⟨d₂, hallowed d₂ ?_, hx₂⟩
    rcases hd₂ with h2 | h2 | h2
    · rcases hd₁ with h1 | h1 | h1 | h1
      · exact Or.inl (by rw [h2, h1]; exact hd)
      · exact Or.inr (Or.inl (h2.trans h1))
      · exact Or.inr (Or.inr (Or.inl (h2.trans h1)))
      · exact Or.inr (Or.inr (Or.inr (h2.trans h1)))
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h2))
  have hadm₃ : Adm ends s e c₃ α₀ j := by
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · exact Or.inl hj0
    obtain ⟨hαE, h7⟩ := hadm.resolve_left (by omega)
    have hst0 : stage ends s c e α₀ δ 0 ⊆ T.erase (p L) :=
      (stage_mono (Nat.zero_le _)).trans (hYsub hj1)
    have hends : endsSet ends e ⊆ T.erase (p L) := (endsSet_subset_stage 0).trans hst0
    have hαE₃ : MissEnd ends s c₃ e α₀ := by
      rcases hαE with h' | h'
      · exact Or.inl ((hAt.misses_iff (hends (by simp [endsSet])) α₀).mp h')
      · exact Or.inr ((hAt.misses_iff (hends (by simp [endsSet])) α₀).mp h')
    have hbase : clo ends s c₃ (endsSet ends e) = clo ends s c (endsSet ends e) :=
      clo_congr (stage_closed 0) (endsSet_subset_stage 0) (hAt.mono hst0)
    exact Or.inr ⟨hαE₃, hbase ▸ h7⟩
  refine ⟨c₃, S', α', ⟨hc₃p, hadm₃, ⟨r', rfl⟩, hSS' hzS,
    (hAt.misses_iff hzE π).mp hzπ, hα'π.symm, hSS' ha₁, hSS' ha₂, fun h' => huT (hS'T h'),
    fun h' => hvT (hS'T h'), ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i hiF hi
    apply hallowed
    rcases hcol₃ i with h' | h' | h'
    · rcases hcol₂ i with h'' | h'' | h'' | h''
      · exact Or.inl (by rw [h', h'']; exact hcol i hiF hi)
      · exact Or.inr (Or.inl (h'.trans h''))
      · exact Or.inr (Or.inr (Or.inl (h'.trans h'')))
      · exact Or.inr (Or.inr (Or.inr (h'.trans h'')))
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inl h'))
  · obtain ⟨d', hd', hud'⟩ := hmissT u a hua ha
    exact ⟨d', hd', hud'⟩
  · obtain ⟨d', hd', hvd'⟩ := hmissT v b hvb hb
    exact ⟨d', hd', hvd'⟩
  · refine ⟨p₂, q₂, M₂, L₂ - 1, hP₂, hM₂, hp₂0, hend₂, fun l hl hlM h' =>
      haft₂ l (by omega) hlM (hS'T h'), ?_⟩
    intro i hiF hi hci
    have hπT : c₂ i = π → (ends i).1 ∈ T := by
      intro hπ
      by_contra h1
      exact hcolF i hiF hi (hπout₂ i hi hπ h1)
    have hnin : ¬ ((ends i).1 ∈ T ∧ (ends i).2 ∈ T) := by
      rintro ⟨h1, h2⟩
      exact hcolF i hiF hi ((hIn i hi h1 h2).trans hci)
    obtain ⟨l, hl, hlM, hql⟩ := he₃ i hi hci hπT hnin
    exact ⟨l, by omega, hlM, hql⟩
  · exact (Finset.ssubset_iff_of_subset hSS').mpr ⟨p L, hx'S', hx'S⟩
theorem A3State.false [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjn : j ≤ n)
    (huv : u ≠ v) (hR₁ : Reaches ends s F₁ a₁ u) (hR₂ : Reaches ends s F₂ a₂ v)
    (hdisj : Disjoint F₁ F₂) {c : ι → Fin k} {S : Finset V} {α : Fin k}
    (h : A3State ends s e α₀ δ j z π F₁ F₂ a₁ a₂ u v c S α) : False := by
  suffices key : ∀ N, ∀ (c : ι → Fin k) (S : Finset V) (α : Fin k),
      Fintype.card V - S.card ≤ N → ¬ A3State ends s e α₀ δ j z π F₁ F₂ a₁ a₂ u v c S α from
    key _ c S α le_rfl h
  intro N
  induction N with
  | zero =>
    intro c S α hN hS
    obtain ⟨c', S', α', hS', hlt⟩ :=
      hS.step hloop hdeg hno he hNB hEU hjn huv hR₁ hR₂ hdisj
    have h1 := Finset.card_lt_card hlt
    have h2 := Finset.card_le_univ S'
    omega
  | succ N ih =>
    intro c S α hN hS
    obtain ⟨c', S', α', hS', hlt⟩ :=
      hS.step hloop hdeg hno he hNB hEU hjn huv hR₁ hR₂ hdisj
    have h1 := Finset.card_lt_card hlt
    exact ih c' S' α' (by omega) hS'
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
theorem kempeSwap_eq_left_of_mem {c : ι → Fin k} {a b : Fin k} {C : Set V} {i : ι}
    (h1 : (ends i).1 ∈ C) (h : kempeSwap ends c a b C i = a) : c i = b := by
  by_cases hcol : c i = a ∨ c i = b
  · rw [kempeSwap_mem_or hcol, if_pos h1, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h
    exact h
  · rw [kempeSwap_of_not hcol] at h
    exact absurd (Or.inl h) hcol
variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {j : ℕ} {z : V} {π : Fin k} {F₁ F₂ : Finset ι}
  {a₁ a₂ u v : V}
set_option maxHeartbeats 1000000 in
theorem A3State.init [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n N : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjN : j ≤ N)
    (hNn : N ≤ n) {c : ι → Fin k} (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ N) {α' β : Fin k} {E : ℕ → V} {Eg : ℕ → ι}
    {ME : ℕ} (hE : IsExit ends s c α' β (stage ends s c e α₀ δ N) E Eg ME)
    (hα' : Misses ends s c (E 0) α')
    (hnoβ : ∀ w ∈ stage ends s c e α₀ δ N, ¬ Misses ends s c w β)
    (hxj1 : 1 ≤ j → E 0 ∉ stage ends s c e α₀ δ (j - 1)) {r : ℕ}
    (hxr : E 0 ∈ layer ends s c (Wset ends s c e α₀ δ j) r)
    (hxmin : ∀ m < r, E 0 ∉ layer ends s c (Wset ends s c e α₀ δ j) m)
    (hzS : z ∈ layer ends s c (Wset ends s c e α₀ δ j) r) (hzπ : Misses ends s c z π)
    (hπα' : π ≠ α')
    (ha₁ : a₁ ∈ layer ends s c (Wset ends s c e α₀ δ j) r)
    (ha₂ : a₂ ∈ layer ends s c (Wset ends s c e α₀ δ j) r)
    (huT : u ∉ stage ends s c e α₀ δ N) (hvT : v ∉ stage ends s c e α₀ δ N)
    (hcolF : ∀ i ∈ F₁ ∪ F₂, i ∈ s →
      Allowed ends s c (layer ends s c (Wset ends s c e α₀ δ j) r) β (c i))
    (hinF : ∀ i ∈ F₁ ∪ F₂, i ∈ s → (ends i).1 ∈ stage ends s c e α₀ δ N →
      (ends i).2 ∈ stage ends s c e α₀ δ N → c i ≠ α')
    (houtF : ∀ i ∈ F₁ ∪ F₂, i ∈ s →
      ¬ ((ends i).1 ∈ stage ends s c e α₀ δ N ∧ (ends i).2 ∈ stage ends s c e α₀ δ N) →
      c i ≠ π)
    (huMiss : ∃ a, Allowed ends s c (layer ends s c (Wset ends s c e α₀ δ j) r) β a ∧
      Misses ends s c u a)
    (hvMiss : ∃ b, Allowed ends s c (layer ends s c (Wset ends s c e α₀ δ j) r) β b ∧
      Misses ends s c v b) :
    ∃ (c' : ι → Fin k) (S : Finset V) (α : Fin k),
      A3State ends s e α₀ δ j z π F₁ F₂ a₁ a₂ u v c' S α := by
  set W := Wset ends s c e α₀ δ j with hWdef
  set T := stage ends s c e α₀ δ N with hTdef
  set S₀ := layer ends s c W r with hS₀def
  have hS₀j : S₀ ⊆ stage ends s c e α₀ δ j := layer_Wset_subset_stage j r
  have hS₀T : S₀ ⊆ T := hS₀j.trans (stage_mono hjN)
  have hcl : Closed ends s c T := stage_closed N
  have hel : Elementary ends s c T :=
    elementary_stage hloop hdeg hno he hNB hc hadm hNn
  have hxT : E 0 ∈ T := hE.start
  have hzT : z ∈ T := hS₀T hzS
  have hα'β : α' ≠ β := fun h' => hnoβ _ hxT (h' ▸ hα')
  have hπβ : π ≠ β := fun h' => hnoβ _ hzT (h' ▸ hzπ)
  have hK₀ : KempeClosed ends s c α' π {w | w ∉ T} := hcl.kempeClosed_compl hxT hzT hα' hzπ
  set c₀ := kempeSwap ends c α' π {w | w ∉ T} with hc₀def
  have hc₀ : ProperOn ends s c₀ := hc.kempeSwap hK₀
  have hA₀ : AgreeAt ends s c c₀ T := agreeAt_kempeSwap_of_disjoint hK₀ (fun v hv h => h hv)
  have hE₀ : IsExit ends s c₀ π β T E Eg ME := hE.swap_out hcl hxT hα' hzT hzπ hα'β hπβ
  have hcl₀ : Closed ends s c₀ T := hA₀.closed_iff.mp hcl
  have hel₀ : Elementary ends s c₀ T := hA₀.elementary_iff.mp hel
  have hzπ₀ : Misses ends s c₀ z π := (hA₀.misses_iff hzT π).mp hzπ
  have hnoβ₀ : ∀ w ∈ T, ¬ Misses ends s c₀ w β :=
    fun w hw h' => hnoβ w hw ((hA₀.misses_iff hw β).mpr h')
  have hα'₀ : Misses ends s c₀ (E 0) α' := (hA₀.misses_iff hxT α').mp hα'
  obtain ⟨c₂, hc₂p, hAt₂, hIn₂, hxβ₂, hnoα'₂, huniq₂, -, hJ1, hE1T, hcol₂, hπout₂, hmiss₂,
    hxsame₂, -⟩ := exit_swap_two hc₀ hloop hcl₀ hel₀ hzT hzπ₀ hπβ hα'β hπα'.symm hnoβ₀ hE₀ hα'₀
  have hsame₂ : ∀ w ∈ T, ∀ d, d ≠ α' → d ≠ β →
      (Misses ends s c₂ w d ↔ Misses ends s c w d) := by
    intro w hw d h1 h2
    rw [hA₀.misses_iff hw d]
    by_cases hwx : w = E 0
    · subst hwx; exact hxsame₂ d h1 h2
    · exact (hAt₂.misses_iff (mem_erase.mpr ⟨hwx, hw⟩) d).symm
  have hzπ₂ : Misses ends s c₂ z π := (hsame₂ z hzT π hπα' hπβ).mpr hzπ
  have hπuniq₂ : ∀ w ∈ T, Misses ends s c₂ w π → w = z := by
    intro w hw hwπ
    by_contra hwz
    exact hel w hw z hzT hwz π ((hsame₂ w hw π hπα' hπβ).mp hwπ) hzπ
  obtain ⟨c₃, p₂, q₂, M₂, L₂, hc₃p, hA₃, hP₂, hM₂, hp₂0, hend₂, hL₂1, hL₂M, -, -, haft₂,
    hcol₃, hmiss₃, he₃, -⟩ :=
    new_chain_swap hc₂p hloop hπα' hzT hzπ₂ hπuniq₂ hnoα'₂ huniq₂ hJ1 hxT hE1T
  have hsame : ∀ w ∈ T, ∀ d, d ≠ α' → d ≠ β →
      (Misses ends s c₃ w d ↔ Misses ends s c w d) := fun w hw d h1 h2 =>
    (hA₃.misses_iff hw d).symm.trans (hsame₂ w hw d h1 h2)
  have hAt : AgreeAt ends s c c₃ (T.erase (E 0)) :=
    (hA₀.trans hAt₂ _ (erase_subset _ _) Subset.rfl).trans hA₃ _ Subset.rfl (erase_subset _ _)
  have hIn : AgreeIn ends s c c₃ T := (hA₀.agreeIn.trans hIn₂).trans hA₃.agreeIn
  have hxβ₃ : Misses ends s c₃ (E 0) β := (hA₃.misses_iff hxT β).mp hxβ₂
  have hxj : E 0 ∈ stage ends s c e α₀ δ j := hS₀j hxr
  have hYsub : 1 ≤ j → stage ends s c e α₀ δ (j - 1) ⊆ T.erase (E 0) := fun hj1 w hw =>
    mem_erase.mpr ⟨fun h' => hxj1 hj1 (h' ▸ hw),
      stage_mono ((Nat.sub_le j 1).trans hjN) hw⟩
  have hInj : AgreeIn ends s c c₃ (stage ends s c e α₀ δ j) := fun i hi h1 h2 =>
    hIn i hi (stage_mono hjN h1) (stage_mono hjN h2)
  have hS : layer ends s c₃ (Wset ends s c₃ e α₀ δ j) r = S₀ := by
    have hr : 1 ≤ r → AgreeAt ends s c c₃ (layer ends s c W (r - 1)) := fun hr0 =>
      hAt.mono fun w hw => mem_erase.mpr ⟨fun h' => hxmin (r - 1) (by omega) (h' ▸ hw),
        hS₀T (layer_mono W (Nat.sub_le r 1) hw)⟩
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · subst hj0
      rcases Nat.eq_zero_or_pos r with hr0 | hr0
      · subst hr0; rfl
      · exact layer_congr (hr hr0) r (by omega)
    · obtain ⟨hαE, h7⟩ := hadm.resolve_left (by omega)
      rcases Nat.eq_zero_or_pos r with hr0 | hr0
      · subst hr0
        exact wset_eq_of_agree hc hloop hc₃p hαE h7 hEU (hYsub hj1) hAt hInj
      · exact layer_wset_eq_of_agree hc hloop hc₃p hαE h7 hEU (hYsub hj1) hAt hInj (hr hr0) r
          (by omega)
  have hallowed : ∀ d, (Allowed ends s c S₀ β d ∨ d = π ∨ d = α' ∨ d = β) →
      Allowed ends s c₃ S₀ α' d := by
    rintro d (hA | rfl | rfl | rfl)
    · rcases hA with rfl | ⟨w, hw, hwd⟩
      · exact Or.inr ⟨E 0, hxr, hxβ₃⟩
      · by_cases hd : d = α'
        · exact Or.inl hd
        · have hdβ : d ≠ β := fun h' => hnoβ w (hS₀T hw) (h' ▸ hwd)
          exact Or.inr ⟨w, hw, (hsame w (hS₀T hw) d hd hdβ).mpr hwd⟩
    · exact Or.inr ⟨z, hzS, (hsame z hzT _ hπα' hπβ).mpr hzπ⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨E 0, hxr, hxβ₃⟩
  have hmissT : ∀ x d, Misses ends s c x d → Allowed ends s c S₀ β d →
      ∃ d', Allowed ends s c₃ S₀ α' d' ∧ Misses ends s c₃ x d' := by
    intro x d hxd hd
    obtain ⟨d₀, hd₀, hx₀⟩ := Misses.kempeSwap_exists hK₀ hxd
    obtain ⟨d₁, hd₁, hx₁⟩ := hmiss₂ x d₀ hx₀
    obtain ⟨d₂, hd₂, hx₂⟩ := hmiss₃ x d₁ hx₁
    refine ⟨d₂, hallowed d₂ ?_, hx₂⟩
    rcases hd₂ with h2 | h2 | h2
    · rcases hd₁ with h1 | h1 | h1 | h1
      · rcases hd₀ with h0 | h0 | h0
        · exact Or.inl (by rw [h2, h1, h0]; exact hd)
        · exact Or.inr (Or.inr (Or.inl (h2.trans (h1.trans h0))))
        · exact Or.inr (Or.inl (h2.trans (h1.trans h0)))
      · exact Or.inr (Or.inl (h2.trans h1))
      · exact Or.inr (Or.inr (Or.inl (h2.trans h1)))
      · exact Or.inr (Or.inr (Or.inr (h2.trans h1)))
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h2))
  have hadm₃ : Adm ends s e c₃ α₀ j := by
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · exact Or.inl hj0
    obtain ⟨hαE, h7⟩ := hadm.resolve_left (by omega)
    have hends : endsSet ends e ⊆ T.erase (E 0) :=
      (endsSet_subset_stage (j - 1)).trans (hYsub hj1)
    have hαE₃ : MissEnd ends s c₃ e α₀ := by
      rcases hαE with h' | h'
      · exact Or.inl ((hAt.misses_iff (hends (by simp [endsSet])) α₀).mp h')
      · exact Or.inr ((hAt.misses_iff (hends (by simp [endsSet])) α₀).mp h')
    have hbase : clo ends s c₃ (endsSet ends e) = clo ends s c (endsSet ends e) :=
      clo_congr (stage_closed 0) (endsSet_subset_stage 0)
        (hAt.mono ((stage_mono (Nat.zero_le _)).trans (hYsub hj1)))
    exact Or.inr ⟨hαE₃, hbase ▸ h7⟩
  refine ⟨c₃, layer ends s c₃ (Wset ends s c₃ e α₀ δ j) r, α', ⟨hc₃p, hadm₃,
    ⟨r, rfl⟩, hS ▸ hzS, (hsame z hzT _ hπα' hπβ).mpr hzπ, hπα', hS ▸ ha₁, hS ▸ ha₂,
    hS ▸ fun h' => huT (hS₀T h'), hS ▸ fun h' => hvT (hS₀T h'), ?_, ?_, ?_, ?_⟩⟩
  · rw [hS]
    intro i hiF hi
    apply hallowed
    rcases hcol₃ i with h3 | h3 | h3
    · rcases hcol₂ i with h2 | h2 | h2 | h2
      · rcases kempeSwap_col_cases (ends := ends) (c := c) (a := α') (b := π)
          (C := {w | w ∉ T}) i with h0 | h0 | h0
        · have h0' : c₀ i = c i := h0
          exact Or.inl (by rw [h3, h2, h0']; exact hcolF i hiF hi)
        · exact Or.inr (Or.inr (Or.inl (h3.trans (h2.trans h0))))
        · exact Or.inr (Or.inl (h3.trans (h2.trans h0)))
      · exact Or.inr (Or.inl (h3.trans h2))
      · exact Or.inr (Or.inr (Or.inl (h3.trans h2)))
      · exact Or.inr (Or.inr (Or.inr (h3.trans h2)))
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr (Or.inl h3))
  · rw [hS]
    obtain ⟨a, ha, hua⟩ := huMiss
    exact hmissT u a hua ha
  · rw [hS]
    obtain ⟨b, hb, hvb⟩ := hvMiss
    exact hmissT v b hvb hb
  · refine ⟨p₂, q₂, M₂, L₂ - 1, hP₂, hM₂, hp₂0, hend₂, fun l hl hlM h' =>
      haft₂ l (by omega) hlM (hS₀T (hS ▸ h')), ?_⟩
    intro i hiF hi hci
    have hπT : c₂ i = π → (ends i).1 ∈ T := by
      intro hπ
      by_contra h1
      have h0 : c₀ i = α' := hπout₂ i hi hπ h1
      have hcπ : c i = π := kempeSwap_eq_left_of_mem (show (ends i).1 ∈ {w | w ∉ T} from h1) h0
      exact houtF i hiF hi (fun h12 => h1 h12.1) hcπ
    have hnin : ¬ ((ends i).1 ∈ T ∧ (ends i).2 ∈ T) := by
      rintro ⟨h1, h2⟩
      exact hinF i hiF hi h1 h2 ((hIn i hi h1 h2).trans hci)
    obtain ⟨l, hl, hlM, hql⟩ := he₃ i hi hci hπT hnin
    exact ⟨l, by omega, hlM, hql⟩
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}
theorem Reaches.mono {F G : Finset ι} {a u : V} (h : Reaches ends s F a u) (hFG : F ⊆ G) :
    Reaches ends s G a u := fun X ha hu => by
  obtain ⟨i, hiF, hi, hb⟩ := h X ha hu
  exact ⟨i, hFG hiF, hi, hb⟩
theorem Reaches.trans {F G : Finset ι} {a b u : V} (h₁ : Reaches ends s F a b)
    (h₂ : Reaches ends s G b u) : Reaches ends s (F ∪ G) a u := fun X ha hu => by
  by_cases hb : b ∈ X
  · exact (h₂.mono subset_union_right) X hb hu
  · exact (h₁.mono subset_union_left) X ha hb
theorem Reaches.symm {F : Finset ι} {a u : V} (h : Reaches ends s F a u) :
    Reaches ends s F u a := fun X hu ha => by
  obtain ⟨i, hiF, hi, hb⟩ := h (univ \ X) (by simpa using ha) (by simpa using hu)
  refine ⟨i, hiF, hi, ?_⟩
  unfold IsBoundary at hb ⊢
  simp only [mem_sdiff, mem_univ, true_and] at hb
  tauto
theorem IsChainPath.reaches_seg {a b : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c a b x g m) {lo hi : ℕ} (hlh : lo ≤ hi) (hhm : hi ≤ m) :
    Reaches ends s ((Icc (lo + 1) hi).image g) (x lo) (x hi) := by
  intro X hlo hhi
  have hex : ∃ n, lo ≤ n ∧ x n ∉ X := ⟨hi, hlh, hhi⟩
  obtain ⟨n, ⟨hln, hn⟩, hmin⟩ : ∃ n, (lo ≤ n ∧ x n ∉ X) ∧ ∀ n' < n, ¬ (lo ≤ n' ∧ x n' ∉ X) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun n' h => Nat.find_min hex h⟩
  have hnhi : n ≤ hi := by
    by_contra h
    exact hmin hi (by omega) ⟨hlh, hhi⟩
  have hlon : lo < n := by
    rcases Nat.lt_or_ge lo n with h | h
    · exact h
    · exact absurd (show n = lo by omega ▸ hlo) hn
  have hprev : x (n - 1) ∈ X := by
    by_contra h
    exact hmin (n - 1) (by omega) ⟨by omega, h⟩
  refine ⟨g n, mem_image.mpr ⟨n, mem_Icc.mpr ⟨by omega, hnhi⟩, rfl⟩,
    hP.mem n (by omega) (by omega), ?_⟩
  rcases hP.joins n (by omega) (by omega) with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Or.inr ⟨by rw [e1]; exact hn, by rw [e2]; exact hprev⟩
  · exact Or.inl ⟨by rw [e1]; exact hprev, by rw [e2]; exact hn⟩
theorem IsChainPath.mem_start_of_kempeClosed {a b : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c a b x g m) {C : Set V} (hC : KempeClosed ends s c a b C) :
    ∀ l ≤ m, x l ∈ C → x 0 ∈ C := by
  intro l
  induction l with
  | zero => exact fun _ h => h
  | succ l ih =>
    intro hl h
    apply ih (by omega)
    have hJ := hP.joins (l + 1) (by omega) hl
    have hK := hC _ (hP.mem (l + 1) (by omega) hl) (hP.col (l + 1) (by omega) hl)
    simp only [Nat.add_sub_cancel] at hJ
    rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2] at hK; exact hK.mp h
    · rw [e1, e2] at hK; exact hK.mpr h
theorem IsChainPath.edge_end_before {a b : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c a b x g m) {l : ℕ} (h1 : 1 ≤ l) (hl : l ≤ m) :
    ((ends (g l)).1 = x (l - 1) ∨ (ends (g l)).2 = x (l - 1)) ∧
      ((ends (g l)).1 = x l ∨ (ends (g l)).2 = x l) := by
  rcases hP.joins l h1 hl with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact ⟨Or.inr e2, Or.inl e1⟩
  · exact ⟨Or.inl e1, Or.inr e2⟩
theorem IsChainPath.ends_mem {a b : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c a b x g m) {l : ℕ} (h1 : 1 ≤ l) (hl : l ≤ m) :
    (ends (g l)).1 ∈ pathSet x m ∧ (ends (g l)).2 ∈ pathSet x m := by
  rcases hP.joins l h1 hl with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact ⟨⟨l, hl, e1.symm⟩, ⟨l - 1, by omega, e2.symm⟩⟩
  · exact ⟨⟨l - 1, by omega, e1.symm⟩, ⟨l, hl, e2.symm⟩⟩
variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {j : ℕ} {z : V} {π : Fin k}
theorem ear_exit_core [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n N : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjN : j ≤ N)
    (hNn : N ≤ n) (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ N) {α' β a : Fin k}
    {E : ℕ → V} {Eg : ℕ → ι} {ME : ℕ}
    (hE : IsExit ends s c α' β (stage ends s c e α₀ δ N) E Eg ME)
    (hα' : Misses ends s c (E 0) α')
    (hnoβ : ∀ w ∈ stage ends s c e α₀ δ N, ¬ Misses ends s c w β)
    (hxj1 : 1 ≤ j → E 0 ∉ stage ends s c e α₀ δ (j - 1)) {r : ℕ}
    (hxr : E 0 ∈ layer ends s c (Wset ends s c e α₀ δ j) r)
    (hxmin : ∀ m < r, E 0 ∉ layer ends s c (Wset ends s c e α₀ δ j) m)
    (hzS : z ∈ layer ends s c (Wset ends s c e α₀ δ j) r) (hzπ : Misses ends s c z π)
    (hπα' : π ≠ α') (hπa : π ≠ a)
    (ha : ∃ w ∈ layer ends s c (Wset ends s c e α₀ δ j) r, Misses ends s c w a)
    {y u v : V} (hy : y ∈ layer ends s c (Wset ends s c e α₀ δ j) r)
    (huT : u ∉ stage ends s c e α₀ δ N) (hvT : v ∉ stage ends s c e α₀ δ N) (huv : u ≠ v)
    {F₁ F₂ : Finset ι} (hR₁ : Reaches ends s F₁ (E 0) u) (hR₂ : Reaches ends s F₂ y v)
    (hdisj : Disjoint F₁ F₂)
    (hFcol : ∀ i ∈ F₁ ∪ F₂, i ∈ s → (c i = α' ∨ c i = β ∨ c i = a) ∧
      ((ends i).1 ∉ stage ends s c e α₀ δ N ∨ (ends i).2 ∉ stage ends s c e α₀ δ N))
    (hu : Misses ends s c u a ∨ Misses ends s c u β ∨ Misses ends s c u α')
    (hv : Misses ends s c v a ∨ Misses ends s c v β ∨ Misses ends s c v α') : False := by
  set S₀ := layer ends s c (Wset ends s c e α₀ δ j) r
  have hπβ : π ≠ β := fun h' =>
    hnoβ z ((layer_Wset_subset_stage j r).trans (stage_mono hjN) hzS) (h' ▸ hzπ)
  have hallow : ∀ d, (d = α' ∨ d = β ∨ d = a) → Allowed ends s c S₀ β d := by
    rintro d (rfl | rfl | rfl)
    · exact Or.inr ⟨E 0, hxr, hα'⟩
    · exact Or.inl rfl
    · exact Or.inr ha
  have hmiss : ∀ w, (Misses ends s c w a ∨ Misses ends s c w β ∨ Misses ends s c w α') →
      ∃ d, Allowed ends s c S₀ β d ∧ Misses ends s c w d := by
    rintro w (h | h | h)
    · exact ⟨a, hallow a (Or.inr (Or.inr rfl)), h⟩
    · exact ⟨β, hallow β (Or.inr (Or.inl rfl)), h⟩
    · exact ⟨α', hallow α' (Or.inl rfl), h⟩
  obtain ⟨c', S, α, hst⟩ := A3State.init (F₁ := F₁) (F₂ := F₂) (a₁ := E 0) (a₂ := y) hloop hdeg
    hno he hNB hEU hjN hNn hc hadm hE hα' hnoβ hxj1 hxr hxmin hzS hzπ hπα' hxr hy huT hvT
    (fun i hiF hi => hallow _ (hFcol i hiF hi).1)
    (fun i hiF hi h1 h2 h' => by
      rcases (hFcol i hiF hi).2 with h | h
      · exact h h1
      · exact h h2)
    (fun i hiF hi _ h' => by
      rcases (hFcol i hiF hi).1 with h | h | h
      · exact hπα' (h'.symm.trans h)
      · exact hπβ (h'.symm.trans h)
      · exact hπa (h'.symm.trans h))
    (hmiss u hu) (hmiss v hv)
  exact hst.false hloop hdeg hno he hNB hEU (hjN.trans hNn) huv hR₁ hR₂ hdisj
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {j : ℕ} {z : V} {π : Fin k}
set_option maxHeartbeats 1000000 in
theorem ear_exit_false [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n N : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjN : j ≤ N)
    (hNn : N ≤ n) (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ N) {α' β a b : Fin k}
    {E : ℕ → V} {Eg : ℕ → ι} {ME : ℕ}
    (hE : IsExit ends s c α' β (stage ends s c e α₀ δ N) E Eg ME)
    (hα' : Misses ends s c (E 0) α')
    (hnoβ : ∀ w ∈ stage ends s c e α₀ δ N, ¬ Misses ends s c w β)
    (hxj1 : 1 ≤ j → E 0 ∉ stage ends s c e α₀ δ (j - 1)) {r : ℕ}
    (hxr : E 0 ∈ layer ends s c (Wset ends s c e α₀ δ j) r)
    (hxmin : ∀ m < r, E 0 ∉ layer ends s c (Wset ends s c e α₀ δ j) m)
    (hzS : z ∈ layer ends s c (Wset ends s c e α₀ δ j) r) (hzπ : Misses ends s c z π)
    (hπα' : π ≠ α') (hπa : π ≠ a)
    (ha : ∃ w ∈ layer ends s c (Wset ends s c e α₀ δ j) r, Misses ends s c w a)
    {y : V} (hy : y ∈ layer ends s c (Wset ends s c e α₀ δ j) r) (hyx : y ≠ E 0)
    {D : ℕ → V} {Dg : ℕ → ι} {MD l₂ : ℕ} (hD : IsChainPath ends s c α' β D Dg MD)
    (hD0 : D 0 = y) (hl₂ : l₂ ≤ MD)
    (hDout : ∀ l, 1 ≤ l → l ≤ l₂ → D l ∉ stage ends s c e α₀ δ N)
    {P : ℕ → V} {Q : ℕ → ι} {MP : ℕ} (hP : IsChainPath ends s c a b P Q MP)
    (hb : b = α' ∨ b = β) (hP0 : MissAB ends s c a b (P 0)) (hPM : MissAB ends s c a b (P MP))
    (hPout : ∀ l ≤ MP, P l ∉ stage ends s c e α₀ δ N)
    {l₁ m₁ m₂ : ℕ} (hl₁ : l₁ ≤ ME) (hm₁ : m₁ ≤ MP) (hm₂ : m₂ ≤ MP) (hEP : E l₁ = P m₁)
    (hEfirst : ∀ l < l₁, E l ∉ pathSet P MP) (hDP : D l₂ = P m₂)
    (hDfirst : ∀ l < l₂, D l ∉ pathSet P MP) : False := by
  set T := stage ends s c e α₀ δ N with hTdef
  have hS₀T : layer ends s c (Wset ends s c e α₀ δ j) r ⊆ T :=
    (layer_Wset_subset_stage j r).trans (stage_mono hjN)
  have hKE : KempeClosed ends s c α' β (pathSet E ME) :=
    hE.path.kempeClosed hc hE.one_le (Or.inl hα') hE.last
  have hDE : ∀ l ≤ MD, D l ∉ pathSet E ME := by
    intro l hl h
    have h0 := hD.mem_start_of_kempeClosed hKE l hl h
    rw [hD0] at h0
    obtain ⟨l', hl', hl'y⟩ := mem_pathSet.mp h0
    rcases Nat.eq_zero_or_pos l' with rfl | hpos
    · exact hyx hl'y.symm
    · exact hE.out l' hpos hl' (hl'y ▸ hS₀T hy)
  have hm12 : m₁ ≠ m₂ := by
    intro h
    apply hDE l₂ hl₂
    rw [hDP, ← h, ← hEP]
    exact ⟨l₁, hl₁, rfl⟩
  have hEnD : ∀ l, 1 ≤ l → l ≤ l₁ → ∀ l', 1 ≤ l' → l' ≤ l₂ → Eg l ≠ Dg l' := by
    intro l h1 h2 l' h1' h2' heq
    have hm := hE.path.ends_mem h1 (h2.trans hl₁)
    rw [heq] at hm
    rcases (hD.edge_end_before h1' (h2'.trans hl₂)).2 with h | h
    · exact hDE l' (h2'.trans hl₂) (h ▸ hm.1)
    · exact hDE l' (h2'.trans hl₂) (h ▸ hm.2)
  have hEnP : ∀ l, 1 ≤ l → l ≤ l₁ → ∀ m, 1 ≤ m → m ≤ MP → Eg l ≠ Q m := by
    intro l h1 h2 m h1' h2' heq
    have hm := hP.ends_mem h1' h2'
    rw [← heq] at hm
    rcases (hE.path.edge_end_before h1 (h2.trans hl₁)).1 with h | h
    · exact hEfirst (l - 1) (by omega) (h ▸ hm.1)
    · exact hEfirst (l - 1) (by omega) (h ▸ hm.2)
  have hDnP : ∀ l, 1 ≤ l → l ≤ l₂ → ∀ m, 1 ≤ m → m ≤ MP → Dg l ≠ Q m := by
    intro l h1 h2 m h1' h2' heq
    have hm := hP.ends_mem h1' h2'
    rw [← heq] at hm
    rcases (hD.edge_end_before h1 (h2.trans hl₂)).1 with h | h
    · exact hDfirst (l - 1) (by omega) (h ▸ hm.1)
    · exact hDfirst (l - 1) (by omega) (h ▸ hm.2)
  have hcolE : ∀ l, 1 ≤ l → l ≤ l₁ → (c (Eg l) = α' ∨ c (Eg l) = β ∨ c (Eg l) = a) ∧
      ((ends (Eg l)).1 ∉ T ∨ (ends (Eg l)).2 ∉ T) := by
    intro l h1 h2
    refine ⟨?_, ?_⟩
    · rcases hE.path.col l h1 (h2.trans hl₁) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · have hout := hE.out l h1 (h2.trans hl₁)
      rcases (hE.path.edge_end_before h1 (h2.trans hl₁)).2 with h | h
      · exact Or.inl (h ▸ hout)
      · exact Or.inr (h ▸ hout)
  have hcolD : ∀ l, 1 ≤ l → l ≤ l₂ → (c (Dg l) = α' ∨ c (Dg l) = β ∨ c (Dg l) = a) ∧
      ((ends (Dg l)).1 ∉ T ∨ (ends (Dg l)).2 ∉ T) := by
    intro l h1 h2
    refine ⟨?_, ?_⟩
    · rcases hD.col l h1 (h2.trans hl₂) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · have hout := hDout l h1 h2
      rcases (hD.edge_end_before h1 (h2.trans hl₂)).2 with h | h
      · exact Or.inl (h ▸ hout)
      · exact Or.inr (h ▸ hout)
  have hcolP : ∀ m, 1 ≤ m → m ≤ MP → (c (Q m) = α' ∨ c (Q m) = β ∨ c (Q m) = a) ∧
      ((ends (Q m)).1 ∉ T ∨ (ends (Q m)).2 ∉ T) := by
    intro m h1 h2
    refine ⟨?_, ?_⟩
    · rcases hP.col m h1 h2 with h | h
      · exact Or.inr (Or.inr h)
      · rcases hb with rfl | rfl
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    · have hout := hPout m h2
      rcases (hP.edge_end_before h1 h2).2 with h | h
      · exact Or.inl (h ▸ hout)
      · exact Or.inr (h ▸ hout)
  have hmissP : ∀ w, MissAB ends s c a b w →
      (Misses ends s c w a ∨ Misses ends s c w β ∨ Misses ends s c w α') := by
    intro w hw
    rcases hw with h | h
    · exact Or.inl h
    · rcases hb with rfl | rfl
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
  set FE := (Icc (0 + 1) l₁).image Eg with hFE
  set FD := (Icc (0 + 1) l₂).image Dg with hFD
  have hRE : Reaches ends s FE (E 0) (P m₁) := hEP ▸ hE.path.reaches_seg (Nat.zero_le _) hl₁
  have hRD : Reaches ends s FD y (P m₂) := hD0 ▸ hDP ▸ hD.reaches_seg (Nat.zero_le _) hl₂
  have finish : ∀ (G₁ G₂ : Finset ℕ) (u v : V), (∀ m ∈ G₁, 1 ≤ m ∧ m ≤ MP) →
      (∀ m ∈ G₂, 1 ≤ m ∧ m ≤ MP) → (∀ m ∈ G₁, ∀ m' ∈ G₂, m ≠ m') →
      Reaches ends s (G₁.image Q) (P m₁) u → Reaches ends s (G₂.image Q) (P m₂) v →
      u ≠ v → u ∉ T → v ∉ T → MissAB ends s c a b u → MissAB ends s c a b v → False := by
    intro G₁ G₂ u v hG₁ hG₂ hG hR₁ hR₂ huv huT hvT hu hv
    refine ear_exit_core (F₁ := FE ∪ G₁.image Q) (F₂ := FD ∪ G₂.image Q) hloop hdeg hno he hNB
      hEU hjN hNn hc hadm hE hα' hnoβ hxj1 hxr hxmin hzS hzπ hπα' hπa ha hy huT hvT huv
      (hRE.trans hR₁) (hRD.trans hR₂) ?_ ?_ (hmissP u hu) (hmissP v hv)
    · rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      rw [mem_union, hFE, mem_image] at hi₁
      rw [mem_union, hFD, mem_image] at hi₂
      rcases hi₁ with ⟨l, hl, rfl⟩ | hi₁ <;> rcases hi₂ with ⟨l', hl', h'⟩ | hi₂
      · rw [mem_Icc] at hl hl'
        exact hEnD l hl.1 hl.2 l' hl'.1 hl'.2 h'.symm
      · obtain ⟨m, hm, h'⟩ := mem_image.mp hi₂
        rw [mem_Icc] at hl
        exact hEnP l hl.1 hl.2 m (hG₂ m hm).1 (hG₂ m hm).2 h'.symm
      · obtain ⟨m, hm, rfl⟩ := mem_image.mp hi₁
        rw [mem_Icc] at hl'
        exact hDnP l' hl'.1 hl'.2 m (hG₁ m hm).1 (hG₁ m hm).2 h'
      · obtain ⟨m, hm, rfl⟩ := mem_image.mp hi₁
        obtain ⟨m', hm', h'⟩ := mem_image.mp hi₂
        exact hG m hm m' hm' (hP.edge_inj (hG₁ m hm).1 (hG₁ m hm).2 (hG₂ m' hm').1
          (hG₂ m' hm').2 h'.symm)
    · intro i hiF _
      simp only [hFE, hFD, mem_union, mem_image, mem_Icc] at hiF
      rcases hiF with (⟨l, hl, rfl⟩ | ⟨m, hm, rfl⟩) | (⟨l, hl, rfl⟩ | ⟨m, hm, rfl⟩)
      · exact hcolE l hl.1 hl.2
      · exact hcolP m (hG₁ m hm).1 (hG₁ m hm).2
      · exact hcolD l hl.1 hl.2
      · exact hcolP m (hG₂ m hm).1 (hG₂ m hm).2
  have hP0M : P 0 ≠ P MP := fun h => by
    have := hP.inj 0 (Nat.zero_le _) MP le_rfl h
    omega
  rcases Nat.lt_or_gt_of_ne hm12 with hlt | hlt
  · refine finish (Icc (0 + 1) m₁) (Icc (m₂ + 1) MP) (P 0) (P MP) ?_ ?_ ?_
      (hP.reaches_seg (Nat.zero_le _) hm₁).symm (hP.reaches_seg hm₂ le_rfl) hP0M
      (hPout 0 (Nat.zero_le _)) (hPout MP le_rfl) hP0 hPM
    · intro m hm; rw [mem_Icc] at hm; omega
    · intro m hm; rw [mem_Icc] at hm; omega
    · intro m hm m' hm'; rw [mem_Icc] at hm hm'; omega
  · refine finish (Icc (m₁ + 1) MP) (Icc (0 + 1) m₂) (P MP) (P 0) ?_ ?_ ?_
      (hP.reaches_seg hm₁ le_rfl) (hP.reaches_seg (Nat.zero_le _) hm₂).symm hP0M.symm
      (hPout MP le_rfl) (hPout 0 (Nat.zero_le _)) hPM hP0
    · intro m hm; rw [mem_Icc] at hm; omega
    · intro m hm; rw [mem_Icc] at hm; omega
    · intro m hm m' hm'; rw [mem_Icc] at hm hm'; omega
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {T : Finset V} {p q : Fin k}
theorem kempeSwap_out_apply (hcl : Closed ends s c T) {u w : V} (hu : u ∈ T) (hw : w ∈ T)
    (hup : Misses ends s c u p) (hwq : Misses ends s c w q) {i : ι} (hi : i ∈ s)
    (h : (ends i).1 ∉ T ∨ (ends i).2 ∉ T) :
    ShannonColouring.kempeSwap ends c p q {v | v ∉ T} i = Equiv.swap p q (c i) := by
  by_cases hcol : c i = p ∨ c i = q
  · have hK := hcl.kempeClosed_compl hu hw hup hwq i hi hcol
    have h1 : (ends i).1 ∈ {v | v ∉ T} := by
      rcases h with h | h
      · exact h
      · exact hK.mpr h
    rw [kempeSwap_mem_or hcol, if_pos h1]
  · rw [kempeSwap_of_not hcol]
    push Not at hcol
    exact (Equiv.swap_apply_of_ne_of_ne hcol.1 hcol.2).symm
theorem Misses.swap_out (hcl : Closed ends s c T) {u w : V} (hu : u ∈ T) (hw : w ∈ T)
    (hup : Misses ends s c u p) (hwq : Misses ends s c w q) {x : V} (hx : x ∉ T) {d : Fin k}
    (h : Misses ends s c x d) :
    Misses ends s (ShannonColouring.kempeSwap ends c p q {v | v ∉ T}) x (Equiv.swap p q d) := by
  have hK := hcl.kempeClosed_compl hu hw hup hwq
  have := Misses.kempeSwap_image hK h
  rwa [if_pos (show x ∈ {v | v ∉ T} from hx)] at this
theorem MissAB.swap_out (hcl : Closed ends s c T) {u w : V} (hu : u ∈ T) (hw : w ∈ T)
    (hup : Misses ends s c u p) (hwq : Misses ends s c w q) {x : V} (hx : x ∉ T) {a b : Fin k}
    (h : MissAB ends s c a b x) :
    MissAB ends s (ShannonColouring.kempeSwap ends c p q {v | v ∉ T}) (Equiv.swap p q a) (Equiv.swap p q b) x := by
  rcases h with h | h
  · exact Or.inl (Misses.swap_out hcl hu hw hup hwq hx h)
  · exact Or.inr (Misses.swap_out hcl hu hw hup hwq hx h)
theorem IsChainPath.swap_out (hcl : Closed ends s c T) {u w : V} (hu : u ∈ T) (hw : w ∈ T)
    (hup : Misses ends s c u p) (hwq : Misses ends s c w q) {a b : Fin k} {x : ℕ → V}
    {g : ℕ → ι} {m : ℕ} (hP : IsChainPath ends s c a b x g m)
    (hout : ∀ l, 1 ≤ l → l ≤ m → (ends (g l)).1 ∉ T ∨ (ends (g l)).2 ∉ T) :
    IsChainPath ends s (ShannonColouring.kempeSwap ends c p q {v | v ∉ T}) (Equiv.swap p q a) (Equiv.swap p q b)
      x g m := by
  refine ⟨hP.inj, hP.mem, fun l h1 h2 => ?_, hP.joins⟩
  rw [kempeSwap_out_apply hcl hu hw hup hwq (hP.mem l h1 h2) (hout l h1 h2)]
  rcases hP.col l h1 h2 with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h])
theorem IsChainPath.out_of_tail {a b : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c a b x g m) (h : ∀ l, 1 ≤ l → l ≤ m → x l ∉ T) :
    ∀ l, 1 ≤ l → l ≤ m → (ends (g l)).1 ∉ T ∨ (ends (g l)).2 ∉ T := by
  intro l h1 h2
  rcases hP.joins l h1 h2 with ⟨e1, -⟩ | ⟨-, e2⟩
  · exact Or.inl (e1 ▸ h l h1 h2)
  · exact Or.inr (e2 ▸ h l h1 h2)
theorem IsExit.swap_out' (hcl : Closed ends s c T) {u w : V} (hu : u ∈ T) (hw : w ∈ T)
    (hup : Misses ends s c u p) (hwq : Misses ends s c w q) {a b : Fin k} {x : ℕ → V}
    {g : ℕ → ι} {m : ℕ} (hE : IsExit ends s c a b T x g m) :
    IsExit ends s (ShannonColouring.kempeSwap ends c p q {v | v ∉ T}) (Equiv.swap p q a) (Equiv.swap p q b) T
      x g m :=
  ⟨hE.one_le, hE.path.swap_out hcl hu hw hup hwq (hE.path.out_of_tail hE.out), hE.start, hE.out,
    hE.last.swap_out hcl hu hw hup hwq (hE.out m hE.one_le le_rfl)⟩
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
theorem stage_eq_of_agree_adm (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {c' : ι → Fin k} {N : ℕ} (hadm : Adm ends s e c α₀ N)
    (hEU : ∀ i < N, ExitUniq ends s e k i)
    (hY : AgreeAt ends s c c' (stage ends s c e α₀ δ N)) :
    ∀ i ≤ N, stage ends s c' e α₀ δ i = stage ends s c e α₀ δ i := by
  rcases hadm with rfl | ⟨hα, h7⟩
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact clo_congr (stage_closed 0) (endsSet_subset_stage 0) hY
  · exact stage_eq_of_agree hc hloop hα h7 hEU hY
theorem layer_eq_of_agreeT (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {c' : ι → Fin k} (hc' : ProperOn ends s c') {N : ℕ} (hadm : Adm ends s e c α₀ N)
    (hEU : ∀ i < N, ExitUniq ends s e k i)
    (hY : AgreeAt ends s c c' (stage ends s c e α₀ δ N)) {j : ℕ} (hjN : j ≤ N) (r : ℕ) :
    layer ends s c' (Wset ends s c' e α₀ δ j) r = layer ends s c (Wset ends s c e α₀ δ j) r := by
  have hr : AgreeAt ends s c c' (layer ends s c (Wset ends s c e α₀ δ j) r) :=
    hY.mono ((layer_Wset_subset_stage j r).trans (stage_mono hjN))
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · exact layer_congr hr r (Nat.le_succ r)
  · obtain ⟨hα, h7⟩ := hadm.resolve_left (by omega)
    exact layer_wset_eq_of_agree hc hloop hc' hα h7 (fun i hi => hEU i (by omega))
      (stage_mono (by omega : j - 1 ≤ N)) hY (hY.mono (stage_mono hjN)).agreeIn hr r
      (Nat.le_succ r)
theorem prefix_total {x y : V} {jx rx jy ry : ℕ}
    (hx : x ∈ layer ends s c (Wset ends s c e α₀ δ jx) rx)
    (hy : y ∈ layer ends s c (Wset ends s c e α₀ δ jy) ry) :
    y ∈ layer ends s c (Wset ends s c e α₀ δ jx) rx ∨
      x ∈ layer ends s c (Wset ends s c e α₀ δ jy) ry := by
  have key : ∀ {a b : V} {ja ra jb rb : ℕ}, a ∈ layer ends s c (Wset ends s c e α₀ δ ja) ra →
      ja < jb → a ∈ layer ends s c (Wset ends s c e α₀ δ jb) rb := by
    intro a b ja ra jb rb ha hlt
    have h1 : a ∈ stage ends s c e α₀ δ (jb - 1) :=
      stage_mono (by omega) (layer_Wset_subset_stage ja ra ha)
    exact subset_layer _ rb (stage_pred_subset_Wset (by omega) h1)
  rcases Nat.lt_trichotomy jy jx with hlt | rfl | hlt
  · exact Or.inl (key (b := x) hy hlt)
  · rcases le_total ry rx with h | h
    · exact Or.inl (layer_mono _ h hy)
    · exact Or.inr (layer_mono _ h hx)
  · exact Or.inr (key (b := y) hx hlt)
theorem exit_start_eq (hc : ProperOn ends s c) {N : ℕ} (hEU : ExitUniq ends s e k N)
    (hadm : Adm ends s e c α₀ N) {γ δ' : Fin k}
    (hγ : ∃ z ∈ stage ends s c e α₀ δ N, Misses ends s c z γ) {x₁ x₂ : ℕ → V} {g₁ g₂ : ℕ → ι}
    {m₁ m₂ : ℕ} (hE₁ : IsExit ends s c γ δ' (stage ends s c e α₀ δ N) x₁ g₁ m₁)
    (hE₂ : IsExit ends s c γ δ' (stage ends s c e α₀ δ N) x₂ g₂ m₂) : x₁ 0 = x₂ 0 :=
  ((hE₁.eq_of_eq_end hc hE₂ (hEU c α₀ δ hc hadm γ δ' hγ _ _ _ _ _ _ hE₁ hE₂)).2 0
    (Nat.zero_le _)).1
theorem exists_missing_avoid [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (he : e ∉ s) {X : Finset V}
    (hel : Elementary ends s c X) (hends : endsSet ends e ⊆ X) (p q : Fin k) :
    ∃ d, d ≠ p ∧ d ≠ q ∧ ∃ w ∈ X, Misses ends s c w d := by
  have hu : (ends e).1 ∈ X := hends (by simp [endsSet])
  have hv : (ends e).2 ∈ X := hends (by simp [endsSet])
  obtain ⟨d₁, hd₁, hd₁p⟩ := exists_misses_ne hdeg he c (x := (ends e).1) (Or.inl rfl) p
  by_cases h1 : d₁ = q
  · subst h1
    obtain ⟨d₂, hd₂, hd₂q⟩ := exists_misses_ne hdeg he c (x := (ends e).1) (Or.inl rfl) d₁
    by_cases h2 : d₂ = p
    · subst h2
      obtain ⟨d₃, hd₃, hd₃p⟩ := exists_misses_ne hdeg he c (x := (ends e).2) (Or.inr rfl) d₂
      refine ⟨d₃, hd₃p, fun h => ?_, _, hv, hd₃⟩
      subst h
      exact hel _ hu _ hv (hloop e) _ hd₁ hd₃
    · exact ⟨d₂, h2, hd₂q, _, hu, hd₂⟩
  · exact ⟨d₁, hd₁p, h1, _, hu, hd₁⟩
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
set_option maxHeartbeats 1000000 in
theorem a3_meets (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {c' : ι → Fin k} (hc' : ProperOn ends s c') {N : ℕ} (hEUN : ExitUniq ends s e k N)
    (hadm : Adm ends s e c α₀ N) (hadm' : Adm ends s e c' α₀ N)
    (hTT : stage ends s c' e α₀ δ N = stage ends s c e α₀ δ N)
    (hAg : AgreeAt ends s c c' (stage ends s c e α₀ δ N)) {γ δ' α β : Fin k}
    (hγ : ∃ z ∈ stage ends s c e α₀ δ N, Misses ends s c z γ)
    (hnoδ : ∀ w ∈ stage ends s c e α₀ δ N, ¬ Misses ends s c w δ')
    (hαT : ∃ w ∈ stage ends s c e α₀ δ N, Misses ends s c w α) (hαγ : α ≠ γ)
    {P : ℕ → V} {MP : ℕ} (hPout : ∀ l ≤ MP, P l ∉ stage ends s c e α₀ δ N)
    (hdiff : ∀ i ∈ s, c' i ≠ c i → (ends i).1 ∈ pathSet P MP ∧ (ends i).2 ∈ pathSet P MP ∧
      (c i = α ∨ c i = β))
    {E E' : ℕ → V} {Eg Eg' : ℕ → ι} {ME ME' : ℕ}
    (hE : IsExit ends s c γ δ' (stage ends s c e α₀ δ N) E Eg ME)
    (hE' : IsExit ends s c' γ δ' (stage ends s c e α₀ δ N) E' Eg' ME') (hxy : E 0 ≠ E' 0) :
    (∃ l₁ m₁, l₁ ≤ ME ∧ m₁ ≤ MP ∧ E l₁ = P m₁ ∧ ∀ l < l₁, E l ∉ pathSet P MP) ∧
    (∃ (D : ℕ → V) (Dg : ℕ → ι) (l₂ m₂ : ℕ), IsChainPath ends s c γ δ' D Dg l₂ ∧ D 0 = E' 0 ∧
      (∀ l, 1 ≤ l → l ≤ l₂ → D l ∉ stage ends s c e α₀ δ N) ∧ m₂ ≤ MP ∧ D l₂ = P m₂ ∧
      ∀ l < l₂, D l ∉ pathSet P MP) ∧
    (β = γ ∨ β = δ') := by
  set T := stage ends s c e α₀ δ N with hTdef
  have hcl : Closed ends s c T := stage_closed N
  have hcl' : Closed ends s c' T := hAg.closed_iff.mp hcl
  obtain ⟨z, hzT, hzγ⟩ := hγ
  have hzγ' : Misses ends s c' z γ := (hAg.misses_iff hzT γ).mp hzγ
  have hγδ : γ ≠ δ' := fun h => hnoδ z hzT (h ▸ hzγ)
  have hTP : ∀ v ∈ T, v ∉ pathSet P MP := by
    rintro v hv ⟨l, hl, rfl⟩
    exact hPout l hl hv
  have hedge : ∀ i ∈ s, ((ends i).1 ∉ pathSet P MP ∨ (ends i).2 ∉ pathSet P MP) → c i = c' i := by
    intro i hi h
    by_contra hne
    obtain ⟨h1, h2, -⟩ := hdiff i hi (Ne.symm hne)
    rcases h with h | h
    · exact h h1
    · exact h h2
  have hvert : ∀ v, v ∉ pathSet P MP → AgreeAt ends s c c' {v} := by
    intro v hv i hi w hw hinc
    rw [mem_singleton] at hw
    subst hw
    apply hedge i hi
    rcases hinc with h | h
    · exact Or.inl (h ▸ hv)
    · exact Or.inr (h ▸ hv)
  have hpathc' : ∀ {a b : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}, IsChainPath ends s c a b x g m →
      (∀ l ≤ m, x l ∉ pathSet P MP) → IsChainPath ends s c' a b x g m := by
    intro a b x g m hX hoff
    refine hX.of_eq fun l h1 h2 => hedge _ (hX.mem l h1 h2) ?_
    rcases hX.joins l h1 h2 with ⟨e1, -⟩ | ⟨e1, -⟩
    · exact Or.inl (e1 ▸ hoff l h2)
    · exact Or.inl (e1 ▸ hoff (l - 1) (by omega))
  have hEU' : ∀ {x₁ x₂ : ℕ → V} {g₁ g₂ : ℕ → ι} {m₁ m₂ : ℕ},
      IsExit ends s c' γ δ' T x₁ g₁ m₁ → IsExit ends s c' γ δ' T x₂ g₂ m₂ → x₁ 0 = x₂ 0 := by
    intro x₁ x₂ g₁ g₂ m₁ m₂ h₁ h₂
    rw [← hTT] at h₁ h₂
    exact exit_start_eq hc' hEUN hadm' ⟨z, hTT ▸ hzT, hzγ'⟩ h₁ h₂
  have hmeetE : ∃ l, l ≤ ME ∧ E l ∈ pathSet P MP := by
    by_contra hno
    push Not at hno
    have hE₁ : IsExit ends s c' γ δ' T E Eg ME :=
      ⟨hE.one_le, hpathc' hE.path hno, hE.start, hE.out,
        by
          have h := hE.last
          rcases h with h | h
          · exact Or.inl (((hvert _ (hno ME le_rfl)).misses_iff (mem_singleton_self _) _).mp h)
          · exact Or.inr (((hvert _ (hno ME le_rfl)).misses_iff (mem_singleton_self _) _).mp h)⟩
    exact hxy (hEU' hE₁ hE')
  obtain ⟨l₁, ⟨hl₁, hl₁P⟩, hl₁min⟩ : ∃ l, (l ≤ ME ∧ E l ∈ pathSet P MP) ∧
      ∀ l' < l, ¬ (l' ≤ ME ∧ E l' ∈ pathSet P MP) :=
    ⟨Nat.find hmeetE, Nat.find_spec hmeetE, fun l' h => Nat.find_min hmeetE h⟩
  obtain ⟨m₁, hm₁, hm₁eq⟩ := mem_pathSet.mp hl₁P
  have hyT : E' 0 ∈ T := hE'.start
  have hJ1 := hE'.path.joins 1 le_rfl hE'.one_le
  simp only [Nat.sub_self] at hJ1
  have hi₀ : Eg' 1 ∈ s := hE'.path.mem 1 le_rfl hE'.one_le
  have hcol' : c' (Eg' 1) = δ' := hE'.first_colour hcl' ⟨z, hzT, hzγ'⟩
  have hcol : c (Eg' 1) = δ' := by
    rw [hedge _ hi₀ (by
      rcases hJ1 with ⟨-, e2⟩ | ⟨e1, -⟩
      · exact Or.inr (e2 ▸ hTP _ hyT)
      · exact Or.inl (e1 ▸ hTP _ hyT))]
    exact hcol'
  have hb : IsBoundary ends T (Eg' 1) := by
    have h1 := hE'.out 1 le_rfl hE'.one_le
    unfold IsBoundary
    rcases hJ1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · right; rw [e1, e2]; exact ⟨h1, hyT⟩
    · left; rw [e1, e2]; exact ⟨hyT, h1⟩
  have hγX : ∀ i ∈ s, IsBoundary ends T i → c i ≠ γ := fun i hi hbi h =>
    hcl i hi hbi z hzT (h ▸ hzγ)
  obtain ⟨D, Dg, MD, hD, hMD, hD0, hDg1, hret | hex⟩ :=
    exit_or_return hc hloop hγδ hγX hyT hi₀ hb hJ1.incident_right hcol
  swap
  · exact absurd (hD0.symm.trans (exit_start_eq hc hEUN hadm ⟨z, hzT, hzγ⟩ hex hE)) (Ne.symm hxy)
  obtain ⟨hDMT, hDint⟩ := hret
  have hunch : (∀ l, 1 ≤ l → l ≤ MD → c (Dg l) = c' (Dg l)) → False := by
    intro hall
    have hDc' := hD.of_eq hall
    have hag := hDc'.agree_of_first hc' hE'.path hD0 (fun _ _ => hDg1)
    rcases Nat.lt_or_ge ME' MD with hlt | hle
    · have := (hag ME' hlt.le le_rfl).1
      exact hDc'.not_missAB hc' hE'.one_le (by omega) (this ▸ hE'.last)
    · have := (hag MD le_rfl hle).1
      exact hE'.out MD hMD hle (this ▸ hDMT)
  have hmeetD : ∃ l, l ≤ MD ∧ D l ∈ pathSet P MP := by
    by_contra hno
    push Not at hno
    exact hunch fun l h1 h2 => hedge _ (hD.mem l h1 h2) (by
      rcases hD.joins l h1 h2 with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact Or.inl (e1 ▸ hno l h2)
      · exact Or.inl (e1 ▸ hno (l - 1) (by omega)))
  obtain ⟨l₂, ⟨hl₂, hl₂P⟩, hl₂min⟩ : ∃ l, (l ≤ MD ∧ D l ∈ pathSet P MP) ∧
      ∀ l' < l, ¬ (l' ≤ MD ∧ D l' ∈ pathSet P MP) :=
    ⟨Nat.find hmeetD, Nat.find_spec hmeetD, fun l' h => Nat.find_min hmeetD h⟩
  obtain ⟨m₂, hm₂, hm₂eq⟩ := mem_pathSet.mp hl₂P
  have hl₂0 : l₂ ≠ 0 := by
    rintro rfl
    exact hTP _ (hD0 ▸ hyT) hl₂P
  have hl₂M : l₂ < MD := by
    rcases Nat.lt_or_ge l₂ MD with h | h
    · exact h
    · obtain rfl : l₂ = MD := by omega
      exact absurd hl₂P (hTP _ hDMT)
  refine ⟨⟨l₁, m₁, hl₁, hm₁, hm₁eq.symm, fun l hl h => hl₁min l hl ⟨by omega, h⟩⟩,
    ⟨D, Dg, l₂, m₂, hD.mono hl₂M.le, hD0, fun l h1 h2 => hDint l (by omega) (by omega), hm₂,
      hm₂eq.symm, fun l hl h => hl₂min l hl ⟨by omega, h⟩⟩, ?_⟩
  by_contra hβ
  push Not at hβ
  obtain ⟨w, hwT, hwα⟩ := hαT
  have hαδ : α ≠ δ' := fun h => hnoδ w hwT (h ▸ hwα)
  apply hunch
  intro l h1 h2
  by_contra hne
  obtain ⟨-, -, hab⟩ := hdiff _ (hD.mem l h1 h2) (Ne.symm hne)
  rcases hD.col l h1 h2 with h | h <;> rcases hab with h' | h'
  · exact hαγ (h'.symm.trans h)
  · exact hβ.1 (h'.symm.trans h)
  · exact hαδ (h'.symm.trans h)
  · exact hβ.2 (h'.symm.trans h)
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
theorem Adm.of_agreeAt {c' : ι → Fin k} {N : ℕ} (hadm : Adm ends s e c α₀ N)
    (hA : AgreeAt ends s c c' (stage ends s c e α₀ δ N)) : Adm ends s e c' α₀ N := by
  rcases hadm with h | ⟨hα, h7⟩
  · exact Or.inl h
  have hends : endsSet ends e ⊆ stage ends s c e α₀ δ N := endsSet_subset_stage N
  refine Or.inr ⟨?_, ?_⟩
  · rcases hα with h | h
    · exact Or.inl ((hA.misses_iff (hends (by simp [endsSet])) α₀).mp h)
    · exact Or.inr ((hA.misses_iff (hends (by simp [endsSet])) α₀).mp h)
  · rw [clo_congr (stage_closed 0) (endsSet_subset_stage 0)
      (hA.mono (stage_mono (Nat.zero_le N)))]
    exact h7
theorem endsSet_subset_Wset (j : ℕ) : endsSet ends e ⊆ Wset ends s c e α₀ δ j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact Subset.rfl
  · exact (endsSet_subset_stage (j - 1)).trans (stage_pred_subset_Wset hj)
set_option maxHeartbeats 4000000 in
theorem a3_tail [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n N : ℕ}
    (hNB : NoBad ends s e k n) (hNn : N ≤ n) (hEUall : ∀ i ≤ N, ExitUniq ends s e k i)
    (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ N) {γ δ' α β : Fin k}
    (hγ : ∃ z ∈ stage ends s c e α₀ δ N, Misses ends s c z γ)
    (hnoδ : ∀ w ∈ stage ends s c e α₀ δ N, ¬ Misses ends s c w δ')
    (hαT : ∃ w ∈ stage ends s c e α₀ δ N, Misses ends s c w α) (hαγ : α ≠ γ)
    {P : ℕ → V} {Q : ℕ → ι} {MP : ℕ} (hP : IsChainPath ends s c α β P Q MP)
    (hP0 : MissAB ends s c α β (P 0)) (hPM : MissAB ends s c α β (P MP))
    (hPout : ∀ l ≤ MP, P l ∉ stage ends s c e α₀ δ N) (hβ : β = γ ∨ β = δ')
    {E : ℕ → V} {Eg : ℕ → ι} {ME : ℕ}
    (hE : IsExit ends s c γ δ' (stage ends s c e α₀ δ N) E Eg ME) {y : V} (hxy : E 0 ≠ y)
    {jx rx : ℕ} (hjx : jx ≤ N) (hxj1 : 1 ≤ jx → E 0 ∉ stage ends s c e α₀ δ (jx - 1))
    (hxr : E 0 ∈ layer ends s c (Wset ends s c e α₀ δ jx) rx)
    (hxmin : ∀ m < rx, E 0 ∉ layer ends s c (Wset ends s c e α₀ δ jx) m)
    (hy : y ∈ layer ends s c (Wset ends s c e α₀ δ jx) rx)
    {l₁ m₁ : ℕ} (hl₁ : l₁ ≤ ME) (hm₁ : m₁ ≤ MP) (hEP : E l₁ = P m₁)
    (hEfirst : ∀ l < l₁, E l ∉ pathSet P MP)
    {D : ℕ → V} {Dg : ℕ → ι} {l₂ m₂ : ℕ} (hD : IsChainPath ends s c γ δ' D Dg l₂) (hD0 : D 0 = y)
    (hDout : ∀ l, 1 ≤ l → l ≤ l₂ → D l ∉ stage ends s c e α₀ δ N) (hm₂ : m₂ ≤ MP)
    (hDP : D l₂ = P m₂) (hDfirst : ∀ l < l₂, D l ∉ pathSet P MP) : False := by
  set T := stage ends s c e α₀ δ N with hTdef
  set S₀ := layer ends s c (Wset ends s c e α₀ δ jx) rx with hS₀def
  have hcl : Closed ends s c T := stage_closed N
  have hel : Elementary ends s c T := elementary_stage hloop hdeg hno he hNB hc hadm hNn
  have hS₀T : S₀ ⊆ T := (layer_Wset_subset_stage jx rx).trans (stage_mono hjx)
  have helS : Elementary ends s c S₀ := fun a ha b hb => hel a (hS₀T ha) b (hS₀T hb)
  have hendsS : endsSet ends e ⊆ S₀ := (endsSet_subset_Wset jx).trans (subset_layer _ rx)
  have hxT : E 0 ∈ T := hE.start
  obtain ⟨z, hzT, hzγ⟩ := hγ
  have hγδ : γ ≠ δ' := fun h => hnoδ z hzT (h ▸ hzγ)
  obtain ⟨γ', hxγ'⟩ := exists_misses hdeg s c (E 0)
  have hγ'δ : γ' ≠ δ' := fun h => hnoδ _ hxT (h ▸ hxγ')
  have hPout' : ∀ l, 1 ≤ l → l ≤ MP → P l ∉ T := fun l _ h2 => hPout l h2
  set c₁ := kempeSwap ends c γ γ' {w | w ∉ T} with hc₁def
  have hK₁ : KempeClosed ends s c γ γ' {w | w ∉ T} := hcl.kempeClosed_compl hzT hxT hzγ hxγ'
  have hc₁ : ProperOn ends s c₁ := hc.kempeSwap hK₁
  have hA₁ : AgreeAt ends s c c₁ T := agreeAt_kempeSwap_of_disjoint hK₁ (fun v hv h => h hv)
  have hcl₁ : Closed ends s c₁ T := hA₁.closed_iff.mp hcl
  set σ₁ := Equiv.swap γ γ' with hσ₁
  have hσ₁γ : σ₁ γ = γ' := Equiv.swap_apply_left _ _
  have hσ₁δ : σ₁ δ' = δ' := Equiv.swap_apply_of_ne_of_ne hγδ.symm hγ'δ.symm
  have hE₁ := hE.swap_out' hcl hzT hxT hzγ hxγ'
  rw [hσ₁γ, hσ₁δ] at hE₁
  have hD₁ := hD.swap_out hcl hzT hxT hzγ hxγ' (hD.out_of_tail hDout)
  rw [← hσ₁, hσ₁γ, hσ₁δ] at hD₁
  have hP₁ := hP.swap_out hcl hzT hxT hzγ hxγ' (hP.out_of_tail hPout')
  have hP0₁ := hP0.swap_out hcl hzT hxT hzγ hxγ' (hPout 0 (Nat.zero_le _))
  have hPM₁ := hPM.swap_out hcl hzT hxT hzγ hxγ' (hPout MP le_rfl)
  set a₁ := σ₁ α with ha₁def
  set b₁ := σ₁ β with hb₁def
  have ha₁γ' : a₁ ≠ γ' := by
    rw [← hσ₁γ]; exact fun h => hαγ (σ₁.injective h)
  have hb₁ : b₁ = γ' ∨ b₁ = δ' := by
    rcases hβ with h | h
    · left; rw [hb₁def, h, hσ₁γ]
    · right; rw [hb₁def, h, hσ₁δ]
  have ha₁T : ∃ w ∈ T, Misses ends s c₁ w a₁ := by
    obtain ⟨w, hwT, hwα⟩ := hαT
    by_cases hαγ' : α = γ'
    · refine ⟨z, hzT, (hA₁.misses_iff hzT _).mp ?_⟩
      rw [ha₁def, hαγ', hσ₁, Equiv.swap_apply_right]; exact hzγ
    · refine ⟨w, hwT, (hA₁.misses_iff hwT _).mp ?_⟩
      rw [ha₁def, hσ₁, Equiv.swap_apply_of_ne_of_ne hαγ hαγ']; exact hwα
  obtain ⟨α', hα'γ', hα'S, ha₁α'⟩ : ∃ α', α' ≠ γ' ∧ (∃ w ∈ S₀, Misses ends s c w α') ∧
      ((∃ w ∈ S₀, Misses ends s c w a₁) → α' = a₁) := by
    by_cases h : ∃ w ∈ S₀, Misses ends s c w a₁
    · exact ⟨a₁, ha₁γ', h, fun _ => rfl⟩
    · obtain ⟨d, hd, -, hdS⟩ := exists_missing_avoid hloop hdeg he helS hendsS γ' γ'
      exact ⟨d, hd, hdS, fun h' => absurd h' h⟩
  obtain ⟨wα, hwαS, hwα⟩ := hα'S
  have hwα₁ : Misses ends s c₁ wα α' := (hA₁.misses_iff (hS₀T hwαS) _).mp hwα
  obtain ⟨wa, hwaT, hwa⟩ := ha₁T
  set c₂ := kempeSwap ends c₁ a₁ α' {w | w ∉ T} with hc₂def
  have hK₂ : KempeClosed ends s c₁ a₁ α' {w | w ∉ T} :=
    hcl₁.kempeClosed_compl hwaT (hS₀T hwαS) hwa hwα₁
  have hc₂ : ProperOn ends s c₂ := hc₁.kempeSwap hK₂
  have hA₂ : AgreeAt ends s c c₂ T :=
    hA₁.trans (agreeAt_kempeSwap_of_disjoint hK₂ (fun v hv h => h hv)) T Subset.rfl Subset.rfl
  have hnoδ₁ : ∀ w ∈ T, ¬ Misses ends s c₁ w δ' :=
    fun w hw h => hnoδ w hw ((hA₁.misses_iff hw δ').mpr h)
  set σ₂ := Equiv.swap a₁ α' with hσ₂
  have ha₁δ : a₁ ≠ δ' := fun h => hnoδ₁ wa hwaT (h ▸ hwa)
  have hα'δ : α' ≠ δ' := fun h => hnoδ wα (hS₀T hwαS) (h ▸ hwα)
  have hσ₂γ : σ₂ γ' = γ' := Equiv.swap_apply_of_ne_of_ne ha₁γ'.symm hα'γ'.symm
  have hσ₂δ : σ₂ δ' = δ' := Equiv.swap_apply_of_ne_of_ne ha₁δ.symm hα'δ.symm
  have hσ₂a : σ₂ a₁ = α' := Equiv.swap_apply_left _ _
  have hE₂ := hE₁.swap_out' hcl₁ hwaT (hS₀T hwαS) hwa hwα₁
  rw [← hσ₂, hσ₂γ, hσ₂δ] at hE₂
  have hD₂ := hD₁.swap_out hcl₁ hwaT (hS₀T hwαS) hwa hwα₁ (hD₁.out_of_tail hDout)
  rw [← hσ₂, hσ₂γ, hσ₂δ] at hD₂
  have hP₂ := hP₁.swap_out hcl₁ hwaT (hS₀T hwαS) hwa hwα₁ (hP₁.out_of_tail hPout')
  have hP0₂ := hP0₁.swap_out hcl₁ hwaT (hS₀T hwαS) hwa hwα₁ (hPout 0 (Nat.zero_le _))
  have hPM₂ := hPM₁.swap_out hcl₁ hwaT (hS₀T hwαS) hwa hwα₁ (hPout MP le_rfl)
  rw [hσ₂a] at hP₂ hP0₂ hPM₂
  have hb₂ : σ₂ b₁ = γ' ∨ σ₂ b₁ = δ' := by
    rcases hb₁ with h | h
    · left; rw [h, hσ₂γ]
    · right; rw [h, hσ₂δ]
  obtain ⟨π, hπγ', hπα', z', hz'S, hz'π⟩ := exists_missing_avoid hloop hdeg he helS hendsS γ' α'
  have hEU : ∀ i < N, ExitUniq ends s e k i := fun i hi => hEUall i hi.le
  have hst : ∀ i ≤ N, stage ends s c₂ e α₀ δ i = stage ends s c e α₀ δ i :=
    stage_eq_of_agree_adm hc hloop hadm hEU hA₂
  have hT₂ : stage ends s c₂ e α₀ δ N = T := hst N le_rfl
  have hL : ∀ m, layer ends s c₂ (Wset ends s c₂ e α₀ δ jx) m =
      layer ends s c (Wset ends s c e α₀ δ jx) m :=
    fun m => layer_eq_of_agreeT hc hloop hc₂ hadm hEU hA₂ hjx m
  have hadm₂ : Adm ends s e c₂ α₀ N := hadm.of_agreeAt hA₂
  have hmiss₂ : ∀ w ∈ T, ∀ d, Misses ends s c w d → Misses ends s c₂ w d :=
    fun w hw d h => (hA₂.misses_iff hw d).mp h
  refine ear_exit_false (c := c₂) (z := z') (π := π) (j := jx) (N := N) (δ := δ) (α₀ := α₀)
    (e := e) hloop hdeg hno he hNB (fun i hi => hEUall i (by omega)) hjx hNn hc₂ hadm₂
    (by rw [hT₂]; exact hE₂) (hmiss₂ _ hxT _ hxγ')
    (by rw [hT₂]; exact fun w hw h => hnoδ w hw ((hA₂.misses_iff hw δ').mpr h))
    (fun h1 => by rw [hst _ (by omega)]; exact hxj1 h1)
    (by rw [hL]; exact hxr) (fun m hm => by rw [hL]; exact hxmin m hm)
    (by rw [hL]; exact hz'S) (hmiss₂ _ (hS₀T hz'S) _ hz'π) hπγ' hπα'
    ⟨wα, by rw [hL]; exact hwαS, hmiss₂ _ (hS₀T hwαS) _ hwα⟩
    (by rw [hL]; exact hy) (Ne.symm hxy) hD₂ hD0 le_rfl
    (by rw [hT₂]; exact hDout) hP₂ hb₂ hP0₂ hPM₂ (by rw [hT₂]; exact hPout)
    hl₁ hm₁ hm₂ hEP hEfirst hDP hDfirst
set_option maxHeartbeats 4000000 in
theorem a3_core [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n N : ℕ}
    (hNB : NoBad ends s e k n) (hNn : N ≤ n) (hEUall : ∀ i ≤ N, ExitUniq ends s e k i)
    (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ N)
    {c' : ι → Fin k} (hc' : ProperOn ends s c') (hadm' : Adm ends s e c' α₀ N)
    (hTT : stage ends s c' e α₀ δ N = stage ends s c e α₀ δ N)
    (hAg : AgreeAt ends s c c' (stage ends s c e α₀ δ N)) {γ δ' α β : Fin k}
    (hγ : ∃ z ∈ stage ends s c e α₀ δ N, Misses ends s c z γ)
    (hnoδ : ∀ w ∈ stage ends s c e α₀ δ N, ¬ Misses ends s c w δ')
    (hαT : ∃ w ∈ stage ends s c e α₀ δ N, Misses ends s c w α) (hαγ : α ≠ γ)
    {P : ℕ → V} {Q : ℕ → ι} {MP : ℕ} (hP : IsChainPath ends s c α β P Q MP)
    (hP0 : MissAB ends s c α β (P 0)) (hPM : MissAB ends s c α β (P MP))
    (hPout : ∀ l ≤ MP, P l ∉ stage ends s c e α₀ δ N)
    (hdiff : ∀ i ∈ s, c' i ≠ c i → (ends i).1 ∈ pathSet P MP ∧ (ends i).2 ∈ pathSet P MP ∧
      (c i = α ∨ c i = β))
    {E E' : ℕ → V} {Eg Eg' : ℕ → ι} {ME ME' : ℕ}
    (hE : IsExit ends s c γ δ' (stage ends s c e α₀ δ N) E Eg ME)
    (hE' : IsExit ends s c' γ δ' (stage ends s c e α₀ δ N) E' Eg' ME') (hxy : E 0 ≠ E' 0)
    {jx rx : ℕ} (hjx : jx ≤ N) (hxj1 : 1 ≤ jx → E 0 ∉ stage ends s c e α₀ δ (jx - 1))
    (hxr : E 0 ∈ layer ends s c (Wset ends s c e α₀ δ jx) rx)
    (hxmin : ∀ m < rx, E 0 ∉ layer ends s c (Wset ends s c e α₀ δ jx) m)
    (hy : E' 0 ∈ layer ends s c (Wset ends s c e α₀ δ jx) rx) : False := by
  obtain ⟨⟨l₁, m₁, hl₁, hm₁, hEP, hEfirst⟩, ⟨D, Dg, l₂, m₂, hD, hD0, hDout, hm₂, hDP, hDfirst⟩,
    hβ⟩ := a3_meets hc hloop hc' (hEUall N le_rfl) hadm hadm' hTT hAg hγ hnoδ hαT hαγ hPout hdiff
      hE hE' hxy
  exact a3_tail hloop hdeg hno he hNB hNn hEUall hc hadm hγ hnoδ hαT hαγ hP hP0 hPM hPout hβ hE hxy
    hjx hxj1 hxr hxmin hy hl₁ hm₁ hEP hEfirst hD hD0 hDout hm₂ hDP hDfirst
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
set_option maxHeartbeats 2000000 in
theorem a3_stage [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n N : ℕ}
    (hNB : NoBad ends s e k n) (hNn : N ≤ n) (hc : ProperOn ends s c)
    (hadm : Adm ends s e c α₀ N) {γ δ' α β : Fin k}
    (hγ : ∃ z ∈ stage ends s c e α₀ δ N, Misses ends s c z γ)
    (hnoδ : ∀ w ∈ stage ends s c e α₀ δ N, ¬ Misses ends s c w δ')
    (hαT : ∃ w ∈ stage ends s c e α₀ δ N, Misses ends s c w α) (hαγ : α ≠ γ)
    {P : ℕ → V} {Q : ℕ → ι} {MP : ℕ} (hP : IsChainPath ends s c α β P Q MP) (hM1 : 1 ≤ MP)
    (hP0 : MissAB ends s c α β (P 0)) (hPM : MissAB ends s c α β (P MP))
    (hPout : ∀ l ≤ MP, P l ∉ stage ends s c e α₀ δ N)
    {E E' : ℕ → V} {Eg Eg' : ℕ → ι} {ME ME' : ℕ}
    (hE : IsExit ends s c γ δ' (stage ends s c e α₀ δ N) E Eg ME)
    (hE' : IsExit ends s (kempeSwap ends c α β (pathSet P MP)) γ δ' (stage ends s c e α₀ δ N)
      E' Eg' ME') : E 0 = E' 0 := by
  set T := stage ends s c e α₀ δ N with hTdef
  have hEUall : ∀ i ≤ N, ExitUniq ends s e k i := fun i hi =>
    exitUniq_of_noBad hloop hdeg hno he i (hNB.mono (hi.trans hNn))
  have hEU : ∀ i < N, ExitUniq ends s e k i := fun i hi => hEUall i hi.le
  have hK : KempeClosed ends s c α β (pathSet P MP) := hP.kempeClosed hc hM1 hP0 hPM
  set c' := kempeSwap ends c α β (pathSet P MP) with hc'def
  have hc' : ProperOn ends s c' := hc.kempeSwap hK
  have hTP : ∀ v ∈ T, v ∉ pathSet P MP := by
    rintro v hv ⟨l, hl, rfl⟩
    exact hPout l hl hv
  have hAg : AgreeAt ends s c c' T := agreeAt_kempeSwap_of_disjoint hK hTP
  have hadm' : Adm ends s e c' α₀ N := hadm.of_agreeAt hAg
  have hst : ∀ i ≤ N, stage ends s c' e α₀ δ i = stage ends s c e α₀ δ i :=
    stage_eq_of_agree_adm hc hloop hadm hEU hAg
  have hTT : stage ends s c' e α₀ δ N = T := hst N le_rfl
  have hL : ∀ j ≤ N, ∀ m, layer ends s c' (Wset ends s c' e α₀ δ j) m =
      layer ends s c (Wset ends s c e α₀ δ j) m :=
    fun j hj m => layer_eq_of_agreeT hc hloop hc' hadm hEU hAg hj m
  have hdiff : ∀ i ∈ s, c' i ≠ c i → (ends i).1 ∈ pathSet P MP ∧ (ends i).2 ∈ pathSet P MP ∧
      (c i = α ∨ c i = β) := by
    intro i hi hne
    by_cases hcol : c i = α ∨ c i = β
    · by_cases h1 : (ends i).1 ∈ pathSet P MP
      · exact ⟨h1, (hK i hi hcol).mp h1, hcol⟩
      · exact absurd (kempeSwap_of_first_notMem h1) hne
    · exact absurd (kempeSwap_of_not hcol) hne
  have hdiff' : ∀ i ∈ s, c i ≠ c' i → (ends i).1 ∈ pathSet P MP ∧ (ends i).2 ∈ pathSet P MP ∧
      (c' i = α ∨ c' i = β) := by
    intro i hi hne
    obtain ⟨h1, h2, hcol⟩ := hdiff i hi (Ne.symm hne)
    refine ⟨h1, h2, ?_⟩
    rw [hc'def, kempeSwap_mem_or hcol, if_pos h1]
    rcases hcol with h | h
    · right; rw [h, Equiv.swap_apply_left]
    · left; rw [h, Equiv.swap_apply_right]
  by_contra hxy
  obtain ⟨jx, hjx, rx, hxr, hxj1, hxmin⟩ := exists_pos (hE.start : E 0 ∈ T)
  obtain ⟨jy, hjy, ry, hyr, hyj1, hymin⟩ := exists_pos (hE'.start : E' 0 ∈ T)
  rcases prefix_total hxr hyr with hy | hx
  · exact a3_core hloop hdeg hno he hNB hNn hEUall hc hadm hc' hadm' hTT hAg hγ hnoδ hαT hαγ
      hP hP0 hPM hPout hdiff hE hE' hxy hjx hxj1 hxr hxmin hy
  ·
    have hmiss : ∀ w ∈ T, ∀ d, Misses ends s c w d ↔ Misses ends s c' w d :=
      fun w hw d => hAg.misses_iff hw d
    have hAg' : AgreeAt ends s c' c (stage ends s c' e α₀ δ N) := by rw [hTT]; exact hAg.symm
    obtain ⟨z, hzT, hzγ⟩ := hγ
    obtain ⟨w, hwT, hwα⟩ := hαT
    exact a3_core (c := c') (c' := c) (E := E') (E' := E) hloop hdeg hno he hNB hNn hEUall hc'
      hadm' hc hadm (by rw [hTT]) hAg'
      ⟨z, by rw [hTT]; exact hzT, (hmiss z hzT γ).mp hzγ⟩
      (by rw [hTT]; exact fun v hv h => hnoδ v hv ((hmiss v hv δ').mpr h))
      ⟨w, by rw [hTT]; exact hwT, (hmiss w hwT α).mp hwα⟩ hαγ
      (hP.kempeSwap_same _) (hP0.kempeSwap hK) (hPM.kempeSwap hK)
      (by rw [hTT]; exact hPout) hdiff' (by rw [hTT]; exact hE') (by rw [hTT]; exact hE)
      (Ne.symm hxy) hjy (fun h1 => by rw [hst _ (by omega)]; exact hyj1 h1)
      (by rw [hL jy hjy]; exact hyr) (fun m hm => by rw [hL jy hjy]; exact hymin m hm)
      (by rw [hL jy hjy]; exact hx)
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
def EarStep (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (α d : Fin k) (T L : Finset V)
    (v : V) : Prop :=
  ∃ (x : ℕ → V) (g : ℕ → ι) (m : ℕ), IsChainPath ends s c α d x g m ∧ x 0 ∈ T ∧ x m ∈ T ∧
    (∀ l, 0 < l → l < m → x l ∉ T) ∧ ∃ l < m, (∀ i ≤ l, x i ∈ L) ∧ x (l + 1) = v ∧ v ∉ L
def IsLevels (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (e : ι) (α₀ : Fin k)
    (δ : ℕ → Fin k) (n : ℕ) (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ) : Prop :=
  L 0 = stage ends s c e α₀ δ n ∧ ∀ i < m, EarStep ends s c α₀ (δ n)
    (stage ends s c e α₀ δ n) (L i) (w i) ∧ L (i + 1) = clo ends s c (insert (w i) (L i))
variable {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}
theorem IsLevels.mono_succ (hL : IsLevels ends s c e α₀ δ n L w m) {i : ℕ} (hi : i < m) :
    L i ⊆ L (i + 1) := by
  obtain ⟨-, hv⟩ := hL.2 i hi
  rw [hv]
  exact (subset_insert _ _).trans (subset_clo _)
theorem IsLevels.stage_subset (hL : IsLevels ends s c e α₀ δ n L w m) :
    ∀ i ≤ m, stage ends s c e α₀ δ n ⊆ L i := by
  intro i hi
  induction i with
  | zero => rw [hL.1]
  | succ i ih => exact (ih (by omega)).trans (hL.mono_succ (by omega))
theorem IsLevels.closed (hL : IsLevels ends s c e α₀ δ n L w m) {i : ℕ} (hi : i ≤ m) :
    Closed ends s c (L i) := by
  rcases i with _ | i
  · rw [hL.1]; exact stage_closed n
  · obtain ⟨-, hv⟩ := hL.2 i (by omega)
    rw [hv]; exact clo_closed _
theorem EarStep.mem_plus {T L : Finset V} {d : Fin k} {v : V} (hTL : T ⊆ L)
    (h : EarStep ends s c α₀ d T L v) : v ∈ plus ends s c α₀ d T := by
  obtain ⟨x, g, M, hP, h0, hM, hint, l, hlM, -, rfl, hvL⟩ := h
  have hlt : l + 1 < M := by
    rcases Nat.lt_or_ge (l + 1) M with h | h
    · exact h
    · obtain rfl : M = l + 1 := by omega
      exact absurd (hTL hM) hvL
  exact GoldbergSeymour.mem_plus.mpr (Or.inr ⟨x, g, M, hP, h0, hM, hint, l + 1, by omega, hlt, rfl⟩)
theorem IsLevels.subset_stage_succ (hL : IsLevels ends s c e α₀ δ n L w m) :
    ∀ i ≤ m, L i ⊆ stage ends s c e α₀ δ (n + 1) := by
  intro i hi
  induction i with
  | zero => rw [hL.1]; exact stage_subset_succ n
  | succ i ih =>
    obtain ⟨hv, hLv⟩ := hL.2 i (by omega)
    rw [hLv]
    refine clo_subset_of_closed (stage_closed (n + 1)) (insert_subset ?_ (ih (by omega)))
    exact plus_subset_stage_succ n (hv.mem_plus (hL.stage_subset i (by omega)))
theorem IsLevels.stage_succ_subset (hL : IsLevels ends s c e α₀ δ n L w m)
    (hfin : ∀ v, ¬ EarStep ends s c α₀ (δ n) (stage ends s c e α₀ δ n) (L m) v) :
    stage ends s c e α₀ δ (n + 1) ⊆ L m := by
  have hTL := hL.stage_subset m le_rfl
  refine clo_subset_of_closed (hL.closed le_rfl) ?_
  intro v hv
  rcases mem_plus.mp hv with hv | ⟨x, g, M, hP, h0, hM, hint, l', hl'0, hl'M, rfl⟩
  · exact hTL hv
  · have key : ∀ l ≤ M, ∀ i ≤ l, x i ∈ L m := by
      intro l hl
      induction l with
      | zero => intro i hi; obtain rfl : i = 0 := by omega
                exact hTL h0
      | succ l ih =>
        intro i hi
        rcases Nat.lt_or_ge i (l + 1) with h | h
        · exact ih (by omega) i (by omega)
        · obtain rfl : i = l + 1 := by omega
          by_contra hout
          exact hfin _ ⟨x, g, M, hP, h0, hM, hint, l, by omega, ih (by omega), rfl, hout⟩
    exact key l' hl'M.le l' le_rfl
theorem exists_finished_levels (n : ℕ) :
    ∃ L w m, IsLevels ends s c e α₀ δ n L w m ∧
      ∀ v, ¬ EarStep ends s c α₀ (δ n) (stage ends s c e α₀ δ n) (L m) v := by
  suffices H : ∀ r, ∀ L w m, IsLevels ends s c e α₀ δ n L w m →
      Fintype.card V - (L m).card ≤ r →
      ∃ L' w' m', IsLevels ends s c e α₀ δ n L' w' m' ∧
        ∀ v, ¬ EarStep ends s c α₀ (δ n) (stage ends s c e α₀ δ n) (L' m') v by
    exact H _ (fun _ => stage ends s c e α₀ δ n) (fun _ => (ends e).1) 0
      ⟨rfl, fun i hi => absurd hi (by omega)⟩ le_rfl
  intro r
  induction r with
  | zero =>
    intro L w m hL hr
    refine ⟨L, w, m, hL, fun v hv => ?_⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hvL⟩ := hv
    have hle : (L m).card ≤ Fintype.card V := card_le_univ _
    have heq : L m = univ := eq_univ_of_card _ (by omega)
    exact hvL (heq ▸ mem_univ v)
  | succ r ih =>
    intro L w m hL hr
    by_cases hfin : ∀ v, ¬ EarStep ends s c α₀ (δ n) (stage ends s c e α₀ δ n) (L m) v
    · exact ⟨L, w, m, hL, hfin⟩
    push Not at hfin
    obtain ⟨v, hv⟩ := hfin
    have hvL : v ∉ L m := by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h⟩ := hv; exact h
    set L' : ℕ → Finset V := fun i => if i ≤ m then L i else clo ends s c (insert v (L m))
      with hL'def
    set w' : ℕ → V := fun i => if i < m then w i else v with hw'def
    have hL' : IsLevels ends s c e α₀ δ n L' w' (m + 1) := by
      refine ⟨by simp [hL'def, hL.1], fun i hi => ?_⟩
      rcases Nat.lt_or_ge i m with him | him
      · obtain ⟨hw, hLw⟩ := hL.2 i him
        refine ⟨by simpa [hL'def, hw'def, him, him.le] using hw, ?_⟩
        simp only [hL'def, hw'def, if_pos him.le, if_pos him, if_pos (show i + 1 ≤ m by omega)]
        exact hLw
      · obtain rfl : i = m := by omega
        refine ⟨by simpa [hL'def, hw'def] using hv, ?_⟩
        simp [hL'def, hw'def]
    apply ih L' w' (m + 1) hL'
    have hsub : insert v (L m) ⊆ L' (m + 1) := by
      simp only [hL'def, if_neg (show ¬ m + 1 ≤ m by omega)]; exact subset_clo _
    have hcard : (L m).card + 1 ≤ (L' (m + 1)).card := by
      rw [← card_insert_of_notMem hvL]; exact card_le_card hsub
    have hle : (L' (m + 1)).card ≤ Fintype.card V := card_le_univ _
    omega
def LevelsElem (ends : ι → V × V) (s : Finset ι) (e : ι) (k : ℕ) (n : ℕ) : Prop :=
  ∀ (c : ι → Fin k) (α₀ : Fin k) (δ : ℕ → Fin k), ProperOn ends s c →
    MissEnd ends s c e α₀ → 7 ≤ (clo ends s c (endsSet ends e)).card →
    ∀ L w m, IsLevels ends s c e α₀ δ n L w m → Elementary ends s c (L m)
theorem noBad_succ_of_levels (hNB : NoBad ends s e k n) (hLv : LevelsElem ends s e k n) :
    NoBad ends s e k (n + 1) := by
  intro c α₀ δ hc j hj1 hjn hα h7
  rcases Nat.lt_or_ge j (n + 1) with hj | hj
  · exact hNB c α₀ δ hc j hj1 (by omega) hα h7
  · obtain rfl : j = n + 1 := by omega
    obtain ⟨L, w, m, hL, hfin⟩ := exists_finished_levels (ends := ends) (s := s) (c := c) (e := e)
      (α₀ := α₀) (δ := δ) n
    have heq : stage ends s c e α₀ δ (n + 1) = L m :=
      Subset.antisymm (hL.stage_succ_subset hfin) (hL.subset_stage_succ m le_rfl)
    rw [heq]
    exact hLv c α₀ δ hc hα h7 L w m hL
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
theorem Joins.isBoundary {X : Finset V} {i : ι} {a b : V} (hJ : Joins ends i a b) (ha : a ∈ X)
    (hb : b ∉ X) : IsBoundary ends X i := by
  unfold IsBoundary
  rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · left; rw [e1, e2]; exact ⟨ha, hb⟩
  · right; rw [e1, e2]; exact ⟨hb, ha⟩
theorem not_ear_exit (hc : ProperOn ends s c) {α d : Fin k} {T : Finset V}
    (hcl : Closed ends s c T) (hαT : ∃ z ∈ T, Misses ends s c z α)
    {x : ℕ → V} {g : ℕ → ι} {m : ℕ} (hP : IsChainPath ends s c α d x g m) (hm : 2 ≤ m)
    (h0 : x 0 ∈ T) (hmT : x m ∈ T) (hint : ∀ l, 0 < l → l < m → x l ∉ T)
    {y : ℕ → V} {h : ℕ → ι} {M : ℕ} (hE : IsExit ends s c α d T y h M) (hy0 : y 0 = x 0) :
    False := by
  obtain ⟨z, hz, hzα⟩ := hαT
  have hJ1 := hP.joins 1 le_rfl (by omega)
  have hE1 := hE.path.joins 1 le_rfl hE.one_le
  simp only [Nat.sub_self] at hJ1 hE1
  have hb1 : IsBoundary ends T (g 1) := hJ1.symm.isBoundary h0 (hint 1 (by omega) (by omega))
  have hbE : IsBoundary ends T (h 1) :=
    hE1.symm.isBoundary (hy0 ▸ h0) (hE.out 1 le_rfl hE.one_le)
  have hg1 : c (g 1) = d := by
    rcases hP.col 1 le_rfl (by omega) with h' | h'
    · exact absurd (h' ▸ hzα) (hcl _ (hP.mem 1 le_rfl (by omega)) hb1 z hz)
    · exact h'
  have hh1 : c (h 1) = d := by
    rcases hE.path.col 1 le_rfl hE.one_le with h' | h'
    · exact absurd (h' ▸ hzα) (hcl _ (hE.path.mem 1 le_rfl hE.one_le) hbE z hz)
    · exact h'
  have hgh : g 1 = h 1 := by
    by_contra hne
    exact hc _ (hP.mem 1 le_rfl (by omega)) _ (hE.path.mem 1 le_rfl hE.one_le) hne
      ⟨x 0, hJ1.symm.incident_left, by rw [← hy0]; exact hE1.symm.incident_left⟩
      (by rw [hg1, hh1])
  have agree := hP.agree_of_first hc hE.path hy0.symm (fun _ _ => hgh)
  rcases Nat.lt_or_ge M m with hMm | hMm
  · have hxy := (agree M (by omega) le_rfl).1
    exact hP.not_missAB hc hE.one_le (by omega) (hxy ▸ hE.last)
  · have hxy := (agree m le_rfl hMm).1
    exact hE.out m (by omega) hMm (hxy ▸ hmT)
variable {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}
theorem IsLevels.mono (hL : IsLevels ends s c e α₀ δ n L w m) {i j : ℕ} (hij : i ≤ j)
    (hjm : j ≤ m) : L i ⊆ L j := by
  induction j with
  | zero => obtain rfl : i = 0 := by omega
            exact Subset.rfl
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · exact (ih (by omega) (by omega)).trans (hL.mono_succ (by omega))
    · obtain rfl : i = j + 1 := by omega
      exact Subset.rfl
theorem EarStep.of_agree (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {c' : ι → Fin k} (hc' : ProperOn ends s c') {d : Fin k} {T Li : Finset V} {v : V}
    (hv : EarStep ends s c α₀ d T Li v) (hTL : T ⊆ Li) (hcl : Closed ends s c T)
    (hcl' : Closed ends s c' T) (hAg : AgreeAt ends s c c' Li)
    (hαT : ∃ z ∈ T, Misses ends s c z α₀) (hαd : α₀ ≠ d)
    (hEx : ∀ (y : ℕ → V) (h : ℕ → ι) (M : ℕ), IsExit ends s c' α₀ d T y h M →
      ∃ (y₁ : ℕ → V) (h₁ : ℕ → ι) (M₁ : ℕ), IsExit ends s c α₀ d T y₁ h₁ M₁ ∧ y₁ 0 = y 0) :
    EarStep ends s c' α₀ d T Li v := by
  obtain ⟨x, g, M, hP, h0, hM, hint, l, hlM, hseg, hxv, hvL⟩ := hv
  have hl1M : l + 1 < M := by
    rcases Nat.lt_or_ge (l + 1) M with h | h
    · exact h
    · obtain rfl : M = l + 1 := by omega
      exact absurd (hxv ▸ hTL hM) hvL
  have hcj : ∀ j, 1 ≤ j → j ≤ l + 1 → c (g j) = c' (g j) := fun j h1 h2 =>
    hAg _ (hP.mem j h1 (by omega)) _ (hseg (j - 1) (by omega))
      (hP.joins j h1 (by omega)).incident_right
  have hseg' : IsChainPath ends s c' α₀ d x g (l + 1) :=
    ⟨fun a ha b hb => hP.inj a (by omega) b (by omega), fun j h1 _ => hP.mem j h1 (by omega),
      fun j h1 h2 => by rw [← hcj j h1 h2]; exact hP.col j h1 (by omega),
      fun j h1 _ => hP.joins j h1 (by omega)⟩
  obtain ⟨z, hz, hzα⟩ := hαT
  have hzα' : Misses ends s c' z α₀ := (hAg.misses_iff (hTL hz) α₀).mp hzα
  have hαX' : ∀ i ∈ s, IsBoundary ends T i → c' i ≠ α₀ := fun i hi hb h =>
    hcl' i hi hb z hz (h ▸ hzα')
  have hJ1 := hP.joins 1 le_rfl (by omega)
  simp only [Nat.sub_self] at hJ1
  have hb1 : IsBoundary ends T (g 1) := hJ1.symm.isBoundary h0 (hint 1 (by omega) (by omega))
  have hcol' : c' (g 1) = d := by
    rcases hseg'.col 1 le_rfl (by omega) with h' | h'
    · exact absurd h' (hαX' _ (hP.mem 1 le_rfl (by omega)) hb1)
    · exact h'
  obtain ⟨y, h, M', hQ, hM'1, hy0, hh1, hcase⟩ :=
    exit_or_return (c := c') hc' hloop hαd hαX' h0 (hP.mem 1 le_rfl (by omega)) hb1
      hJ1.symm.incident_left hcol'
  have agree := hseg'.agree_of_first hc' hQ hy0.symm (fun _ _ => hh1.symm)
  rcases hcase with ⟨hyT, hyint⟩ | hE'
  · have hlM' : l + 1 ≤ M' := by
      by_contra hlt
      have hxy := (agree M' (by omega) le_rfl).1
      exact hint M' (by omega) (by omega) (hxy ▸ hyT)
    refine ⟨y, h, M', hQ, hy0 ▸ h0, hyT, hyint, l, by omega, fun j hj => ?_, ?_, hvL⟩
    · rw [← (agree j (by omega) (by omega)).1]; exact hseg j hj
    · rw [← (agree (l + 1) le_rfl hlM').1]; exact hxv
  · obtain ⟨y₁, h₁, M₁, hE₁, hy₁⟩ := hEx y h M' hE'
    exact (not_ear_exit hc hcl ⟨z, hz, hzα⟩ hP (by omega) h0 hM hint hE₁
      (hy₁.trans hy0)).elim
theorem IsLevels.of_agree (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {c' : ι → Fin k} (hc' : ProperOn ends s c') (hL : IsLevels ends s c e α₀ δ n L w m)
    (hst : stage ends s c' e α₀ δ n = stage ends s c e α₀ δ n)
    (hAg : AgreeAt ends s c c' (L m))
    (hαT : ∃ z ∈ stage ends s c e α₀ δ n, Misses ends s c z α₀) (hαδ : α₀ ≠ δ n)
    (hEx : ∀ (y : ℕ → V) (h : ℕ → ι) (M : ℕ),
      IsExit ends s c' α₀ (δ n) (stage ends s c e α₀ δ n) y h M →
      ∃ (y₁ : ℕ → V) (h₁ : ℕ → ι) (M₁ : ℕ),
        IsExit ends s c α₀ (δ n) (stage ends s c e α₀ δ n) y₁ h₁ M₁ ∧ y₁ 0 = y 0) :
    IsLevels ends s c' e α₀ δ n L w m := by
  refine ⟨by rw [hst, hL.1], fun i hi => ?_⟩
  obtain ⟨hv, hLv⟩ := hL.2 i hi
  have hAgi : AgreeAt ends s c c' (L i) := hAg.mono (hL.mono hi.le le_rfl)
  refine ⟨?_, ?_⟩
  · rw [hst]
    exact hv.of_agree hc hloop hc' (hL.stage_subset i hi.le) (stage_closed n)
      (by rw [← hst]; exact stage_closed n) hAgi hαT hαδ hEx
  · rw [hLv]
    exact (clo_congr (clo_closed _) (subset_clo _) (hAg.mono (hLv ▸ hL.mono hi le_rfl))).symm
theorem IsLevels.exists_pos (hL : IsLevels ends s c e α₀ δ n L w m) {v : V} (hv : v ∈ L m) :
    v ∈ stage ends s c e α₀ δ n ∨ ∃ i < m, v ∉ L i ∧ ∃ r,
      v ∈ layer ends s c (insert (w i) (L i)) r ∧
      ∀ r' < r, v ∉ layer ends s c (insert (w i) (L i)) r' := by
  by_cases h0 : v ∈ stage ends s c e α₀ δ n
  · exact Or.inl h0
  right
  have hex : ∃ j, v ∈ L j ∧ j ≤ m := ⟨m, hv, le_rfl⟩
  obtain ⟨hvj, hjm⟩ := Nat.find_spec hex
  have hj0 : Nat.find hex ≠ 0 := by
    intro h
    rw [h, hL.1] at hvj
    exact h0 hvj
  obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hvi : v ∉ L i := fun h => Nat.find_min hex (show i < Nat.find hex by omega) ⟨h, by omega⟩
  obtain ⟨-, hLi⟩ := hL.2 i (by omega)
  have hvc : v ∈ clo ends s c (insert (w i) (L i)) := by rw [← hLi, ← hi]; exact hvj
  have hex' : ∃ r, v ∈ layer ends s c (insert (w i) (L i)) r := ⟨_, hvc⟩
  exact ⟨i, by omega, hvi, Nat.find hex', Nat.find_spec hex', fun r' hr' => Nat.find_min hex' hr'⟩
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {e : ι} {c c' : ι → Fin k} {α₀ : Fin k} {δ : ℕ → Fin k}
def WAgree (ends : ι → V × V) (s : Finset ι) (c c' : ι → Fin k) (W : Finset V)
    (C : Set (Fin k)) : Prop :=
  (∀ v ∈ W, ∀ β, Misses ends s c v β ↔ Misses ends s c' v β) ∧
    ∀ i ∈ s, ∀ v ∈ W, Incident ends i v → (c i ∈ C ∨ c' i ∈ C) → c i = c' i
variable {W : Finset V} {C : Set (Fin k)}
theorem AgreeAt.wAgree (h : AgreeAt ends s c c' W) (C : Set (Fin k)) :
    WAgree ends s c c' W C :=
  ⟨fun _ hv β => h.misses_iff hv β, fun i hi v hv hI _ => h i hi v hv hI⟩
theorem WAgree.mono (h : WAgree ends s c c' W C) {W' : Finset V} (hW : W' ⊆ W) {C' : Set (Fin k)}
    (hC : C' ⊆ C) : WAgree ends s c c' W' C' :=
  ⟨fun v hv β => h.1 v (hW hv) β,
    fun i hi v hv hI hC' => h.2 i hi v (hW hv) hI (hC'.imp (fun h => hC h) fun h => hC h)⟩
theorem WAgree.misses_iff (h : WAgree ends s c c' W C) {v : V} (hv : v ∈ W) (β : Fin k) :
    Misses ends s c v β ↔ Misses ends s c' v β := h.1 v hv β
theorem WAgree.grow_eq (h : WAgree ends s c c' W C)
    (hC : ∀ v ∈ W, ∀ β, Misses ends s c v β → β ∈ C) {X : Finset V} (hX : X ⊆ W) :
    grow ends s c X = grow ends s c' X := by
  ext v
  simp only [mem_grow]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨i, hi, u, hu, hJ, w, hw, hm⟩
    have hci : c i = c' i :=
      h.2 i hi u (hX hu) hJ.symm.incident_left (Or.inl (hC w (hX hw) _ hm))
    exact ⟨i, hi, u, hu, hJ, w, hw, by rw [← hci]; exact (h.misses_iff (hX hw) _).mp hm⟩
  · rintro ⟨i, hi, u, hu, hJ, w, hw, hm⟩
    have hm' := (h.misses_iff (hX hw) _).mpr hm
    have hci : c i = c' i :=
      h.2 i hi u (hX hu) hJ.symm.incident_left (Or.inr (hC w (hX hw) _ hm'))
    exact ⟨i, hi, u, hu, hJ, w, hw, by rw [hci]; exact hm'⟩
theorem clo_congr_w {U : Finset V} (hW : Closed ends s c W) (hUW : U ⊆ W)
    (h : WAgree ends s c c' W C) (hC : ∀ v ∈ W, ∀ β, Misses ends s c v β → β ∈ C) :
    clo ends s c' U = clo ends s c U := by
  have key : ∀ m, layer ends s c' U m = layer ends s c U m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [layer_succ, layer_succ, ih]
      exact (h.grow_eq hC (layer_subset_of_closed hW hUW m)).symm
  exact key _
theorem IsChainPath.of_wAgree (hAg : WAgree ends s c c' W C) {α β : Fin k} (hα : α ∈ C)
    (hβ : β ∈ C) {x : ℕ → V} {g : ℕ → ι} {m : ℕ} (hP : IsChainPath ends s c α β x g m)
    (hZ : ∀ l ≤ m, x l ∈ W) : IsChainPath ends s c' α β x g m where
  inj := hP.inj
  mem := hP.mem
  col l h1 h2 := by
    have hcC : c (g l) ∈ C := by
      rcases hP.col l h1 h2 with h | h <;> rw [h] <;> assumption
    have hci : c (g l) = c' (g l) :=
      hAg.2 _ (hP.mem l h1 h2) _ (hZ l h2) (hP.joins l h1 h2).incident_left (Or.inl hcC)
    rw [← hci]; exact hP.col l h1 h2
  joins := hP.joins
theorem exit_of_new_path_w (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {α₀ δ : Fin k} {X Y : Finset V} (hXcl : Closed ends s c X)
    (hα : ∃ z ∈ X, Misses ends s c z α₀) (hY : WAgree ends s c c' Y C) (hα₀C : α₀ ∈ C)
    (hδC : δ ∈ C) (hXY : X ⊆ Y)
    (hplus : plus ends s c α₀ δ X ⊆ Y) {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hQ : IsChainPath ends s c' α₀ δ x g m) (hm : 2 ≤ m) (h0 : x 0 ∈ X)
    (hint : ∀ l, 0 < l → l < m → x l ∉ X) (hdiff : ∃ l, 1 ≤ l ∧ l ≤ m ∧ c (g l) ≠ c' (g l)) :
    ∃ (y : ℕ → V) (h : ℕ → ι) (r : ℕ), IsExit ends s c α₀ δ X y h r ∧ y 0 = x 0 ∧ h 1 = g 1 := by
  obtain ⟨z, hz, hzα⟩ := hα
  have hQC : ∀ l, 1 ≤ l → l ≤ m → c' (g l) ∈ C := by
    intro l h1 h2
    rcases hQ.col l h1 h2 with h | h <;> rw [h] <;> assumption
  have hg1 := hQ.mem 1 le_rfl (by omega)
  have hJ1 := hQ.joins 1 le_rfl (by omega)
  simp only [Nat.sub_self] at hJ1
  have hc1 : c (g 1) = c' (g 1) :=
    hY.2 _ hg1 _ (hXY h0) hJ1.incident_right (Or.inr (hQC 1 le_rfl (by omega)))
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
    exact hl1d (hY.2 _ (hQ.mem l₁ hl1 hl1m) _ hxY hJl.incident_right (Or.inr (hQC l₁ hl1 hl1m)))
  · exact ⟨y, h, r, hex, hy0, hh1⟩
theorem innerPath_iff_w (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {α₀ δ : Fin k} {X Y : Finset V} (hXcl : Closed ends s c X)
    (hα : ∃ z ∈ X, Misses ends s c z α₀) (hY : WAgree ends s c c' Y C) (hα₀C : α₀ ∈ C)
    (hδC : δ ∈ C) (hXY : X ⊆ Y) (hplus : plus ends s c α₀ δ X ⊆ Y)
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
      exit_of_new_path_w hc hloop hXcl hα hY hα₀C hδC hXY hplus hQ (by omega) h0 hint
        ⟨l', hl'1, hl'm, hl'd⟩
    have hQr := hQ.reverse
    obtain ⟨y₂, h₂, r₂, hE₂, hy₂, -⟩ :=
      exit_of_new_path_w hc hloop hXcl hα hY hα₀C hδC hXY hplus hQr (by omega) (by simpa using hm)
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
    refine ⟨x, g, m, hR.of_wAgree hY hα₀C hδC fun l hl =>
      hplus (mem_plus_of_path hR h0 hm hint l hl), h0, hm, hint, l, hl0, hlm, rfl⟩
theorem stage_eq_of_wAgree (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {J : ℕ} (hadm : Adm ends s e c α₀ J) (hEU : ∀ i < J, ExitUniq ends s e k i)
    (hY : WAgree ends s c c' (stage ends s c e α₀ δ J) C)
    (hC : ∀ v ∈ stage ends s c e α₀ δ J, ∀ β, Misses ends s c v β → β ∈ C)
    (hα₀C : α₀ ∈ C) (hδC : ∀ i < J, δ i ∈ C) :
    ∀ i ≤ J, stage ends s c' e α₀ δ i = stage ends s c e α₀ δ i := by
  intro i
  induction i with
  | zero =>
    intro _
    exact clo_congr_w (stage_closed 0) (subset_clo _)
      (hY.mono (stage_mono (Nat.zero_le J)) subset_rfl)
      (fun v hv => hC v (stage_mono (Nat.zero_le J) hv))
  | succ i ih =>
    intro hi
    obtain ⟨hα, h7⟩ := hadm.resolve_left (by omega)
    have hXY : stage ends s c e α₀ δ (i + 1) ⊆ stage ends s c e α₀ δ J := stage_mono hi
    have hplus_eq : plus ends s c' α₀ (δ i) (stage ends s c e α₀ δ i) =
        plus ends s c α₀ (δ i) (stage ends s c e α₀ δ i) := by
      ext v
      rw [mem_plus, mem_plus]
      apply or_congr Iff.rfl
      exact innerPath_iff_w hc hloop (stage_closed i) (hα.exists_mem i) hY hα₀C
        (hδC i (by omega)) ((stage_subset_succ i).trans hXY)
        ((plus_subset_stage_succ i).trans hXY)
        (fun x₁ x₂ g₁ g₂ m₁ m₂ h₁ h₂ => hEU i (by omega) c α₀ δ hc (Adm.of_pos hα h7) α₀ (δ i)
          (hα.exists_mem i) x₁ x₂ g₁ g₂ m₁ m₂ h₁ h₂) v
    rw [stage_succ, stage_succ, ih (by omega), hplus_eq]
    exact clo_congr_w (stage_closed (i + 1)) (plus_subset_stage_succ i)
      (hY.mono hXY subset_rfl) (fun v hv => hC v (hXY hv))
theorem EarStep.of_wAgree (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hc' : ProperOn ends s c') {d : Fin k} {T Li : Finset V} {v : V}
    (hv : EarStep ends s c α₀ d T Li v) (hTL : T ⊆ Li) (hcl : Closed ends s c T)
    (hcl' : Closed ends s c' T) (hAg : WAgree ends s c c' Li C) (hα₀C : α₀ ∈ C) (hdC : d ∈ C)
    (hαT : ∃ z ∈ T, Misses ends s c z α₀) (hαd : α₀ ≠ d)
    (hEx : ∀ (y : ℕ → V) (h : ℕ → ι) (M : ℕ), IsExit ends s c' α₀ d T y h M →
      ∃ (y₁ : ℕ → V) (h₁ : ℕ → ι) (M₁ : ℕ), IsExit ends s c α₀ d T y₁ h₁ M₁ ∧ y₁ 0 = y 0) :
    EarStep ends s c' α₀ d T Li v := by
  obtain ⟨x, g, M, hP, h0, hM, hint, l, hlM, hseg, hxv, hvL⟩ := hv
  have hl1M : l + 1 < M := by
    rcases Nat.lt_or_ge (l + 1) M with h | h
    · exact h
    · obtain rfl : M = l + 1 := by omega
      exact absurd (hxv ▸ hTL hM) hvL
  have hcj : ∀ j, 1 ≤ j → j ≤ l + 1 → c (g j) = c' (g j) := fun j h1 h2 =>
    hAg.2 _ (hP.mem j h1 (by omega)) _ (hseg (j - 1) (by omega))
      (hP.joins j h1 (by omega)).incident_right
      (Or.inl (by rcases hP.col j h1 (by omega) with h | h <;> rw [h] <;> assumption))
  have hseg' : IsChainPath ends s c' α₀ d x g (l + 1) :=
    ⟨fun a ha b hb => hP.inj a (by omega) b (by omega), fun j h1 _ => hP.mem j h1 (by omega),
      fun j h1 h2 => by rw [← hcj j h1 h2]; exact hP.col j h1 (by omega),
      fun j h1 _ => hP.joins j h1 (by omega)⟩
  obtain ⟨z, hz, hzα⟩ := hαT
  have hzα' : Misses ends s c' z α₀ := (hAg.misses_iff (hTL hz) α₀).mp hzα
  have hαX' : ∀ i ∈ s, IsBoundary ends T i → c' i ≠ α₀ := fun i hi hb h =>
    hcl' i hi hb z hz (h ▸ hzα')
  have hJ1 := hP.joins 1 le_rfl (by omega)
  simp only [Nat.sub_self] at hJ1
  have hb1 : IsBoundary ends T (g 1) := hJ1.symm.isBoundary h0 (hint 1 (by omega) (by omega))
  have hcol' : c' (g 1) = d := by
    rcases hseg'.col 1 le_rfl (by omega) with h' | h'
    · exact absurd h' (hαX' _ (hP.mem 1 le_rfl (by omega)) hb1)
    · exact h'
  obtain ⟨y, h, M', hQ, hM'1, hy0, hh1, hcase⟩ :=
    exit_or_return (c := c') hc' hloop hαd hαX' h0 (hP.mem 1 le_rfl (by omega)) hb1
      hJ1.symm.incident_left hcol'
  have agree := hseg'.agree_of_first hc' hQ hy0.symm (fun _ _ => hh1.symm)
  rcases hcase with ⟨hyT, hyint⟩ | hE'
  · have hlM' : l + 1 ≤ M' := by
      by_contra hlt
      have hxy := (agree M' (by omega) le_rfl).1
      exact hint M' (by omega) (by omega) (hxy ▸ hyT)
    refine ⟨y, h, M', hQ, hy0 ▸ h0, hyT, hyint, l, by omega, fun j hj => ?_, ?_, hvL⟩
    · rw [← (agree j (by omega) (by omega)).1]; exact hseg j hj
    · rw [← (agree (l + 1) le_rfl hlM').1]; exact hxv
  · obtain ⟨y₁, h₁, M₁, hE₁, hy₁⟩ := hEx y h M' hE'
    exact (not_ear_exit hc hcl ⟨z, hz, hzα⟩ hP (by omega) h0 hM hint hE₁
      (hy₁.trans hy0)).elim
variable {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}
theorem IsLevels.of_wAgree (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hc' : ProperOn ends s c') (hL : IsLevels ends s c e α₀ δ n L w m)
    (hst : stage ends s c' e α₀ δ n = stage ends s c e α₀ δ n)
    (hAg : WAgree ends s c c' (L m) C)
    (hC : ∀ v ∈ L m, ∀ β, Misses ends s c v β → β ∈ C) (hα₀C : α₀ ∈ C) (hδC : δ n ∈ C)
    (hαT : ∃ z ∈ stage ends s c e α₀ δ n, Misses ends s c z α₀) (hαδ : α₀ ≠ δ n)
    (hEx : ∀ (y : ℕ → V) (h : ℕ → ι) (M : ℕ),
      IsExit ends s c' α₀ (δ n) (stage ends s c e α₀ δ n) y h M →
      ∃ (y₁ : ℕ → V) (h₁ : ℕ → ι) (M₁ : ℕ),
        IsExit ends s c α₀ (δ n) (stage ends s c e α₀ δ n) y₁ h₁ M₁ ∧ y₁ 0 = y 0) :
    IsLevels ends s c' e α₀ δ n L w m := by
  refine ⟨by rw [hst, hL.1], fun i hi => ?_⟩
  obtain ⟨hv, hLv⟩ := hL.2 i hi
  have hAgi : WAgree ends s c c' (L i) C := hAg.mono (hL.mono hi.le le_rfl) subset_rfl
  refine ⟨?_, ?_⟩
  · rw [hst]
    exact hv.of_wAgree hc hloop hc' (hL.stage_subset i hi.le) (stage_closed n)
      (by rw [← hst]; exact stage_closed n) hAgi hα₀C hδC hαT hαδ hEx
  · rw [hLv]
    have hsub : L (i + 1) ⊆ L m := hL.mono hi le_rfl
    exact (clo_congr_w (clo_closed _) (subset_clo _) (hAg.mono (hLv ▸ hsub) subset_rfl)
      (fun v hv => hC v (hsub (hLv ▸ hv)))).symm
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
noncomputable def missSet (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (X : Finset V) :
    Finset (Fin k) :=
  univ.filter fun β => ∃ v ∈ X, Misses ends s c v β
theorem mem_missSet {X : Finset V} {β : Fin k} :
    β ∈ missSet ends s c X ↔ ∃ v ∈ X, Misses ends s c v β := by
  simp [missSet]
theorem missSet_mono {X Y : Finset V} (h : X ⊆ Y) : missSet ends s c X ⊆ missSet ends s c Y := by
  intro β hβ
  obtain ⟨v, hv, hm⟩ := mem_missSet.mp hβ
  exact mem_missSet.mpr ⟨v, h hv, hm⟩
theorem card_missSet_ge [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (he : e ∉ s) {X : Finset V}
    (hel : Elementary ends s c X) (hends : endsSet ends e ⊆ X) :
    X.card + 2 ≤ (missSet ends s c X).card := by
  let M : V → Finset (Fin k) := fun v => univ.filter (Misses ends s c v)
  have hdisj : (X : Set V).PairwiseDisjoint M := by
    intro a ha b hb hab
    rw [Function.onFun, Finset.disjoint_left]
    intro γ hγa hγb
    simp only [M, mem_filter, mem_univ, true_and] at hγa hγb
    exact hel a ha b hb hab γ hγa hγb
  have heq : missSet ends s c X = X.biUnion M := by
    ext β
    simp only [mem_missSet, mem_biUnion, M, mem_filter, mem_univ, true_and]
  rw [heq, card_biUnion hdisj]
  have hu : (ends e).1 ∈ X := hends (by simp [endsSet])
  have hv : (ends e).2 ∈ X := hends (by simp [endsSet])
  have hne := hloop e
  have hle : ∀ v ∈ X, (1 + (if v = (ends e).1 then 1 else 0) + (if v = (ends e).2 then 1 else 0))
      ≤ (M v).card := by
    intro v _
    by_cases h1 : v = (ends e).1
    · have h2 : v ≠ (ends e).2 := fun h => hne (h1.symm.trans h)
      have := two_le_card_misses_of_incident (s := s) (c := c) hdeg he
        (x := v) (Or.inl h1.symm)
      simp only [if_pos h1, if_neg h2]
      exact this
    · by_cases h2 : v = (ends e).2
      · have := two_le_card_misses_of_incident (s := s) (c := c) hdeg he
          (x := v) (Or.inr h2.symm)
        simp only [if_neg h1, if_pos h2]
        exact this
      · have := one_le_card_misses (s := s) (c := c) hdeg v
        simp only [if_neg h1, if_neg h2]
        exact this
  have hsum := Finset.sum_le_sum hle
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' X (ends e).1,
    Finset.sum_ite_eq' X (ends e).2, if_pos hu, if_pos hv] at hsum
  simp only [sum_const, smul_eq_mul, mul_one] at hsum
  omega
theorem stage_congr_delta {δ' : ℕ → Fin k} :
    ∀ j, (∀ i < j, δ i = δ' i) → stage ends s c e α₀ δ j = stage ends s c e α₀ δ' j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro h
    rw [stage_succ, stage_succ, ih (fun i hi => h i (by omega)), h j (by omega)]
def skipAt (i j : ℕ) : ℕ := if j < i then j else j + 1
theorem stage_skip {i : ℕ}
    (h : stage ends s c e α₀ δ (i + 1) = stage ends s c e α₀ δ i) :
    ∀ j, i ≤ j →
      stage ends s c e α₀ (fun t => δ (skipAt i t)) j = stage ends s c e α₀ δ (j + 1) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    rw [h]
    exact stage_congr_delta i fun t ht => by simp [skipAt, ht]
  | succ j hj ih =>
    rw [stage_succ, ih, stage_succ (δ := δ) (j + 1)]
    have : skipAt i j = j + 1 := by simp [skipAt]; omega
    rw [this]
def Nondeg (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (e : ι) (α₀ : Fin k)
    (δ : ℕ → Fin k) (n : ℕ) : Prop :=
  ∀ i < n, stage ends s c e α₀ δ (i + 1) ≠ stage ends s c e α₀ δ i
theorem card_stage_nondeg [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hc : ProperOn ends s c) (hα : MissEnd ends s c e α₀)
    (h7 : 7 ≤ (clo ends s c (endsSet ends e)).card) (hnd : Nondeg ends s c e α₀ δ n) :
    ∀ j ≤ n, 7 + 2 * j ≤ (stage ends s c e α₀ δ j).card := by
  have hodd : ∀ j ≤ n, Odd (stage ends s c e α₀ δ j).card := by
    intro j hj
    obtain ⟨z, hz, hzα⟩ := hα.exists_mem (δ := δ) j
    exact odd_card_of_closed hloop hc (stage_closed j)
      (elementary_stage hloop hdeg hno he hNB hc (Adm.of_pos hα h7) hj) hz hzα
  intro j
  induction j with
  | zero => intro _; exact h7
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have hss : stage ends s c e α₀ δ j ⊂ stage ends s c e α₀ δ (j + 1) :=
      (stage_subset_succ j).ssubset_of_ne (hnd j (by omega)).symm
    have hlt := card_lt_card hss
    obtain ⟨a, ha⟩ := hodd j (by omega)
    obtain ⟨b, hb⟩ := hodd (j + 1) hj
    omega
variable {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}
theorem IsLevels.of_degenerate {N i : ℕ} (hi : i ≤ N)
    (h : stage ends s c e α₀ δ (i + 1) = stage ends s c e α₀ δ i)
    (hL : IsLevels ends s c e α₀ δ (N + 1) L w m) :
    IsLevels ends s c e α₀ (fun t => δ (skipAt i t)) N L w m := by
  have hst := stage_skip h N hi
  have hd : skipAt i N = N + 1 := by simp [skipAt]; omega
  refine ⟨by rw [hst]; exact hL.1, fun t ht => ?_⟩
  have h2 := hL.2 t ht
  show EarStep ends s c α₀ (δ (skipAt i N)) _ _ _ ∧ _
  rw [hd, hst]
  exact h2
theorem levels_elem_of_degenerate {N i : ℕ} (hNB : NoBad ends s e k (N + 1))
    (hc : ProperOn ends s c) (hα : MissEnd ends s c e α₀)
    (h7 : 7 ≤ (clo ends s c (endsSet ends e)).card) (hi : i ≤ N)
    (h : stage ends s c e α₀ δ (i + 1) = stage ends s c e α₀ δ i)
    (hL : IsLevels ends s c e α₀ δ (N + 1) L w m) : Elementary ends s c (L m) := by
  have hel := hNB c α₀ (fun t => δ (skipAt i t)) hc (N + 1) (by omega) le_rfl hα h7
  have hsub := (hL.of_degenerate hi h).subset_stage_succ m le_rfl
  exact fun x hx y hy => hel x (hsub hx) y (hsub hy)
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {B : Finset V} {y : ℕ → V} {f : ℕ → ι}
def TV (B : Finset V) (y : ℕ → V) (i : ℕ) : Finset V := B ∪ (Icc 1 i).image y
theorem mem_TV {i : ℕ} {v : V} : v ∈ TV B y i ↔ v ∈ B ∨ ∃ j, 1 ≤ j ∧ j ≤ i ∧ y j = v := by
  simp only [TV, mem_union, mem_image, mem_Icc]
  constructor
  · rintro (h | ⟨j, ⟨h1, h2⟩, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, h1, h2, h3⟩
  · rintro (h | ⟨j, h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, ⟨h1, h2⟩, h3⟩
theorem TV_zero : TV B y 0 = B := by
  ext v; rw [mem_TV]
  constructor
  · rintro (h | ⟨j, h1, h2, -⟩)
    · exact h
    · omega
  · exact Or.inl
theorem base_subset_TV (i : ℕ) : B ⊆ TV B y i := fun _ h => mem_TV.mpr (Or.inl h)
theorem TV_mono {i j : ℕ} (h : i ≤ j) : TV B y i ⊆ TV B y j := by
  intro v hv
  rcases mem_TV.mp hv with h' | ⟨l, h1, h2, h3⟩
  · exact mem_TV.mpr (Or.inl h')
  · exact mem_TV.mpr (Or.inr ⟨l, h1, by omega, h3⟩)
theorem mem_TV_self {i j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ i) : y j ∈ TV B y i :=
  mem_TV.mpr (Or.inr ⟨j, h1, hj, rfl⟩)
theorem TV_succ (i : ℕ) : TV B y (i + 1) = insert (y (i + 1)) (TV B y i) := by
  ext v
  rw [mem_insert, mem_TV, mem_TV]
  constructor
  · rintro (h | ⟨j, h1, h2, h3⟩)
    · exact Or.inr (Or.inl h)
    · rcases Nat.eq_or_lt_of_le h2 with rfl | h2'
      · exact Or.inl h3.symm
      · exact Or.inr (Or.inr ⟨j, h1, by omega, h3⟩)
  · rintro (rfl | h | ⟨j, h1, h2, h3⟩)
    · exact Or.inr ⟨i + 1, by omega, le_rfl, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨j, h1, by omega, h3⟩
def Dang (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (Dn : Finset (Fin k))
    (X : Finset V) (d : Fin k) : Prop :=
  d ∈ Dn ∧ ∀ v ∈ X, ¬ Misses ends s c v d
variable {Dn : Finset (Fin k)} {G : Fin k → Finset (Fin k)} {X Y : Finset V} {d x : Fin k}
theorem Dang.mono (h : Dang ends s c Dn Y d) (hXY : X ⊆ Y) : Dang ends s c Dn X d :=
  ⟨h.1, fun v hv => h.2 v (hXY hv)⟩
def GamOf (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (Dn : Finset (Fin k))
    (G : Fin k → Finset (Fin k)) (X : Finset V) (x : Fin k) : Prop :=
  ∃ d, Dang ends s c Dn X d ∧ x ∈ G d
theorem GamOf.mono (h : GamOf ends s c Dn G Y x) (hXY : X ⊆ Y) : GamOf ends s c Dn G X x := by
  obtain ⟨d, hd, hx⟩ := h
  exact ⟨d, hd.mono hXY, hx⟩
def GClosed (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (Dn : Finset (Fin k))
    (G : Fin k → Finset (Fin k)) (X : Finset V) : Prop :=
  ∀ g ∈ s, IsBoundary ends X g → (∃ v ∈ X, Misses ends s c v (c g)) →
    GamOf ends s c Dn G X (c g)
structure IsLvl (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (α₀ γ : Fin k)
    (Dn : Finset (Fin k)) (B : Finset V) (y : ℕ → V) (f : ℕ → ι) (a b : ℕ)
    (G : Fin k → Finset (Fin k)) : Prop where
  le : a ≤ b
  gsub : ∀ d, Dang ends s c Dn (TV B y a) d → ∀ x ∈ G d,
    x ≠ α₀ ∧ x ≠ γ ∧ ∃ v ∈ TV B y a, Misses ends s c v x
  gcard : ∀ d, Dang ends s c Dn (TV B y a) d → (G d).card = 2
  gdisj : ∀ d d', Dang ends s c Dn (TV B y a) d → Dang ends s c Dn (TV B y a) d' → d ≠ d' →
    Disjoint (G d) (G d')
  mem : ∀ i, a < i → i ≤ b → f i ∈ s
  new : ∀ i, a < i → i ≤ b → y i ∉ TV B y (i - 1)
  joins : ∀ i, a < i → i ≤ b → ∃ u ∈ TV B y (i - 1), Joins ends (f i) (y i) u
  taa : ∀ i, a < i → i ≤ b → 2 ≤ i → ∃ v ∈ TV B y (i - 1), Misses ends s c v (c (f i))
  use : ∀ i, a < i → i ≤ b → ∀ d, Dang ends s c Dn (TV B y a) d → c (f i) ∈ G d →
    ∃ v ∈ TV B y (i - 1), Misses ends s c v d
def Fresh (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (Dn : Finset (Fin k))
    (G G' : Fin k → Finset (Fin k)) (X X' : Finset V) : Prop :=
  ∀ x, GamOf ends s c Dn G' X' x →
    GamOf ends s c Dn G X x ∨ ∃ v ∈ X', v ∉ X ∧ Misses ends s c v x
structure IsLow (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (α₀ γ : Fin k)
    (Dn : Finset (Fin k)) (B : Finset V) (y : ℕ → V) (f : ℕ → ι) (pb : ℕ → ℕ)
    (Γ : ℕ → Fin k → Finset (Fin k)) (q : ℕ) : Prop where
  zero : pb 0 = 0
  lt : ∀ j < q, pb j < pb (j + 1)
  lvl : ∀ j < q, IsLvl ends s c α₀ γ Dn B y f (pb j) (pb (j + 1)) (Γ j)
  closed : ∀ j < q, GClosed ends s c Dn (Γ j) (TV B y (pb (j + 1)))
  fresh : ∀ j, j + 1 < q → Fresh ends s c Dn (Γ j) (Γ (j + 1)) (TV B y (pb j))
    (TV B y (pb (j + 1)))
structure IsHier (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (α₀ γ : Fin k)
    (Dn : Finset (Fin k)) (B : Finset V) (y : ℕ → V) (f : ℕ → ι) (pb : ℕ → ℕ)
    (Γ : ℕ → Fin k → Finset (Fin k)) (q P : ℕ) : Prop where
  low : IsLow ends s c α₀ γ Dn B y f pb Γ q
  top : IsLvl ends s c α₀ γ Dn B y f (pb q) P (Γ q)
  fresh : ∀ j, j + 1 = q → Fresh ends s c Dn (Γ j) (Γ (j + 1)) (TV B y (pb j))
    (TV B y (pb (j + 1)))
variable {α₀ γ : Fin k} {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
theorem IsLow.mono (h : IsLow ends s c α₀ γ Dn B y f pb Γ q) {q' : ℕ} (hq : q' ≤ q) :
    IsLow ends s c α₀ γ Dn B y f pb Γ q' :=
  ⟨h.zero, fun j hj => h.lt j (by omega), fun j hj => h.lvl j (by omega),
    fun j hj => h.closed j (by omega), fun j hj => h.fresh j (by omega)⟩
theorem IsLow.pb_mono (h : IsLow ends s c α₀ γ Dn B y f pb Γ q) :
    ∀ {i j : ℕ}, i ≤ j → j ≤ q → pb i ≤ pb j := by
  intro i j hij
  induction hij with
  | refl => intro _; exact le_rfl
  | step _ ih => intro hj; exact (ih (by omega)).trans (h.lt _ (by omega)).le
theorem IsLow.isHier (h : IsLow ends s c α₀ γ Dn B y f pb Γ (q + 1)) :
    IsHier ends s c α₀ γ Dn B y f pb Γ q (pb (q + 1)) :=
  ⟨h.mono (Nat.le_succ q), h.lvl q (Nat.lt_succ_self q),
    fun j hj => h.fresh j (by omega)⟩
theorem IsLvl.gamOf {a b : ℕ} (h : IsLvl ends s c α₀ γ Dn B y f a b G)
    (hx : GamOf ends s c Dn G (TV B y a) x) :
    x ≠ α₀ ∧ x ≠ γ ∧ ∃ v ∈ TV B y a, Misses ends s c v x := by
  obtain ⟨d, hd, hxd⟩ := hx
  exact h.gsub d hd x hxd
theorem IsLow.closed_of_not_gamOf (h : IsLow ends s c α₀ γ Dn B y f pb Γ q) {j : ℕ}
    (hj : j < q) (hx : ∃ v ∈ TV B y (pb (j + 1)), Misses ends s c v x)
    (hnot : ¬ GamOf ends s c Dn (Γ j) (TV B y (pb (j + 1))) x) :
    ∀ g ∈ s, IsBoundary ends (TV B y (pb (j + 1))) g → c g ≠ x := by
  intro g hg hb hcg
  exact hnot (hcg ▸ h.closed j hj g hg hb (hcg ▸ hx))
theorem IsLow.closed_of_base (h : IsLow ends s c α₀ γ Dn B y f pb Γ q)
    (hB : Closed ends s c B) (hx : ∃ v ∈ B, Misses ends s c v x)
    (hnot : ∀ j < q, ¬ GamOf ends s c Dn (Γ j) (TV B y (pb j)) x) {j : ℕ} (hj : j ≤ q) :
    ∀ g ∈ s, IsBoundary ends (TV B y (pb j)) g → c g ≠ x := by
  obtain ⟨v, hv, hm⟩ := hx
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · rw [h.zero, TV_zero]
    intro g hg hb hcg
    exact hB g hg hb v hv (hcg ▸ hm)
  · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact h.closed_of_not_gamOf (by omega) ⟨v, base_subset_TV _ hv, hm⟩
      (fun hG => hnot j (by omega) (hG.mono (TV_mono (h.lt j (by omega)).le)))
theorem IsLow.closed_α₀ (h : IsLow ends s c α₀ γ Dn B y f pb Γ q)
    (hB : Closed ends s c B) (hx : ∃ v ∈ B, Misses ends s c v α₀) {j : ℕ} (hj : j ≤ q) :
    ∀ g ∈ s, IsBoundary ends (TV B y (pb j)) g → c g ≠ α₀ :=
  h.closed_of_base hB hx (fun j hj hG => ((h.lvl j hj).gamOf hG).1 rfl) hj
theorem IsLow.closed_γ (h : IsLow ends s c α₀ γ Dn B y f pb Γ q)
    (hB : Closed ends s c B) (hx : ∃ v ∈ B, Misses ends s c v γ) {j : ℕ} (hj : j ≤ q) :
    ∀ g ∈ s, IsBoundary ends (TV B y (pb j)) g → c g ≠ γ :=
  h.closed_of_base hB hx (fun j hj hG => ((h.lvl j hj).gamOf hG).2.1 rfl) hj
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c c' : ι → Fin k} {B : Finset V} {y : ℕ → V} {f : ℕ → ι} {Dn : Finset (Fin k)}
  {G : Fin k → Finset (Fin k)} {X : Finset V} {α₀ γ : Fin k} {pb : ℕ → ℕ}
  {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
theorem dang_congr (hm : ∀ v ∈ X, ∀ d, Misses ends s c' v d ↔ Misses ends s c v d) {d : Fin k} :
    Dang ends s c' Dn X d ↔ Dang ends s c Dn X d :=
  and_congr Iff.rfl (forall₂_congr fun v hv => not_congr (hm v hv d))
theorem gamOf_congr (hm : ∀ v ∈ X, ∀ d, Misses ends s c' v d ↔ Misses ends s c v d) {x : Fin k} :
    GamOf ends s c' Dn G X x ↔ GamOf ends s c Dn G X x :=
  exists_congr fun _ => and_congr (dang_congr hm) Iff.rfl
theorem IsLvl.congr {a b t : ℕ} (h : IsLvl ends s c α₀ γ Dn B y f a b G) (hat : a ≤ t)
    (hbt : b ≤ t + 1)
    (hm : ∀ v ∈ TV B y t, ∀ d, Misses ends s c' v d ↔ Misses ends s c v d)
    (he : ∀ i, a < i → i ≤ b → c' (f i) = c (f i)) :
    IsLvl ends s c' α₀ γ Dn B y f a b G := by
  have hma : ∀ v ∈ TV B y a, ∀ d, Misses ends s c' v d ↔ Misses ends s c v d :=
    fun v hv => hm v (TV_mono hat hv)
  have hD : ∀ d, Dang ends s c' Dn (TV B y a) d ↔ Dang ends s c Dn (TV B y a) d :=
    fun d => dang_congr hma
  refine ⟨h.le, ?_, ?_, ?_, h.mem, h.new, h.joins, ?_, ?_⟩
  · intro d hd x hx
    obtain ⟨h1, h2, v, hv, hmv⟩ := h.gsub d ((hD d).mp hd) x hx
    exact ⟨h1, h2, v, hv, (hma v hv x).mpr hmv⟩
  · exact fun d hd => h.gcard d ((hD d).mp hd)
  · exact fun d d' hd hd' => h.gdisj d d' ((hD d).mp hd) ((hD d').mp hd')
  · intro i hai hib h2
    obtain ⟨v, hv, hmv⟩ := h.taa i hai hib h2
    rw [he i hai hib]
    exact ⟨v, hv, (hm v (TV_mono (by omega) hv) _).mpr hmv⟩
  · intro i hai hib d hd hG
    rw [he i hai hib] at hG
    obtain ⟨v, hv, hmv⟩ := h.use i hai hib d ((hD d).mp hd) hG
    exact ⟨v, hv, (hm v (TV_mono (by omega) hv) _).mpr hmv⟩
theorem Fresh.congr {G' : Fin k → Finset (Fin k)} {X' : Finset V}
    (h : Fresh ends s c Dn G G' X X') (hXX : X ⊆ X')
    (hm : ∀ v ∈ X', ∀ d, Misses ends s c' v d ↔ Misses ends s c v d) :
    Fresh ends s c' Dn G G' X X' := by
  intro x hx
  rcases h x ((gamOf_congr hm).mp hx) with h1 | ⟨v, hv, hvX, hmv⟩
  · exact Or.inl ((gamOf_congr fun v hv => hm v (hXX hv)).mpr h1)
  · exact Or.inr ⟨v, hv, hvX, (hm v hv x).mpr hmv⟩
theorem misses_kempeSwap_of_clean {α β : Fin k} {C : Set V}
    (hK : KempeClosed ends s c α β C) {v : V}
    (hv : v ∈ C → ¬ Misses ends s c v α ∧ ¬ Misses ends s c v β) (d : Fin k) :
    Misses ends s (kempeSwap ends c α β C) v d ↔ Misses ends s c v d := by
  rw [misses_kempeSwap_iff hK]
  by_cases hC : v ∈ C
  · rw [if_pos hC]
    obtain ⟨h1, h2⟩ := hv hC
    by_cases hdα : d = α
    · subst hdα
      rw [Equiv.swap_apply_left]
      exact ⟨fun h => absurd h h2, fun h => absurd h h1⟩
    · by_cases hdβ : d = β
      · subst hdβ
        rw [Equiv.swap_apply_right]
        exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
      · rw [Equiv.swap_apply_of_ne_of_ne hdα hdβ]
  · rw [if_neg hC]
theorem GClosed.kempe {α β : Fin k} {C : Set V} (h : GClosed ends s c Dn G X)
    (hK : KempeClosed ends s c α β C)
    (hm : ∀ v ∈ X, v ∈ C → ¬ Misses ends s c v α ∧ ¬ Misses ends s c v β)
    (hor : (∀ v ∈ X, v ∉ C) ∨ ∀ x, (x = α ∨ x = β) → (∃ v ∈ X, Misses ends s c v x) →
      GamOf ends s c Dn G X x) :
    GClosed ends s (kempeSwap ends c α β C) Dn G X := by
  have hm' : ∀ v ∈ X, ∀ d, Misses ends s (kempeSwap ends c α β C) v d ↔ Misses ends s c v d :=
    fun v hv d => misses_kempeSwap_of_clean hK (hm v hv) d
  rintro g hg hb ⟨v, hv, hmv⟩
  rw [gamOf_congr hm']
  have hmv' := (hm' v hv _).mp hmv
  by_cases hch : kempeSwap ends c α β C g = c g
  · rw [hch] at hmv' ⊢
    exact h g hg hb ⟨v, hv, hmv'⟩
  · obtain ⟨hcol, hcol', hC1⟩ := kempeSwap_ne_cases hch
    rcases hor with hor | hor
    · exfalso
      unfold IsBoundary at hb
      rcases hb with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact hor _ h1 hC1
      · exact hor _ h2 ((hK g hg hcol).mp hC1)
    · exact hor _ hcol' ⟨v, hv, hmv'⟩
theorem IsLow.kempe {α β : Fin k} {C : Set V}
    (h : IsLow ends s c α₀ γ Dn B y f pb Γ q) (hK : KempeClosed ends s c α β C)
    (hm : ∀ v ∈ TV B y (pb q), v ∈ C → ¬ Misses ends s c v α ∧ ¬ Misses ends s c v β)
    (he : ∀ i, 1 ≤ i → i ≤ pb q → kempeSwap ends c α β C (f i) = c (f i))
    (hor : ∀ j < q, (∀ v ∈ TV B y (pb (j + 1)), v ∉ C) ∨
      ∀ x, (x = α ∨ x = β) → (∃ v ∈ TV B y (pb (j + 1)), Misses ends s c v x) →
        GamOf ends s c Dn (Γ j) (TV B y (pb (j + 1))) x) :
    IsLow ends s (kempeSwap ends c α β C) α₀ γ Dn B y f pb Γ q := by
  have hm' : ∀ v ∈ TV B y (pb q), ∀ d,
      Misses ends s (kempeSwap ends c α β C) v d ↔ Misses ends s c v d :=
    fun v hv d => misses_kempeSwap_of_clean hK (hm v hv) d
  refine ⟨h.zero, h.lt, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · have hle : pb (j + 1) ≤ pb q := h.pb_mono (i := j + 1) (j := q) (by omega) le_rfl
    exact (h.lvl j hj).congr (t := pb q) ((h.lt j hj).le.trans hle) (by omega) hm'
      (fun i hai hib => he i (by omega) (by omega))
  · have hle : pb (j + 1) ≤ pb q := h.pb_mono (i := j + 1) (j := q) (by omega) le_rfl
    exact (h.closed j hj).kempe hK (fun v hv => hm v (TV_mono hle hv)) (hor j hj)
  · have hle : pb (j + 1) ≤ pb q := h.pb_mono (i := j + 1) (j := q) (by omega) le_rfl
    exact (h.fresh j hj).congr (TV_mono (h.lt j (by omega)).le)
      (fun v hv => hm' v (TV_mono hle hv))
theorem wAgree_kempeSwap {α β : Fin k} {C : Set V} (hK : KempeClosed ends s c α β C)
    {W : Finset V} {Cs : Set (Fin k)} (hα : α ∉ Cs) (hβ : β ∉ Cs)
    (hm : ∀ v ∈ W, v ∈ C → ¬ Misses ends s c v α ∧ ¬ Misses ends s c v β) :
    WAgree ends s c (kempeSwap ends c α β C) W Cs := by
  refine ⟨fun v hv d => (misses_kempeSwap_of_clean hK (hm v hv) d).symm,
    fun i hi v hv hI hC => ?_⟩
  by_contra hne
  obtain ⟨h1, h2, -⟩ := kempeSwap_ne_cases (Ne.symm hne)
  rcases hC with hC | hC
  · rcases h1 with h | h
    · exact hα (h ▸ hC)
    · exact hβ (h ▸ hC)
  · rcases h2 with h | h
    · exact hα (h ▸ hC)
    · exact hβ (h ▸ hC)
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
def SameOn (ends : ι → V × V) (s : Finset ι) (c c' : ι → Fin k) (a b : Fin k) : Prop :=
  ∀ i ∈ s, (c i = a ∨ c i = b ∨ c' i = a ∨ c' i = b) → c i = c' i
variable {c' : ι → Fin k} {a b : Fin k}
theorem SameOn.symm (h : SameOn ends s c c' a b) : SameOn ends s c' c a b :=
  fun i hi hcol => (h i hi (by tauto)).symm
theorem SameOn.misses_iff (h : SameOn ends s c c' a b) (v : V) {d : Fin k} (hd : d = a ∨ d = b) :
    Misses ends s c v d ↔ Misses ends s c' v d := by
  constructor
  · intro hm i hi hI hci
    have heq := h i hi (by rcases hd with rfl | rfl <;> tauto)
    exact hm i hi hI (heq.trans hci)
  · intro hm i hi hI hci
    have heq := h i hi (by rcases hd with rfl | rfl <;> tauto)
    exact hm i hi hI (heq.symm.trans hci)
theorem SameOn.missAB (h : SameOn ends s c c' a b) {v : V} (hv : MissAB ends s c a b v) :
    MissAB ends s c' a b v := by
  rcases hv with hv | hv
  · exact Or.inl ((h.misses_iff v (Or.inl rfl)).mp hv)
  · exact Or.inr ((h.misses_iff v (Or.inr rfl)).mp hv)
theorem IsChainPath.of_sameOn (h : SameOn ends s c c' a b) {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c a b x g m) : IsChainPath ends s c' a b x g m where
  inj := hP.inj
  mem := hP.mem
  col l h1 h2 := by
    have hcol := hP.col l h1 h2
    rw [← h _ (hP.mem l h1 h2) (by tauto)]; exact hcol
  joins := hP.joins
theorem IsExit.of_sameOn (h : SameOn ends s c c' a b) {X : Finset V} {x : ℕ → V} {g : ℕ → ι}
    {m : ℕ} (hE : IsExit ends s c a b X x g m) : IsExit ends s c' a b X x g m :=
  ⟨hE.one_le, hE.path.of_sameOn h, hE.start, hE.out, h.missAB hE.last⟩
theorem sameOn_kempeSwap {α γ : Fin k} (C : Set V) (ha : a ≠ α) (ha' : a ≠ γ) (hb : b ≠ α)
    (hb' : b ≠ γ) : SameOn ends s c (kempeSwap ends c α γ C) a b := by
  intro i _ hcol
  by_cases hc : c i = α ∨ c i = γ
  · exfalso
    have hnew : kempeSwap ends c α γ C i = α ∨ kempeSwap ends c α γ C i = γ := by
      rw [kempeSwap_mem_or hc]
      split_ifs
      · rcases hc with h | h
        · right; rw [h, Equiv.swap_apply_left]
        · left; rw [h, Equiv.swap_apply_right]
      · exact hc
    rcases hc with h | h <;> rcases hnew with h2 | h2 <;> rcases hcol with h3 | h3 | h3 | h3 <;>
      simp_all
  · push Not at hc
    exact (kempeSwap_eq_of_ne hc.1 hc.2).symm
variable {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}
theorem IsLevels.of_sameOn (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hc' : ProperOn ends s c') (hL : IsLevels ends s c e α₀ δ n L w m)
    (hst : stage ends s c' e α₀ δ n = stage ends s c e α₀ δ n)
    (hAg : AgreeAt ends s c c' (L m))
    (hαT : ∃ z ∈ stage ends s c e α₀ δ n, Misses ends s c z α₀) (hαδ : α₀ ≠ δ n)
    (hS : SameOn ends s c c' α₀ (δ n)) : IsLevels ends s c' e α₀ δ n L w m :=
  hL.of_agree hc hloop hc' hst hAg hαT hαδ fun y h M hE => ⟨y, h, M, hE.of_sameOn hS.symm, rfl⟩
theorem IsLevels.swap_out (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hL : IsLevels ends s c e α₀ δ n L w m) (hadm : Adm ends s e c α₀ n)
    (hEU : ∀ i < n, ExitUniq ends s e k i)
    (hαT : ∃ z ∈ stage ends s c e α₀ δ n, Misses ends s c z α₀) (hαδ : α₀ ≠ δ n)
    {α γ : Fin k} {z₁ z₂ : V} (hz₁ : z₁ ∈ L m) (hz₂ : z₂ ∈ L m) (hα : Misses ends s c z₁ α)
    (hγ : Misses ends s c z₂ γ) (h1 : α₀ ≠ α) (h2 : α₀ ≠ γ) (h3 : δ n ≠ α) (h4 : δ n ≠ γ) :
    IsLevels ends s (kempeSwap ends c α γ {u | u ∉ L m}) e α₀ δ n L w m ∧
      stage ends s (kempeSwap ends c α γ {u | u ∉ L m}) e α₀ δ n = stage ends s c e α₀ δ n := by
  have hK : KempeClosed ends s c α γ {u | u ∉ L m} :=
    (hL.closed le_rfl).kempeClosed_compl hz₁ hz₂ hα hγ
  have hAg : AgreeAt ends s c (kempeSwap ends c α γ {u | u ∉ L m}) (L m) :=
    agreeAt_kempeSwap_of_disjoint hK fun v hv h => h hv
  have hst : stage ends s (kempeSwap ends c α γ {u | u ∉ L m}) e α₀ δ n =
      stage ends s c e α₀ δ n :=
    stage_eq_of_agree_adm hc hloop hadm hEU (hAg.mono (hL.stage_subset m le_rfl)) n le_rfl
  exact ⟨hL.of_sameOn hc hloop (hc.kempeSwap hK) hst hAg hαT hαδ
    (sameOn_kempeSwap _ h1 h2 h3 h4), hst⟩
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {T : Finset V} {p q : Fin k}
omit [Fintype V] in
theorem kempeClosed_compl_of_colClosed (hp : ∀ g ∈ s, IsBoundary ends T g → c g ≠ p)
    (hq : ∀ g ∈ s, IsBoundary ends T g → c g ≠ q) :
    KempeClosed ends s c p q {v | v ∉ T} := by
  intro i hi hcol
  show (ends i).1 ∉ T ↔ (ends i).2 ∉ T
  by_contra hne
  have hb : IsBoundary ends T i := by
    unfold IsBoundary
    by_cases h1 : (ends i).1 ∈ T <;> by_cases h2 : (ends i).2 ∈ T
    · exact absurd (iff_of_false (not_not.mpr h1) (not_not.mpr h2)) hne
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (iff_of_true h1 h2) hne
  rcases hcol with h | h
  · exact hp i hi hb h
  · exact hq i hi hb h
theorem kempeSwap_compl_apply (hK : KempeClosed ends s c p q {v | v ∉ T}) {i : ι} (hi : i ∈ s)
    (h : (ends i).1 ∉ T ∨ (ends i).2 ∉ T) :
    ShannonColouring.kempeSwap ends c p q {v | v ∉ T} i = Equiv.swap p q (c i) := by
  by_cases hcol : c i = p ∨ c i = q
  · have hKi := hK i hi hcol
    have h1 : (ends i).1 ∈ {v | v ∉ T} := by
      rcases h with h | h
      · exact h
      · exact hKi.mpr h
    rw [kempeSwap_mem_or hcol, if_pos h1]
  · rw [kempeSwap_of_not hcol]
    push Not at hcol
    exact (Equiv.swap_apply_of_ne_of_ne hcol.1 hcol.2).symm
theorem Misses.swap_compl (hK : KempeClosed ends s c p q {v | v ∉ T}) {x : V} (hx : x ∉ T)
    {d : Fin k} (h : Misses ends s c x d) :
    Misses ends s (ShannonColouring.kempeSwap ends c p q {v | v ∉ T}) x (Equiv.swap p q d) := by
  have := Misses.kempeSwap_image hK h
  rwa [if_pos (show x ∈ {v | v ∉ T} from hx)] at this
theorem MissAB.swap_compl (hK : KempeClosed ends s c p q {v | v ∉ T}) {x : V} (hx : x ∉ T)
    {a b : Fin k} (h : MissAB ends s c a b x) :
    MissAB ends s (ShannonColouring.kempeSwap ends c p q {v | v ∉ T}) (Equiv.swap p q a)
      (Equiv.swap p q b) x := by
  rcases h with h | h
  · exact Or.inl (Misses.swap_compl hK hx h)
  · exact Or.inr (Misses.swap_compl hK hx h)
theorem IsChainPath.swap_compl (hK : KempeClosed ends s c p q {v | v ∉ T}) {a b : Fin k}
    {x : ℕ → V} {g : ℕ → ι} {m : ℕ} (hP : IsChainPath ends s c a b x g m)
    (hout : ∀ l, 1 ≤ l → l ≤ m → (ends (g l)).1 ∉ T ∨ (ends (g l)).2 ∉ T) :
    IsChainPath ends s (ShannonColouring.kempeSwap ends c p q {v | v ∉ T}) (Equiv.swap p q a)
      (Equiv.swap p q b) x g m := by
  refine ⟨hP.inj, hP.mem, fun l h1 h2 => ?_, hP.joins⟩
  rw [kempeSwap_compl_apply hK (hP.mem l h1 h2) (hout l h1 h2)]
  rcases hP.col l h1 h2 with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h])
omit [Fintype V] in
theorem IsExit.first_colour_of {α β : Fin k} {X : Finset V} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hE : IsExit ends s c α β X x g m) (hα : ∀ g ∈ s, IsBoundary ends X g → c g ≠ α) :
    c (g 1) = β := by
  have hJ := hE.path.joins 1 le_rfl hE.one_le
  have hb : IsBoundary ends X (g 1) := by
    have h1 : x 1 ∉ X := hE.out 1 le_rfl hE.one_le
    have h0 : x 0 ∈ X := hE.start
    unfold IsBoundary
    rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · right; rw [e1, e2]; exact ⟨h1, h0⟩
    · left; rw [e1, e2]; exact ⟨h0, h1⟩
  rcases hE.path.col 1 le_rfl hE.one_le with h | h
  · exact absurd h (hα _ (hE.path.mem 1 le_rfl hE.one_le) hb)
  · exact h
theorem IsExit.swap_compl {X : Finset V} {α β μ : Fin k}
    (hC₁ : KempeClosed ends s c α μ {u | u ∉ X})
    (hα : ∀ g ∈ s, IsBoundary ends X g → c g ≠ α) (hαβ : α ≠ β) (hμβ : μ ≠ β) {x : ℕ → V}
    {g : ℕ → ι} {m : ℕ} (hE : IsExit ends s c α β X x g m) :
    IsExit ends s (ShannonColouring.kempeSwap ends c α μ {u | u ∉ X}) μ β X x g m := by
  have hfirst := hE.first_colour_of hα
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
        rw [show ShannonColouring.kempeSwap ends c α μ {u | u ∉ X} (g l) = _ from
          kempeSwap_mem_or (Or.inl h), if_pos hout, h, Equiv.swap_apply_left]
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
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c c' : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}
structure GSCtx (ends : ι → V × V) (s : Finset ι) (e : ι) (k n : ℕ) : Prop where
  hloop : ∀ i, (ends i).1 ≠ (ends i).2
  hdeg : ∀ v, degree ends v + 1 ≤ k
  hno : NoExt ends s e k
  he : e ∉ s
  hNB : NoBad ends s e k n
theorem GSCtx.exitUniq (G : GSCtx ends s e k n) {i : ℕ} (hi : i ≤ n) : ExitUniq ends s e k i :=
  exitUniq_of_noBad G.hloop G.hdeg G.hno G.he i (G.hNB.mono hi)
structure Base (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (e : ι) (α₀ γ : Fin k)
    (δ : ℕ → Fin k) (n : ℕ) (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ) : Prop where
  proper : ProperOn ends s c
  miss : MissEnd ends s c e α₀
  seven : 7 ≤ (clo ends s c (endsSet ends e)).card
  lev : IsLevels ends s c e α₀ δ n L w m
  ear : EarStep ends s c α₀ (δ n) (stage ends s c e α₀ δ n) (L m) (w m)
  gmiss : Misses ends s c (ends e).1 γ
  gne : γ ≠ α₀
  nd : Nondeg ends s c e α₀ δ n
omit [Fintype ι] in
theorem Base.adm (h : Base ends s c e α₀ γ δ n L w m) : Adm ends s e c α₀ n :=
  Adm.of_pos h.miss h.seven
omit [Fintype ι] in
theorem Base.stage_sub (h : Base ends s c e α₀ γ δ n L w m) :
    stage ends s c e α₀ δ n ⊆ L m := h.lev.stage_subset m le_rfl
omit [Fintype ι] in
theorem Base.exα (h : Base ends s c e α₀ γ δ n L w m) :
    ∃ z ∈ stage ends s c e α₀ δ n, Misses ends s c z α₀ := h.miss.exists_mem n
omit [Fintype ι] in
theorem Base.exαL (h : Base ends s c e α₀ γ δ n L w m) : ∃ z ∈ L m, Misses ends s c z α₀ := by
  obtain ⟨z, hz, hm⟩ := h.exα
  exact ⟨z, h.stage_sub hz, hm⟩
omit [Fintype ι] in
theorem Base.closed (h : Base ends s c e α₀ γ δ n L w m) : Closed ends s c (L m) :=
  h.lev.closed le_rfl
omit [Fintype ι] in
theorem Base.w_notMem (h : Base ends s c e α₀ γ δ n L w m) : w m ∉ L m := by
  obtain ⟨x, g, M, hP, h0, hM, hint, l, hlM, hseg, hxv, hvL⟩ := h.ear
  exact hvL
omit [Fintype ι] in
theorem Base.first_edge (h : Base ends s c e α₀ γ δ n L w m) :
    ∃ g ∈ s, ∃ u ∈ L m, Joins ends g (w m) u ∧ c g = δ n := by
  obtain ⟨x, g, M, hP, h0, hM, hint, l, hlM, hseg, hxv, hvL⟩ := h.ear
  obtain ⟨z, hz, hzα⟩ := h.exαL
  have hJ := hP.joins (l + 1) (by omega) (by omega)
  rw [Nat.add_sub_cancel, hxv] at hJ
  have hb : IsBoundary ends (L m) (g (l + 1)) := hJ.symm.isBoundary (hseg l le_rfl) hvL
  have hmem := hP.mem (l + 1) (by omega) (by omega)
  refine ⟨g (l + 1), hmem, x l, hseg l le_rfl, hJ, ?_⟩
  rcases hP.col (l + 1) (by omega) (by omega) with h' | h'
  · exact absurd (h' ▸ hzα) (h.closed _ hmem hb z hz)
  · exact h'
omit [Fintype ι] in
theorem Base.ne (h : Base ends s c e α₀ γ δ n L w m) : α₀ ≠ δ n := by
  obtain ⟨g, hg, u, hu, hJ, hcol⟩ := h.first_edge
  obtain ⟨z, hz, hzα⟩ := h.exαL
  intro heq
  exact h.closed g hg (hJ.symm.isBoundary hu h.w_notMem) z hz (by rw [hcol, ← heq]; exact hzα)
omit [Fintype ι] in
theorem Base.delta_not_missing (h : Base ends s c e α₀ γ δ n L w m) :
    ∀ v ∈ L m, ¬ Misses ends s c v (δ n) := by
  obtain ⟨g, hg, u, hu, hJ, hcol⟩ := h.first_edge
  intro v hv hm
  exact h.closed g hg (hJ.symm.isBoundary hu h.w_notMem) v hv (hcol ▸ hm)
omit [Fintype ι] in
theorem Base.exγ (h : Base ends s c e α₀ γ δ n L w m) :
    ∃ z ∈ stage ends s c e α₀ δ n, Misses ends s c z γ :=
  ⟨(ends e).1, endsSet_subset_stage n (by simp [endsSet]), h.gmiss⟩
omit [Fintype ι] in
theorem Base.exγL (h : Base ends s c e α₀ γ δ n L w m) : ∃ z ∈ L m, Misses ends s c z γ := by
  obtain ⟨z, hz, hm⟩ := h.exγ
  exact ⟨z, h.stage_sub hz, hm⟩
theorem Base.card_missSet (G : GSCtx ends s e k n) (h : Base ends s c e α₀ γ δ n L w m) :
    9 + 2 * n ≤ (missSet ends s c (L m)).card := by
  have h1 := card_stage_nondeg G.hloop G.hdeg G.hno G.he G.hNB h.proper h.miss h.seven h.nd n
    le_rfl
  have h2 := card_missSet_ge G.hloop G.hdeg G.he
    (elementary_stage G.hloop G.hdeg G.hno G.he G.hNB h.proper h.adm le_rfl)
    (endsSet_subset_stage (ends := ends) (s := s) (c := c) (e := e) (α₀ := α₀) (δ := δ) n)
  have h3 := card_le_card (missSet_mono (ends := ends) (s := s) (c := c) h.stage_sub)
  omega
theorem Base.of_wAgree (G : GSCtx ends s e k n) (hB : Base ends s c e α₀ γ δ n L w m)
    (hc' : ProperOn ends s c') {Cs : Set (Fin k)} (hAg : WAgree ends s c c' (L m) Cs)
    (hC : ∀ v ∈ L m, ∀ β, Misses ends s c v β → β ∈ Cs) (hδC : ∀ i ≤ n, δ i ∈ Cs)
    (hEx : ∀ (y : ℕ → V) (h : ℕ → ι) (M : ℕ),
      IsExit ends s c' α₀ (δ n) (stage ends s c e α₀ δ n) y h M →
      ∃ (y₁ : ℕ → V) (h₁ : ℕ → ι) (M₁ : ℕ),
        IsExit ends s c α₀ (δ n) (stage ends s c e α₀ δ n) y₁ h₁ M₁ ∧ y₁ 0 = y 0) :
    Base ends s c' e α₀ γ δ n L w m := by
  obtain ⟨z, hz, hzα⟩ := hB.exα
  have hsub := hB.stage_sub
  have hα₀C : α₀ ∈ Cs := hC z (hsub hz) α₀ hzα
  have hAgS : WAgree ends s c c' (stage ends s c e α₀ δ n) Cs := hAg.mono hsub subset_rfl
  have hCS : ∀ v ∈ stage ends s c e α₀ δ n, ∀ β, Misses ends s c v β → β ∈ Cs :=
    fun v hv => hC v (hsub hv)
  have hst := stage_eq_of_wAgree hB.proper G.hloop hB.adm (fun i hi => G.exitUniq hi.le) hAgS
    hCS hα₀C (fun i hi => hδC i hi.le)
  have hends : endsSet ends e ⊆ stage ends s c e α₀ δ n := endsSet_subset_stage n
  refine ⟨hc', ?_, ?_, ?_, ?_, ?_, hB.gne, ?_⟩
  · rcases hB.miss with h | h
    · exact Or.inl ((hAgS.misses_iff (hends (by simp [endsSet])) α₀).mp h)
    · exact Or.inr ((hAgS.misses_iff (hends (by simp [endsSet])) α₀).mp h)
  · rw [clo_congr_w (stage_closed 0) (endsSet_subset_stage 0)
      (hAgS.mono (stage_mono (Nat.zero_le n)) subset_rfl)
      (fun v hv => hCS v (stage_mono (Nat.zero_le n) hv))]
    exact hB.seven
  · exact hB.lev.of_wAgree hB.proper G.hloop hc' (hst n le_rfl) hAg hC hα₀C (hδC n le_rfl)
      hB.exα hB.ne hEx
  · rw [hst n le_rfl]
    exact hB.ear.of_wAgree hB.proper G.hloop hc' hsub (stage_closed n)
      (by rw [← hst n le_rfl]; exact stage_closed n) hAg hα₀C (hδC n le_rfl) hB.exα hB.ne hEx
  · exact (hAgS.misses_iff (hends (by simp [endsSet])) γ).mp hB.gmiss
  · intro i hi
    rw [hst (i + 1) (by omega), hst i (by omega)]
    exact hB.nd i hi
theorem Base.kempe_out (G : GSCtx ends s e k n) (hB : Base ends s c e α₀ γ δ n L w m)
    {α β : Fin k} {C : Set V} (hK : KempeClosed ends s c α β C) (hout : ∀ v ∈ L m, v ∉ C)
    (hEx : ∀ (y : ℕ → V) (h : ℕ → ι) (M : ℕ),
      IsExit ends s (kempeSwap ends c α β C) α₀ (δ n) (stage ends s c e α₀ δ n) y h M →
      ∃ (y₁ : ℕ → V) (h₁ : ℕ → ι) (M₁ : ℕ),
        IsExit ends s c α₀ (δ n) (stage ends s c e α₀ δ n) y₁ h₁ M₁ ∧ y₁ 0 = y 0) :
    Base ends s (kempeSwap ends c α β C) e α₀ γ δ n L w m :=
  hB.of_wAgree G (hB.proper.kempeSwap hK)
    ((agreeAt_kempeSwap_of_disjoint hK hout).wAgree Set.univ)
    (fun _ _ _ _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _) hEx
theorem Base.kempe_same (G : GSCtx ends s e k n) (hB : Base ends s c e α₀ γ δ n L w m)
    {α β : Fin k} {C : Set V} (hK : KempeClosed ends s c α β C)
    (hα : ∀ v ∈ L m, ¬ Misses ends s c v α) (hβ : ∀ v ∈ L m, ¬ Misses ends s c v β)
    (hαD : ∀ i ≤ n, δ i ≠ α) (hβD : ∀ i ≤ n, δ i ≠ β) :
    Base ends s (kempeSwap ends c α β C) e α₀ γ δ n L w m := by
  obtain ⟨z, hz, hzα⟩ := hB.exαL
  have hα₀α : α₀ ≠ α := fun h => hα z hz (h ▸ hzα)
  have hα₀β : α₀ ≠ β := fun h => hβ z hz (h ▸ hzα)
  refine hB.of_wAgree G (hB.proper.kempeSwap hK)
    (Cs := {x | (∃ v ∈ L m, Misses ends s c v x) ∨ ∃ i ≤ n, x = δ i})
    (wAgree_kempeSwap hK ?_ ?_ (fun v hv _ => ⟨hα v hv, hβ v hv⟩))
    (fun v hv β hm => Or.inl ⟨v, hv, hm⟩) (fun i hi => Or.inr ⟨i, hi, rfl⟩) ?_
  · rintro (⟨v, hv, hm⟩ | ⟨i, hi, h⟩)
    · exact hα v hv hm
    · exact hαD i hi h.symm
  · rintro (⟨v, hv, hm⟩ | ⟨i, hi, h⟩)
    · exact hβ v hv hm
    · exact hβD i hi h.symm
  · intro y h M hE
    exact ⟨y, h, M, hE.of_sameOn
      (sameOn_kempeSwap C hα₀α hα₀β (hαD n le_rfl) (hβD n le_rfl)).symm, rfl⟩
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
set_option maxHeartbeats 2000000 in
theorem a35_core [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ n)
    {z₀ : V} (hz₀ : z₀ ∈ stage ends s c e α₀ δ n) (hz₀α : Misses ends s c z₀ α₀)
    {U : Finset V} (hTU : stage ends s c e α₀ δ n ⊆ U)
    (hnoδT : ∀ x ∈ stage ends s c e α₀ δ n, ¬ Misses ends s c x (δ n)) {α β η : Fin k}
    (hK₁ : KempeClosed ends s c α η {v | v ∉ U}) (hαα₀ : α ≠ α₀) (hαβ : α ≠ β)
    (hαδ : α ≠ δ n) (hηβ : η ≠ β) (hηα₀ : η ≠ α₀) (hηα : η ≠ α) {w : V}
    (hwT : w ∈ stage ends s c e α₀ δ n) (hwη : Misses ends s c w η)
    {P : ℕ → V} {Q : ℕ → ι} {MP : ℕ} (hP : IsChainPath ends s c α β P Q MP) (hM1 : 1 ≤ MP)
    (hP0 : MissAB ends s c α β (P 0)) (hPM : MissAB ends s c α β (P MP))
    (hPout : ∀ l ≤ MP, P l ∉ U)
    {E E' : ℕ → V} {Eg Eg' : ℕ → ι} {ME ME' : ℕ}
    (hE : IsExit ends s c α₀ (δ n) (stage ends s c e α₀ δ n) E Eg ME)
    (hE' : IsExit ends s (kempeSwap ends c α β (pathSet P MP)) α₀ (δ n)
      (stage ends s c e α₀ δ n) E' Eg' ME') : E 0 = E' 0 := by
  set T₀ := stage ends s c e α₀ δ n with hT₀def
  have hPT : ∀ l ≤ MP, P l ∉ T₀ := fun l hl h' => hPout l hl (hTU h')
  have hηδ : η ≠ δ n := fun h' => hnoδT w hwT (h' ▸ hwη)
  set c₁ := kempeSwap ends c α η {v | v ∉ U} with hc₁def
  have hc₁ : ProperOn ends s c₁ := hc.kempeSwap hK₁
  have hA₁ : AgreeAt ends s c c₁ U := agreeAt_kempeSwap_of_disjoint hK₁ (fun v hv h => h hv)
  have hA₁T : AgreeAt ends s c c₁ T₀ := hA₁.mono hTU
  have hS₁ : SameOn ends s c c₁ α₀ (δ n) :=
    sameOn_kempeSwap _ hαα₀.symm hηα₀.symm hαδ.symm hηδ.symm
  have hEUall : ∀ i ≤ n, ExitUniq ends s e k i := fun i hi =>
    exitUniq_of_noBad hloop hdeg hno he i (hNB.mono hi)
  have hst₁ : stage ends s c₁ e α₀ δ n = T₀ :=
    stage_eq_of_agree_adm hc hloop hadm (fun i hi => hEUall i hi.le) hA₁T n le_rfl
  have hadm₁ : Adm ends s e c₁ α₀ n := hadm.of_agreeAt hA₁T
  have hP₁ : IsChainPath ends s c₁ η β P Q MP := by
    have := hP.swap_compl hK₁ (hP.out_of_tail (fun l _ h2 => hPout l h2))
    rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hαβ.symm hηβ.symm] at this
  have hmiss₁ : ∀ x, x ∉ U → MissAB ends s c α β x → MissAB ends s c₁ η β x := by
    intro x hx hm
    have := hm.swap_compl hK₁ hx
    rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hαβ.symm hηβ.symm] at this
  have hcmp : ∀ i, kempeSwap ends c α β (pathSet P MP) i =
      kempeSwap ends c₁ η β (pathSet P MP) i ∨
      ((kempeSwap ends c α β (pathSet P MP) i = α ∨ kempeSwap ends c α β (pathSet P MP) i = η) ∧
        (kempeSwap ends c₁ η β (pathSet P MP) i = α ∨
          kempeSwap ends c₁ η β (pathSet P MP) i = η)) := by
    intro i
    by_cases h1 : (ends i).1 ∈ pathSet P MP
    · have h1U : (ends i).1 ∈ {v | v ∉ U} := by
        obtain ⟨l, hl, hl'⟩ := h1
        exact hl' ▸ hPout l hl
      by_cases hia : c i = α
      · left
        have hc₁i : c₁ i = η := by
          show kempeSwap ends c α η {v | v ∉ U} i = η
          rw [kempeSwap_mem_or (Or.inl hia), if_pos h1U, hia, Equiv.swap_apply_left]
        rw [kempeSwap_mem_or (Or.inl hia), if_pos h1, hia, Equiv.swap_apply_left,
          kempeSwap_mem_or (Or.inl hc₁i), if_pos h1, hc₁i, Equiv.swap_apply_left]
      by_cases hib : c i = β
      · right
        have hc₁i : c₁ i = β :=
          (kempeSwap_eq_of_ne (by rw [hib]; exact hαβ.symm) (by rw [hib]; exact hηβ.symm)).trans hib
        refine ⟨Or.inl ?_, Or.inr ?_⟩
        · rw [kempeSwap_mem_or (Or.inr hib), if_pos h1, hib, Equiv.swap_apply_right]
        · rw [kempeSwap_mem_or (Or.inr hc₁i), if_pos h1, hc₁i, Equiv.swap_apply_right]
      by_cases hie : c i = η
      · right
        have hc₁i : c₁ i = α := by
          show kempeSwap ends c α η {v | v ∉ U} i = α
          rw [kempeSwap_mem_or (Or.inr hie), if_pos h1U, hie, Equiv.swap_apply_right]
        refine ⟨Or.inr ?_, Or.inl ?_⟩
        · exact (kempeSwap_eq_of_ne hia hib).trans hie
        · exact (kempeSwap_eq_of_ne (by rw [hc₁i]; exact hηα.symm) (by rw [hc₁i]; exact hαβ)).trans
            hc₁i
      · left
        have hc₁i : c₁ i = c i := kempeSwap_eq_of_ne hia hie
        rw [kempeSwap_eq_of_ne hia hib, kempeSwap_eq_of_ne (by rw [hc₁i]; exact hie)
          (by rw [hc₁i]; exact hib), hc₁i]
    · rw [kempeSwap_of_first_notMem h1, kempeSwap_of_first_notMem h1]
      by_cases hch : c₁ i = c i
      · exact Or.inl hch.symm
      · obtain ⟨h1', h2', -⟩ := kempeSwap_ne_cases hch
        exact Or.inr ⟨h1', h2'⟩
  have hS' : SameOn ends s (kempeSwap ends c α β (pathSet P MP))
      (kempeSwap ends c₁ η β (pathSet P MP)) α₀ (δ n) := by
    intro i _ hcol
    rcases hcmp i with h' | ⟨h1, h2⟩
    · exact h'
    · exfalso
      rcases hcol with h' | h' | h' | h'
      · rcases h1 with h'' | h''
        · exact hαα₀ (h''.symm.trans h')
        · exact hηα₀ (h''.symm.trans h')
      · rcases h1 with h'' | h''
        · exact hαδ (h''.symm.trans h')
        · exact hηδ (h''.symm.trans h')
      · rcases h2 with h'' | h''
        · exact hαα₀ (h''.symm.trans h')
        · exact hηα₀ (h''.symm.trans h')
      · rcases h2 with h'' | h''
        · exact hαδ (h''.symm.trans h')
        · exact hηδ (h''.symm.trans h')
  exact a3_stage (c := c₁) (α := η) (β := β) hloop hdeg hno he hNB le_rfl hc₁ hadm₁
    ⟨z₀, by rw [hst₁]; exact hz₀, (hA₁T.misses_iff hz₀ α₀).mp hz₀α⟩
    (by rw [hst₁]; exact fun x hx h' => hnoδT x hx ((hA₁T.misses_iff hx _).mpr h'))
    ⟨w, by rw [hst₁]; exact hwT, (hA₁T.misses_iff hwT η).mp hwη⟩ hηα₀ hP₁ hM1
    (hmiss₁ _ (hPout 0 (Nat.zero_le _)) hP0) (hmiss₁ _ (hPout MP le_rfl) hPM)
    (by rw [hst₁]; exact hPT) (by rw [hst₁]; exact hE.of_sameOn hS₁)
    (by rw [hst₁]; exact hE'.of_sameOn hS')
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}
theorem IsExit.last_edge {α β : Fin k} {X : Finset V} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hE : IsExit ends s c α β X x g m) :
    g m ∈ s ∧ Incident ends (g m) (x m) ∧ (c (g m) = α ∨ c (g m) = β) :=
  ⟨hE.path.mem m hE.one_le le_rfl, (hE.path.joins m hE.one_le le_rfl).incident_left,
    hE.path.col m hE.one_le le_rfl⟩
theorem exists_third_exit [Fintype ι] (hc : ProperOn ends s c)
    (hloop : ∀ i, (ends i).1 ≠ (ends i).2) {T : Finset V} (hcl : Closed ends s c T)
    (hel : Elementary ends s c T) {α β : Fin k} {z : V} (hz : z ∈ T) (hzα : Misses ends s c z α)
    {x₁ x₂ : ℕ → V} {g₁ g₂ : ℕ → ι} {m₁ m₂ : ℕ} (hE₁ : IsExit ends s c α β T x₁ g₁ m₁)
    (hE₂ : IsExit ends s c α β T x₂ g₂ m₂) (hne : x₁ m₁ ≠ x₂ m₂) :
    ∃ (x₃ : ℕ → V) (g₃ : ℕ → ι) (m₃ : ℕ), IsExit ends s c α β T x₃ g₃ m₃ ∧ x₃ m₃ ≠ x₁ m₁ ∧
      x₃ m₃ ≠ x₂ m₂ := by
  have hb₁ := hE₁.first_colour hcl ⟨z, hz, hzα⟩
  have hβT : ∀ v ∈ T, ¬ Misses ends s c v β := by
    intro v hv hm
    have hJ := hE₁.path.joins 1 le_rfl hE₁.one_le
    simp only [Nat.sub_self] at hJ
    have hb : IsBoundary ends T (g₁ 1) := hJ.symm.isBoundary hE₁.start (hE₁.out 1 le_rfl hE₁.one_le)
    exact hcl _ (hE₁.path.mem 1 le_rfl hE₁.one_le) hb v hv (by rw [hb₁]; exact hm)
  have hαβ : α ≠ β := fun h => hβT z hz (h ▸ hzα)
  have inT : ∀ v ∈ T, MissAB ends s c α β v → v = z := by
    intro v hv hm
    rcases hm with hm | hm
    · by_contra hvz
      exact hel v hv z hz hvz α hm hzα
    · exact absurd hm (hβT v hv)
  have ha₁ : x₁ m₁ ∉ T := hE₁.out m₁ hE₁.one_le le_rfl
  have ha₂ : x₂ m₂ ∉ T := hE₂.out m₂ hE₂.one_le le_rfl
  have hr₁ : (kempeGraph ends s c α β).Reachable (x₁ 0) (x₁ m₁) := hE₁.path.reachable m₁ le_rfl
  have hr₂ : (kempeGraph ends s c α β).Reachable (x₂ 0) (x₂ m₂) := hE₂.path.reachable m₂ le_rfl
  have hzMiss : MissAB ends s c α β z := Or.inl hzα
  have hza₁ : z ≠ x₁ m₁ := fun h => ha₁ (h ▸ hz)
  have hza₂ : z ≠ x₂ m₂ := fun h => ha₂ (h ▸ hz)
  have three : (kempeGraph ends s c α β).Reachable z (x₁ m₁) →
      (kempeGraph ends s c α β).Reachable z (x₂ m₂) → False := fun h1 h2 =>
    not_three_missing_in_chain hc hza₁ hza₂ hne hzMiss hE₁.last hE₂.last h1 h2
  have mk : ∀ {w v : V}, (kempeGraph ends s c α β).Reachable w v → v ∈ T → w ∉ T →
      MissAB ends s c α β w → w ≠ x₁ m₁ → w ≠ x₂ m₂ →
      ∃ (x₃ : ℕ → V) (g₃ : ℕ → ι) (m₃ : ℕ), IsExit ends s c α β T x₃ g₃ m₃ ∧ x₃ m₃ ≠ x₁ m₁ ∧
        x₃ m₃ ≠ x₂ m₂ := by
    intro w v hr hv hw hwm h1 h2
    obtain ⟨x, g, m, hE, hxm⟩ := exists_exit_of_reachable hr hv hw hwm
    exact ⟨x, g, m, hE, hxm ▸ h1, hxm ▸ h2⟩
  obtain ⟨hi₂, hI₂, hc₂⟩ := hE₂.last_edge
  obtain ⟨w₂, hw₂a, hw₂m, hr₂w⟩ := exists_other_end hc hloop hαβ hE₂.last hi₂ hI₂ hc₂
  by_cases hw₂T : w₂ ∈ T
  · have hw₂z : w₂ = z := inT w₂ hw₂T hw₂m
    rw [hw₂z] at hr₂w
    obtain ⟨hi₁, hI₁, hc₁⟩ := hE₁.last_edge
    obtain ⟨w₁, hw₁a, hw₁m, hr₁w⟩ := exists_other_end hc hloop hαβ hE₁.last hi₁ hI₁ hc₁
    by_cases hw₁T : w₁ ∈ T
    · have hw₁z : w₁ = z := inT w₁ hw₁T hw₁m
      rw [hw₁z] at hr₁w
      exact (three hr₁w.symm hr₂w.symm).elim
    · refine mk (hr₁w.symm.trans hr₁.symm) hE₁.start hw₁T hw₁m hw₁a (fun h => ?_)
      rw [h] at hr₁w
      exact three (hr₂w.symm.trans hr₁w.symm) hr₂w.symm
  · by_cases hw₂a₁ : w₂ = x₁ m₁
    · rw [hw₂a₁] at hr₂w
      have hzβ : ∃ i ∈ s, Incident ends i z ∧ c i = β := by
        have h := hβT z hz
        unfold Misses at h
        push Not at h
        exact h
      obtain ⟨i₀, hi₀, hI₀, hc₀⟩ := hzβ
      obtain ⟨w, hwz, hwm, hrz⟩ := exists_other_end hc hloop hαβ hzMiss hi₀ hI₀ (Or.inr hc₀)
      have hwT : w ∉ T := fun h => hwz (inT w h hwm)
      refine mk hrz.symm hz hwT hwm (fun h => ?_) (fun h => ?_)
      · rw [h] at hrz
        exact three hrz (hrz.trans hr₂w.symm)
      · rw [h] at hrz
        exact three (hrz.trans hr₂w) hrz
    · exact mk (hr₂w.symm.trans hr₂.symm) hE₂.start hw₂T hw₂m hw₂a₁ hw₂a
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
theorem IsExit.notMissing_snd {α β : Fin k} {X : Finset V} (hcl : Closed ends s c X)
    (hα : ∃ v ∈ X, Misses ends s c v α) {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hE : IsExit ends s c α β X x g m) : ∀ v ∈ X, ¬ Misses ends s c v β := by
  intro v hv hm
  have hb₁ := hE.first_colour hcl hα
  have hJ := hE.path.joins 1 le_rfl hE.one_le
  simp only [Nat.sub_self] at hJ
  have hb : IsBoundary ends X (g 1) := hJ.symm.isBoundary hE.start (hE.out 1 le_rfl hE.one_le)
  exact hcl _ (hE.path.mem 1 le_rfl hE.one_le) hb v hv (by rw [hb₁]; exact hm)
theorem IsExit.of_subset {α β : Fin k} {X Y : Finset V} (hXY : X ⊆ Y) {x : ℕ → V} {g : ℕ → ι}
    {m : ℕ} (hE : IsExit ends s c α β Y x g m) (h0 : x 0 ∈ X) : IsExit ends s c α β X x g m :=
  ⟨hE.one_le, hE.path, h0, fun l h1 h2 h => hE.out l h1 h2 (hXY h), hE.last⟩
variable {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}
theorem level_exits_not_both_in_stage [Fintype ι] (hc : ProperOn ends s c)
    (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (hL : IsLevels ends s c e α₀ δ n L w m) (hadm : Adm ends s e c α₀ n)
    (hEU : ∀ i < n, ExitUniq ends s e k i) (hEUn : ExitUniq ends s e k n)
    {α β : Fin k} {z : V} (hz : z ∈ L m) (hzα : Misses ends s c z α)
    {x₁ x₂ : ℕ → V} {g₁ g₂ : ℕ → ι} {m₁ m₂ : ℕ} (hE₁ : IsExit ends s c α β (L m) x₁ g₁ m₁)
    (hE₂ : IsExit ends s c α β (L m) x₂ g₂ m₂) (hne : x₁ m₁ ≠ x₂ m₂)
    (h₁ : x₁ 0 ∈ stage ends s c e α₀ δ n) (h₂ : x₂ 0 ∈ stage ends s c e α₀ δ n) : False := by
  have hcl := hL.closed le_rfl
  have hTL := hL.stage_subset m le_rfl
  have hβ := hE₁.notMissing_snd hcl ⟨z, hz, hzα⟩
  have hαβ : α ≠ β := fun h => hβ z hz (h ▸ hzα)
  set u := (ends e).1 with hudef
  have hu : u ∈ stage ends s c e α₀ δ n := endsSet_subset_stage n (by simp [endsSet, hudef])
  obtain ⟨γ, hγ⟩ := exists_misses hdeg s c u
  have hγβ : γ ≠ β := fun h => hβ u (hTL hu) (h ▸ hγ)
  have hK : KempeClosed ends s c α γ {v | v ∉ L m} := hcl.kempeClosed_compl hz (hTL hu) hzα hγ
  set c' := kempeSwap ends c α γ {v | v ∉ L m} with hc'def
  have hc' : ProperOn ends s c' := hc.kempeSwap hK
  have hAg : AgreeAt ends s c c' (L m) := agreeAt_kempeSwap_of_disjoint hK fun v hv h => h hv
  have hAgT : AgreeAt ends s c c' (stage ends s c e α₀ δ n) := hAg.mono hTL
  have hst : stage ends s c' e α₀ δ n = stage ends s c e α₀ δ n :=
    stage_eq_of_agree_adm hc hloop hadm hEU hAgT n le_rfl
  have hadm' : Adm ends s e c' α₀ n := hadm.of_agreeAt hAgT
  have hE₁' := hE₁.swap_out hcl hz hzα (hTL hu) hγ hαβ hγβ
  have hE₂' := hE₂.swap_out hcl hz hzα (hTL hu) hγ hαβ hγβ
  have hγ' : Misses ends s c' u γ := (hAg.misses_iff (hTL hu) γ).mp hγ
  have hF₁ : IsExit ends s c' γ β (stage ends s c' e α₀ δ n) x₁ g₁ m₁ := by
    rw [hst]; exact hE₁'.of_subset hTL h₁
  have hF₂ : IsExit ends s c' γ β (stage ends s c' e α₀ δ n) x₂ g₂ m₂ := by
    rw [hst]; exact hE₂'.of_subset hTL h₂
  exact hne (hEUn c' α₀ δ hc' hadm' γ β ⟨u, by rw [hst]; exact hu, hγ'⟩ _ _ _ _ _ _ hF₁ hF₂)
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {α₀ : Fin k}
def EarsIn (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (α d : Fin k) (T Z : Finset V) :
    Prop :=
  ∀ (x : ℕ → V) (g : ℕ → ι) (M : ℕ), IsChainPath ends s c α d x g M → 1 ≤ M → x 0 ∈ T →
    x M ∈ T → (∀ l, 0 < l → l < M → x l ∉ T) → ∀ l ≤ M, x l ∈ Z
def AgreeCols (ends : ι → V × V) (s : Finset ι) (c c' : ι → Fin k) (Z : Finset V) (a b : Fin k) :
    Prop :=
  ∀ i ∈ s, (ends i).1 ∈ Z → (ends i).2 ∈ Z → (c i = a ∨ c i = b) → c i = c' i
theorem AgreeIn.cols {c' : ι → Fin k} {Z : Finset V} (h : AgreeIn ends s c c' Z) (a b : Fin k) :
    AgreeCols ends s c c' Z a b := fun i hi h1 h2 _ => h i hi h1 h2
theorem IsChainPath.of_agreeCols {c' : ι → Fin k} {Z : Finset V} {a b : Fin k}
    (hAg : AgreeCols ends s c c' Z a b) {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c a b x g m) (hZ : ∀ l ≤ m, x l ∈ Z) :
    IsChainPath ends s c' a b x g m where
  inj := hP.inj
  mem := hP.mem
  col l h1 h2 := by
    have hJ := hP.joins l h1 h2
    have hcol := hP.col l h1 h2
    have hci : c (g l) = c' (g l) := by
      rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact hAg _ (hP.mem l h1 h2) (e1 ▸ hZ l h2) (e2 ▸ hZ (l - 1) (by omega)) hcol
      · exact hAg _ (hP.mem l h1 h2) (e1 ▸ hZ (l - 1) (by omega)) (e2 ▸ hZ l h2) hcol
    rw [← hci]; exact hcol
  joins := hP.joins
theorem earsIn_of_closed {d : Fin k} {T Z : Finset V} (hTZ : T ⊆ Z) (hZ : Closed ends s c Z)
    {u v : V} (hu : u ∈ Z) (hv : v ∈ Z) (huα : Misses ends s c u α₀) (hvd : Misses ends s c v d) :
    EarsIn ends s c α₀ d T Z := by
  intro x g M hP _ h0 _ _ l hl
  have hK : KempeClosed ends s c α₀ d {w | w ∈ Z} := hZ.kempeClosed hu hv huα hvd
  exact (hP.mem_iff_of_closed hK l hl).mpr (hTZ h0)
theorem exitStart_of_earsIn (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {c' : ι → Fin k} (hc' : ProperOn ends s c') {d : Fin k} {T Z : Finset V}
    (hcl : Closed ends s c T) (hcl' : Closed ends s c' T) (hαT : ∃ z ∈ T, Misses ends s c z α₀)
    (hαd : α₀ ≠ d) (hAgT : AgreeAt ends s c c' T) (hAgZ : AgreeCols ends s c c' Z α₀ d)
    (hears : EarsIn ends s c α₀ d T Z) :
    ∀ (y : ℕ → V) (h : ℕ → ι) (M : ℕ), IsExit ends s c' α₀ d T y h M →
      ∃ (y₁ : ℕ → V) (h₁ : ℕ → ι) (M₁ : ℕ), IsExit ends s c α₀ d T y₁ h₁ M₁ ∧ y₁ 0 = y 0 := by
  intro y h M hE
  obtain ⟨z, hz, hzα⟩ := hαT
  have hzα' : Misses ends s c' z α₀ := (hAgT.misses_iff hz α₀).mp hzα
  have hJ1 := hE.path.joins 1 le_rfl hE.one_le
  simp only [Nat.sub_self] at hJ1
  have hb1 : IsBoundary ends T (h 1) := hJ1.symm.isBoundary hE.start (hE.out 1 le_rfl hE.one_le)
  have hmem := hE.path.mem 1 le_rfl hE.one_le
  have hcol' : c' (h 1) = d := by
    rcases hE.path.col 1 le_rfl hE.one_le with h' | h'
    · exact absurd (h' ▸ hzα') (hcl' _ hmem hb1 z hz)
    · exact h'
  have hcol : c (h 1) = d := by
    rw [hAgT _ hmem _ hE.start hJ1.symm.incident_left]; exact hcol'
  have hαX : ∀ i ∈ s, IsBoundary ends T i → c i ≠ α₀ := fun i hi hb hci =>
    hcl i hi hb z hz (hci ▸ hzα)
  obtain ⟨x, g, M', hQ, hM'1, hx0, hg1, hcase⟩ :=
    exit_or_return (c := c) hc hloop hαd hαX hE.start hmem hb1 hJ1.symm.incident_left hcol
  rcases hcase with ⟨hxT, hxint⟩ | hE₁
  · exfalso
    have hZ := hears x g M' hQ hM'1 (hx0 ▸ hE.start) hxT hxint
    have hQ' : IsChainPath ends s c' α₀ d x g M' := hQ.of_agreeCols hAgZ hZ
    have hM'2 : 2 ≤ M' := by
      by_contra hlt
      obtain rfl : M' = 1 := by omega
      have hJx := hQ.joins 1 le_rfl le_rfl
      simp only [Nat.sub_self] at hJx
      rw [hx0, hg1] at hJx
      have hxy : x 1 = y 1 := hJx.symm.eq_right hJ1.symm
      exact hE.out 1 le_rfl hE.one_le (hxy ▸ hxT)
    exact not_ear_exit hc' hcl' ⟨z, hz, hzα'⟩ hQ' hM'2 (hx0 ▸ hE.start) hxT hxint hE hx0.symm
  · exact ⟨x, g, M', hE₁, hx0⟩
variable {e : ι} {δ : ℕ → Fin k} {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}
theorem IsLevels.swap_out' (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hL : IsLevels ends s c e α₀ δ n L w m) (hadm : Adm ends s e c α₀ n)
    (hEU : ∀ i < n, ExitUniq ends s e k i)
    (hαT : ∃ z ∈ stage ends s c e α₀ δ n, Misses ends s c z α₀) (hαδ : α₀ ≠ δ n)
    {α γ : Fin k} {z₁ z₂ : V} (hz₁ : z₁ ∈ L m) (hz₂ : z₂ ∈ L m) (hα : Misses ends s c z₁ α)
    (hγ : Misses ends s c z₂ γ) (h1 : α₀ ≠ α) (h2 : α₀ ≠ γ) :
    IsLevels ends s (kempeSwap ends c α γ {u | u ∉ L m}) e α₀ δ n L w m ∧
      stage ends s (kempeSwap ends c α γ {u | u ∉ L m}) e α₀ δ n = stage ends s c e α₀ δ n := by
  by_cases hδ : ∃ v ∈ L m, Misses ends s c v (δ n)
  · obtain ⟨v, hv, hvδ⟩ := hδ
    have hTL := hL.stage_subset m le_rfl
    have hK : KempeClosed ends s c α γ {u | u ∉ L m} :=
      (hL.closed le_rfl).kempeClosed_compl hz₁ hz₂ hα hγ
    set c' := kempeSwap ends c α γ {u | u ∉ L m} with hc'def
    have hc' : ProperOn ends s c' := hc.kempeSwap hK
    have hAg : AgreeAt ends s c c' (L m) := agreeAt_kempeSwap_of_disjoint hK fun v hv h => h hv
    have hst : stage ends s c' e α₀ δ n = stage ends s c e α₀ δ n :=
      stage_eq_of_agree_adm hc hloop hadm hEU (hAg.mono hTL) n le_rfl
    obtain ⟨z₀, hz₀, hz₀α⟩ := hαT
    refine ⟨hL.of_agree hc hloop hc' hst hAg ⟨z₀, hz₀, hz₀α⟩ hαδ ?_, hst⟩
    exact exitStart_of_earsIn hc hloop hc' (stage_closed n) (by rw [← hst]; exact stage_closed n)
      ⟨z₀, hz₀, hz₀α⟩ hαδ (hAg.mono hTL) (hAg.agreeIn.cols _ _)
      (earsIn_of_closed hTL (hL.closed le_rfl) (hTL hz₀) hv hz₀α hvδ)
  · push Not at hδ
    exact hL.swap_out hc hloop hadm hEU hαT hαδ hz₁ hz₂ hα hγ h1 h2
      (fun h => hδ z₁ hz₁ (h ▸ hα)) (fun h => hδ z₂ hz₂ (h ▸ hγ))
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {n : ℕ} {L : ℕ → Finset V}
  {w : ℕ → V} {m : ℕ}
theorem Adm.lower {j i : ℕ} (h : Adm ends s e c α₀ (j + 1)) : Adm ends s e c α₀ i :=
  Or.inr (h.resolve_left (by omega))
theorem Adm.of_agreeAt' {c' : ι → Fin k} {N M : ℕ} (hadm : Adm ends s e c α₀ N)
    (hA : AgreeAt ends s c c' (stage ends s c e α₀ δ M)) : Adm ends s e c' α₀ N := by
  rcases hadm with h | ⟨hα, h7⟩
  · exact Or.inl h
  have hends : endsSet ends e ⊆ stage ends s c e α₀ δ M := endsSet_subset_stage M
  refine Or.inr ⟨?_, ?_⟩
  · rcases hα with h | h
    · exact Or.inl ((hA.misses_iff (hends (by simp [endsSet])) α₀).mp h)
    · exact Or.inr ((hA.misses_iff (hends (by simp [endsSet])) α₀).mp h)
  · rw [clo_congr (stage_closed 0) (endsSet_subset_stage 0)
      (hA.mono (stage_mono (Nat.zero_le M)))]
    exact h7
theorem IsLevels.trunc (hL : IsLevels ends s c e α₀ δ n L w m) {m' : ℕ} (hm : m' ≤ m) :
    IsLevels ends s c e α₀ δ n L w m' :=
  ⟨hL.1, fun i hi => hL.2 i (by omega)⟩
theorem SameOn.trans {c₁ c₂ : ι → Fin k} {a b : Fin k} (h₁ : SameOn ends s c c₁ a b)
    (h₂ : SameOn ends s c₁ c₂ a b) : SameOn ends s c c₂ a b := by
  intro i hi hcol
  rcases hcol with h | h | h | h
  · have e1 := h₁ i hi (Or.inl h)
    exact e1.trans (h₂ i hi (Or.inl (e1 ▸ h)))
  · have e1 := h₁ i hi (Or.inr (Or.inl h))
    exact e1.trans (h₂ i hi (Or.inr (Or.inl (e1 ▸ h))))
  · have e2 := h₂ i hi (Or.inr (Or.inr (Or.inl h)))
    exact (h₁ i hi (Or.inr (Or.inr (Or.inl (e2.trans h))))).trans e2
  · have e2 := h₂ i hi (Or.inr (Or.inr (Or.inr h)))
    exact (h₁ i hi (Or.inr (Or.inr (Or.inr (e2.trans h))))).trans e2
set_option maxHeartbeats 1600000 in
theorem level_caseI [Fintype ι] (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hL : IsLevels ends s c e α₀ δ n L w m) (hadm : Adm ends s e c α₀ (n + 1))
    (hEU : ∀ i < n, ExitUniq ends s e k i)
    (hαT : ∃ z ∈ stage ends s c e α₀ δ n, Misses ends s c z α₀) (hαδ : α₀ ≠ δ n)
    (hel : Elementary ends s c (L m))
    {α β : Fin k} (hα₀α : α₀ ≠ α) (hβδ : β ≠ δ n) {z : V} (hz : z ∈ L m)
    (hzα : Misses ends s c z α)
    {x₁ x₂ x₃ : ℕ → V} {g₁ g₂ g₃ : ℕ → ι} {m₁ m₂ m₃ : ℕ}
    (hE₁ : IsExit ends s c α β (L m) x₁ g₁ m₁) (hE₂ : IsExit ends s c α β (L m) x₂ g₂ m₂)
    (hE₃ : IsExit ends s c α β (L m) x₃ g₃ m₃) (h12 : x₁ m₁ ≠ x₂ m₂) (h13 : x₁ m₁ ≠ x₃ m₃)
    (h23 : x₂ m₂ ≠ x₃ m₃) {i₃ r₃ : ℕ} (hi₃ : i₃ < m) (hb₃i : x₃ 0 ∉ L i₃)
    (hb₃ : x₃ 0 ∈ layer ends s c (insert (w i₃) (L i₃)) r₃)
    (hb₃min : ∀ r' < r₃, x₃ 0 ∉ layer ends s c (insert (w i₃) (L i₃)) r')
    (hb₁ : x₁ 0 ∈ layer ends s c (insert (w i₃) (L i₃)) r₃)
    (hb₂ : x₂ 0 ∈ layer ends s c (insert (w i₃) (L i₃)) r₃)
    (helLev : ∀ σ' : ι → Fin k, ProperOn ends s σ' → Adm ends s e σ' α₀ (n + 1) → ∀ L' w',
      IsLevels ends s σ' e α₀ δ n L' w' (i₃ + 1) → Elementary ends s σ' (L' (i₃ + 1)))
    {γ : Fin k} (hγ : Misses ends s c (x₃ 0) γ) :
    ∃ σ : ι → Fin k, ProperOn ends s σ ∧ Adm ends s e σ α₀ (n + 1) ∧
      stage ends s σ e α₀ δ n = stage ends s c e α₀ δ n ∧
      IsLevels ends s σ e α₀ δ n
        (fun j => if j ≤ i₃ then L j else clo ends s σ (insert (w i₃) (L i₃))) w (i₃ + 1) ∧
      layer ends s σ (insert (w i₃) (L i₃)) r₃ = layer ends s c (insert (w i₃) (L i₃)) r₃ ∧
      (∀ v ∈ L m, v ≠ x₃ 0 → ∀ d, Misses ends s c v d ↔ Misses ends s σ v d) ∧
      x₃ 0 ∈ clo ends s σ (insert (w i₃) (L i₃)) ∧ Misses ends s σ (x₃ 0) β ∧ β ≠ α₀ ∧
      ∃ (y₁ y₂ y₃ : ℕ → V) (h₁ h₂ h₃ : ℕ → ι) (M₁ M₂ M₃ : ℕ),
        IsExit ends s σ β γ (clo ends s σ (insert (w i₃) (L i₃))) y₁ h₁ M₁ ∧
        IsExit ends s σ β γ (clo ends s σ (insert (w i₃) (L i₃))) y₂ h₂ M₂ ∧
        IsExit ends s σ β γ (clo ends s σ (insert (w i₃) (L i₃))) y₃ h₃ M₃ ∧
        y₁ M₁ = x₁ m₁ ∧ y₂ M₂ = x₂ m₂ ∧ y₃ M₃ = x₃ m₃ ∧ M₁ + M₂ + M₃ < m₁ + m₂ + m₃ ∧
        y₁ 0 ∉ layer ends s c (insert (w i₃) (L i₃)) r₃ ∧
        y₂ 0 ∉ layer ends s c (insert (w i₃) (L i₃)) r₃ := by
  set T := stage ends s c e α₀ δ n with hTdef
  set W := insert (w i₃) (L i₃) with hWdef
  have hTL : T ⊆ L m := hL.stage_subset m le_rfl
  have hcl : Closed ends s c (L m) := hL.closed le_rfl
  have hLi : L i₃ ⊆ L m := hL.mono hi₃.le le_rfl
  have hLsucc : L (i₃ + 1) = clo ends s c W := (hL.2 i₃ hi₃).2
  have hWL : ∀ r, layer ends s c W r ⊆ L m := fun r =>
    (layer_subset_clo W r).trans (hLsucc ▸ hL.mono (by omega) le_rfl)
  have hβ : ∀ v ∈ L m, ¬ Misses ends s c v β := hE₁.notMissing_snd hcl ⟨z, hz, hzα⟩
  have hb₃L : x₃ 0 ∈ L m := hE₃.start
  have hγβ : γ ≠ β := fun h => hβ _ hb₃L (h ▸ hγ)
  have hαβ : α ≠ β := fun h => hβ z hz (h ▸ hzα)
  have hβα₀ : β ≠ α₀ := by
    obtain ⟨z₀, hz₀, hz₀α⟩ := hαT
    exact fun h => hβ z₀ (hTL hz₀) (h ▸ hz₀α)
  have hb₃T : x₃ 0 ∉ T := fun h => hb₃i (hL.stage_subset i₃ hi₃.le h)
  have hγα₀ : α₀ ≠ γ := by
    intro h
    obtain ⟨z₀, hz₀, hz₀α⟩ := hαT
    exact hel z₀ (hTL hz₀) _ hb₃L (fun h' => hb₃T (h' ▸ hz₀)) α₀ hz₀α (h ▸ hγ)
  have eqEnd : ∀ {y y' : ℕ → V} {h h' : ℕ → ι} {M M' : ℕ}, IsExit ends s c α β (L m) y h M →
      IsExit ends s c α β (L m) y' h' M' → y 0 = y' 0 → y M = y' M' := fun hE hE' h0 =>
    hE.eq_end_of_eq_start hc hcl ⟨z, hz, hzα⟩ hE' h0
  obtain ⟨hL₁, hst₁⟩ := hL.swap_out' hc hloop hadm.lower hEU hαT hαδ hz hb₃L hzα hγ hα₀α hγα₀
  have hK₁ : KempeClosed ends s c α γ {u | u ∉ L m} := hcl.kempeClosed_compl hz hb₃L hzα hγ
  set c₁ := kempeSwap ends c α γ {u | u ∉ L m} with hc₁def
  have hc₁ : ProperOn ends s c₁ := hc.kempeSwap hK₁
  have hAg₁ : AgreeAt ends s c c₁ (L m) := agreeAt_kempeSwap_of_disjoint hK₁ fun v hv h => h hv
  have hE₁' := hE₁.swap_out hcl hz hzα hb₃L hγ hαβ hγβ
  have hE₂' := hE₂.swap_out hcl hz hzα hb₃L hγ hαβ hγβ
  have hE₃' := hE₃.swap_out hcl hz hzα hb₃L hγ hαβ hγβ
  have hγ₁ : Misses ends s c₁ (x₃ 0) γ := (hAg₁.misses_iff hb₃L γ).mp hγ
  have hK₂ : KempeClosed ends s c₁ γ β (pathSet x₃ m₃) :=
    hE₃'.path.kempeClosed hc₁ hE₃'.one_le (Or.inl hγ₁) hE₃'.last
  set σ := kempeSwap ends c₁ γ β (pathSet x₃ m₃) with hσdef
  have hσ : ProperOn ends s σ := hc₁.kempeSwap hK₂
  have pathL : ∀ v ∈ L m, v ∈ pathSet x₃ m₃ → v = x₃ 0 := by
    intro v hv hvP
    obtain ⟨l, hl, rfl⟩ := mem_pathSet.mp hvP
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · rfl
    · exact absurd hv (hE₃.out l hl0 hl)
  have hx0P : x₃ 0 ∈ pathSet x₃ m₃ := mem_pathSet.mpr ⟨0, Nat.zero_le _, rfl⟩
  have hAg₂ : AgreeAt ends s c₁ σ ((L m).erase (x₃ 0)) := by
    intro i hi v hv hI
    obtain ⟨hvx, hvL⟩ := mem_erase.mp hv
    by_cases hcol : c₁ i = γ ∨ c₁ i = β
    · by_cases h1 : (ends i).1 ∈ pathSet x₃ m₃
      · exfalso
        have h2 := (hK₂ i hi hcol).mp h1
        have hvP : v ∈ pathSet x₃ m₃ := by
          rcases hI with h | h
          · exact h ▸ h1
          · exact h ▸ h2
        exact hvx (pathL v hvL hvP)
      · exact (kempeSwap_of_first_notMem h1).symm
    · push Not at hcol
      exact (kempeSwap_eq_of_ne hcol.1 hcol.2).symm
  have hAgIn₂ : AgreeIn ends s c₁ σ (L m) := by
    intro i hi h1 h2
    by_cases hcol : c₁ i = γ ∨ c₁ i = β
    · by_cases hP1 : (ends i).1 ∈ pathSet x₃ m₃
      · exfalso
        have hP2 := (hK₂ i hi hcol).mp hP1
        exact hloop i ((pathL _ h1 hP1).trans (pathL _ h2 hP2).symm)
      · exact (kempeSwap_of_first_notMem hP1).symm
    · push Not at hcol
      exact (kempeSwap_eq_of_ne hcol.1 hcol.2).symm
  have agZ : ∀ Z : Finset V, Z ⊆ L m → x₃ 0 ∉ Z → AgreeAt ends s c σ Z := fun Z hZ hxZ =>
    hAg₁.trans hAg₂ Z hZ (fun v hv => mem_erase.mpr ⟨fun h => hxZ (h ▸ hv), hZ hv⟩)
  have hAgT : AgreeAt ends s c σ T := agZ T hTL hb₃T
  have hstσ : stage ends s σ e α₀ δ n = T := stage_eq_of_agree_adm hc hloop hadm.lower hEU hAgT n le_rfl
  have hadmσ : Adm ends s e σ α₀ (n + 1) := hadm.of_agreeAt' hAgT
  have hclT' : Closed ends s σ T := by rw [← hstσ]; exact stage_closed n
  have hEx : ∀ (y : ℕ → V) (h : ℕ → ι) (M : ℕ), IsExit ends s σ α₀ (δ n) T y h M →
      ∃ (y₁ : ℕ → V) (h₁ : ℕ → ι) (M₁ : ℕ), IsExit ends s c α₀ (δ n) T y₁ h₁ M₁ ∧
        y₁ 0 = y 0 := by
    by_cases hδ : ∃ v ∈ L m, Misses ends s c v (δ n)
    · obtain ⟨v, hv, hvδ⟩ := hδ
      obtain ⟨z₀, hz₀, hz₀α⟩ := hαT
      exact exitStart_of_earsIn hc hloop hσ (stage_closed n) hclT' ⟨z₀, hz₀, hz₀α⟩ hαδ hAgT
        ((hAg₁.agreeIn.trans hAgIn₂).cols _ _)
        (earsIn_of_closed hTL hcl (hTL hz₀) hv hz₀α hvδ)
    · push Not at hδ
      have hS₁ : SameOn ends s c c₁ α₀ (δ n) :=
        sameOn_kempeSwap _ hα₀α hγα₀ (fun h => hδ z hz (h ▸ hzα))
          (fun h => hδ _ hb₃L (h ▸ hγ))
      have hS₂ : SameOn ends s c₁ σ α₀ (δ n) :=
        sameOn_kempeSwap _ hγα₀ hβα₀.symm (fun h => hδ _ hb₃L (h ▸ hγ)) hβδ.symm
      exact fun y h M hE => ⟨y, h, M, hE.of_sameOn (hS₁.trans hS₂).symm, rfl⟩
  have hLσ : IsLevels ends s σ e α₀ δ n L w i₃ :=
    (hL.trunc hi₃.le).of_agree hc hloop hσ hstσ (agZ _ hLi hb₃i) hαT hαδ hEx
  have hstep : EarStep ends s σ α₀ (δ n) (stage ends s σ e α₀ δ n) (L i₃) (w i₃) := by
    rw [hstσ]
    exact (hL.2 i₃ hi₃).1.of_agree hc hloop hσ (hL.stage_subset i₃ hi₃.le) (stage_closed n)
      hclT' (agZ _ hLi hb₃i) hαT hαδ hEx
  set T' := clo ends s σ W with hT'def
  have hL' : IsLevels ends s σ e α₀ δ n (fun j => if j ≤ i₃ then L j else T') w (i₃ + 1) := by
    refine ⟨by simp only [if_pos (Nat.zero_le _)]; rw [hstσ, hL.1], fun j hj => ?_⟩
    rcases Nat.lt_or_ge j i₃ with hji | hji
    · obtain ⟨hs, he'⟩ := hLσ.2 j hji
      simp only [if_pos hji.le, if_pos (show j + 1 ≤ i₃ by omega)]
      exact ⟨hs, he'⟩
    · obtain rfl : j = i₃ := by omega
      simp only [if_pos le_rfl, if_neg (show ¬ j + 1 ≤ j by omega)]
      exact ⟨hstep, rfl⟩
  have hlay : layer ends s σ W r₃ = layer ends s c W r₃ := by
    rcases Nat.eq_zero_or_pos r₃ with h0 | hr
    · rw [h0]; rfl
    · have hA : AgreeAt ends s c σ (layer ends s c W (r₃ - 1)) :=
        agZ _ (hWL _) (hb₃min _ (by omega))
      exact layer_congr hA r₃ (by omega)
  have hlayT' : layer ends s c W r₃ ⊆ T' := hlay ▸ layer_subset_clo W r₃
  have hb₃T' : x₃ 0 ∈ T' := hlayT' hb₃
  have hb₁T' : x₁ 0 ∈ T' := hlayT' hb₁
  have hb₂T' : x₂ 0 ∈ T' := hlayT' hb₂
  have hβσ : Misses ends s σ (x₃ 0) β := by
    rw [misses_kempeSwap_of_mem_iff hK₂ hx0P, Equiv.swap_apply_right]; exact hγ₁
  have hmissσ : ∀ v ∈ L m, v ≠ x₃ 0 → ∀ d, Misses ends s c v d ↔ Misses ends s σ v d := by
    intro v hv hvx d
    have hA : AgreeAt ends s c σ {v} := agZ {v} (by simpa using hv) (by simpa using hvx.symm)
    exact hA.misses_iff (mem_singleton_self v) d
  have avoid : ∀ {y : ℕ → V} {h : ℕ → ι} {M : ℕ}, IsExit ends s c α β (L m) y h M →
      IsExit ends s c₁ γ β (L m) y h M → y M ≠ x₃ m₃ → ∀ l ≤ M, y l ∉ pathSet x₃ m₃ := by
    intro y h M hE hE' hne l hl hP
    have h0P := (hE'.path.mem_iff_of_closed hK₂ l hl).mp hP
    exact hne (eqEnd hE hE₃ (pathL _ hE.start h0P))
  have hP₁ : IsChainPath ends s σ γ β x₁ g₁ m₁ := hE₁'.path.kempeSwap_same _
  have hP₂ : IsChainPath ends s σ γ β x₂ g₂ m₂ := hE₂'.path.kempeSwap_same _
  have hP₃ : IsChainPath ends s σ γ β x₃ g₃ m₃ := hE₃'.path.kempeSwap_same _
  have ha₁ : MissAB ends s σ γ β (x₁ m₁) := hE₁'.last.kempeSwap hK₂
  have ha₂ : MissAB ends s σ γ β (x₂ m₂) := hE₂'.last.kempeSwap hK₂
  have ha₃ : MissAB ends s σ γ β (x₃ m₃) := hE₃'.last.kempeSwap hK₂
  have helT' : Elementary ends s σ T' := by
    have := helLev σ hσ hadmσ _ w hL'
    simpa using this
  have hclT'' : Closed ends s σ T' := clo_closed W
  have outT : ∀ {y : ℕ → V} {h : ℕ → ι} {M : ℕ}, IsExit ends s c α β (L m) y h M →
      y M ∉ L m := fun hE => hE.out _ hE.one_le le_rfl
  have hnone : x₁ m₁ ∉ T' ∧ x₂ m₂ ∉ T' ∧ x₃ m₃ ∉ T' := by
    have key : ∀ a, a ∈ T' → a ≠ x₃ 0 → MissAB ends s σ γ β a →
        x₁ m₁ ∈ T' ∧ x₂ m₂ ∈ T' ∧ x₃ m₃ ∈ T' := by
      intro a ha hax ham
      rcases ham with haγ | haβ
      · have hK : KempeClosed ends s σ γ β {u | u ∈ T'} :=
          hclT''.kempeClosed ha hb₃T' haγ hβσ
        exact ⟨(hP₁.mem_iff_of_closed hK m₁ le_rfl).mpr hb₁T',
          (hP₂.mem_iff_of_closed hK m₂ le_rfl).mpr hb₂T',
          (hP₃.mem_iff_of_closed hK m₃ le_rfl).mpr hb₃T'⟩
      · exact absurd hβσ (helT' a ha _ hb₃T' hax β haβ)
    have hne₃ : ∀ {y : ℕ → V} {h : ℕ → ι} {M : ℕ}, IsExit ends s c α β (L m) y h M →
        y M ≠ x₃ 0 := fun hE h => outT hE (h ▸ hb₃L)
    have all3 : x₁ m₁ ∈ T' ∧ x₂ m₂ ∈ T' ∧ x₃ m₃ ∈ T' → False := fun ⟨i1, i2, i3⟩ =>
      not_three_missAB helT' i1 i2 i3 h12 h13 h23 ha₁ ha₂ ha₃
    refine ⟨fun h => all3 (key _ h (hne₃ hE₁) ha₁), fun h => all3 (key _ h (hne₃ hE₂) ha₂),
      fun h => all3 (key _ h (hne₃ hE₃) ha₃)⟩
  have second : ∀ {y : ℕ → V} {h : ℕ → ι} {M : ℕ}, IsExit ends s c α β (L m) y h M →
      IsExit ends s c₁ γ β (L m) y h M → y M ≠ x₃ m₃ → y 0 ∈ T' → y 1 ∈ T' := by
    intro y h M hE hE' hne h0
    by_contra hout
    have hJ := hE.path.joins 1 le_rfl hE.one_le
    simp only [Nat.sub_self] at hJ
    have hb : IsBoundary ends T' (h 1) := hJ.symm.isBoundary h0 hout
    have hcolc : c (h 1) = β := hE.first_colour hcl ⟨z, hz, hzα⟩
    have hcol₁ : c₁ (h 1) = β := by
      rw [← hAg₁ _ (hE.path.mem 1 le_rfl hE.one_le) _ hE.start hJ.symm.incident_left]
      exact hcolc
    have hfirst : (ends (h 1)).1 ∉ pathSet x₃ m₃ := by
      rcases hJ with ⟨e1, _⟩ | ⟨e1, _⟩
      · rw [e1]; exact avoid hE hE' hne 1 hE.one_le
      · rw [e1]; exact avoid hE hE' hne 0 (Nat.zero_le _)
    have hcolσ : σ (h 1) = β := by rw [hσdef, kempeSwap_of_first_notMem hfirst, hcol₁]
    exact hclT'' _ (hE.path.mem 1 le_rfl hE.one_le) hb _ hb₃T' (by rw [hcolσ]; exact hβσ)
  have hy₁1 := second hE₁ hE₁' h13 hb₁T'
  have hy₂1 := second hE₂ hE₂' h23 hb₂T'
  obtain ⟨l₁, hl₁, hl₁T, hlast₁, hF₁⟩ := exists_exit_suffix hP₁ hb₁T' hnone.1 ha₁
  obtain ⟨l₂, hl₂, hl₂T, hlast₂, hF₂⟩ := exists_exit_suffix hP₂ hb₂T' hnone.2.1 ha₂
  obtain ⟨l₃, hl₃, -, -, hF₃⟩ := exists_exit_suffix hP₃ hb₃T' hnone.2.2 ha₃
  have hl₁1 : 1 ≤ l₁ := by
    by_contra h0
    exact hlast₁ 1 (by omega) hE₁.one_le hy₁1
  have hl₂1 : 1 ≤ l₂ := by
    by_contra h0
    exact hlast₂ 1 (by omega) hE₂.one_le hy₂1
  have sw : ∀ {x : ℕ → V} {g : ℕ → ι} {M : ℕ}, IsExit ends s σ γ β T' x g M →
      IsExit ends s σ β γ T' x g M := fun hF =>
    ⟨hF.one_le, hF.path.symm, hF.start, hF.out, hF.last.symm⟩
  have e₁ : x₁ (l₁ + (m₁ - l₁)) = x₁ m₁ := by rw [show l₁ + (m₁ - l₁) = m₁ by omega]
  have e₂ : x₂ (l₂ + (m₂ - l₂)) = x₂ m₂ := by rw [show l₂ + (m₂ - l₂) = m₂ by omega]
  have e₃ : x₃ (l₃ + (m₃ - l₃)) = x₃ m₃ := by rw [show l₃ + (m₃ - l₃) = m₃ by omega]
  have outlay : ∀ {y : ℕ → V} {h : ℕ → ι} {M : ℕ}, IsExit ends s c α β (L m) y h M →
      ∀ l, 1 ≤ l → l ≤ M → y l ∉ layer ends s c W r₃ := fun hE l h1 h2 hl =>
    hE.out l h1 h2 (hWL r₃ hl)
  refine ⟨σ, hσ, hadmσ, hstσ, hL', hlay, hmissσ, hb₃T', hβσ, hβα₀, _, _, _, _, _, _,
    m₁ - l₁, m₂ - l₂, m₃ - l₃, sw hF₁, sw hF₂, sw hF₃, e₁, e₂, e₃, by omega, ?_, ?_⟩
  · simpa using outlay hE₁ l₁ hl₁1 hl₁.le
  · simpa using outlay hE₂ l₂ hl₂1 hl₂.le
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {n : ℕ} {L : ℕ → Finset V}
  {w : ℕ → V} {m : ℕ}
set_option maxHeartbeats 1600000 in
theorem level_caseII [Fintype ι] (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hL : IsLevels ends s c e α₀ δ n L w m) (hadm : Adm ends s e c α₀ (n + 1))
    (hEU : ∀ i < n, ExitUniq ends s e k i)
    (hαT : ∃ z ∈ stage ends s c e α₀ δ n, Misses ends s c z α₀) (hαδ : α₀ ≠ δ n)
    (hel : Elementary ends s c (L m))
    {α : Fin k} (hα₀α : α₀ ≠ α) {z : V} (hz : z ∈ L m)
    (hzα : Misses ends s c z α)
    {x₁ x₃ : ℕ → V} {g₁ g₃ : ℕ → ι} {m₁ m₃ : ℕ}
    (hE₁ : IsExit ends s c α (δ n) (L m) x₁ g₁ m₁) (hE₃ : IsExit ends s c α (δ n) (L m) x₃ g₃ m₃)
    (h13 : x₁ m₁ ≠ x₃ m₃) {i₃ r₃ : ℕ} (hi₃ : i₃ < m) (hb₃i : x₃ 0 ∉ L i₃)
    (hb₃ : x₃ 0 ∈ layer ends s c (insert (w i₃) (L i₃)) r₃)
    (hb₃min : ∀ r' < r₃, x₃ 0 ∉ layer ends s c (insert (w i₃) (L i₃)) r')
    (hb₁ : x₁ 0 ∈ layer ends s c (insert (w i₃) (L i₃)) r₃)
    (helLev : ∀ σ' : ι → Fin k, ProperOn ends s σ' → Adm ends s e σ' α₀ (n + 1) → ∀ L' w',
      IsLevels ends s σ' e α₀ δ n L' w' (i₃ + 1) → Elementary ends s σ' (L' (i₃ + 1)))
    {γ : Fin k} (hγ : Misses ends s c (x₃ 0) γ)
    (hEx : ∀ (y : ℕ → V) (h : ℕ → ι) (M : ℕ),
      IsExit ends s (kempeSwap ends (kempeSwap ends c α γ {u | u ∉ L m}) γ (δ n)
        (pathSet x₃ m₃)) α₀ (δ n) (stage ends s c e α₀ δ n) y h M →
      ∃ (y₁ : ℕ → V) (h₁ : ℕ → ι) (M₁ : ℕ),
        IsExit ends s c α₀ (δ n) (stage ends s c e α₀ δ n) y₁ h₁ M₁ ∧ y₁ 0 = y 0) :
    ∃ σ : ι → Fin k, ProperOn ends s σ ∧ Adm ends s e σ α₀ (n + 1) ∧
      stage ends s σ e α₀ δ n = stage ends s c e α₀ δ n ∧
      IsLevels ends s σ e α₀ δ n
        (fun j => if j ≤ i₃ then L j else clo ends s σ (insert (w i₃) (L i₃))) w (i₃ + 1) ∧
      layer ends s σ (insert (w i₃) (L i₃)) r₃ = layer ends s c (insert (w i₃) (L i₃)) r₃ ∧
      (∀ v ∈ L m, v ≠ x₃ 0 → ∀ d, Misses ends s c v d ↔ Misses ends s σ v d) ∧
      x₃ 0 ∈ clo ends s σ (insert (w i₃) (L i₃)) ∧ Misses ends s σ (x₃ 0) (δ n) ∧
      ∃ (y₁ y₃ : ℕ → V) (h₁ h₃ : ℕ → ι) (M₁ M₃ : ℕ),
        IsExit ends s σ (δ n) γ (clo ends s σ (insert (w i₃) (L i₃))) y₁ h₁ M₁ ∧
        IsExit ends s σ (δ n) γ (clo ends s σ (insert (w i₃) (L i₃))) y₃ h₃ M₃ ∧
        y₁ M₁ = x₁ m₁ ∧ y₃ M₃ = x₃ m₃ ∧
        y₁ 0 ∉ layer ends s c (insert (w i₃) (L i₃)) r₃ ∧
        (y₃ 0 = x₃ 0 ∨ y₃ 0 ∉ layer ends s c (insert (w i₃) (L i₃)) r₃) := by
  set T := stage ends s c e α₀ δ n with hTdef
  set W := insert (w i₃) (L i₃) with hWdef
  have hTL : T ⊆ L m := hL.stage_subset m le_rfl
  have hcl : Closed ends s c (L m) := hL.closed le_rfl
  have hLi : L i₃ ⊆ L m := hL.mono hi₃.le le_rfl
  have hLsucc : L (i₃ + 1) = clo ends s c W := (hL.2 i₃ hi₃).2
  have hWL : ∀ r, layer ends s c W r ⊆ L m := fun r =>
    (layer_subset_clo W r).trans (hLsucc ▸ hL.mono (by omega) le_rfl)
  have hβ : ∀ v ∈ L m, ¬ Misses ends s c v (δ n) := hE₁.notMissing_snd hcl ⟨z, hz, hzα⟩
  have hb₃L : x₃ 0 ∈ L m := hE₃.start
  have hγβ : γ ≠ δ n := fun h => hβ _ hb₃L (h ▸ hγ)
  have hαβ : α ≠ δ n := fun h => hβ z hz (h ▸ hzα)
  have hb₃T : x₃ 0 ∉ T := fun h => hb₃i (hL.stage_subset i₃ hi₃.le h)
  have hγα₀ : α₀ ≠ γ := by
    intro h
    obtain ⟨z₀, hz₀, hz₀α⟩ := hαT
    exact hel z₀ (hTL hz₀) _ hb₃L (fun h' => hb₃T (h' ▸ hz₀)) α₀ hz₀α (h ▸ hγ)
  have eqEnd : ∀ {y y' : ℕ → V} {h h' : ℕ → ι} {M M' : ℕ}, IsExit ends s c α (δ n) (L m) y h M →
      IsExit ends s c α (δ n) (L m) y' h' M' → y 0 = y' 0 → y M = y' M' := fun hE hE' h0 =>
    hE.eq_end_of_eq_start hc hcl ⟨z, hz, hzα⟩ hE' h0
  obtain ⟨hL₁, hst₁⟩ := hL.swap_out' hc hloop hadm.lower hEU hαT hαδ hz hb₃L hzα hγ hα₀α hγα₀
  have hK₁ : KempeClosed ends s c α γ {u | u ∉ L m} := hcl.kempeClosed_compl hz hb₃L hzα hγ
  set c₁ := kempeSwap ends c α γ {u | u ∉ L m} with hc₁def
  have hc₁ : ProperOn ends s c₁ := hc.kempeSwap hK₁
  have hAg₁ : AgreeAt ends s c c₁ (L m) := agreeAt_kempeSwap_of_disjoint hK₁ fun v hv h => h hv
  have hE₁' := hE₁.swap_out hcl hz hzα hb₃L hγ hαβ hγβ
  have hE₃' := hE₃.swap_out hcl hz hzα hb₃L hγ hαβ hγβ
  have hγ₁ : Misses ends s c₁ (x₃ 0) γ := (hAg₁.misses_iff hb₃L γ).mp hγ
  have hK₂ : KempeClosed ends s c₁ γ (δ n) (pathSet x₃ m₃) :=
    hE₃'.path.kempeClosed hc₁ hE₃'.one_le (Or.inl hγ₁) hE₃'.last
  set σ := kempeSwap ends c₁ γ (δ n) (pathSet x₃ m₃) with hσdef
  have hσ : ProperOn ends s σ := hc₁.kempeSwap hK₂
  have pathL : ∀ v ∈ L m, v ∈ pathSet x₃ m₃ → v = x₃ 0 := by
    intro v hv hvP
    obtain ⟨l, hl, rfl⟩ := mem_pathSet.mp hvP
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · rfl
    · exact absurd hv (hE₃.out l hl0 hl)
  have hx0P : x₃ 0 ∈ pathSet x₃ m₃ := mem_pathSet.mpr ⟨0, Nat.zero_le _, rfl⟩
  have hAg₂ : AgreeAt ends s c₁ σ ((L m).erase (x₃ 0)) := by
    intro i hi v hv hI
    obtain ⟨hvx, hvL⟩ := mem_erase.mp hv
    by_cases hcol : c₁ i = γ ∨ c₁ i = δ n
    · by_cases h1 : (ends i).1 ∈ pathSet x₃ m₃
      · exfalso
        have h2 := (hK₂ i hi hcol).mp h1
        have hvP : v ∈ pathSet x₃ m₃ := by
          rcases hI with h | h
          · exact h ▸ h1
          · exact h ▸ h2
        exact hvx (pathL v hvL hvP)
      · exact (kempeSwap_of_first_notMem h1).symm
    · push Not at hcol
      exact (kempeSwap_eq_of_ne hcol.1 hcol.2).symm
  have hAgIn₂ : AgreeIn ends s c₁ σ (L m) := by
    intro i hi h1 h2
    by_cases hcol : c₁ i = γ ∨ c₁ i = δ n
    · by_cases hP1 : (ends i).1 ∈ pathSet x₃ m₃
      · exfalso
        have hP2 := (hK₂ i hi hcol).mp hP1
        exact hloop i ((pathL _ h1 hP1).trans (pathL _ h2 hP2).symm)
      · exact (kempeSwap_of_first_notMem hP1).symm
    · push Not at hcol
      exact (kempeSwap_eq_of_ne hcol.1 hcol.2).symm
  have agZ : ∀ Z : Finset V, Z ⊆ L m → x₃ 0 ∉ Z → AgreeAt ends s c σ Z := fun Z hZ hxZ =>
    hAg₁.trans hAg₂ Z hZ (fun v hv => mem_erase.mpr ⟨fun h => hxZ (h ▸ hv), hZ hv⟩)
  have hAgT : AgreeAt ends s c σ T := agZ T hTL hb₃T
  have hstσ : stage ends s σ e α₀ δ n = T := stage_eq_of_agree_adm hc hloop hadm.lower hEU hAgT n le_rfl
  have hadmσ : Adm ends s e σ α₀ (n + 1) := hadm.of_agreeAt' hAgT
  have hclT' : Closed ends s σ T := by rw [← hstσ]; exact stage_closed n
  have hLσ : IsLevels ends s σ e α₀ δ n L w i₃ :=
    (hL.trunc hi₃.le).of_agree hc hloop hσ hstσ (agZ _ hLi hb₃i) hαT hαδ hEx
  have hstep : EarStep ends s σ α₀ (δ n) (stage ends s σ e α₀ δ n) (L i₃) (w i₃) := by
    rw [hstσ]
    exact (hL.2 i₃ hi₃).1.of_agree hc hloop hσ (hL.stage_subset i₃ hi₃.le) (stage_closed n)
      hclT' (agZ _ hLi hb₃i) hαT hαδ hEx
  set T' := clo ends s σ W with hT'def
  have hL' : IsLevels ends s σ e α₀ δ n (fun j => if j ≤ i₃ then L j else T') w (i₃ + 1) := by
    refine ⟨by simp only [if_pos (Nat.zero_le _)]; rw [hstσ, hL.1], fun j hj => ?_⟩
    rcases Nat.lt_or_ge j i₃ with hji | hji
    · obtain ⟨hs, he'⟩ := hLσ.2 j hji
      simp only [if_pos hji.le, if_pos (show j + 1 ≤ i₃ by omega)]
      exact ⟨hs, he'⟩
    · obtain rfl : j = i₃ := by omega
      simp only [if_pos le_rfl, if_neg (show ¬ j + 1 ≤ j by omega)]
      exact ⟨hstep, rfl⟩
  have hlay : layer ends s σ W r₃ = layer ends s c W r₃ := by
    rcases Nat.eq_zero_or_pos r₃ with h0 | hr
    · rw [h0]; rfl
    · have hA : AgreeAt ends s c σ (layer ends s c W (r₃ - 1)) :=
        agZ _ (hWL _) (hb₃min _ (by omega))
      exact layer_congr hA r₃ (by omega)
  have hlayT' : layer ends s c W r₃ ⊆ T' := hlay ▸ layer_subset_clo W r₃
  have hb₃T' : x₃ 0 ∈ T' := hlayT' hb₃
  have hb₁T' : x₁ 0 ∈ T' := hlayT' hb₁
  have hβσ : Misses ends s σ (x₃ 0) (δ n) := by
    rw [misses_kempeSwap_of_mem_iff hK₂ hx0P, Equiv.swap_apply_right]; exact hγ₁
  have hmissσ : ∀ v ∈ L m, v ≠ x₃ 0 → ∀ d, Misses ends s c v d ↔ Misses ends s σ v d := by
    intro v hv hvx d
    have hA : AgreeAt ends s c σ {v} := agZ {v} (by simpa using hv) (by simpa using hvx.symm)
    exact hA.misses_iff (mem_singleton_self v) d
  have avoid : ∀ {y : ℕ → V} {h : ℕ → ι} {M : ℕ}, IsExit ends s c α (δ n) (L m) y h M →
      IsExit ends s c₁ γ (δ n) (L m) y h M → y M ≠ x₃ m₃ → ∀ l ≤ M, y l ∉ pathSet x₃ m₃ := by
    intro y h M hE hE' hne l hl hP
    have h0P := (hE'.path.mem_iff_of_closed hK₂ l hl).mp hP
    exact hne (eqEnd hE hE₃ (pathL _ hE.start h0P))
  have hP₁ : IsChainPath ends s σ γ (δ n) x₁ g₁ m₁ := hE₁'.path.kempeSwap_same _
  have hP₃ : IsChainPath ends s σ γ (δ n) x₃ g₃ m₃ := hE₃'.path.kempeSwap_same _
  have ha₁ : MissAB ends s σ γ (δ n) (x₁ m₁) := hE₁'.last.kempeSwap hK₂
  have ha₃ : MissAB ends s σ γ (δ n) (x₃ m₃) := hE₃'.last.kempeSwap hK₂
  have helT' : Elementary ends s σ T' := by
    have := helLev σ hσ hadmσ _ w hL'
    simpa using this
  have hclT'' : Closed ends s σ T' := clo_closed W
  have outT : ∀ {y : ℕ → V} {h : ℕ → ι} {M : ℕ}, IsExit ends s c α (δ n) (L m) y h M →
      y M ∉ L m := fun hE => hE.out _ hE.one_le le_rfl
  have hne₃ : ∀ {y : ℕ → V} {h : ℕ → ι} {M : ℕ}, IsExit ends s c α (δ n) (L m) y h M →
      y M ≠ x₃ 0 := fun hE h => outT hE (h ▸ hb₃L)
  have hb₃m : MissAB ends s σ γ (δ n) (x₃ 0) := Or.inr hβσ
  have hnone : x₁ m₁ ∉ T' ∧ x₃ m₃ ∉ T' := by
    have key : ∀ a, a ∈ T' → a ≠ x₃ 0 → MissAB ends s σ γ (δ n) a →
        x₁ m₁ ∈ T' ∧ x₃ m₃ ∈ T' := by
      intro a ha hax ham
      rcases ham with haγ | haβ
      · have hK : KempeClosed ends s σ γ (δ n) {u | u ∈ T'} :=
          hclT''.kempeClosed ha hb₃T' haγ hβσ
        exact ⟨(hP₁.mem_iff_of_closed hK m₁ le_rfl).mpr hb₁T',
          (hP₃.mem_iff_of_closed hK m₃ le_rfl).mpr hb₃T'⟩
      · exact absurd hβσ (helT' a ha _ hb₃T' hax (δ n) haβ)
    have all2 : x₁ m₁ ∈ T' ∧ x₃ m₃ ∈ T' → False := fun ⟨i1, i3⟩ =>
      not_three_missAB helT' hb₃T' i1 i3 (hne₃ hE₁).symm (hne₃ hE₃).symm h13 hb₃m ha₁ ha₃
    exact ⟨fun h => all2 (key _ h (hne₃ hE₁) ha₁), fun h => all2 (key _ h (hne₃ hE₃) ha₃)⟩
  have hy₁1 : x₁ 1 ∈ T' := by
    by_contra hout
    have hJ := hE₁.path.joins 1 le_rfl hE₁.one_le
    simp only [Nat.sub_self] at hJ
    have hb : IsBoundary ends T' (g₁ 1) := hJ.symm.isBoundary hb₁T' hout
    have hcolc : c (g₁ 1) = δ n := hE₁.first_colour hcl ⟨z, hz, hzα⟩
    have hcol₁ : c₁ (g₁ 1) = δ n := by
      rw [← hAg₁ _ (hE₁.path.mem 1 le_rfl hE₁.one_le) _ hE₁.start hJ.symm.incident_left]
      exact hcolc
    have hfirst : (ends (g₁ 1)).1 ∉ pathSet x₃ m₃ := by
      rcases hJ with ⟨e1, _⟩ | ⟨e1, _⟩
      · rw [e1]; exact avoid hE₁ hE₁' h13 1 hE₁.one_le
      · rw [e1]; exact avoid hE₁ hE₁' h13 0 (Nat.zero_le _)
    have hcolσ : σ (g₁ 1) = δ n := by rw [hσdef, kempeSwap_of_first_notMem hfirst, hcol₁]
    exact hclT'' _ (hE₁.path.mem 1 le_rfl hE₁.one_le) hb _ hb₃T' (by rw [hcolσ]; exact hβσ)
  obtain ⟨l₁, hl₁, hl₁T, hlast₁, hF₁⟩ := exists_exit_suffix hP₁ hb₁T' hnone.1 ha₁
  obtain ⟨l₃, hl₃, -, -, hF₃⟩ := exists_exit_suffix hP₃ hb₃T' hnone.2 ha₃
  have hl₁1 : 1 ≤ l₁ := by
    by_contra h0
    exact hlast₁ 1 (by omega) hE₁.one_le hy₁1
  have sw : ∀ {x : ℕ → V} {g : ℕ → ι} {M : ℕ}, IsExit ends s σ γ (δ n) T' x g M →
      IsExit ends s σ (δ n) γ T' x g M := fun hF =>
    ⟨hF.one_le, hF.path.symm, hF.start, hF.out, hF.last.symm⟩
  have e₁ : x₁ (l₁ + (m₁ - l₁)) = x₁ m₁ := by rw [show l₁ + (m₁ - l₁) = m₁ by omega]
  have e₃ : x₃ (l₃ + (m₃ - l₃)) = x₃ m₃ := by rw [show l₃ + (m₃ - l₃) = m₃ by omega]
  have outlay : ∀ {y : ℕ → V} {h : ℕ → ι} {M : ℕ}, IsExit ends s c α (δ n) (L m) y h M →
      ∀ l, 1 ≤ l → l ≤ M → y l ∉ layer ends s c W r₃ := fun hE l h1 h2 hl =>
    hE.out l h1 h2 (hWL r₃ hl)
  refine ⟨σ, hσ, hadmσ, hstσ, hL', hlay, hmissσ, hb₃T', hβσ, _, _, _, _, m₁ - l₁, m₃ - l₃,
    sw hF₁, sw hF₃, e₁, e₃, ?_, ?_⟩
  · simpa using outlay hE₁ l₁ hl₁1 hl₁.le
  · rcases Nat.eq_zero_or_pos l₃ with h0 | hpos
    · left; simp [h0]
    · right; simpa using outlay hE₃ l₃ hpos hl₃.le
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
def LPre (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (e : ι) (α₀ : Fin k)
    (δ : ℕ → Fin k) (n : ℕ) (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ) (v b : V) : Prop :=
  (b ∈ stage ends s c e α₀ δ n → v ∈ stage ends s c e α₀ δ n) ∧
    ∀ t < m, ∀ r, b ∈ layer ends s c (insert (w t) (L t)) r →
      v ∈ layer ends s c (insert (w t) (L t)) r
theorem LPre.refl (v : V) : LPre ends s c e α₀ δ n L w m v v :=
  ⟨id, fun _ _ _ h => h⟩
theorem LPre.trans {u v b : V} (h₁ : LPre ends s c e α₀ δ n L w m u v)
    (h₂ : LPre ends s c e α₀ δ n L w m v b) : LPre ends s c e α₀ δ n L w m u b :=
  ⟨fun h => h₁.1 (h₂.1 h), fun t ht r hb => h₁.2 t ht r (h₂.2 t ht r hb)⟩
theorem IsLevels.layer_subset_succ (hL : IsLevels ends s c e α₀ δ n L w m) {t : ℕ} (ht : t < m)
    (r : ℕ) : layer ends s c (insert (w t) (L t)) r ⊆ L (t + 1) := by
  rw [(hL.2 t ht).2]; exact layer_subset_clo _ r
theorem IsLevels.subset_layer (hL : IsLevels ends s c e α₀ δ n L w m) {i t : ℕ} (hit : i ≤ t)
    (htm : t ≤ m) (r : ℕ) : L i ⊆ layer ends s c (insert (w t) (L t)) r :=
  (hL.mono hit htm).trans ((subset_insert _ _).trans (GoldbergSeymour.subset_layer _ r))
theorem LPre.iff_layer (hL : IsLevels ends s c e α₀ δ n L w m) {i r : ℕ} (hi : i < m) {b : V}
    (hbi : b ∉ L i) (hb : b ∈ layer ends s c (insert (w i) (L i)) r)
    (hbmin : ∀ r' < r, b ∉ layer ends s c (insert (w i) (L i)) r') (v : V) :
    LPre ends s c e α₀ δ n L w m v b ↔ v ∈ layer ends s c (insert (w i) (L i)) r := by
  constructor
  · intro h; exact h.2 i hi r hb
  · intro hv
    refine ⟨fun h => absurd (hL.stage_subset i hi.le h) hbi, fun t ht r' hb' => ?_⟩
    rcases Nat.lt_trichotomy t i with hti | rfl | hti
    · exact absurd ((hL.mono (by omega) hi.le) (hL.layer_subset_succ ht r' hb')) hbi
    · rcases Nat.lt_or_ge r' r with hr | hr
      · exact absurd hb' (hbmin r' hr)
      · exact layer_mono _ hr hv
    · exact hL.subset_layer (by omega) ht.le r' (hL.layer_subset_succ hi r hv)
theorem LPre.iff_stage (hL : IsLevels ends s c e α₀ δ n L w m) {b : V}
    (hb : b ∈ stage ends s c e α₀ δ n) (v : V) :
    LPre ends s c e α₀ δ n L w m v b ↔ v ∈ stage ends s c e α₀ δ n := by
  constructor
  · intro h; exact h.1 hb
  · intro hv
    exact ⟨fun _ => hv, fun t ht r _ =>
      hL.subset_layer (Nat.zero_le t) ht.le r (by rw [hL.1]; exact hv)⟩
theorem LPre.of_pos (hL : IsLevels ends s c e α₀ δ n L w m) {iv rv ib rb : ℕ} (hiv : iv < m)
    (hib : ib < m) {v b : V} (hvr : v ∈ layer ends s c (insert (w iv) (L iv)) rv)
    (hbi : b ∉ L ib) (hbr : b ∈ layer ends s c (insert (w ib) (L ib)) rb)
    (hbmin : ∀ r' < rb, b ∉ layer ends s c (insert (w ib) (L ib)) r')
    (hle : iv < ib ∨ (iv = ib ∧ rv ≤ rb)) : LPre ends s c e α₀ δ n L w m v b := by
  refine (LPre.iff_layer hL hib hbi hbr hbmin v).mpr ?_
  rcases hle with hlt | ⟨rfl, hr⟩
  · exact hL.subset_layer (by omega) hib.le rb (hL.layer_subset_succ hiv rv hvr)
  · exact layer_mono _ hr hvr
theorem LPre.total (hL : IsLevels ends s c e α₀ δ n L w m) {v b : V} (hv : v ∈ L m)
    (hb : b ∈ L m) : LPre ends s c e α₀ δ n L w m v b ∨ LPre ends s c e α₀ δ n L w m b v := by
  have hst : ∀ {u : V} {i : ℕ}, u ∈ stage ends s c e α₀ δ n → i ≤ m → ∀ r,
      u ∈ layer ends s c (insert (w i) (L i)) r := fun hu hi r =>
    hL.subset_layer (Nat.zero_le _) hi r (by rw [hL.1]; exact hu)
  rcases hL.exists_pos hb with hbT | ⟨ib, hib, hbi, rb, hbr, hbmin⟩
  · rcases hL.exists_pos hv with hvT | ⟨iv, hiv, hvi, rv, hvr, hvmin⟩
    · exact Or.inl ((LPre.iff_stage hL hbT v).mpr hvT)
    · exact Or.inr ((LPre.iff_layer hL hiv hvi hvr hvmin b).mpr (hst hbT hiv.le rv))
  · rcases hL.exists_pos hv with hvT | ⟨iv, hiv, hvi, rv, hvr, hvmin⟩
    · exact Or.inl ((LPre.iff_layer hL hib hbi hbr hbmin v).mpr (hst hvT hib.le rb))
    · by_cases hle : iv < ib ∨ (iv = ib ∧ rv ≤ rb)
      · exact Or.inl (LPre.of_pos hL hiv hib hvr hbi hbr hbmin hle)
      · refine Or.inr (LPre.of_pos hL hib hiv hbr hvi hvr hvmin ?_)
        omega
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}
theorem IsChainPath.eq_of_start_miss (hc : ProperOn ends s c) {π α : Fin k} {p p' : ℕ → V}
    {q q' : ℕ → ι} {M M' : ℕ} (hP : IsChainPath ends s c π α p q M)
    (hP' : IsChainPath ends s c π α p' q' M') (h0 : p 0 = p' 0)
    (hz : Misses ends s c (p 0) π) (hM : 1 ≤ M) (hM' : 1 ≤ M')
    (hend : MissAB ends s c π α (p M)) (hend' : MissAB ends s c π α (p' M')) :
    M = M' ∧ ∀ l ≤ M, p l = p' l := by
  have first : ∀ {x : ℕ → V} {g : ℕ → ι} {m : ℕ}, IsChainPath ends s c π α x g m → 1 ≤ m →
      x 0 = p 0 → c (g 1) = α := by
    intro x g m hX hm hx0
    have hJ := hX.joins 1 le_rfl hm
    simp only [Nat.sub_self] at hJ
    rcases hX.col 1 le_rfl hm with h | h
    · exact absurd h (hz _ (hX.mem 1 le_rfl hm) (hx0 ▸ hJ.incident_right))
    · exact h
  have agree : ∀ n, n ≤ M → n ≤ M' → p n = p' n ∧ (1 ≤ n → q n = q' n) := by
    intro n
    induction n with
    | zero => intro _ _; exact ⟨h0, fun h => absurd h (by omega)⟩
    | succ n ih =>
      intro hn hn'
      obtain ⟨hx, hg⟩ := ih (by omega) (by omega)
      have hJ := hP.joins (n + 1) (by omega) hn
      have hJ' := hP'.joins (n + 1) (by omega) hn'
      rw [Nat.add_sub_cancel] at hJ hJ'
      have hmem := hP.mem (n + 1) (by omega) hn
      have hmem' := hP'.mem (n + 1) (by omega) hn'
      have hcol : c (q (n + 1)) = c (q' (n + 1)) := by
        by_cases hn0 : n = 0
        · subst hn0
          rw [first hP hM rfl, first hP' hM' h0.symm]
        · have hgn := hg (by omega)
          have hA := hP.col_ne_succ hc (l := n) (by omega) hn
          have hB := hP'.col_ne_succ hc (l := n) (by omega) hn'
          rw [← hgn] at hB
          by_contra hab
          exact three_in_two (hP.col (n + 1) (by omega) hn)
            (hP'.col (n + 1) (by omega) hn') (hP.col n (by omega) (by omega)) hab
            (Ne.symm hA) (Ne.symm hB)
      have hgeq : q (n + 1) = q' (n + 1) := by
        by_contra hne
        exact hc _ hmem _ hmem' hne ⟨p n, hJ.incident_right, by rw [hx]; exact hJ'.incident_right⟩
          hcol
      refine ⟨?_, fun _ => hgeq⟩
      rw [hgeq] at hJ
      exact hJ.symm.eq_right (b' := p' (n + 1)) (by rw [hx]; exact hJ'.symm)
  have hMM : M = M' := by
    rcases lt_trichotomy M M' with hlt | heq | hgt
    · have := (agree M le_rfl hlt.le).1
      exact absurd (this ▸ hend) (hP'.not_missAB hc hM hlt)
    · exact heq
    · have := (agree M' hgt.le le_rfl).1
      exact absurd (this.symm ▸ hend') (hP.not_missAB hc hM' hgt)
  exact ⟨hMM, fun l hl => (agree l hl (hMM ▸ hl)).1⟩
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
theorem two_alpha_boundary_frz {c : ι → Fin k} {T S : Finset V} (hcl : Closed ends s c T)
    (hel : Elementary ends s c T) (hST : S ⊆ T) {α a b : Fin k} {F₁ F₂ : Finset ι}
    {a₁ a₂ u v : V} (ha₁ : a₁ ∈ S) (ha₂ : a₂ ∈ S)
    (hR₁ : Reaches ends s F₁ a₁ u) (hR₂ : Reaches ends s F₂ a₂ v)
    (hbcol : ∀ i ∈ F₁ ∪ F₂, i ∈ s → IsBoundary ends T i → Allowed ends s c S α (c i))
    (huS : u ∉ S) (hvS : v ∉ S) (huv : u ≠ v) (ha : u ∈ T → Allowed ends s c S α a)
    (hb : v ∈ T → Allowed ends s c S α b) (hua : Misses ends s c u a)
    (hvb : Misses ends s c v b) :
    u ∉ T ∧ v ∉ T ∧ (∀ w ∈ T, ¬ Misses ends s c w α) ∧
      (∃ i ∈ F₁, i ∈ s ∧ IsBoundary ends T i ∧ c i = α) ∧
      (∃ i ∈ F₂, i ∈ s ∧ IsBoundary ends T i ∧ c i = α) := by
  have hbd : ∀ i ∈ F₁ ∪ F₂, i ∈ s → IsBoundary ends T i → c i = α := fun i hiF hi hb =>
    Allowed.eq_of_boundary hcl hST hi hb (hbcol i hiF hi hb)
  have hnob : (∃ w ∈ T, Misses ends s c w α) → ∀ i ∈ F₁ ∪ F₂, i ∈ s → ¬ IsBoundary ends T i := by
    rintro ⟨w, hw, hwα⟩ i hiF hi hb
    exact hcl i hi hb w hw (by rw [hbd i hiF hi hb]; exact hwα)
  have hin₁ : (∃ w ∈ T, Misses ends s c w α) → u ∈ T := by
    intro h
    by_contra huT
    obtain ⟨i, hiF, hi, hb⟩ := hR₁ T (hST ha₁) huT
    exact hnob h i (mem_union_left _ hiF) hi hb
  have hin₂ : (∃ w ∈ T, Misses ends s c w α) → v ∈ T := by
    intro h
    by_contra hvT
    obtain ⟨i, hiF, hi, hb⟩ := hR₂ T (hST ha₂) hvT
    exact hnob h i (mem_union_right _ hiF) hi hb
  have hnoα : ∀ w ∈ T, ¬ Misses ends s c w α := by
    intro w hw hwα
    have hu := hin₁ ⟨w, hw, hwα⟩
    have hv := hin₂ ⟨w, hw, hwα⟩
    exact ends_allowed_false hel hST hu hv huS hvS huv (ha hu) (hb hv) hua hvb
  have huT : u ∉ T := fun hu =>
    hnoα u hu ((ha hu).misses_alpha hel hST hu huS hua)
  have hvT : v ∉ T := fun hv =>
    hnoα v hv ((hb hv).misses_alpha hel hST hv hvS hvb)
  obtain ⟨i₁, hiF₁, hi₁, hb₁⟩ := hR₁ T (hST ha₁) huT
  obtain ⟨i₂, hiF₂, hi₂, hb₂⟩ := hR₂ T (hST ha₂) hvT
  exact ⟨huT, hvT, hnoα, ⟨i₁, hiF₁, hi₁, hb₁, hbd i₁ (mem_union_left _ hiF₁) hi₁ hb₁⟩,
    ⟨i₂, hiF₂, hi₂, hb₂, hbd i₂ (mem_union_right _ hiF₂) hi₂ hb₂⟩⟩
def FrozenOn (ends : ι → V × V) (s : Finset ι) (c c' : ι → Fin k) (Fz : Finset (Fin k)) :
    Prop :=
  ∀ i ∈ s, (c i ∈ Fz ∨ c' i ∈ Fz) → c i = c' i
theorem FrozenOn.refl (c : ι → Fin k) (Fz : Finset (Fin k)) : FrozenOn ends s c c Fz :=
  fun _ _ _ => rfl
theorem FrozenOn.trans {c c₁ c₂ : ι → Fin k} {Fz : Finset (Fin k)} (h₁ : FrozenOn ends s c c₁ Fz)
    (h₂ : FrozenOn ends s c₁ c₂ Fz) : FrozenOn ends s c c₂ Fz := by
  intro i hi hcol
  rcases hcol with h | h
  · have e1 := h₁ i hi (Or.inl h)
    exact e1.trans (h₂ i hi (Or.inl (e1 ▸ h)))
  · have e2 := h₂ i hi (Or.inr h)
    exact (h₁ i hi (Or.inr (e2 ▸ h))).trans e2
theorem FrozenOn.misses_iff {c c' : ι → Fin k} {Fz : Finset (Fin k)} (h : FrozenOn ends s c c' Fz)
    (x : V) {d : Fin k} (hd : d ∈ Fz) : Misses ends s c x d ↔ Misses ends s c' x d := by
  constructor
  · intro hm i hi hI hci
    exact hm i hi hI ((h i hi (Or.inr (hci ▸ hd))).trans hci)
  · intro hm i hi hI hci
    exact hm i hi hI ((h i hi (Or.inl (hci ▸ hd))).symm.trans hci)
def FrzExitIn (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (π α : Fin k) (z : V)
    (T S' : Finset V) : Prop :=
  ∀ (p' : ℕ → V) (q' : ℕ → ι) (M' L' : ℕ), IsChainPath ends s c π α p' q' M' → p' 0 = z →
    1 ≤ M' → MissAB ends s c π α (p' M') → L' ≤ M' → p' L' ∈ T →
    (∀ n', L' < n' → n' ≤ M' → p' n' ∉ T) → p' L' ∈ S'
variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {j : ℕ}
  {z : V} {π : Fin k} {H F₁ F₂ : Finset ι} {a₁ a₂ u v ω : V} {ε : Fin k} {Fm : Finset (Fin k)} {Ω : Prop}
  {c₀ : ι → Fin k}
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
def FrzStopS (ends : ι → V × V) (s : Finset ι) (e : ι) (α₀ : Fin k) (δ : ℕ → Fin k) (j : ℕ)
    (c : ι → Fin k) (π α : Fin k) (z : V) (H : Finset ι) (S : Finset V) (ε : Fin k) : Prop :=
  ∀ (p : ℕ → V) (q : ℕ → ι) (M lx Lx r' : ℕ), IsChainPath ends s c π α p q M →
    p 0 = z → lx < Lx → Lx < M → (∀ l, lx < l → l ≤ M → p l ∉ S) →
    (∀ i ∈ H, i ∈ s → c i = α → ∃ l, lx < l ∧ l ≤ M ∧ q l = i) →
    (∀ x ∈ stage ends s c e α₀ δ j, ¬ Misses ends s c x α) →
    p Lx ∈ stage ends s c e α₀ δ j →
    (∀ n', Lx < n' → n' ≤ M → p n' ∉ stage ends s c e α₀ δ j) →
    IsExit ends s c π α (stage ends s c e α₀ δ j) (fun n' => p (Lx + n'))
      (fun n' => q (Lx + n')) (M - Lx) →
    p Lx ∈ layer ends s c (Wset ends s c e α₀ δ j) r' →
    (∀ m < r', p Lx ∉ layer ends s c (Wset ends s c e α₀ δ j) m) →
    (∃ x ∈ layer ends s c (Wset ends s c e α₀ δ j) r', Misses ends s c x ε) → False
structure FrzStateS (ends : ι → V × V) (s : Finset ι) (e : ι) (α₀ : Fin k) (δ : ℕ → Fin k)
    (j : ℕ) (z : V) (π : Fin k) (H : Finset ι) (a₁ a₂ u v ω : V) (ε : Fin k)
    (Fm : Finset (Fin k)) (Ω : Prop) (c₀ : ι → Fin k) (c : ι → Fin k) (S : Finset V) (α : Fin k) :
    Prop where
  proper : ProperOn ends s c
  adm : Adm ends s e c α₀ j
  pre : ∃ r, S = layer ends s c (Wset ends s c e α₀ δ j) r
  zS : z ∈ S
  zπ : Misses ends s c z π
  πα : π ≠ α
  a₁S : a₁ ∈ S
  a₂S : a₂ ∈ S
  uS : u ∉ S
  vS : v ∉ S
  col : ∀ i ∈ H, i ∈ s → Allowed ends s c S α (c i) ∨ c i = ε
  uMiss : ∃ a, (Allowed ends s c S α a ∨ a = ε) ∧ Misses ends s c u a
  vMiss : ∃ b, (Allowed ends s c S α b ∨ b = ε) ∧ Misses ends s c v b
  chainE : ∃ (p : ℕ → V) (q : ℕ → ι) (M lx : ℕ), IsChainPath ends s c π α p q M ∧ 1 ≤ M ∧
    p 0 = z ∧ MissAB ends s c π α (p M) ∧ (∀ l, lx < l → l ≤ M → p l ∉ S) ∧
    (∀ i ∈ H, i ∈ s → c i = α → ∃ l, lx < l ∧ l ≤ M ∧ q l = i)
  αε : α ≠ ε
  αFm : α ∉ Fm
  FmS : ∀ d ∈ Fm, ∃ r ∈ S, Misses ends s c r d
  frozen : FrozenOn ends s c₀ c (insert ε Fm)
  ωS : ω ∉ S
  ωMiss : ∃ d, (Allowed ends s c S α d ∨ d = ε) ∧ Misses ends s c ω d ∧ (Ω → d ≠ α ∧ d ≠ π) ∧
    (¬ Ω → d ≠ ε)
variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {j : ℕ}
  {z : V} {π : Fin k} {H F₁ F₂ : Finset ι} {a₁ a₂ u v ω : V} {ε : Fin k} {Fm : Finset (Fin k)}
  {Ω : Prop} {c₀ : ι → Fin k}
set_option maxHeartbeats 3000000 in
theorem FrzStateS.advance [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjn : j ≤ n)
    (hπε : π ≠ ε) (hπFm : π ∉ Fm) {c : ι → Fin k} {S : Finset V} {α : Fin k}
    (h : FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm Ω c₀ c S α)
    (hnoα : ∀ x ∈ stage ends s c e α₀ δ j, ¬ Misses ends s c x α)
    (hstop : FrzStopS ends s e α₀ δ j c π α z H S ε)
    {i₁ i₂ : ι} (hi₁F : i₁ ∈ H) (hi₂F : i₂ ∈ H)
    (hi₁s : i₁ ∈ s) (hi₂s : i₂ ∈ s) (hb₁ : IsBoundary ends (stage ends s c e α₀ δ j) i₁)
    (hb₂ : IsBoundary ends (stage ends s c e α₀ δ j) i₂) (hc₁ : c i₁ = α)
    (hc₂ : c i₂ = α) (hne12 : i₁ ≠ i₂) :
    ∃ (c' : ι → Fin k) (S' : Finset V) (α' : Fin k),
      FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm Ω c₀ c' S' α' ∧ S ⊂ S' ∧
        S' ⊆ stage ends s c e α₀ δ j ∧
        FrzExitIn ends s c π α z (stage ends s c e α₀ δ j) S' := by
  obtain ⟨hc, hadm, ⟨r, hSeq⟩, hzS, hzπ, hπα, ha₁, ha₂, huS, hvS, hcol, ⟨a, ha, hua⟩,
    ⟨b, hb, hvb⟩, ⟨p, q, M, lx, hP, hM, hp0, hpM, havoid, hFe⟩, hαε, hαFm, hFmS, hfrz, hωS,
    ⟨dω, hdω, hωd, hΩ, hΩn⟩⟩ := h
  set W := Wset ends s c e α₀ δ j with hWdef
  set T := stage ends s c e α₀ δ j with hTdef
  have hST : S ⊆ T := hSeq ▸ layer_Wset_subset_stage j r
  have hcl : Closed ends s c T := stage_closed j
  have hel : Elementary ends s c T := elementary_stage hloop hdeg hno he hNB hc hadm hjn
  have hzT : z ∈ T := hST hzS
  obtain ⟨l₁, hl₁, hl₁M, hq₁⟩ := hFe i₁ hi₁F hi₁s hc₁
  obtain ⟨l₂, hl₂, hl₂M, hq₂⟩ := hFe i₂ hi₂F hi₂s hc₂
  obtain ⟨Lx, hlxL, hLM, hpLT, hlast, hE⟩ :=
    exists_exit_after hel hP hM (hp0 ▸ hzT) (hp0 ▸ hzπ) hpM hnoα hl₁ hl₁M hl₂ hl₂M
      (hq₁ ▸ hb₁) (hq₂ ▸ hb₂) (by rw [hq₁, hq₂]; exact hne12)
  have hx'S : p Lx ∉ S := havoid Lx hlxL hLM.le
  have hzx' : z ≠ p Lx := fun h' => hx'S (h' ▸ hzS)
  obtain ⟨α', hα'⟩ := exists_misses hdeg s c (p Lx)
  have hα'π : α' ≠ π := fun h' => hel _ hpLT z hzT hzx'.symm α' hα' (h' ▸ hzπ)
  have hα'α : α' ≠ α := fun h' => hnoα _ hpLT (h' ▸ hα')
  have hα'Fm : α' ∉ Fm := fun h' => by
    obtain ⟨rd, hrS, hrd⟩ := hFmS α' h'
    exact hel _ hpLT rd (hST hrS) (fun h'' => hx'S (h'' ▸ hrS)) α' hα' hrd
  have hexr : ∃ m, p Lx ∈ layer ends s c W m := by
    have := hpLT
    rw [hTdef, stage_eq_clo_Wset] at this
    exact ⟨_, this⟩
  obtain ⟨r', hr', hmin⟩ :
      ∃ r', p Lx ∈ layer ends s c W r' ∧ ∀ m < r', p Lx ∉ layer ends s c W m :=
    ⟨Nat.find hexr, Nat.find_spec hexr, fun m hm => Nat.find_min hexr hm⟩
  have hinε : ∀ y, y ∉ S → (∃ d, (Allowed ends s c S α d ∨ d = ε) ∧ Misses ends s c y d) →
      y ∈ T → Misses ends s c y ε := by
    rintro y hyS ⟨d, hd, hyd⟩ hyT
    rcases hd with (rfl | ⟨w', hw', hw'd⟩) | rfl
    · exact absurd hyd (hnoα y hyT)
    · exact (hel y hyT w' (hST hw') (fun h' => hyS (h' ▸ hw')) d hyd hw'd).elim
    · exact hyd
  have hnotin : ∀ y, y ∉ S → (∃ d, (Allowed ends s c S α d ∨ d = ε) ∧ Misses ends s c y d) →
      y ∉ layer ends s c W r' := fun y hyS hm hy =>
    hstop p q M lx Lx r' hP hp0 hlxL hLM havoid hFe hnoα hpLT hlast hE hr' hmin
      ⟨y, hy, hinε y hyS hm (layer_Wset_subset_stage j r' hy)⟩
  have hα'ε : α' ≠ ε := fun h' =>
    hstop p q M lx Lx r' hP hp0 hlxL hLM havoid hFe hnoα hpLT hlast hE hr' hmin
      ⟨p Lx, hr', h' ▸ hα'⟩
  have hωS' : ω ∉ layer ends s c W r' := hnotin ω hωS ⟨dω, hdω, hωd⟩
  have huS' : u ∉ layer ends s c W r' := hnotin u huS ⟨a, ha, hua⟩
  have hvS' : v ∉ layer ends s c W r' := hnotin v hvS ⟨b, hb, hvb⟩
  obtain ⟨c₂, hc₂p, hAt₂, hIn₂, hx'α₂, hnoα'₂, huniq₂, -, hJ1, hE1T, hcol₂, hπout₂, hmiss₂,
    hx'same₂, hchg₂⟩ := exit_swap_two hc hloop hcl hel hzT hzπ hπα hα'α hα'π hnoα hE hα'
  have hAt₂' : AgreeAt ends s c c₂ (T.erase (p Lx)) := hAt₂
  have hzE : z ∈ T.erase (p Lx) := mem_erase.mpr ⟨hzx', hzT⟩
  have hzπ₂ : Misses ends s c₂ z π := (hAt₂'.misses_iff hzE π).mp hzπ
  have hπuniq₂ : ∀ w ∈ T, Misses ends s c₂ w π → w = z := by
    intro w hw hwπ
    by_cases hwx : w = p Lx
    · subst hwx
      have := (hx'same₂ π hα'π.symm hπα).mp hwπ
      exact absurd (hel _ hpLT z hzT hzx'.symm π this hzπ) id
    · have hwπ' := (hAt₂'.misses_iff (mem_erase.mpr ⟨hwx, hw⟩) π).mpr hwπ
      by_contra hwz
      exact hel w hw z hzT hwz π hwπ' hzπ
  obtain ⟨c₃, p₂, q₂, M₂, L₂, hc₃p, hA₃, hP₂, hM₂, hp₂0, hend₂, hL₂1, hL₂M, -, -, haft₂,
    hcol₃, hmiss₃, he₃, hchg₃⟩ :=
    new_chain_swap hc₂p hloop hα'π.symm hzT hzπ₂ hπuniq₂ hnoα'₂ huniq₂ hJ1 hpLT hE1T
  have hAt : AgreeAt ends s c c₃ (T.erase (p Lx)) :=
    hAt₂'.trans hA₃ _ Subset.rfl (erase_subset _ _)
  have hIn : AgreeIn ends s c c₃ T := hIn₂.trans hA₃.agreeIn
  have hx'α₃ : Misses ends s c₃ (p Lx) α := (hA₃.misses_iff hpLT α).mp hx'α₂
  have notFz : ∀ x : Fin k, (x = π ∨ x = α' ∨ x = α) → x ∉ insert ε Fm := by
    rintro x (rfl | rfl | rfl) hx <;> rcases mem_insert.mp hx with h' | h'
    · exact hπε h'
    · exact hπFm h'
    · exact hα'ε h'
    · exact hα'Fm h'
    · exact hαε h'
    · exact hαFm h'
  have hfr₂ : FrozenOn ends s c c₂ (insert ε Fm) := by
    intro i hi hcolI
    by_contra hne
    obtain ⟨hc1, hc2, -⟩ := hchg₂ i hi (Ne.symm hne)
    rcases hcolI with h' | h'
    · exact notFz _ hc1 h'
    · exact notFz _ hc2 h'
  have hfr₃ : FrozenOn ends s c₂ c₃ (insert ε Fm) := by
    intro i hi hcolI
    by_contra hne
    obtain ⟨hc1, hc2⟩ := hchg₃ i hi (Ne.symm hne)
    rcases hcolI with h' | h'
    · exact notFz _ (hc1.imp_right Or.inl) h'
    · exact notFz _ (hc2.imp_right Or.inl) h'
  have hfr : FrozenOn ends s c c₃ (insert ε Fm) := hfr₂.trans hfr₃
  have hrr' : r < r' := by
    by_contra hle
    push Not at hle
    exact hx'S (hSeq ▸ layer_mono W hle hr')
  have hWS : W ⊆ S := hSeq ▸ subset_layer W r
  have hYsub : 1 ≤ j → stage ends s c e α₀ δ (j - 1) ⊆ T.erase (p Lx) := by
    intro hj1 w hw
    have hwS : w ∈ S := hWS (stage_pred_subset_Wset hj1 hw)
    exact mem_erase.mpr ⟨fun h' => hx'S (h' ▸ hwS), hST hwS⟩
  have hr : AgreeAt ends s c c₃ (layer ends s c W (r' - 1)) := hAt.mono fun w hw =>
    mem_erase.mpr ⟨fun h' => hmin (r' - 1) (by omega) (h' ▸ hw),
      layer_Wset_subset_stage j (r' - 1) hw⟩
  set S' := layer ends s c₃ (Wset ends s c₃ e α₀ δ j) r' with hS'def
  have hS' : S' = layer ends s c W r' := by
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · subst hj0
      exact layer_congr hr r' (by omega)
    · obtain ⟨hαE, h7⟩ := hadm.resolve_left (by omega)
      exact layer_wset_eq_of_agree hc hloop hc₃p hαE h7 hEU (hYsub hj1) hAt hIn hr r' (by omega)
  have hSS' : S ⊆ S' := hS' ▸ hSeq ▸ layer_mono W hrr'.le
  have hS'T : S' ⊆ T := hS' ▸ layer_Wset_subset_stage j r'
  have hx'S' : p Lx ∈ S' := hS' ▸ hr'
  have hallowed : ∀ d, (Allowed ends s c S α d ∨ d = π ∨ d = α' ∨ d = α) →
      Allowed ends s c₃ S' α' d := by
    rintro d (hA | rfl | rfl | rfl)
    · rcases hA with rfl | ⟨w, hw, hwd⟩
      · exact Or.inr ⟨p Lx, hx'S', hx'α₃⟩
      · have hwE : w ∈ T.erase (p Lx) := mem_erase.mpr ⟨fun h' => hx'S (h' ▸ hw), hST hw⟩
        exact Or.inr ⟨w, hSS' hw, (hAt.misses_iff hwE d).mp hwd⟩
    · exact Or.inr ⟨z, hSS' hzS, (hAt.misses_iff hzE _).mp hzπ⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨p Lx, hx'S', hx'α₃⟩
  have hcolF : ∀ i ∈ H, i ∈ s → c i ≠ α' := by
    intro i hiF hi hci
    rcases hcol i hiF hi with (h' | ⟨w, hw, hwd⟩) | h'
    · exact hα'α (hci.symm.trans h')
    · exact hel w (hST hw) (p Lx) hpLT (fun h' => hx'S (h' ▸ hw)) α' (hci ▸ hwd) hα'
    · exact hα'ε (hci.symm.trans h')
  have hmissT₀ : ∀ x d, Misses ends s c x d → Allowed ends s c S α d →
      ∃ d', Allowed ends s c₃ S' α' d' ∧ Misses ends s c₃ x d' := by
    intro x d hxd hd
    obtain ⟨d₁, hd₁, hx₁⟩ := hmiss₂ x d hxd
    obtain ⟨d₂, hd₂, hx₂⟩ := hmiss₃ x d₁ hx₁
    refine ⟨d₂, hallowed d₂ ?_, hx₂⟩
    rcases hd₂ with h2 | h2 | h2
    · rcases hd₁ with h1 | h1 | h1 | h1
      · exact Or.inl (by rw [h2, h1]; exact hd)
      · exact Or.inr (Or.inl (h2.trans h1))
      · exact Or.inr (Or.inr (Or.inl (h2.trans h1)))
      · exact Or.inr (Or.inr (Or.inr (h2.trans h1)))
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h2))
  have hmissT : ∀ x d, Misses ends s c x d → (Allowed ends s c S α d ∨ d = ε) →
      ∃ d', (Allowed ends s c₃ S' α' d' ∨ d' = ε) ∧ Misses ends s c₃ x d' := by
    rintro x d hxd (hd | rfl)
    · obtain ⟨d', hd', h'⟩ := hmissT₀ x d hxd hd
      exact ⟨d', Or.inl hd', h'⟩
    · exact ⟨d, Or.inr rfl, (hfr.misses_iff x (mem_insert_self _ _)).mp hxd⟩
  have hfrd : ∀ d, d ≠ π → d ≠ α' → d ≠ α → FrozenOn ends s c c₃ {d} := by
    intro d h1 h2 h3
    have nz : ∀ x : Fin k, (x = π ∨ x = α' ∨ x = α) → x ∉ ({d} : Finset (Fin k)) := by
      rintro x (rfl | rfl | rfl) hx <;> rw [mem_singleton] at hx
      · exact h1 hx.symm
      · exact h2 hx.symm
      · exact h3 hx.symm
    have f2 : FrozenOn ends s c c₂ {d} := by
      intro i hi hcolI
      by_contra hne
      obtain ⟨hc1, hc2, -⟩ := hchg₂ i hi (Ne.symm hne)
      rcases hcolI with h' | h'
      · exact nz _ hc1 h'
      · exact nz _ hc2 h'
    have f3 : FrozenOn ends s c₂ c₃ {d} := by
      intro i hi hcolI
      by_contra hne
      obtain ⟨hc1, hc2⟩ := hchg₃ i hi (Ne.symm hne)
      rcases hcolI with h' | h'
      · exact nz _ (hc1.imp_right Or.inl) h'
      · exact nz _ (hc2.imp_right Or.inl) h'
    exact f2.trans f3
  have hadm₃ : Adm ends s e c₃ α₀ j := by
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · exact Or.inl hj0
    obtain ⟨hαE, h7⟩ := hadm.resolve_left (by omega)
    have hst0 : stage ends s c e α₀ δ 0 ⊆ T.erase (p Lx) :=
      (stage_mono (Nat.zero_le _)).trans (hYsub hj1)
    have hends : endsSet ends e ⊆ T.erase (p Lx) := (endsSet_subset_stage 0).trans hst0
    have hαE₃ : MissEnd ends s c₃ e α₀ := by
      rcases hαE with h' | h'
      · exact Or.inl ((hAt.misses_iff (hends (by simp [endsSet])) α₀).mp h')
      · exact Or.inr ((hAt.misses_iff (hends (by simp [endsSet])) α₀).mp h')
    have hbase : clo ends s c₃ (endsSet ends e) = clo ends s c (endsSet ends e) :=
      clo_congr (stage_closed 0) (endsSet_subset_stage 0) (hAt.mono hst0)
    exact Or.inr ⟨hαE₃, hbase ▸ h7⟩
  refine ⟨c₃, S', α', ⟨hc₃p, hadm₃, ⟨r', rfl⟩, hSS' hzS,
    (hAt.misses_iff hzE π).mp hzπ, hα'π.symm, hSS' ha₁, hSS' ha₂, hS' ▸ huS', hS' ▸ hvS',
    ?_, ?_, ?_, ?_, hα'ε, hα'Fm, ?_, hfrz.trans hfr, hS' ▸ hωS', ?_⟩, ?_⟩
  · intro i hiF hi
    rcases hcol₃ i with h' | h' | h'
    · rcases hcol₂ i with h'' | h'' | h'' | h''
      · rcases hcol i hiF hi with hA | hE'
        · exact Or.inl (hallowed _ (Or.inl (by rw [h', h'']; exact hA)))
        · exact Or.inr (by rw [h', h'']; exact hE')
      · exact Or.inl (hallowed _ (Or.inr (Or.inl (h'.trans h''))))
      · exact Or.inl (hallowed _ (Or.inr (Or.inr (Or.inl (h'.trans h'')))))
      · exact Or.inl (hallowed _ (Or.inr (Or.inr (Or.inr (h'.trans h'')))))
    · exact Or.inl (hallowed _ (Or.inr (Or.inl h')))
    · exact Or.inl (hallowed _ (Or.inr (Or.inr (Or.inl h'))))
  · exact hmissT u a hua ha
  · exact hmissT v b hvb hb
  · refine ⟨p₂, q₂, M₂, L₂ - 1, hP₂, hM₂, hp₂0, hend₂, fun l hl hlM h' =>
      haft₂ l (by omega) hlM (hS'T h'), ?_⟩
    intro i hiF hi hci
    have hπT : c₂ i = π → (ends i).1 ∈ T := by
      intro hπ
      by_contra h1
      exact hcolF i hiF hi (hπout₂ i hi hπ h1)
    have hnin : ¬ ((ends i).1 ∈ T ∧ (ends i).2 ∈ T) := by
      rintro ⟨h1, h2⟩
      exact hcolF i hiF hi ((hIn i hi h1 h2).trans hci)
    obtain ⟨l, hl, hlM, hql⟩ := he₃ i hi hci hπT hnin
    exact ⟨l, by omega, hlM, hql⟩
  · intro d hd
    obtain ⟨rd, hrS, hrd⟩ := hFmS d hd
    have hrE : rd ∈ T.erase (p Lx) := mem_erase.mpr ⟨fun h' => hx'S (h' ▸ hrS), hST hrS⟩
    exact ⟨rd, hSS' hrS, (hAt.misses_iff hrE d).mp hrd⟩
  · by_cases hΩ' : Ω
    · obtain ⟨hdα, hdπ⟩ := hΩ hΩ'
      rcases hdω with (rfl | ⟨y, hy, hyd⟩) | rfl
      · exact absurd rfl hdα
      · have hdα' : dω ≠ α' := fun h' =>
          hel _ hpLT y (hST hy) (fun h'' => hx'S (h'' ▸ hy)) α' hα' (h' ▸ hyd)
        have hF := hfrd dω hdπ hdα' hdα
        exact ⟨dω, Or.inl (Or.inr ⟨y, hSS' hy, (hF.misses_iff y (mem_singleton_self _)).mp hyd⟩),
          (hF.misses_iff ω (mem_singleton_self _)).mp hωd, fun _ => ⟨hdα', hdπ⟩,
          fun h'' => absurd hΩ' h''⟩
      · exact ⟨dω, Or.inr rfl, (hfr.misses_iff ω (mem_insert_self _ _)).mp hωd,
          fun _ => ⟨fun h' => hα'ε h'.symm, fun h' => hπε h'.symm⟩, fun h'' => absurd hΩ' h''⟩
    · have hdA : Allowed ends s c S α dω := hdω.resolve_right (hΩn hΩ')
      obtain ⟨d', hd', h'⟩ := hmissT₀ ω dω hωd hdA
      refine ⟨d', Or.inl hd', h', fun h'' => absurd h'' hΩ', fun _ hd'ε => ?_⟩
      rcases hd' with h1 | ⟨y, hy, hyd⟩
      · exact hα'ε (h1.symm.trans hd'ε)
      · have hyε : Misses ends s c y ε :=
          (hfr.misses_iff y (mem_insert_self _ _)).mpr (hd'ε ▸ hyd)
        exact hstop p q M lx Lx r' hP hp0 hlxL hLM havoid hFe hnoα hpLT hlast hE hr' hmin
          ⟨y, hS' ▸ hy, hyε⟩
  · refine ⟨(Finset.ssubset_iff_of_subset hSS').mpr ⟨p Lx, hx'S', hx'S⟩, hS'T, ?_⟩
    intro p' q' M' L' hP' hp'0 hM' hend' hL'M hL'T hL'last
    obtain ⟨hMM, hpp⟩ := hP.eq_of_start_miss hc hP' (hp0.trans hp'0.symm) (hp0 ▸ hzπ) hM hM'
      hpM hend'
    have hLL : L' = Lx := by
      rcases lt_trichotomy L' Lx with hlt | heq | hgt
      · exact absurd (by rw [← hpp Lx hLM.le]; exact hpLT) (hL'last Lx hlt (by omega))
      · exact heq
      · exact absurd (by rw [hpp L' (by omega)]; exact hL'T) (hlast L' hgt (by omega))
    rw [hLL, ← hpp Lx hLM.le]
    exact hx'S'
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
theorem IsChainPath.of_frozen {c₀ c : ι → Fin k} {Fz : Finset (Fin k)}
    (hF : FrozenOn ends s c₀ c Fz) {a b : Fin k} (ha : a ∈ Fz) (hb : b ∈ Fz) {x : ℕ → V}
    {g : ℕ → ι} {m : ℕ} (hP : IsChainPath ends s c₀ a b x g m) : IsChainPath ends s c a b x g m where
  inj := hP.inj
  mem := hP.mem
  col l h1 h2 := by
    have hcol := hP.col l h1 h2
    have hin : c₀ (g l) ∈ Fz := by rcases hcol with h | h <;> rw [h] <;> assumption
    rw [← hF _ (hP.mem l h1 h2) (Or.inl hin)]
    exact hcol
  joins := hP.joins
theorem MissAB.of_frozen {c₀ c : ι → Fin k} {Fz : Finset (Fin k)}
    (hF : FrozenOn ends s c₀ c Fz) {a b : Fin k} (ha : a ∈ Fz) (hb : b ∈ Fz) {v : V}
    (h : MissAB ends s c₀ a b v) : MissAB ends s c a b v := by
  rcases h with h | h
  · exact Or.inl ((hF.misses_iff v ha).mp h)
  · exact Or.inr ((hF.misses_iff v hb).mp h)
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
theorem FrzStateS.step [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjn : j ≤ n)
    (huv : u ≠ v) (hR₁ : Reaches ends s F₁ a₁ u) (hR₂ : Reaches ends s F₂ a₂ v)
    (hdisj : Disjoint F₁ F₂) (hFH : F₁ ∪ F₂ ⊆ H) (hπε : π ≠ ε) (hπFm : π ∉ Fm)
    {c : ι → Fin k} {S : Finset V} {α : Fin k}
    (hcont : ∀ i ∈ F₁ ∪ F₂, i ∈ s → c i = ε →
      ¬ IsBoundary ends (stage ends s c e α₀ δ j) i)
    (hεT : ∀ x ∈ stage ends s c e α₀ δ j, ¬ Misses ends s c x ε)
    (h : FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm Ω c₀ c S α) :
    ∃ (c' : ι → Fin k) (S' : Finset V) (α' : Fin k),
      FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm Ω c₀ c' S' α' ∧ S ⊂ S' ∧
        S' ⊆ stage ends s c e α₀ δ j ∧
        FrzExitIn ends s c π α z (stage ends s c e α₀ δ j) S' := by
  obtain ⟨r, hSeq⟩ := h.pre
  have hST : S ⊆ stage ends s c e α₀ δ j := hSeq ▸ layer_Wset_subset_stage j r
  have hel : Elementary ends s c (stage ends s c e α₀ δ j) :=
    elementary_stage hloop hdeg hno he hNB h.proper h.adm hjn
  obtain ⟨a, ha, hua⟩ := h.uMiss
  obtain ⟨b, hb, hvb⟩ := h.vMiss
  obtain ⟨huT, hvT, hnoα, ⟨i₁, hi₁F, hi₁s, hb₁, hc₁⟩, ⟨i₂, hi₂F, hi₂s, hb₂, hc₂⟩⟩ :=
    two_alpha_boundary_frz (stage_closed j) hel hST h.a₁S h.a₂S hR₁ hR₂
      (fun i hiF hi hbd => (h.col i (hFH hiF) hi).resolve_right fun hε => hcont i hiF hi hε hbd)
      h.uS h.vS huv (fun hu => ha.resolve_right fun hε => hεT u hu (hε ▸ hua))
      (fun hv => hb.resolve_right fun hε => hεT v hv (hε ▸ hvb)) hua hvb
  exact h.advance hloop hdeg hno he hNB hEU hjn hπε hπFm hnoα
    (fun _ _ _ _ _ r' _ _ _ _ _ _ _ _ _ _ _ _ ⟨x, hx, hxε⟩ =>
      hεT x (layer_Wset_subset_stage j r' hx) hxε)
    (hFH (mem_union_left _ hi₁F)) (hFH (mem_union_right _ hi₂F)) hi₁s hi₂s hb₁ hb₂ hc₁ hc₂
    (fun h12 => Finset.disjoint_left.mp hdisj hi₁F (h12 ▸ hi₂F))
theorem FrzStateS.run1 [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjn : j ≤ n)
    (huv : u ≠ v) (hR₁ : Reaches ends s F₁ a₁ u) (hR₂ : Reaches ends s F₂ a₂ v)
    (hdisj : Disjoint F₁ F₂) (hFH : F₁ ∪ F₂ ⊆ H) (hπε : π ≠ ε) (hπFm : π ∉ Fm)
    (hP₁ : IsChainPath ends s c₀ τ ε p₁ q₁ M₁)
    (hηH : ∀ i ∈ H, i ∈ s → c₀ i = ε → ∃ l, lw < l ∧ l ≤ M₁ ∧ q₁ l = i)
    {c : ι → Fin k} {S : Finset V} {α : Fin k}
    (h : FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm False c₀ c S α)
    (hInv : ∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ S) :
    ∃ (c' : ι → Fin k) (S' : Finset V) (α' : Fin k),
      FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm False c₀ c' S' α' ∧
      (∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ S') ∧ S ⊆ S' ∧
      ¬ ((∀ x ∈ stage ends s c' e α₀ δ j, ¬ Misses ends s c' x ε) ∧
        ∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ stage ends s c' e α₀ δ j) := by
  suffices key : ∀ N, ∀ (c : ι → Fin k) (S : Finset V) (α : Fin k),
      Fintype.card V - S.card ≤ N →
      FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm False c₀ c S α →
      (∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ S) →
      ∃ (c' : ι → Fin k) (S' : Finset V) (α' : Fin k),
        FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm False c₀ c' S' α' ∧
        (∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ S') ∧ S ⊆ S' ∧
        ¬ ((∀ x ∈ stage ends s c' e α₀ δ j, ¬ Misses ends s c' x ε) ∧
          ∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ stage ends s c' e α₀ δ j) from
    key _ c S α le_rfl h hInv
  have hcontOf : ∀ (c : ι → Fin k) (S : Finset V) (α : Fin k),
      FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm False c₀ c S α →
      (∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ stage ends s c e α₀ δ j) →
      ∀ i ∈ F₁ ∪ F₂, i ∈ s → c i = ε → ¬ IsBoundary ends (stage ends s c e α₀ δ j) i := by
    intro c S α hS hC2 i hiF hi hci
    have hc₀ : c₀ i = ε :=
      (hS.frozen i hi (Or.inr (by rw [hci]; exact mem_insert_self _ _))).trans hci
    obtain ⟨l, hl, hlM, rfl⟩ := hηH _ (hFH hiF) hi hc₀
    have hn : ∀ y, (y = p₁ l ∨ y = p₁ (l - 1)) → y ∉ stage ends s c e α₀ δ j := by
      rintro y (rfl | rfl)
      · exact hC2 l (by omega) hlM
      · exact hC2 (l - 1) (by omega) (by omega)
    have hn1 : (ends (q₁ l)).1 ∉ stage ends s c e α₀ δ j := hn _ (by
      rcases hP₁.joins l (by omega) hlM with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact Or.inl e1
      · exact Or.inr e1)
    have hn2 : (ends (q₁ l)).2 ∉ stage ends s c e α₀ δ j := hn _ (by
      rcases hP₁.joins l (by omega) hlM with ⟨-, e2⟩ | ⟨-, e2⟩
      · exact Or.inr e2
      · exact Or.inl e2)
    exact fun hb => hb.elim (fun h' => hn1 h'.1) (fun h' => hn2 h'.2)
  intro N
  induction N with
  | zero =>
    intro c S α hN hS hI
    by_cases hC : (∀ x ∈ stage ends s c e α₀ δ j, ¬ Misses ends s c x ε) ∧
        ∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ stage ends s c e α₀ δ j
    · exfalso
      obtain ⟨c', S', α', -, hlt, -⟩ := hS.step hloop hdeg hno he hNB hEU hjn huv hR₁ hR₂ hdisj
        hFH hπε hπFm (hcontOf c S α hS hC.2) hC.1
      have h3 := Finset.card_lt_card hlt
      have h4 := Finset.card_le_univ S'
      omega
    · exact ⟨c, S, α, hS, hI, Subset.rfl, hC⟩
  | succ N ih =>
    intro c S α hN hS hI
    by_cases hC : (∀ x ∈ stage ends s c e α₀ δ j, ¬ Misses ends s c x ε) ∧
        ∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ stage ends s c e α₀ δ j
    · obtain ⟨c', S', α', hS', hlt, hS'T, -⟩ := hS.step hloop hdeg hno he hNB hEU hjn huv hR₁
        hR₂ hdisj hFH hπε hπFm (hcontOf c S α hS hC.2) hC.1
      have h3 := Finset.card_lt_card hlt
      obtain ⟨c'', S'', α'', hS'', hI'', hsub, hC''⟩ := ih c' S' α' (by omega) hS'
        (fun l h1 h2 h' => hC.2 l h1 h2 (hS'T h'))
      exact ⟨c'', S'', α'', hS'', hI'', hlt.subset.trans hsub, hC''⟩
    · exact ⟨c, S, α, hS, hI, Subset.rfl, hC⟩
theorem FrzStateS.phase1_eta [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hjn : j ≤ n)
    (huv : u ≠ v) (huω : u ≠ ω) (hvω : v ≠ ω)
    (hR₁ : Reaches ends s F₁ a₁ u) (hR₂ : Reaches ends s F₂ a₂ v) (hFH : F₁ ∪ F₂ ⊆ H)
    (hτFm : τ ∈ Fm) (hP₁ : IsChainPath ends s c₀ τ ε p₁ q₁ M₁) (hlw : lw ≤ M₁)
    (hω : p₁ lw = ω) (hr₀τ : Misses ends s c₀ (p₁ 0) τ)
    {c : ι → Fin k} {S : Finset V} {α : Fin k}
    (h : FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm False c₀ c S α)
    (hr₀S : p₁ 0 ∈ S)
    (hx : ∃ x ∈ stage ends s c e α₀ δ j, Misses ends s c x ε) : False := by
  set T := stage ends s c e α₀ δ j with hTdef
  obtain ⟨r, hSeq⟩ := h.pre
  have hST : S ⊆ T := hSeq ▸ layer_Wset_subset_stage j r
  have hcl : Closed ends s c T := stage_closed j
  have hel : Elementary ends s c T := elementary_stage hloop hdeg hno he hNB h.proper h.adm hjn
  obtain ⟨x, hxT, hxε⟩ := hx
  have hτz : τ ∈ insert ε Fm := mem_insert_of_mem hτFm
  have hεz : ε ∈ insert ε Fm := mem_insert_self _ _
  have hP₁c := hP₁.of_frozen h.frozen hτz hεz
  have hr₀τ' : Misses ends s c (p₁ 0) τ := (h.frozen.misses_iff _ hτz).mp hr₀τ
  have hK : KempeClosed ends s c τ ε {y | y ∈ T} := hcl.kempeClosed (hST hr₀S) hxT hr₀τ' hxε
  have hωT : ω ∈ T := hω ▸ (hP₁c.mem_iff_of_closed hK lw hlw).mpr (hST hr₀S)
  obtain ⟨d, hd, hωd, -, hne⟩ := h.ωMiss
  have hdα : d = α := by
    rcases hd with (h1 | ⟨y, hy, hyd⟩) | h1
    · exact h1
    · exact (hel ω hωT y (hST hy) (fun h' => h.ωS (h' ▸ hy)) d hωd hyd).elim
    · exact absurd h1 (hne not_false)
  have hωα : Misses ends s c ω α := hdα ▸ hωd
  have hin : ∀ (Fx : Finset ι) (ax y : V), Fx ⊆ H → ax ∈ S → Reaches ends s Fx ax y → y ∈ T := by
    intro Fx ax y hFx hax hR
    by_contra hyT
    obtain ⟨i, hiF, hi, hbi⟩ := hR T (hST hax) hyT
    rcases h.col i (hFx hiF) hi with hA | hεc
    · exact hcl i hi hbi ω hωT (by rw [Allowed.eq_of_boundary hcl hST hi hbi hA]; exact hωα)
    · exact hcl i hi hbi x hxT (by rw [hεc]; exact hxε)
  have huT := hin F₁ a₁ u (subset_union_left.trans hFH) h.a₁S hR₁
  have hvT := hin F₂ a₂ v (subset_union_right.trans hFH) h.a₂S hR₂
  have hmε : ∀ y, y ∈ T → y ∉ S → y ≠ ω →
      (∃ a, (Allowed ends s c S α a ∨ a = ε) ∧ Misses ends s c y a) → Misses ends s c y ε := by
    rintro y hyT hyS hyω ⟨a, ha, hya⟩
    rcases ha with (rfl | ⟨y', hy', hy'a⟩) | rfl
    · exact (hel y hyT ω hωT hyω a hya hωα).elim
    · exact (hel y hyT y' (hST hy') (fun h' => hyS (h' ▸ hy')) a hya hy'a).elim
    · exact hya
  exact hel u huT v hvT huv ε (hmε u huT h.uS huω h.uMiss) (hmε v hvT h.vS hvω h.vMiss)
set_option maxHeartbeats 1600000 in
theorem FrzStateS.step2 [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjn : j ≤ n)
    (huv : u ≠ v) (huω : u ≠ ω) (hvω : v ≠ ω)
    (hR₁ : Reaches ends s F₁ a₁ u) (hR₂ : Reaches ends s F₂ a₂ v)
    (hdisj : Disjoint F₁ F₂) (hFH : F₁ ∪ F₂ ⊆ H)
    (hG₁ : Reaches ends s G₁ b₁ ω) (hG₂ : Reaches ends s G₂ b₂ ω)
    (hdisjG : Disjoint G₁ G₂) (hGH : G₁ ∪ G₂ ⊆ H)
    (hGε : ∀ i ∈ G₁ ∪ G₂, i ∈ s → c₀ i ≠ ε)
    (hπε : π ≠ ε) (hπFm : π ∉ Fm) {c : ι → Fin k} {S : Finset V} {α : Fin k}
    (h : FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm True c₀ c S α)
    (hb₁ : b₁ ∈ stage ends s c e α₀ δ j) (hb₂ : b₂ ∈ stage ends s c e α₀ δ j)
    (hstop : FrzStopS ends s e α₀ δ j c π α z H S ε) :
    ∃ (c' : ι → Fin k) (S' : Finset V) (α' : Fin k),
      FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm True c₀ c' S' α' ∧ S ⊂ S' ∧
        S' ⊆ stage ends s c e α₀ δ j ∧
        FrzExitIn ends s c π α z (stage ends s c e α₀ δ j) S' := by
  set T := stage ends s c e α₀ δ j with hTdef
  obtain ⟨r, hSeq⟩ := h.pre
  have hST : S ⊆ T := hSeq ▸ layer_Wset_subset_stage j r
  have hcl : Closed ends s c T := stage_closed j
  have hel : Elementary ends s c T := elementary_stage hloop hdeg hno he hNB h.proper h.adm hjn
  obtain ⟨dω, hdω, hωd, hΩ, -⟩ := h.ωMiss
  obtain ⟨hdα, -⟩ := hΩ trivial
  obtain ⟨a, ha, hua⟩ := h.uMiss
  obtain ⟨b, hb, hvb⟩ := h.vMiss
  have hGε' : ∀ i ∈ G₁ ∪ G₂, i ∈ s → c i ≠ ε := by
    intro i hiG hi hci
    have := h.frozen i hi (Or.inr (by rw [hci]; exact mem_insert_self _ _))
    exact hGε i hiG hi (this.trans hci)
  have hωε : ω ∈ T → Misses ends s c ω ε := by
    intro hωT
    rcases hdω with (rfl | ⟨y, hy, hyd⟩) | rfl
    · exact absurd rfl hdα
    · exact (hel ω hωT y (hST hy) (fun h' => h.ωS (h' ▸ hy)) dω hωd hyd).elim
    · exact hωd
  have hin : ∀ y d, y ∉ S → (Allowed ends s c S α d ∨ d = ε) → Misses ends s c y d → y ∈ T →
      Misses ends s c y α ∨ Misses ends s c y ε := by
    intro y d hyS hd hyd hyT
    rcases hd with (rfl | ⟨y', hy', hy'd⟩) | rfl
    · exact Or.inl hyd
    · exact (hel y hyT y' (hST hy') (fun h' => hyS (h' ▸ hy')) d hyd hy'd).elim
    · exact Or.inr hyd
  have hbd : ∀ i ∈ H, i ∈ s → IsBoundary ends T i → c i = α ∨ c i = ε := by
    intro i hiH hi hbd
    rcases h.col i hiH hi with hA | hE
    · exact Or.inl (Allowed.eq_of_boundary hcl hST hi hbd hA)
    · exact Or.inr hE
  have hbG : ∀ i ∈ G₁ ∪ G₂, i ∈ s → IsBoundary ends T i → c i = α := fun i hiG hi hbd' =>
    (hbd i (hGH hiG) hi hbd').resolve_right (hGε' i hiG hi)
  have hnoα : ∀ x ∈ T, ¬ Misses ends s c x α := by
    intro x₀ hx₀ hx₀α
    have hωT : ω ∈ T := by
      by_contra hωT
      obtain ⟨i, hiG, hi, hbi⟩ := hG₁ T hb₁ hωT
      exact hcl i hi hbi x₀ hx₀ (by rw [hbG i (mem_union_left _ hiG) hi hbi]; exact hx₀α)
    have hωε' := hωε hωT
    have hinT : ∀ (Fx : Finset ι) (ax y : V), Fx ⊆ H → ax ∈ S → Reaches ends s Fx ax y →
        y ∈ T := by
      intro Fx ax y hFx hax hR
      by_contra hyT
      obtain ⟨i, hiF, hi, hbi⟩ := hR T (hST hax) hyT
      rcases hbd i (hFx hiF) hi hbi with hc' | hc'
      · exact hcl i hi hbi x₀ hx₀ (by rw [hc']; exact hx₀α)
      · exact hcl i hi hbi ω hωT (by rw [hc']; exact hωε')
    have huT := hinT F₁ a₁ u (subset_union_left.trans hFH) h.a₁S hR₁
    have hvT := hinT F₂ a₂ v (subset_union_right.trans hFH) h.a₂S hR₂
    have huα : Misses ends s c u α := (hin u a h.uS ha hua huT).resolve_right
      fun h' => hel u huT ω hωT huω ε h' hωε'
    have hvα : Misses ends s c v α := (hin v b h.vS hb hvb hvT).resolve_right
      fun h' => hel v hvT ω hωT hvω ε h' hωε'
    exact hel u huT v hvT huv α huα hvα
  by_cases hωT : ω ∈ T
  · have hωε' := hωε hωT
    have hout : ∀ y d, y ∉ S → y ≠ ω → (Allowed ends s c S α d ∨ d = ε) →
        Misses ends s c y d → y ∉ T := by
      intro y d hyS hyω hd hyd hyT
      rcases hin y d hyS hd hyd hyT with h' | h'
      · exact hnoα y hyT h'
      · exact hel y hyT ω hωT hyω ε h' hωε'
    have huT := hout u a h.uS huω ha hua
    have hvT := hout v b h.vS hvω hb hvb
    have hcF : ∀ i ∈ F₁ ∪ F₂, i ∈ s → IsBoundary ends T i → c i = α := fun i hiF hi hbi =>
      (hbd i (hFH hiF) hi hbi).resolve_right fun hc' =>
        hcl i hi hbi ω hωT (by rw [hc']; exact hωε')
    obtain ⟨i₁, hi₁F, hi₁s, hb₁'⟩ := hR₁ T (hST h.a₁S) huT
    obtain ⟨i₂, hi₂F, hi₂s, hb₂'⟩ := hR₂ T (hST h.a₂S) hvT
    exact h.advance hloop hdeg hno he hNB hEU hjn hπε hπFm hnoα hstop
      (hFH (mem_union_left _ hi₁F)) (hFH (mem_union_right _ hi₂F)) hi₁s hi₂s hb₁' hb₂'
      (hcF i₁ (mem_union_left _ hi₁F) hi₁s hb₁') (hcF i₂ (mem_union_right _ hi₂F) hi₂s hb₂')
      (fun h12 => Finset.disjoint_left.mp hdisj hi₁F (h12 ▸ hi₂F))
  · obtain ⟨i₁, hi₁G, hi₁s, hb₁'⟩ := hG₁ T hb₁ hωT
    obtain ⟨i₂, hi₂G, hi₂s, hb₂'⟩ := hG₂ T hb₂ hωT
    exact h.advance hloop hdeg hno he hNB hEU hjn hπε hπFm hnoα hstop
      (hGH (mem_union_left _ hi₁G)) (hGH (mem_union_right _ hi₂G)) hi₁s hi₂s hb₁' hb₂'
      (hbG i₁ (mem_union_left _ hi₁G) hi₁s hb₁') (hbG i₂ (mem_union_right _ hi₂G) hi₂s hb₂')
      (fun h12 => Finset.disjoint_left.mp hdisjG hi₁G (h12 ▸ hi₂G))
theorem FrzStateS.run2 [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjn : j ≤ n)
    (huv : u ≠ v) (huω : u ≠ ω) (hvω : v ≠ ω)
    (hR₁ : Reaches ends s F₁ a₁ u) (hR₂ : Reaches ends s F₂ a₂ v)
    (hdisj : Disjoint F₁ F₂) (hFH : F₁ ∪ F₂ ⊆ H)
    (hG₁ : Reaches ends s G₁ b₁ ω) (hG₂ : Reaches ends s G₂ b₂ ω)
    (hdisjG : Disjoint G₁ G₂) (hGH : G₁ ∪ G₂ ⊆ H)
    (hGε : ∀ i ∈ G₁ ∪ G₂, i ∈ s → c₀ i ≠ ε) (hπε : π ≠ ε) (hπFm : π ∉ Fm)
    (Good : (ι → Fin k) → Finset V → Fin k → Prop)
    (hGood : ∀ c S α, FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm True c₀ c S α →
      Good c S α → (b₁ ∈ stage ends s c e α₀ δ j ∧ b₂ ∈ stage ends s c e α₀ δ j) ∧
        FrzStopS ends s e α₀ δ j c π α z H S ε)
    (hGoodS : ∀ c S α c' S' α',
      FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm True c₀ c S α → Good c S α →
      S ⊂ S' → S' ⊆ stage ends s c e α₀ δ j →
      FrzExitIn ends s c π α z (stage ends s c e α₀ δ j) S' → Good c' S' α')
    {c : ι → Fin k} {S : Finset V} {α : Fin k}
    (h : FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm True c₀ c S α)
    (hG : Good c S α) : False := by
  suffices key : ∀ N, ∀ (c : ι → Fin k) (S : Finset V) (α : Fin k),
      Fintype.card V - S.card ≤ N →
      FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm True c₀ c S α → Good c S α → False
    from key _ c S α le_rfl h hG
  intro N
  induction N with
  | zero =>
    intro c S α hN hS hG
    obtain ⟨⟨hb₁, hb₂⟩, hst⟩ := hGood c S α hS hG
    obtain ⟨c', S', α', -, hlt, -⟩ := hS.step2 hloop hdeg hno he hNB hEU hjn huv
      huω hvω hR₁ hR₂ hdisj hFH hG₁ hG₂ hdisjG hGH hGε hπε hπFm hb₁ hb₂ hst
    have h3 := Finset.card_lt_card hlt
    have h4 := Finset.card_le_univ S'
    omega
  | succ N ih =>
    intro c S α hN hS hG
    obtain ⟨⟨hb₁, hb₂⟩, hst⟩ := hGood c S α hS hG
    obtain ⟨c', S', α', hS', hlt, hS'T, hex⟩ := hS.step2 hloop hdeg hno he hNB hEU hjn huv
      huω hvω hR₁ hR₂ hdisj hFH hG₁ hG₂ hdisjG hGH hGε hπε hπFm hb₁ hb₂ hst
    have h3 := Finset.card_lt_card hlt
    exact ih c' S' α' (by omega) hS' (hGoodS c S α c' S' α' hS hG hlt hS'T hex)
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}
structure IsWalk (ends : ι → V × V) (s : Finset ι) (x : ℕ → V) (g : ℕ → ι) (m : ℕ) : Prop where
  mem : ∀ l, 1 ≤ l → l ≤ m → g l ∈ s
  joins : ∀ l, 1 ≤ l → l ≤ m → Joins ends (g l) (x l) (x (l - 1))
theorem IsChainPath.isWalk {a b : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c a b x g m) : IsWalk ends s x g m :=
  ⟨hP.mem, hP.joins⟩
noncomputable def segE (g : ℕ → ι) (lo hi : ℕ) : Finset ι := (Icc (lo + 1) hi).image g
theorem mem_segE {g : ℕ → ι} {lo hi : ℕ} {i : ι} :
    i ∈ segE g lo hi ↔ ∃ l, lo + 1 ≤ l ∧ l ≤ hi ∧ g l = i := by
  simp [segE, and_assoc]
theorem IsWalk.reaches_seg {x : ℕ → V} {g : ℕ → ι} {m : ℕ} [Fintype V]
    (hW : IsWalk ends s x g m) {lo hi : ℕ} (hlh : lo ≤ hi) (hhm : hi ≤ m) :
    Reaches ends s (segE g lo hi) (x lo) (x hi) := by
  intro X hlo hhi
  have hex : ∃ n, lo ≤ n ∧ x n ∉ X := ⟨hi, hlh, hhi⟩
  obtain ⟨n, ⟨hln, hn⟩, hmin⟩ : ∃ n, (lo ≤ n ∧ x n ∉ X) ∧ ∀ n' < n, ¬ (lo ≤ n' ∧ x n' ∉ X) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun n' h => Nat.find_min hex h⟩
  have hnhi : n ≤ hi := by
    by_contra h
    exact hmin hi (by omega) ⟨hlh, hhi⟩
  have hlon : lo < n := by
    rcases Nat.lt_or_ge lo n with h | h
    · exact h
    · exact absurd (show n = lo by omega ▸ hlo) hn
  have hprev : x (n - 1) ∈ X := by
    by_contra h
    exact hmin (n - 1) (by omega) ⟨by omega, h⟩
  refine ⟨g n, mem_segE.mpr ⟨n, by omega, hnhi, rfl⟩, hW.mem n (by omega) (by omega), ?_⟩
  rcases hW.joins n (by omega) (by omega) with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Or.inr ⟨by rw [e1]; exact hn, by rw [e2]; exact hprev⟩
  · exact Or.inl ⟨by rw [e1]; exact hprev, by rw [e2]; exact hn⟩
theorem IsWalk.ends_at {x : ℕ → V} {g : ℕ → ι} {m : ℕ} (hW : IsWalk ends s x g m) {l : ℕ}
    (h1 : 1 ≤ l) (hl : l ≤ m) :
    ((ends (g l)).1 = x (l - 1) ∧ (ends (g l)).2 = x l) ∨
      ((ends (g l)).1 = x l ∧ (ends (g l)).2 = x (l - 1)) := by
  rcases hW.joins l h1 hl with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Or.inr ⟨e1, e2⟩
  · exact Or.inl ⟨e1, e2⟩
theorem IsWalk.rev {x : ℕ → V} {g : ℕ → ι} {m : ℕ} (hW : IsWalk ends s x g m) :
    IsWalk ends s (fun l => x (m - l)) (fun l => g (m + 1 - l)) m := by
  refine ⟨fun l h1 hl => hW.mem _ (by omega) (by omega), fun l h1 hl => ?_⟩
  have hJ := hW.joins (m + 1 - l) (by omega) (by omega)
  have e1 : m + 1 - l - 1 = m - l := by omega
  have e2 : m + 1 - l = m - (l - 1) := by omega
  rw [e1] at hJ
  show Joins ends (g (m + 1 - l)) (x (m - l)) (x (m - (l - 1)))
  rw [← e2]
  exact hJ.symm
theorem IsWalk.append {x y : ℕ → V} {g h : ℕ → ι} {m n : ℕ} (hW : IsWalk ends s x g m)
    (hW' : IsWalk ends s y h n) (hxy : x m = y 0) :
    IsWalk ends s (fun l => if l ≤ m then x l else y (l - m))
      (fun l => if l ≤ m then g l else h (l - m)) (m + n) := by
  refine ⟨fun l h1 hl => ?_, fun l h1 hl => ?_⟩
  · by_cases hlm : l ≤ m
    · rw [if_pos hlm]; exact hW.mem l h1 hlm
    · rw [if_neg hlm]; exact hW'.mem (l - m) (by omega) (by omega)
  · by_cases hlm : l ≤ m
    · have hl1 : l - 1 ≤ m := by omega
      rw [if_pos hlm, if_pos hlm, if_pos hl1]; exact hW.joins l h1 hlm
    · have hJ := hW'.joins (l - m) (by omega) (by omega)
      show Joins ends (if l ≤ m then g l else h (l - m)) (if l ≤ m then x l else y (l - m))
        (if l - 1 ≤ m then x (l - 1) else y (l - 1 - m))
      rw [if_neg hlm, if_neg hlm]
      by_cases hl1 : l - 1 ≤ m
      · have hl1' : l - 1 = m := by omega
        rw [if_pos hl1]
        rw [hl1', hxy]
        have : l - m - 1 = 0 := by omega
        rw [this] at hJ
        exact hJ
      · rw [if_neg hl1]
        have : l - 1 - m = l - m - 1 := by omega
        rw [this]
        exact hJ
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι}
omit [Fintype V] in
theorem IsWalk.end_cases {x : ℕ → V} {g : ℕ → ι} {m : ℕ} (hW : IsWalk ends s x g m) {l : ℕ}
    (h1 : 1 ≤ l) (hl : l ≤ m) {y : V} (hy : (ends (g l)).1 = y ∨ (ends (g l)).2 = y) :
    y = x (l - 1) ∨ y = x l := by
  rcases hW.ends_at h1 hl with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hy with h | h
  · exact Or.inl (h ▸ e1)
  · exact Or.inr (h ▸ e2)
  · exact Or.inr (h ▸ e1)
  · exact Or.inl (h ▸ e2)
omit [Fintype V] in
theorem IsWalk.end_right {x : ℕ → V} {g : ℕ → ι} {m : ℕ} (hW : IsWalk ends s x g m) {l : ℕ}
    (h1 : 1 ≤ l) (hl : l ≤ m) : (ends (g l)).1 = x l ∨ (ends (g l)).2 = x l := by
  rcases hW.ends_at h1 hl with ⟨_, e2⟩ | ⟨e1, _⟩
  · exact Or.inr e2
  · exact Or.inl e1
omit [Fintype V] in
theorem IsWalk.end_left {x : ℕ → V} {g : ℕ → ι} {m : ℕ} (hW : IsWalk ends s x g m) {l : ℕ}
    (h1 : 1 ≤ l) (hl : l ≤ m) : (ends (g l)).1 = x (l - 1) ∨ (ends (g l)).2 = x (l - 1) := by
  rcases hW.ends_at h1 hl with ⟨e1, _⟩ | ⟨_, e2⟩
  · exact Or.inl e1
  · exact Or.inr e2
theorem walk_tail {p : ℕ → V} {q : ℕ → ι} {M Lx : ℕ} (hP : IsWalk ends s p q M) (hLM : Lx ≤ M)
    {T : Finset V} (hout : ∀ n, Lx < n → n ≤ M → p n ∉ T) {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hW : IsWalk ends s x g m) (h0 : x 0 ∈ T) (hm : x m ∉ T)
    (hbd : ∀ l, 1 ≤ l → l ≤ m → IsBoundary ends T (g l) → ∃ l', 1 ≤ l' ∧ l' ≤ M ∧ q l' = g l) :
    ∃ t n, t ≤ m ∧ n ≤ Lx ∧ x t = p n ∧ (∀ l, t < l → l ≤ m → x l ∉ T) ∧
      (∀ l, t < l → l ≤ m → ∀ n' ≤ Lx, x l ≠ p n') := by
  set tl := Nat.findGreatest (fun t => x t ∈ T) m with htl
  have htlT : x tl ∈ T := Nat.findGreatest_spec (P := fun t => x t ∈ T) (Nat.zero_le m) h0
  have htlm : tl ≤ m := Nat.findGreatest_le m
  have hafter : ∀ l, tl < l → l ≤ m → x l ∉ T := fun l h1 h2 =>
    Nat.findGreatest_is_greatest h1 h2
  have htlm' : tl < m := by
    rcases Nat.lt_or_ge tl m with h | h
    · exact h
    · exact absurd (show tl = m by omega ▸ htlT) hm
  have hb : IsBoundary ends T (g (tl + 1)) := by
    have hJ := hW.joins (tl + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hJ
    have h1 := hafter (tl + 1) (by omega) (by omega)
    unfold IsBoundary
    rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · right; rw [e1, e2]; exact ⟨h1, htlT⟩
    · left; rw [e1, e2]; exact ⟨htlT, h1⟩
  obtain ⟨l', hl'1, hl'M, hq⟩ := hbd (tl + 1) (by omega) (by omega) hb
  have hend : (ends (q l')).1 = x tl ∨ (ends (q l')).2 = x tl := by
    rw [hq]; simpa using hW.end_left (l := tl + 1) (by omega) (by omega)
  have hA : ∃ n ≤ Lx, x tl = p n := by
    rcases hP.end_cases hl'1 hl'M hend with h | h
    · refine ⟨l' - 1, ?_, h⟩
      by_contra hc
      exact hout (l' - 1) (by omega) (by omega) (h ▸ htlT)
    · refine ⟨l', ?_, h⟩
      by_contra hc
      exact hout l' (by omega) hl'M (h ▸ htlT)
  set ts := Nat.findGreatest (fun t => ∃ n ≤ Lx, x t = p n) m with hts
  have htsA : ∃ n ≤ Lx, x ts = p n :=
    Nat.findGreatest_spec (P := fun t => ∃ n ≤ Lx, x t = p n) htlm hA
  have htsm : ts ≤ m := Nat.findGreatest_le m
  have htlts : tl ≤ ts := Nat.le_findGreatest htlm hA
  obtain ⟨n, hn, hxn⟩ := htsA
  refine ⟨ts, n, htsm, hn, hxn, fun l h1 h2 => hafter l (by omega) h2, fun l h1 h2 n' hn' h => ?_⟩
  exact Nat.findGreatest_is_greatest (P := fun t => ∃ n ≤ Lx, x t = p n) h1 h2 ⟨n', hn', h⟩
theorem splice_two {p : ℕ → V} {q : ℕ → ι} {M Lx : ℕ} (hP : IsWalk ends s p q M)
    (hqinj : ∀ a b, 1 ≤ a → a ≤ M → 1 ≤ b → b ≤ M → q a = q b → a = b) (hLM : Lx ≤ M)
    {T : Finset V} (hout : ∀ n, Lx < n → n ≤ M → p n ∉ T) {x₁ x₂ : ℕ → V} {g₁ g₂ : ℕ → ι}
    {m₁ m₂ : ℕ} (hW₁ : IsWalk ends s x₁ g₁ m₁) (hW₂ : IsWalk ends s x₂ g₂ m₂)
    (h₁0 : x₁ 0 ∈ T) (h₁m : x₁ m₁ ∉ T) (h₂0 : x₂ 0 ∈ T) (h₂m : x₂ m₂ ∉ T)
    (hbd₁ : ∀ l, 1 ≤ l → l ≤ m₁ → IsBoundary ends T (g₁ l) → ∃ l', 1 ≤ l' ∧ l' ≤ M ∧ q l' = g₁ l)
    (hbd₂ : ∀ l, 1 ≤ l → l ≤ m₂ → IsBoundary ends T (g₂ l) → ∃ l', 1 ≤ l' ∧ l' ≤ M ∧ q l' = g₂ l)
    (hdisj : ∀ l₁ l₂, 1 ≤ l₁ → l₁ ≤ m₁ → 1 ≤ l₂ → l₂ ≤ m₂ → g₁ l₁ ≠ g₂ l₂) :
    ∃ (F₅ F₆ : Finset ι) (e₅ e₆ : V), Reaches ends s F₅ (p 0) e₅ ∧ Reaches ends s F₆ (p Lx) e₆ ∧
      Disjoint F₅ F₆ ∧ ((e₅ = x₁ m₁ ∧ e₆ = x₂ m₂) ∨ (e₅ = x₂ m₂ ∧ e₆ = x₁ m₁)) ∧
      ∀ i ∈ F₅ ∪ F₆, (∃ l, 1 ≤ l ∧ l ≤ Lx ∧ q l = i) ∨
        (((∃ l, 1 ≤ l ∧ l ≤ m₁ ∧ g₁ l = i) ∨ (∃ l, 1 ≤ l ∧ l ≤ m₂ ∧ g₂ l = i)) ∧
          ¬ ((ends i).1 ∈ T ∧ (ends i).2 ∈ T)) := by
  obtain ⟨t₁, n₁, ht₁, hn₁, hx₁, hT₁, hN₁⟩ := walk_tail hP hLM hout hW₁ h₁0 h₁m hbd₁
  obtain ⟨t₂, n₂, ht₂, hn₂, hx₂, hT₂, hN₂⟩ := walk_tail hP hLM hout hW₂ h₂0 h₂m hbd₂
  have tailNot : ∀ {x : ℕ → V} {g : ℕ → ι} {m t : ℕ}, IsWalk ends s x g m →
      (∀ l, t < l → l ≤ m → ∀ n' ≤ Lx, x l ≠ p n') →
      ∀ l, t < l → l ≤ m → ∀ l', 1 ≤ l' → l' ≤ Lx → g l ≠ q l' := by
    intro x g m t hW hN l hl hlm l' hl'1 hl'L heq
    have h := hW.end_right (l := l) (by omega) hlm
    rw [heq] at h
    rcases hP.end_cases hl'1 (by omega) h with h' | h'
    · exact hN l hl hlm (l' - 1) (by omega) h'
    · exact hN l hl hlm l' hl'L h'
  have tailOut : ∀ {x : ℕ → V} {g : ℕ → ι} {m t : ℕ}, IsWalk ends s x g m →
      (∀ l, t < l → l ≤ m → x l ∉ T) → ∀ l, t < l → l ≤ m →
        ¬ ((ends (g l)).1 ∈ T ∧ (ends (g l)).2 ∈ T) := by
    intro x g m t hW hT' l hl hlm ⟨h1, h2⟩
    rcases hW.end_right (l := l) (by omega) hlm with h | h
    · exact hT' l hl hlm (h ▸ h1)
    · exact hT' l hl hlm (h ▸ h2)
  have hR₁ : Reaches ends s (segE g₁ t₁ m₁) (p n₁) (x₁ m₁) := hx₁ ▸ hW₁.reaches_seg ht₁ le_rfl
  have hR₂ : Reaches ends s (segE g₂ t₂ m₂) (p n₂) (x₂ m₂) := hx₂ ▸ hW₂.reaches_seg ht₂ le_rfl
  have assemble : ∀ (xa xb : ℕ → V) (ga gb : ℕ → ι) (ma mb ta tb na nb : ℕ),
      IsWalk ends s xa ga ma → IsWalk ends s xb gb mb → na ≤ nb → nb ≤ Lx →
      (∀ l, ta < l → l ≤ ma → ∀ n' ≤ Lx, xa l ≠ p n') →
      (∀ l, tb < l → l ≤ mb → ∀ n' ≤ Lx, xb l ≠ p n') →
      (∀ l, ta < l → l ≤ ma → xa l ∉ T) → (∀ l, tb < l → l ≤ mb → xb l ∉ T) →
      (∀ la lb, 1 ≤ la → la ≤ ma → 1 ≤ lb → lb ≤ mb → ga la ≠ gb lb) →
      Reaches ends s (segE ga ta ma) (p na) (xa ma) →
      Reaches ends s (segE gb tb mb) (p nb) (xb mb) →
      Reaches ends s (segE q 0 na ∪ segE ga ta ma) (p 0) (xa ma) ∧
        Reaches ends s (segE q nb Lx ∪ segE gb tb mb) (p Lx) (xb mb) ∧
        Disjoint (segE q 0 na ∪ segE ga ta ma) (segE q nb Lx ∪ segE gb tb mb) ∧
        ∀ i ∈ (segE q 0 na ∪ segE ga ta ma) ∪ (segE q nb Lx ∪ segE gb tb mb),
          (∃ l, 1 ≤ l ∧ l ≤ Lx ∧ q l = i) ∨
            (((∃ l, 1 ≤ l ∧ l ≤ ma ∧ ga l = i) ∨ (∃ l, 1 ≤ l ∧ l ≤ mb ∧ gb l = i)) ∧
              ¬ ((ends i).1 ∈ T ∧ (ends i).2 ∈ T)) := by
    intro xa xb ga gb ma mb ta tb na nb hWa hWb hab hbL hNa hNb hTa hTb hdab hRa hRb
    refine ⟨(hP.reaches_seg (Nat.zero_le _) (by omega)).trans hRa,
      ((hP.reaches_seg hbL hLM).symm).trans hRb, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro i hi hi'
      rw [mem_union, mem_segE, mem_segE] at hi hi'
      rcases hi with ⟨l, hl1, hl2, rfl⟩ | ⟨l, hl1, hl2, rfl⟩ <;>
        rcases hi' with ⟨l', hl1', hl2', h'⟩ | ⟨l', hl1', hl2', h'⟩
      · have := hqinj l' l (by omega) (by omega) (by omega) (by omega) h'
        omega
      · exact tailNot hWb hNb l' (by omega) hl2' l (by omega) (by omega) h'
      · exact tailNot hWa hNa l (by omega) hl2 l' (by omega) (by omega) h'.symm
      · exact hdab l l' (by omega) hl2 (by omega) hl2' h'.symm
    · intro i hi
      simp only [mem_union, mem_segE] at hi
      rcases hi with (⟨l, hl1, hl2, rfl⟩ | ⟨l, hl1, hl2, rfl⟩) |
          (⟨l, hl1, hl2, rfl⟩ | ⟨l, hl1, hl2, rfl⟩)
      · exact Or.inl ⟨l, by omega, by omega, rfl⟩
      · exact Or.inr ⟨Or.inl ⟨l, by omega, hl2, rfl⟩, tailOut hWa hTa l (by omega) hl2⟩
      · exact Or.inl ⟨l, by omega, hl2, rfl⟩
      · exact Or.inr ⟨Or.inr ⟨l, by omega, hl2, rfl⟩, tailOut hWb hTb l (by omega) hl2⟩
  rcases le_total n₁ n₂ with h12 | h21
  · obtain ⟨hA, hB, hD, hC⟩ := assemble x₁ x₂ g₁ g₂ m₁ m₂ t₁ t₂ n₁ n₂ hW₁ hW₂ h12 hn₂ hN₁ hN₂
      hT₁ hT₂ hdisj hR₁ hR₂
    exact ⟨_, _, _, _, hA, hB, hD, Or.inl ⟨rfl, rfl⟩, hC⟩
  · obtain ⟨hA, hB, hD, hC⟩ := assemble x₂ x₁ g₂ g₁ m₂ m₁ t₂ t₁ n₂ n₁ hW₂ hW₁ h21 hn₁ hN₂ hN₁
      hT₂ hT₁ (fun la lb h1 h2 h3 h4 h => hdisj lb la h3 h4 h1 h2 h.symm) hR₂ hR₁
    refine ⟨_, _, _, _, hA, hB, hD, Or.inr ⟨rfl, rfl⟩, fun i hi => ?_⟩
    rcases hC i hi with h | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨h.symm, h'⟩
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {j : ℕ}
  {z : V} {π : Fin k} {H : Finset ι} {a₁ a₂ u v ω : V} {ε : Fin k}
  {Fm : Finset (Fin k)} {Ω : Prop} {c₀ : ι → Fin k}
set_option maxHeartbeats 4000000 in
theorem FrzStateS.final [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjn : j ≤ n)
    {c : ι → Fin k} {S : Finset V} {α : Fin k}
    (h : FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm Ω c₀ c S α)
    {p : ℕ → V} {q : ℕ → ι} {M lx Lx r' : ℕ} (hP : IsChainPath ends s c π α p q M)
    (hp0 : p 0 = z) (hlxL : lx < Lx) (hLM : Lx < M)
    (havoid : ∀ l, lx < l → l ≤ M → p l ∉ S)
    (hFe : ∀ i ∈ H, i ∈ s → c i = α → ∃ l, lx < l ∧ l ≤ M ∧ q l = i)
    (hnoα : ∀ x ∈ stage ends s c e α₀ δ j, ¬ Misses ends s c x α)
    (hpLT : p Lx ∈ stage ends s c e α₀ δ j)
    (hlast : ∀ n', Lx < n' → n' ≤ M → p n' ∉ stage ends s c e α₀ δ j)
    (hE : IsExit ends s c π α (stage ends s c e α₀ δ j) (fun n' => p (Lx + n'))
      (fun n' => q (Lx + n')) (M - Lx))
    (hr' : p Lx ∈ layer ends s c (Wset ends s c e α₀ δ j) r')
    (hmin : ∀ m < r', p Lx ∉ layer ends s c (Wset ends s c e α₀ δ j) m)
    (hεS' : ∃ x ∈ layer ends s c (Wset ends s c e α₀ δ j) r', Misses ends s c x ε)
    (hεin : ∀ i ∈ H, i ∈ s → c i = ε →
      (ends i).1 ∈ stage ends s c e α₀ δ j ∧ (ends i).2 ∈ stage ends s c e α₀ δ j)
    {x₁ x₂ : ℕ → V} {g₁ g₂ : ℕ → ι} {m₁ m₂ : ℕ} (hW₁ : IsWalk ends s x₁ g₁ m₁)
    (hW₂ : IsWalk ends s x₂ g₂ m₂)
    (h₁0 : x₁ 0 ∈ stage ends s c e α₀ δ j) (h₁m : x₁ m₁ ∉ stage ends s c e α₀ δ j)
    (h₂0 : x₂ 0 ∈ stage ends s c e α₀ δ j) (h₂m : x₂ m₂ ∉ stage ends s c e α₀ δ j)
    (hg₁H : ∀ l, 1 ≤ l → l ≤ m₁ → g₁ l ∈ H) (hg₂H : ∀ l, 1 ≤ l → l ≤ m₂ → g₂ l ∈ H)
    (hdisj : ∀ l₁ l₂, 1 ≤ l₁ → l₁ ≤ m₁ → 1 ≤ l₂ → l₂ ≤ m₂ → g₁ l₁ ≠ g₂ l₂)
    (hne : x₁ m₁ ≠ x₂ m₂)
    (hm₁ : ∃ d, (Allowed ends s c S α d ∨ d = ε) ∧ Misses ends s c (x₁ m₁) d)
    (hm₂ : ∃ d, (Allowed ends s c S α d ∨ d = ε) ∧ Misses ends s c (x₂ m₂) d) : False := by
  set W := Wset ends s c e α₀ δ j with hWdef
  set T := stage ends s c e α₀ δ j with hTdef
  obtain ⟨r, hSeq⟩ := h.pre
  have hc := h.proper
  have hadm := h.adm
  have hST : S ⊆ T := hSeq ▸ layer_Wset_subset_stage j r
  have hcl : Closed ends s c T := stage_closed j
  have hel : Elementary ends s c T := elementary_stage hloop hdeg hno he hNB hc hadm hjn
  have hWS : W ⊆ S := hSeq ▸ subset_layer W r
  have hzS := h.zS
  have hzT : z ∈ T := hST hzS
  have hzπ := h.zπ
  have hx'S : p Lx ∉ S := havoid Lx hlxL hLM.le
  have hrr' : r < r' := by
    by_contra hle
    push Not at hle
    exact hx'S (hSeq ▸ layer_mono W hle hr')
  set S' := layer ends s c W r' with hS'def
  have hSS' : S ⊆ S' := hSeq ▸ layer_mono W hrr'.le
  have hS'T : S' ⊆ T := layer_Wset_subset_stage j r'
  have hbd : ∀ {x : ℕ → V} {g : ℕ → ι} {m : ℕ}, (∀ l, 1 ≤ l → l ≤ m → g l ∈ H) →
      IsWalk ends s x g m → ∀ l, 1 ≤ l → l ≤ m → IsBoundary ends T (g l) →
        ∃ l', 1 ≤ l' ∧ l' ≤ M ∧ q l' = g l := by
    intro x g m hgH hW l h1 hlm hb
    have hi := hW.mem l h1 hlm
    have hcα : c (g l) = α := by
      rcases h.col _ (hgH l h1 hlm) hi with hA | hεc
      · exact Allowed.eq_of_boundary hcl hST hi hb hA
      · exfalso
        obtain ⟨x0, hx0, hx0ε⟩ := hεS'
        exact hcl _ hi hb x0 (hS'T hx0) (by rw [hεc]; exact hx0ε)
    obtain ⟨l', hl', hl'M, hq⟩ := hFe _ (hgH l h1 hlm) hi hcα
    exact ⟨l', by omega, hl'M, hq⟩
  obtain ⟨F₅, F₆, e₅, e₆, hR₅, hR₆, hD, hends, hF⟩ :=
    splice_two hP.isWalk (fun a b ha1 ha2 hb1 hb2 hab => hP.edge_inj ha1 ha2 hb1 hb2 hab) hLM.le
      (T := T) hlast hW₁ hW₂ h₁0 h₁m h₂0 h₂m (hbd hg₁H hW₁) (hbd hg₂H hW₂) hdisj
  have he₅T : e₅ ∉ T := by rcases hends with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
  have he₆T : e₆ ∉ T := by rcases hends with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
  have he56 : e₅ ≠ e₆ := by
    rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne
    · exact hne.symm
  have hm₅ : ∃ d, (Allowed ends s c S α d ∨ d = ε) ∧ Misses ends s c e₅ d := by
    rcases hends with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
  have hm₆ : ∃ d, (Allowed ends s c S α d ∨ d = ε) ∧ Misses ends s c e₆ d := by
    rcases hends with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
  have hcolF : ∀ i ∈ F₅ ∪ F₆, i ∈ s → ((c i = π ∨ c i = α) ∧ ∃ l, 1 ≤ l ∧ l ≤ Lx ∧ q l = i) ∨
      (Allowed ends s c S α (c i) ∧ ¬ ((ends i).1 ∈ T ∧ (ends i).2 ∈ T)) := by
    intro i hiF hi
    rcases hF i hiF with ⟨l, hl1, hl2, rfl⟩ | ⟨hw, hnot⟩
    · exact Or.inl ⟨hP.col l hl1 (by omega), l, hl1, hl2, rfl⟩
    · refine Or.inr ⟨?_, hnot⟩
      have hiH : i ∈ H := by
        rcases hw with ⟨l, hl1, hl2, rfl⟩ | ⟨l, hl1, hl2, rfl⟩
        · exact hg₁H l hl1 hl2
        · exact hg₂H l hl1 hl2
      rcases h.col i hiH hi with hA | hεc
      · exact hA
      · exact absurd (hεin i hiH hi hεc) hnot
  obtain ⟨α', hα'⟩ := exists_misses hdeg s c (p Lx)
  have hzx' : z ≠ p Lx := fun h' => hx'S (h' ▸ hzS)
  have hα'π : α' ≠ π := fun h' => hel _ hpLT z hzT hzx'.symm α' hα' (h' ▸ hzπ)
  have hα'α : α' ≠ α := fun h' => hnoα _ hpLT (h' ▸ hα')
  have hα'S : ∀ y ∈ S, ¬ Misses ends s c y α' := fun y hy hyα =>
    hel _ hpLT y (hST hy) (fun h' => hx'S (h' ▸ hy)) α' hα' hyα
  have hK : KempeClosed ends s c π α' {v | v ∉ T} := hcl.kempeClosed_compl hzT hpLT hzπ hα'
  set φ := kempeSwap ends c π α' {v | v ∉ T} with hφdef
  have hφp : ProperOn ends s φ := hc.kempeSwap hK
  have hA : AgreeAt ends s c φ T := agreeAt_kempeSwap_of_disjoint hK (fun v hv h => h hv)
  have hIn : AgreeIn ends s c φ T := hA.agreeIn
  have hcl' : Closed ends s φ T := hA.closed_iff.mp hcl
  have hel' : Elementary ends s φ T := hA.elementary_iff.mp hel
  have hstall : ∀ i ≤ j, stage ends s φ e α₀ δ i = stage ends s c e α₀ δ i :=
    stage_eq_of_agree_adm hc hloop hadm hEU hA
  have hst : stage ends s φ e α₀ δ j = T := hstall j le_rfl
  have hadm' : Adm ends s e φ α₀ j := hadm.of_agreeAt hA
  have hlay : ∀ m ≤ r' + 1, layer ends s φ (Wset ends s φ e α₀ δ j) m = layer ends s c W m := by
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · subst hj0
      exact layer_congr (hA.mono (layer_Wset_subset_stage 0 r'))
    · obtain ⟨hαE, h7⟩ := hadm.resolve_left (by omega)
      exact layer_wset_eq_of_agree hc hloop hφp hαE h7 hEU (stage_mono (Nat.sub_le j 1)) hA hIn
        (hA.mono (layer_Wset_subset_stage j r'))
  have hS'φ : layer ends s φ (Wset ends s φ e α₀ δ j) r' = S' := hlay r' (by omega)
  have hE' : IsExit ends s φ α' α T (fun n' => p (Lx + n')) (fun n' => q (Lx + n')) (M - Lx) := by
    have := hE.swap_out' hcl hzT hpLT hzπ hα'
    rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h.πα.symm hα'α.symm] at this
  have hxj1 : 1 ≤ j → p Lx ∉ stage ends s φ e α₀ δ (j - 1) := fun hj1 h' => by
    rw [hstall (j - 1) (by omega)] at h'
    exact hx'S (hWS (stage_pred_subset_Wset hj1 h'))
  have hxr' : p Lx ∈ layer ends s φ (Wset ends s φ e α₀ δ j) r' := by rw [hS'φ]; exact hr'
  have hxmin' : ∀ m < r', p Lx ∉ layer ends s φ (Wset ends s φ e α₀ δ j) m := fun m hm => by
    rw [hlay m (by omega)]; exact hmin m hm
  have hzS' : z ∈ layer ends s φ (Wset ends s φ e α₀ δ j) r' := by rw [hS'φ]; exact hSS' hzS
  have hzπ' : Misses ends s φ z π := (hA.misses_iff hzT π).mp hzπ
  have hα'φ : Misses ends s φ (p Lx) α' := (hA.misses_iff hpLT α').mp hα'
  have hnoα' : ∀ x ∈ T, ¬ Misses ends s φ x α := fun x hx h' =>
    hnoα x hx ((hA.misses_iff hx α).mpr h')
  have hAll : ∀ d, (d = π ∨ d = α' ∨ d = α ∨ ∃ y ∈ S', Misses ends s c y d) →
      Allowed ends s φ (layer ends s φ (Wset ends s φ e α₀ δ j) r') α d := by
    rw [hS'φ]
    rintro d (rfl | rfl | rfl | ⟨y, hy, hyd⟩)
    · exact Or.inr ⟨z, hSS' hzS, hzπ'⟩
    · exact Or.inr ⟨p Lx, hr', hα'φ⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨y, hy, (hA.misses_iff (hS'T hy) d).mp hyd⟩
  have hAllS : ∀ d, Allowed ends s c S α d → (d = α ∨ ∃ y ∈ S', Misses ends s c y d) := by
    rintro d (rfl | ⟨y, hy, hyd⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨y, hSS' hy, hyd⟩
  have hπout : ∀ i ∈ s, c i = π → ¬ ((ends i).1 ∈ T ∧ (ends i).2 ∈ T) → φ i = α' := by
    intro i hi hci hnot
    have h1 : (ends i).1 ∉ T := by
      intro h1
      have h2 : (ends i).2 ∉ T := fun h2 => hnot ⟨h1, h2⟩
      exact hcl i hi (Or.inl ⟨h1, h2⟩) z hzT (by rw [hci]; exact hzπ)
    rw [hφdef, kempeSwap_mem_or (Or.inl hci), if_pos (show (ends i).1 ∈ {v | v ∉ T} from h1), hci,
      Equiv.swap_apply_left]
  have hmissφ : ∀ x, x ∉ T → (∃ d, (Allowed ends s c S α d ∨ d = ε) ∧ Misses ends s c x d) →
      ∃ a, Allowed ends s φ (layer ends s φ (Wset ends s φ e α₀ δ j) r') α a ∧ Misses ends s φ x a := by
    rintro x hxT ⟨d, hd, hxd⟩
    have hxC : x ∈ {v | v ∉ T} := hxT
    refine ⟨Equiv.swap π α' d, ?_, (misses_kempeSwap_of_mem_iff hK hxC _).mpr
      (by rw [Equiv.swap_apply_self]; exact hxd)⟩
    by_cases h1 : d = π
    · rw [h1, Equiv.swap_apply_left]; exact hAll _ (Or.inr (Or.inl rfl))
    by_cases h2 : d = α'
    · rw [h2, Equiv.swap_apply_right]; exact hAll _ (Or.inl rfl)
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    apply hAll
    rcases hd with hA' | rfl
    · rcases hAllS _ hA' with h'' | h''
      · exact Or.inr (Or.inr (Or.inl h''))
      · exact Or.inr (Or.inr (Or.inr h''))
    · obtain ⟨x0, hx0, hx0ε⟩ := hεS'
      exact Or.inr (Or.inr (Or.inr ⟨x0, hx0, hx0ε⟩))
  have hF1 : ∀ i ∈ F₅ ∪ F₆, i ∈ s → Allowed ends s φ (layer ends s φ (Wset ends s φ e α₀ δ j) r') α (φ i) := by
    intro i hiF hi
    have hcases : φ i = c i ∨ φ i = π ∨ φ i = α' := kempeSwap_col_cases i
    rcases hcases with h' | h' | h'
    · rw [h']
      apply hAll
      rcases hcolF i hiF hi with ⟨hc' | hc', -⟩ | ⟨hA', -⟩
      · exact Or.inl hc'
      · exact Or.inr (Or.inr (Or.inl hc'))
      · rcases hAllS _ hA' with h'' | h''
        · exact Or.inr (Or.inr (Or.inl h''))
        · exact Or.inr (Or.inr (Or.inr h''))
    · rw [h']; exact hAll _ (Or.inl rfl)
    · rw [h']; exact hAll _ (Or.inr (Or.inl rfl))
  have hF2 : ∀ i ∈ F₅ ∪ F₆, i ∈ s → (ends i).1 ∈ T → (ends i).2 ∈ T → φ i ≠ α' := by
    intro i hiF hi h1 h2
    rw [← hIn i hi h1 h2]
    rcases hcolF i hiF hi with ⟨hc' | hc', -⟩ | ⟨-, hnot⟩
    · rw [hc']; exact hα'π.symm
    · rw [hc']; exact hα'α.symm
    · exact absurd ⟨h1, h2⟩ hnot
  have hF3 : ∀ i ∈ F₅ ∪ F₆, i ∈ s → ¬ ((ends i).1 ∈ T ∧ (ends i).2 ∈ T) → φ i ≠ π := by
    intro i hiF hi hnot hφπ
    have hpair : φ i = c i ∨ φ i = Equiv.swap π α' (c i) := kempeSwap_mem_pair
    rcases hpair with h' | h'
    · have hci : c i = π := h'.symm.trans hφπ
      rw [hπout i hi hci hnot] at hφπ
      exact hα'π hφπ
    · have hci : c i = α' := by
        rw [h'] at hφπ
        have := congrArg (Equiv.swap π α') hφπ
        rwa [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
      rcases hcolF i hiF hi with ⟨hc' | hc', -⟩ | ⟨hA', -⟩
      · exact hα'π (hci.symm.trans hc')
      · exact hα'α (hci.symm.trans hc')
      · rcases hA' with h'' | ⟨y, hy, hyd⟩
        · exact hα'α (hci.symm.trans h'')
        · exact hα'S y hy (hci ▸ hyd)
  obtain ⟨c', S'', α'', hst''⟩ := A3State.init (F₁ := F₅) (F₂ := F₆) (a₁ := p 0)
    (a₂ := p Lx) (u := e₅) (v := e₆) (z := z) (π := π) (N := j) hloop hdeg hno he hNB hEU le_rfl
    hjn hφp hadm' (by rw [hst]; exact hE') hα'φ (by rw [hst]; exact hnoα') hxj1 hxr' hxmin' hzS'
    hzπ' hα'π.symm (by rw [hp0]; exact hzS') hxr' (by rw [hst]; exact he₅T)
    (by rw [hst]; exact he₆T) hF1 (by rw [hst]; exact hF2) (by rw [hst]; exact hF3)
    (hmissφ e₅ he₅T hm₅) (hmissφ e₆ he₆T hm₆)
  exact hst''.false hloop hdeg hno he hNB hEU hjn he56 hR₅ hR₆ hD
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι}
omit [DecidableEq V] in
theorem IsWalk.seg {x : ℕ → V} {g : ℕ → ι} {m : ℕ} (hW : IsWalk ends s x g m) {lo hi : ℕ}
    (hlh : lo ≤ hi) (hhm : hi ≤ m) :
    IsWalk ends s (fun l => x (lo + l)) (fun l => g (lo + l)) (hi - lo) := by
  refine ⟨fun l h1 hl => hW.mem _ (by omega) (by omega), fun l h1 hl => ?_⟩
  have hJ := hW.joins (lo + l) (by omega) (by omega)
  have e : lo + l - 1 = lo + (l - 1) := by omega
  rw [e] at hJ
  exact hJ
def EdgesIn (f : ℕ → ι) (n : ℕ) (E : Set ι) : Prop := ∀ a, 1 ≤ a → a ≤ n → f a ∈ E
theorem EdgesIn.rev {f : ℕ → ι} {n : ℕ} {E : Set ι} (h : EdgesIn f n E) :
    EdgesIn (fun l => f (n + 1 - l)) n E := fun a h1 h2 => h _ (by omega) (by omega)
theorem EdgesIn.append {f g : ℕ → ι} {m n : ℕ} {E F : Set ι} (hf : EdgesIn f m E)
    (hg : EdgesIn g n F) :
    EdgesIn (fun l => if l ≤ m then f l else g (l - m)) (m + n) (E ∪ F) := by
  intro a h1 h2
  by_cases ha : a ≤ m
  · simp only [ha, if_true]; exact Or.inl (hf a h1 ha)
  · simp only [ha, if_false]; exact Or.inr (hg (a - m) (by omega) (by omega))
theorem EdgesIn.seg {g : ℕ → ι} {lo hi : ℕ} :
    EdgesIn (fun l => g (lo + l)) (hi - lo) {i | ∃ l, lo < l ∧ l ≤ hi ∧ g l = i} :=
  fun a h1 h2 => ⟨lo + a, by omega, by omega, rfl⟩
theorem EdgesIn.disj {f₁ f₂ : ℕ → ι} {n₁ n₂ : ℕ} {E₁ E₂ : Set ι} (h₁ : EdgesIn f₁ n₁ E₁)
    (h₂ : EdgesIn f₂ n₂ E₂) (hE : ∀ i ∈ E₁, i ∉ E₂) :
    ∀ a b, 1 ≤ a → a ≤ n₁ → 1 ≤ b → b ≤ n₂ → f₁ a ≠ f₂ b := fun a b ha1 ha2 hb1 hb2 h =>
  hE _ (h₁ a ha1 ha2) (h ▸ h₂ b hb1 hb2)
theorem EdgesIn.mono {f : ℕ → ι} {n : ℕ} {E F : Set ι} (h : EdgesIn f n E) (hEF : E ⊆ F) :
    EdgesIn f n F := fun a h1 h2 => hEF (h a h1 h2)
theorem splice_first_meet {p : ℕ → V} {q : ℕ → ι} {M : ℕ} (hP : IsWalk ends s p q M)
    (hqinj : ∀ a b, 1 ≤ a → a ≤ M → 1 ≤ b → b ≤ M → q a = q b → a = b) {lb lw ly : ℕ}
    (h1 : lb ≤ lw) (h2 : lw ≤ ly) (h3 : ly ≤ M) {X : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hX : IsWalk ends s X g m) (hXm : X m = p lw) :
    ∃ (Y₁ Y₂ : ℕ → V) (f₁ f₂ : ℕ → ι) (n₁ n₂ : ℕ), IsWalk ends s Y₁ f₁ n₁ ∧
      IsWalk ends s Y₂ f₂ n₂ ∧ ((Y₁ 0 = p lb ∧ Y₂ 0 = p ly) ∨ (Y₁ 0 = p ly ∧ Y₂ 0 = p lb)) ∧
      Y₁ n₁ = p lw ∧ Y₂ n₂ = X 0 ∧
      (∀ a b, 1 ≤ a → a ≤ n₁ → 1 ≤ b → b ≤ n₂ → f₁ a ≠ f₂ b) ∧
      EdgesIn f₁ n₁ ({i | ∃ l, lb < l ∧ l ≤ ly ∧ q l = i} ∪ {i | ∃ l, 0 < l ∧ l ≤ m ∧ g l = i}) ∧
      EdgesIn f₂ n₂ ({i | ∃ l, lb < l ∧ l ≤ ly ∧ q l = i} ∪ {i | ∃ l, 0 < l ∧ l ≤ m ∧ g l = i}) := by
  have hex : ∃ t, t ≤ m ∧ ∃ k, lb ≤ k ∧ k ≤ ly ∧ X t = p k := ⟨m, le_rfl, lw, h1, h2, hXm⟩
  set t₀ := Nat.find hex with ht₀
  obtain ⟨ht₀m, k₀, hk₀1, hk₀2, hXk⟩ := Nat.find_spec hex
  have hfirst : ∀ t < t₀, ∀ k, lb ≤ k → k ≤ ly → X t ≠ p k := fun t ht k hk1 hk2 h =>
    Nat.find_min hex ht ⟨by omega, k, hk1, hk2, h⟩
  have hR : IsWalk ends s (fun l => X (t₀ - l)) (fun l => g (t₀ + 1 - l)) t₀ :=
    (IsWalk.mk (fun l h1 hl => hX.mem l h1 (by omega)) (fun l h1 hl => hX.joins l h1 (by omega))).rev
  have hRE : EdgesIn (fun l => g (t₀ + 1 - l)) t₀ {i | ∃ l, 0 < l ∧ l ≤ t₀ ∧ g l = i} :=
    EdgesIn.rev (fun a h1 h2 => ⟨a, by omega, h2, rfl⟩)
  have hXq : ∀ i ∈ {i | ∃ l, 0 < l ∧ l ≤ t₀ ∧ g l = i},
      ∀ lo hi, lb ≤ lo → hi ≤ ly → i ∉ {i | ∃ l, lo < l ∧ l ≤ hi ∧ q l = i} := by
    rintro i ⟨l, hl1, hl2, rfl⟩ lo hi hlo hhi ⟨l', hl'1, hl'2, heq⟩
    have hend := hX.end_left (l := l) (by omega) (by omega)
    rw [← heq] at hend
    rcases hP.end_cases (l := l') (by omega) (by omega) hend with h | h
    · exact hfirst (l - 1) (by omega) (l' - 1) (by omega) (by omega) h
    · exact hfirst (l - 1) (by omega) l' (by omega) (by omega) h
  have hqq : ∀ lo hi lo' hi', hi ≤ lo' → ∀ i ∈ {i | ∃ l, lo < l ∧ l ≤ hi ∧ q l = i},
      hi' ≤ M → i ∉ {i | ∃ l, lo' < l ∧ l ≤ hi' ∧ q l = i} := by
    rintro lo hi lo' hi' hle i ⟨l, hl1, hl2, rfl⟩ hM ⟨l', hl'1, hl'2, heq⟩
    have := hqinj l' l (by omega) (by omega) (by omega) (by omega) heq
    omega
  have hsub : ∀ lo hi, lb ≤ lo → hi ≤ ly → {i | ∃ l, lo < l ∧ l ≤ hi ∧ q l = i} ⊆
      {i | ∃ l, lb < l ∧ l ≤ ly ∧ q l = i} ∪ {i | ∃ l, 0 < l ∧ l ≤ m ∧ g l = i} := by
    rintro lo hi hlo hhi i ⟨l, hl1, hl2, rfl⟩
    exact Or.inl ⟨l, by omega, by omega, rfl⟩
  have hsubX : {i | ∃ l, 0 < l ∧ l ≤ t₀ ∧ g l = i} ⊆
      {i | ∃ l, lb < l ∧ l ≤ ly ∧ q l = i} ∪ {i | ∃ l, 0 < l ∧ l ≤ m ∧ g l = i} := by
    rintro i ⟨l, hl1, hl2, rfl⟩
    exact Or.inr ⟨l, hl1, by omega, rfl⟩
  rcases le_or_gt k₀ lw with hk | hk
  ·
    have hA := (hP.seg h2 h3).rev
    have hxy : (fun l => p (lb + l)) (k₀ - lb) = (fun l => X (t₀ - l)) 0 := by
      simp only [Nat.sub_zero]; rw [Nat.add_sub_cancel' hk₀1, hXk]
    have hB := (hP.seg hk₀1 (by omega)).append hR hxy
    have hAE := (EdgesIn.seg (g := q) (lo := lw) (hi := ly)).rev
    have hBE := (EdgesIn.seg (g := q) (lo := lb) (hi := k₀)).append hRE
    refine ⟨_, _, _, _, _, _, hA, hB, Or.inr ⟨?_, ?_⟩, ?_, ?_, hAE.disj hBE ?_,
      hAE.mono (hsub lw ly (by omega) le_rfl), hBE.mono (Set.union_subset (hsub lb k₀ le_rfl hk₀2)
        hsubX)⟩
    · simp only [Nat.sub_zero]; rw [Nat.add_sub_cancel' h2]
    · rw [if_pos (Nat.zero_le _), Nat.add_zero]
    · simp only [Nat.sub_self, Nat.add_zero]
    · split_ifs with hc
      · have h0 : t₀ = 0 := by omega
        rw [show lb + (k₀ - lb + t₀) = k₀ by omega, ← hXk]; exact congrArg X h0
      · rw [show t₀ - (k₀ - lb + t₀ - (k₀ - lb)) = 0 by omega]
    · rintro i hi (hi' | hi')
      · exact hqq lb k₀ lw ly hk i hi' h3 hi
      · exact hXq i hi' lw ly (by omega) le_rfl hi
  ·
    have hA := hP.seg h1 (by omega)
    have hxy : (fun l => (fun l => p (k₀ + l)) (ly - k₀ - l)) (ly - k₀) =
        (fun l => X (t₀ - l)) 0 := by
      simp only [Nat.sub_self, Nat.add_zero, Nat.sub_zero]; exact hXk.symm
    have hB := (hP.seg hk₀2 h3).rev.append hR hxy
    have hAE := EdgesIn.seg (g := q) (lo := lb) (hi := lw)
    have hBE := (EdgesIn.seg (g := q) (lo := k₀) (hi := ly)).rev.append hRE
    refine ⟨_, _, _, _, _, _, hA, hB, Or.inl ⟨?_, ?_⟩, ?_, ?_, hAE.disj hBE ?_,
      hAE.mono (hsub lb lw le_rfl h2), hBE.mono (Set.union_subset (hsub k₀ ly hk₀1 le_rfl)
        hsubX)⟩
    · simp
    · rw [if_pos (Nat.zero_le _), Nat.sub_zero, Nat.add_sub_cancel' hk₀2]
    · show p (lb + (lw - lb)) = p lw
      rw [Nat.add_sub_cancel' h1]
    · split_ifs with hc
      · have h0 : t₀ = 0 := by omega
        rw [show k₀ + (ly - k₀ - (ly - k₀ + t₀)) = k₀ by omega, ← hXk]; exact congrArg X h0
      · rw [show t₀ - (ly - k₀ + t₀ - (ly - k₀)) = 0 by omega]
    · rintro i hi (hi' | hi')
      · exact hqq lb lw k₀ ly hk.le i hi h3 hi'
      · exact hXq i hi' lb lw le_rfl h2 hi
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {j : ℕ}
  {z : V} {π τ η : Fin k} {H F₁ F₂ : Finset ι} {a₁ a₂ u v ω : V}
  {Fm : Finset (Fin k)} {c₀ : ι → Fin k} {p₁ : ℕ → V} {q₁ : ℕ → ι} {M₁ lw : ℕ}
set_option maxHeartbeats 4000000 in
theorem FrzStateS.phase2_false [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjn : j ≤ n)
    (hτη : τ ≠ η) (hπη : π ≠ η) (hπFm : π ∉ Fm)
    {c : ι → Fin k} {S : Finset V} {αi : Fin k}
    (h : FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω η Fm False c₀ c S αi)
    (hτFm : τ ∈ Fm)
    (hP₁ : IsChainPath ends s c₀ τ η p₁ q₁ M₁) (hM₁ : 1 ≤ M₁)
    (hend₁ : MissAB ends s c₀ τ η (p₁ M₁)) (hr₀ : Misses ends s c₀ (p₁ 0) τ)
    (hr₀S : p₁ 0 ∈ S) (hlw : lw ≤ M₁) (hω : p₁ lw = ω)
    (hInv : ∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ S)
    (hηT : ∀ x ∈ stage ends s c e α₀ δ j, ¬ Misses ends s c x η)
    (hmeet : ∃ l, lw ≤ l ∧ l ≤ M₁ ∧ p₁ l ∈ stage ends s c e α₀ δ j)
    (hηH : ∀ i ∈ H, i ∈ s → c₀ i = η → ∃ l, lw < l ∧ l ≤ M₁ ∧ q₁ l = i)
    (huv : u ≠ v) (huω : u ≠ ω) (hvω : v ≠ ω)
    (hR₁ : Reaches ends s F₁ a₁ u) (hR₂ : Reaches ends s F₂ a₂ v)
    (hdisj : Disjoint F₁ F₂) (hFH : F₁ ∪ F₂ ⊆ H)
    {xu xv xpu xpv : ℕ → V} {gu gv gpu gpv : ℕ → ι} {mu mv mpu mpv : ℕ}
    (hXu : IsWalk ends s xu gu mu) (hXv : IsWalk ends s xv gv mv)
    (hXu0 : xu 0 = a₁) (hXum : xu mu = u) (hXv0 : xv 0 = a₂) (hXvm : xv mv = v)
    (hXuH : EdgesIn gu mu H) (hXvH : EdgesIn gv mv H)
    (hXuv : ∀ a b, 1 ≤ a → a ≤ mu → 1 ≤ b → b ≤ mv → gu a ≠ gv b)
    (hXpu : IsWalk ends s xpu gpu mpu) (hXpv : IsWalk ends s xpv gpv mpv)
    (hXpu0 : xpu 0 = u) (hXpum : xpu mpu = ω) (hXpv0 : xpv 0 = v) (hXpvm : xpv mpv = ω)
    (hXpuH : EdgesIn gpu mpu H) (hXpvH : EdgesIn gpv mpv H) : False := by
  set T₁ := stage ends s c e α₀ δ j with hT₁def
  obtain ⟨r, hSeq⟩ := h.pre
  have hST : S ⊆ T₁ := hSeq ▸ layer_Wset_subset_stage j r
  have hc := h.proper
  have hel₁ : Elementary ends s c T₁ := elementary_stage hloop hdeg hno he hNB hc h.adm hjn
  have hτz : τ ∈ insert η Fm := mem_insert_of_mem hτFm
  have hηz : η ∈ insert η Fm := mem_insert_self _ _
  have hP₁c : IsChainPath ends s c τ η p₁ q₁ M₁ := hP₁.of_frozen h.frozen hτz hηz
  have hend₁c : MissAB ends s c τ η (p₁ M₁) := hend₁.of_frozen h.frozen hτz hηz
  have hr₀c : Misses ends s c (p₁ 0) τ := (h.frozen.misses_iff _ hτz).mp hr₀
  have hqinj : ∀ a b, 1 ≤ a → a ≤ M₁ → 1 ≤ b → b ≤ M₁ → q₁ a = q₁ b → a = b :=
    fun a b ha1 ha2 hb1 hb2 hab => hP₁c.edge_inj ha1 ha2 hb1 hb2 hab
  set lb := Nat.findGreatest (fun l => p₁ l ∈ S) M₁ with hlbdef
  have hlbS : p₁ lb ∈ S := Nat.findGreatest_spec (P := fun l => p₁ l ∈ S) (Nat.zero_le _) hr₀S
  have hlbM : lb ≤ M₁ := Nat.findGreatest_le M₁
  have hafterS : ∀ l, lb < l → l ≤ M₁ → p₁ l ∉ S := fun l h1 h2 =>
    Nat.findGreatest_is_greatest h1 h2
  have hlblw : lb < lw := by
    by_contra hc'
    exact hInv lb (by omega) hlbM hlbS
  obtain ⟨l₀, hl₀1, hl₀2, hl₀T⟩ := hmeet
  set ly := Nat.findGreatest (fun l => p₁ l ∈ T₁) M₁ with hlydef
  have hlyT : p₁ ly ∈ T₁ := Nat.findGreatest_spec (P := fun l => p₁ l ∈ T₁) hl₀2 hl₀T
  have hlyM : ly ≤ M₁ := Nat.findGreatest_le M₁
  have hlwly : lw ≤ ly := le_trans hl₀1 (Nat.le_findGreatest hl₀2 hl₀T)
  have hafterT : ∀ l, ly < l → l ≤ M₁ → p₁ l ∉ T₁ := fun l h1 h2 =>
    Nat.findGreatest_is_greatest h1 h2
  have hαiτ : αi ≠ τ := fun h' => h.αFm (h' ▸ hτFm)
  have hαiη : αi ≠ η := h.αε
  have hπτ : π ≠ τ := fun h' => hπFm (h' ▸ hτFm)
  have hsegcol : ∀ i ∈ segE q₁ lb ly, c i = τ ∨ c i = η := by
    intro i hi
    obtain ⟨l, hl1, hl2, rfl⟩ := mem_segE.mp hi
    exact hP₁c.col l (by omega) (by omega)
  have hG₁ : Reaches ends s (segE q₁ lb lw) (p₁ lb) ω :=
    hω ▸ hP₁c.isWalk.reaches_seg hlblw.le hlw
  have hG₂ : Reaches ends s (segE q₁ lw ly) (p₁ ly) ω :=
    hω ▸ (hP₁c.isWalk.reaches_seg hlwly hlyM).symm
  have hdisjG : Disjoint (segE q₁ lb lw) (segE q₁ lw ly) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    obtain ⟨l, hl1, hl2, rfl⟩ := mem_segE.mp h1
    obtain ⟨l', hl1', hl2', h'⟩ := mem_segE.mp h2
    have := hqinj l' l (by omega) (by omega) (by omega) (by omega) h'
    omega
  have hGH : segE q₁ lb lw ∪ segE q₁ lw ly ⊆ H ∪ segE q₁ lb ly := by
    intro i hi
    apply mem_union_right
    rcases mem_union.mp hi with h' | h' <;> obtain ⟨l, hl1, hl2, rfl⟩ := mem_segE.mp h' <;>
      exact mem_segE.mpr ⟨l, by omega, by omega, rfl⟩
  have hGε : ∀ i ∈ segE q₁ lb lw ∪ segE q₁ lw ly, i ∈ s → c i ≠ αi := by
    intro i hi _ hci
    have : i ∈ segE q₁ lb ly := by
      rcases mem_union.mp hi with h' | h' <;> obtain ⟨l, hl1, hl2, rfl⟩ := mem_segE.mp h' <;>
        exact mem_segE.mpr ⟨l, by omega, by omega, rfl⟩
    rcases hsegcol i this with h' | h'
    · exact hαiτ (hci.symm.trans h')
    · exact hαiη (hci.symm.trans h')
  have hmap : ∀ d, (Allowed ends s c S αi d ∨ d = η) → (Allowed ends s c S η d ∨ d = αi) := by
    rintro d ((h' | ⟨y, hy, hyd⟩) | h')
    · exact Or.inr h'
    · exact Or.inl (Or.inr ⟨y, hy, hyd⟩)
    · exact Or.inl (Or.inl h')
  have h₂ : FrzStateS ends s e α₀ δ j (p₁ 0) τ (H ∪ segE q₁ lb ly) a₁ a₂ u v ω αi {π} True
      c c S η := by
    refine ⟨hc, h.adm, h.pre, hr₀S, hr₀c, hτη, h.a₁S, h.a₂S,
      h.uS, h.vS, ?_, ?_, ?_, ?_, hαiη.symm, fun h' => hπη (mem_singleton.mp h').symm, ?_,
      FrozenOn.refl _ _, h.ωS, ?_⟩
    · intro i hi hi'
      rcases mem_union.mp hi with hH | hseg
      · exact hmap _ (h.col i hH hi')
      · rcases hsegcol i hseg with h' | h'
        · exact Or.inl (Or.inr ⟨p₁ 0, hr₀S, h' ▸ hr₀c⟩)
        · exact Or.inl (Or.inl h')
    · obtain ⟨a, ha, hua⟩ := h.uMiss
      exact ⟨a, hmap a ha, hua⟩
    · obtain ⟨b, hb, hvb⟩ := h.vMiss
      exact ⟨b, hmap b hb, hvb⟩
    · refine ⟨p₁, q₁, M₁, lb, hP₁c, hM₁, rfl, hend₁c, hafterS, ?_⟩
      · intro i hi hi' hci
        rcases mem_union.mp hi with hH | hseg
        · have hc₀ : c₀ i = η := (h.frozen i hi' (Or.inr (by rw [hci]; exact hηz))).trans hci
          obtain ⟨l, hl, hlM, hq⟩ := hηH i hH hi' hc₀
          exact ⟨l, by omega, hlM, hq⟩
        · obtain ⟨l, hl1, hl2, hq⟩ := mem_segE.mp hseg
          exact ⟨l, by omega, by omega, hq⟩
    · intro d hd
      rw [mem_singleton] at hd
      exact ⟨z, h.zS, hd ▸ h.zπ⟩
    · obtain ⟨d, hd, hωd, -, hne⟩ := h.ωMiss
      have hdη : d ≠ η := hne not_false
      have hdτ : d ≠ τ := by
        intro hdτ
        have hωτ : Misses ends s c (p₁ lw) τ := by rw [hω, ← hdτ]; exact hωd
        rcases Nat.lt_or_ge lw M₁ with hlt | hge
        · exact hP₁c.not_missAB hc (by omega : 1 ≤ lw) (by omega) (Or.inl hωτ)
        · have hωT : p₁ lw ∈ T₁ := by
            have : lw = ly := by omega
            rw [this]; exact hlyT
          exact hel₁ _ hωT (p₁ 0) (hST hr₀S) (fun h' => h.ωS (hω ▸ h' ▸ hr₀S)) τ hωτ hr₀c
      rcases hd with (hA | ⟨y, hy, hyd⟩) | hE
      · exact ⟨d, Or.inr hA, hωd, fun _ => ⟨hdη, hdτ⟩, fun h' => absurd trivial h'⟩
      · exact ⟨d, Or.inl (Or.inr ⟨y, hy, hyd⟩), hωd, fun _ => ⟨hdη, hdτ⟩,
          fun h' => absurd trivial h'⟩
      · exact absurd hE hdη
  refine h₂.run2 hloop hdeg hno he hNB hEU hjn huv huω hvω hR₁ hR₂ hdisj
    (hFH.trans subset_union_left) hG₁ hG₂ hdisjG hGH hGε hαiτ.symm
    (fun h' => hπτ (mem_singleton.mp h').symm)
    (fun c' S' α' => S ⊆ S' ∧ (p₁ ly ∈ S' ∨ (c' = c ∧ α' = η))) ?_ ?_ ⟨Subset.rfl, Or.inr ⟨rfl, rfl⟩⟩
  ·
    rintro c' S' α' hst' ⟨hSS', hy⟩
    obtain ⟨r₂, hSeq₂⟩ := hst'.pre
    have hS'T' : S' ⊆ stage ends s c' e α₀ δ j := hSeq₂ ▸ layer_Wset_subset_stage j r₂
    have hlyT' : p₁ ly ∈ stage ends s c' e α₀ δ j := by
      rcases hy with hy | ⟨rfl, -⟩
      · exact hS'T' hy
      · exact hlyT
    refine ⟨⟨hS'T' (hSS' hlbS), hlyT'⟩, ?_⟩
    intro p q M lx Lx r' hP hp0 hlxL hLM havoid hFe hnoα hpLT hlast hE hr' hmin hεS'
    have hel' : Elementary ends s c' (stage ends s c' e α₀ δ j) :=
      elementary_stage hloop hdeg hno he hNB hst'.proper hst'.adm hjn
    have hcl' : Closed ends s c' (stage ends s c' e α₀ δ j) := stage_closed j
    have hεin : ∀ i ∈ H ∪ segE q₁ lb ly, i ∈ s → c' i = αi →
        (ends i).1 ∈ stage ends s c' e α₀ δ j ∧ (ends i).2 ∈ stage ends s c' e α₀ δ j := by
      intro i hiH hi hci
      have hcc : c i = αi :=
        (hst'.frozen i hi (Or.inr (by rw [hci]; exact mem_insert_self _ _))).trans hci
      have hiH₁ : i ∈ H := by
        rcases mem_union.mp hiH with h' | h'
        · exact h'
        · rcases hsegcol i h' with h'' | h''
          · exact absurd (hcc.symm.trans h'') hαiτ
          · exact absurd (hcc.symm.trans h'') hαiη
      obtain ⟨pC, qC, MC, lxC, hPC, hMC, hpC0, hpCM, -, hFeC⟩ := h.chainE
      obtain ⟨l, hl, hlM, rfl⟩ := hFeC i hiH₁ hi hcc
      have hFz : π ∈ insert αi ({π} : Finset (Fin k)) := mem_insert_of_mem (mem_singleton_self _)
      have hFz' : αi ∈ insert αi ({π} : Finset (Fin k)) := mem_insert_self _ _
      have hPC' := hPC.of_frozen hst'.frozen hFz hFz'
      obtain ⟨x₀, hx₀, hx₀ε⟩ := hεS'
      have hzπ' : Misses ends s c' z π := (hst'.frozen.misses_iff z hFz).mp h.zπ
      have hzT' : z ∈ stage ends s c' e α₀ δ j := hS'T' (hSS' h.zS)
      have hK : KempeClosed ends s c' π αi {y | y ∈ stage ends s c' e α₀ δ j} :=
        hcl'.kempeClosed hzT' (layer_Wset_subset_stage j r' hx₀) hzπ' hx₀ε
      have hall : ∀ l' ≤ MC, pC l' ∈ stage ends s c' e α₀ δ j := fun l' hl' =>
        (hPC'.mem_iff_of_closed hK l' hl').mpr (by rw [hpC0]; exact hzT')
      rcases hPC.joins l (by omega) hlM with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact ⟨by rw [e1]; exact hall l hlM, by rw [e2]; exact hall (l - 1) (by omega)⟩
      · exact ⟨by rw [e1]; exact hall (l - 1) (by omega), by rw [e2]; exact hall l hlM⟩
    have hinε : ∀ y, y ∉ S' → (∃ d, (Allowed ends s c' S' α' d ∨ d = αi) ∧
        Misses ends s c' y d) → y ∈ stage ends s c' e α₀ δ j → Misses ends s c' y αi := by
      rintro y hyS ⟨d, hd, hyd⟩ hyT
      rcases hd with (rfl | ⟨y', hy', hy'd⟩) | rfl
      · exact absurd hyd (hnoα y hyT)
      · exact (hel' y hyT y' (hS'T' hy') (fun h' => hyS (h' ▸ hy')) d hyd hy'd).elim
      · exact hyd
    have huM := hst'.uMiss
    have hvM := hst'.vMiss
    obtain ⟨dω, hdω, hωd, -⟩ := hst'.ωMiss
    have hωM : ∃ d, (Allowed ends s c' S' α' d ∨ d = αi) ∧ Misses ends s c' ω d := ⟨dω, hdω, hωd⟩
    have hεu : u ∈ stage ends s c' e α₀ δ j → Misses ends s c' u αi := hinε u hst'.uS huM
    have hεv : v ∈ stage ends s c' e α₀ δ j → Misses ends s c' v αi := hinε v hst'.vS hvM
    have hεω : ω ∈ stage ends s c' e α₀ δ j → Misses ends s c' ω αi := hinε ω hst'.ωS hωM
    have hlbT' : p₁ lb ∈ stage ends s c' e α₀ δ j := hS'T' (hSS' hlbS)
    by_cases huT : u ∈ stage ends s c' e α₀ δ j
    · have hvT : v ∉ stage ends s c' e α₀ δ j := fun hv =>
        hel' u huT v hv huv αi (hεu huT) (hεv hv)
      have hωT : ω ∉ stage ends s c' e α₀ δ j := fun hw =>
        hel' u huT ω hw huω αi (hεu huT) (hεω hw)
      obtain ⟨Y₁, Y₂, f₁, f₂, n₁, n₂, hY₁, hY₂, hst0, hY₁e, hY₂e, hdis, hE₁, hE₂⟩ :=
        splice_first_meet hP₁c.isWalk hqinj hlblw.le hlwly hlyM hXpv (hXpvm.trans hω.symm)
      have h0₁ : Y₁ 0 ∈ stage ends s c' e α₀ δ j := by
        rcases hst0 with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h'] <;> assumption
      have h0₂ : Y₂ 0 ∈ stage ends s c' e α₀ δ j := by
        rcases hst0 with ⟨-, h'⟩ | ⟨-, h'⟩ <;> rw [h'] <;> assumption
      have hEd : ∀ {f : ℕ → ι} {m : ℕ}, EdgesIn f m ({i | ∃ l, lb < l ∧ l ≤ ly ∧ q₁ l = i} ∪
          {i | ∃ l, 0 < l ∧ l ≤ mpv ∧ gpv l = i}) → ∀ l, 1 ≤ l → l ≤ m →
            f l ∈ H ∪ segE q₁ lb ly := by
        intro f m hf l h1 h2
        rcases hf l h1 h2 with ⟨l', hl1, hl2, hq⟩ | ⟨l', hl1, hl2, hq⟩
        · exact mem_union_right _ (mem_segE.mpr ⟨l', by omega, hl2, hq⟩)
        · exact mem_union_left _ (hq ▸ hXpvH l' hl1 hl2)
      exact hst'.final hloop hdeg hno he hNB hEU hjn hP hp0 hlxL hLM havoid hFe
        hnoα hpLT hlast hE hr' hmin hεS' hεin hY₁ hY₂ h0₁
        (by rw [hY₁e, hω]; exact hωT) h0₂ (by rw [hY₂e, hXpv0]; exact hvT) (hEd hE₁) (hEd hE₂) hdis
        (by rw [hY₁e, hY₂e, hω, hXpv0]; exact hvω.symm) (by rw [hY₁e, hω]; exact hωM)
        (by rw [hY₂e, hXpv0]; exact hvM)
    by_cases hvT : v ∈ stage ends s c' e α₀ δ j
    · have hωT : ω ∉ stage ends s c' e α₀ δ j := fun hw =>
        hel' v hvT ω hw hvω αi (hεv hvT) (hεω hw)
      obtain ⟨Y₁, Y₂, f₁, f₂, n₁, n₂, hY₁, hY₂, hst0, hY₁e, hY₂e, hdis, hE₁, hE₂⟩ :=
        splice_first_meet hP₁c.isWalk hqinj hlblw.le hlwly hlyM hXpu (hXpum.trans hω.symm)
      have h0₁ : Y₁ 0 ∈ stage ends s c' e α₀ δ j := by
        rcases hst0 with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h'] <;> assumption
      have h0₂ : Y₂ 0 ∈ stage ends s c' e α₀ δ j := by
        rcases hst0 with ⟨-, h'⟩ | ⟨-, h'⟩ <;> rw [h'] <;> assumption
      have hEd : ∀ {f : ℕ → ι} {m : ℕ}, EdgesIn f m ({i | ∃ l, lb < l ∧ l ≤ ly ∧ q₁ l = i} ∪
          {i | ∃ l, 0 < l ∧ l ≤ mpu ∧ gpu l = i}) → ∀ l, 1 ≤ l → l ≤ m →
            f l ∈ H ∪ segE q₁ lb ly := by
        intro f m hf l h1 h2
        rcases hf l h1 h2 with ⟨l', hl1, hl2, hq⟩ | ⟨l', hl1, hl2, hq⟩
        · exact mem_union_right _ (mem_segE.mpr ⟨l', by omega, hl2, hq⟩)
        · exact mem_union_left _ (hq ▸ hXpuH l' hl1 hl2)
      exact hst'.final hloop hdeg hno he hNB hEU hjn hP hp0 hlxL hLM havoid hFe
        hnoα hpLT hlast hE hr' hmin hεS' hεin hY₁ hY₂ h0₁
        (by rw [hY₁e, hω]; exact hωT) h0₂ (by rw [hY₂e, hXpu0]; exact huT) (hEd hE₁) (hEd hE₂)
        hdis (by rw [hY₁e, hY₂e, hω, hXpu0]; exact huω.symm) (by rw [hY₁e, hω]; exact hωM)
        (by rw [hY₂e, hXpu0]; exact huM)
    · exact hst'.final hloop hdeg hno he hNB hEU hjn hP hp0 hlxL hLM havoid hFe
        hnoα hpLT hlast hE hr' hmin hεS' hεin hXu hXv
        (by rw [hXu0]; exact hS'T' (hSS' h.a₁S)) (by rw [hXum]; exact huT)
        (by rw [hXv0]; exact hS'T' (hSS' h.a₂S)) (by rw [hXvm]; exact hvT)
        (fun l h1 h2 => mem_union_left _ (hXuH l h1 h2))
        (fun l h1 h2 => mem_union_left _ (hXvH l h1 h2)) hXuv
        (by rw [hXum, hXvm]; exact huv) (by rw [hXum]; exact huM) (by rw [hXvm]; exact hvM)
  · rintro c' S' α' c'' S'' α'' hst' ⟨hSS', hy⟩ hlt hS''T hex
    refine ⟨hSS'.trans hlt.subset, ?_⟩
    rcases hy with hy | ⟨rfl, rfl⟩
    · exact Or.inl (hlt.subset hy)
    · exact Or.inl (hex p₁ q₁ M₁ ly hP₁c rfl hM₁ hend₁c hlyM hlyT hafterT)
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι}
omit [DecidableEq V] in
theorem IsWalk.edge_inj {p : ℕ → V} {q : ℕ → ι} {M : ℕ} (hP : IsWalk ends s p q M)
    (hinj : ∀ a ≤ M, ∀ b ≤ M, p a = p b → a = b) {l n : ℕ} (hl1 : 1 ≤ l) (hlM : l ≤ M)
    (hn1 : 1 ≤ n) (hnM : n ≤ M) (h : q l = q n) : l = n := by
  have hJl := hP.joins l hl1 hlM
  have hJn := hP.joins n hn1 hnM
  rw [h] at hJl
  rcases hJl with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hJn with ⟨f1, f2⟩ | ⟨f1, f2⟩
  · exact hinj l hlM n hnM (e1.symm.trans f1)
  · have := hinj l hlM (n - 1) (by omega) (e1.symm.trans f1)
    have := hinj (l - 1) (by omega) n hnM (e2.symm.trans f2)
    omega
  · have := hinj (l - 1) (by omega) n hnM (e1.symm.trans f1)
    have := hinj l hlM (n - 1) (by omega) (e2.symm.trans f2)
    omega
  · exact hinj l hlM n hnM (e2.symm.trans f2)
theorem jing_three {E D P : ℕ → V} {Eg Dg Pq : ℕ → ι} {ME MD MP : ℕ}
    (hEw : IsWalk ends s E Eg ME) (hDw : IsWalk ends s D Dg MD) (hPw : IsWalk ends s P Pq MP)
    (hPinj : ∀ a ≤ MP, ∀ b ≤ MP, P a = P b → a = b) {l₁ l₂ m₁ m₂ : ℕ} (hl₁ : l₁ ≤ ME)
    (hl₂ : l₂ ≤ MD) (hm12 : m₁ < m₂) (hm₂ : m₂ ≤ MP) (hEP : E l₁ = P m₁) (hDP : D l₂ = P m₂)
    (hEfirst : ∀ l < l₁, ∀ t ≤ MP, E l ≠ P t) (hDfirst : ∀ l < l₂, ∀ t ≤ MP, D l ≠ P t)
    (hDE : ∀ a ≤ l₁, ∀ b ≤ l₂, E a ≠ D b) :
    ∃ (xu xv : ℕ → V) (gu gv : ℕ → ι) (mu mv : ℕ), IsWalk ends s xu gu mu ∧
      IsWalk ends s xv gv mv ∧ xu 0 = E 0 ∧ xu mu = P 0 ∧ xv 0 = D 0 ∧ xv mv = P MP ∧
      EdgesIn gu mu ({i | ∃ l, 0 < l ∧ l ≤ l₁ ∧ Eg l = i} ∪ {i | ∃ t, 0 < t ∧ t ≤ m₁ ∧ Pq t = i}) ∧
      EdgesIn gv mv ({i | ∃ l, 0 < l ∧ l ≤ l₂ ∧ Dg l = i} ∪ {i | ∃ t, m₂ < t ∧ t ≤ MP ∧ Pq t = i}) ∧
      ∀ i ∈ ({i | ∃ l, 0 < l ∧ l ≤ l₁ ∧ Eg l = i} ∪ {i | ∃ t, 0 < t ∧ t ≤ m₁ ∧ Pq t = i} : Set ι),
        i ∉ ({i | ∃ l, 0 < l ∧ l ≤ l₂ ∧ Dg l = i} ∪
          {i | ∃ t, m₂ < t ∧ t ≤ MP ∧ Pq t = i} : Set ι) := by
  have hxy₁ : (fun l => E (0 + l)) (l₁ - 0) = (fun l => (fun l => P (0 + l)) (m₁ - 0 - l)) 0 := by
    simp only [Nat.zero_add, Nat.sub_zero]; exact hEP
  have hxy₂ : (fun l => D (0 + l)) (l₂ - 0) = (fun l => P (m₂ + l)) 0 := by
    simp only [Nat.zero_add, Nat.sub_zero, Nat.add_zero]; exact hDP
  have hW₁ := (hEw.seg (Nat.zero_le l₁) hl₁).append (hPw.seg (Nat.zero_le m₁) (by omega)).rev hxy₁
  have hW₂ := (hDw.seg (Nat.zero_le l₂) hl₂).append (hPw.seg hm₂ le_rfl) hxy₂
  have hE₁ := (EdgesIn.seg (g := Eg) (lo := 0) (hi := l₁)).append
    (EdgesIn.seg (g := Pq) (lo := 0) (hi := m₁)).rev
  have hE₂ := (EdgesIn.seg (g := Dg) (lo := 0) (hi := l₂)).append
    (EdgesIn.seg (g := Pq) (lo := m₂) (hi := MP))
  refine ⟨_, _, _, _, _, _, hW₁, hW₂, ?_, ?_, ?_, ?_, hE₁, hE₂, ?_⟩
  · simp
  · simp only [Nat.sub_zero, Nat.zero_add]
    split_ifs with hc
    · rw [show l₁ + m₁ = l₁ by omega, hEP, show m₁ = 0 by omega]
    · rw [show m₁ - (l₁ + m₁ - l₁) = 0 by omega]
  · simp
  · simp only [Nat.sub_zero, Nat.zero_add]
    split_ifs with hc
    · rw [show l₂ + (MP - m₂) = l₂ by omega, hDP]; congr 1; omega
    · congr 1; omega
  · rintro i (⟨l, hl0, hl1, rfl⟩ | ⟨t, ht0, ht1, rfl⟩) (⟨l', hl0', hl1', h'⟩ | ⟨t', ht0', ht1', h'⟩)
    · have hend := hEw.end_right (l := l) (by omega) (by omega)
      rw [← h'] at hend
      rcases hDw.end_cases (l := l') (by omega) (by omega) hend with h'' | h''
      · exact hDE l hl1 (l' - 1) (by omega) h''
      · exact hDE l hl1 l' hl1' h''
    · have hend := hEw.end_left (l := l) (by omega) (by omega)
      rw [← h'] at hend
      rcases hPw.end_cases (l := t') (by omega) ht1' hend with h'' | h''
      · exact hEfirst (l - 1) (by omega) (t' - 1) (by omega) h''
      · exact hEfirst (l - 1) (by omega) t' ht1' h''
    · have hend := hDw.end_left (l := l') (by omega) (by omega)
      rw [h'] at hend
      rcases hPw.end_cases (l := t) (by omega) (by omega) hend with h'' | h''
      · exact hDfirst (l' - 1) (by omega) (t - 1) (by omega) h''
      · exact hDfirst (l' - 1) (by omega) t (by omega) h''
    · have := hPw.edge_inj hPinj (by omega : 1 ≤ t) (by omega) (by omega : 1 ≤ t') ht1' h'.symm
      omega
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {j : ℕ} {z : V} {π : Fin k} {H : Finset ι}
  {a₁ a₂ u v ω : V} {ε : Fin k} {Fm : Finset (Fin k)}
set_option maxHeartbeats 1000000 in
theorem FrzStateS.init [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n N : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjN : j ≤ N)
    (hNn : N ≤ n) {c : ι → Fin k} (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ N) {α' β : Fin k} {E : ℕ → V} {Eg : ℕ → ι}
    {ME : ℕ} (hE : IsExit ends s c α' β (stage ends s c e α₀ δ N) E Eg ME)
    (hα' : Misses ends s c (E 0) α')
    (hnoβ : ∀ w ∈ stage ends s c e α₀ δ N, ¬ Misses ends s c w β)
    (hxj1 : 1 ≤ j → E 0 ∉ stage ends s c e α₀ δ (j - 1)) {r : ℕ}
    (hxr : E 0 ∈ layer ends s c (Wset ends s c e α₀ δ j) r)
    (hxmin : ∀ m < r, E 0 ∉ layer ends s c (Wset ends s c e α₀ δ j) m)
    (hzS : z ∈ layer ends s c (Wset ends s c e α₀ δ j) r) (hzπ : Misses ends s c z π)
    (hπα' : π ≠ α')
    (ha₁ : a₁ ∈ layer ends s c (Wset ends s c e α₀ δ j) r)
    (ha₂ : a₂ ∈ layer ends s c (Wset ends s c e α₀ δ j) r)
    (huT : u ∉ stage ends s c e α₀ δ N) (hvT : v ∉ stage ends s c e α₀ δ N)
    (hcolF : ∀ i ∈ H, i ∈ s →
      Allowed ends s c (layer ends s c (Wset ends s c e α₀ δ j) r) β (c i) ∨ c i = ε)
    (hinF : ∀ i ∈ H, i ∈ s → (ends i).1 ∈ stage ends s c e α₀ δ N →
      (ends i).2 ∈ stage ends s c e α₀ δ N → c i ≠ α')
    (houtF : ∀ i ∈ H, i ∈ s →
      ¬ ((ends i).1 ∈ stage ends s c e α₀ δ N ∧ (ends i).2 ∈ stage ends s c e α₀ δ N) →
      c i ≠ π)
    (huMiss : ∃ a, (Allowed ends s c (layer ends s c (Wset ends s c e α₀ δ j) r) β a ∨ a = ε) ∧
      Misses ends s c u a)
    (hvMiss : ∃ b, (Allowed ends s c (layer ends s c (Wset ends s c e α₀ δ j) r) β b ∨ b = ε) ∧
      Misses ends s c v b)
    (hωS : ω ∉ layer ends s c (Wset ends s c e α₀ δ j) r)
    (hεS : ∀ x ∈ layer ends s c (Wset ends s c e α₀ δ j) r, ¬ Misses ends s c x ε)
    (hωMiss : ∃ d, Allowed ends s c (layer ends s c (Wset ends s c e α₀ δ j) r) β d ∧
      Misses ends s c ω d)
    (hπε : π ≠ ε) (hπFm : π ∉ Fm) (hα'ε : α' ≠ ε) (hα'Fm : α' ∉ Fm) (hβε : β ≠ ε)
    (hβFm : β ∉ Fm)
    (hFmS : ∀ d ∈ Fm, ∃ r' ∈ layer ends s c (Wset ends s c e α₀ δ j) r, Misses ends s c r' d) :
    ∃ (c' : ι → Fin k) (S : Finset V) (α : Fin k),
      FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm False c c' S α ∧
        S = layer ends s c (Wset ends s c e α₀ δ j) r := by
  set W := Wset ends s c e α₀ δ j with hWdef
  set T := stage ends s c e α₀ δ N with hTdef
  set S₀ := layer ends s c W r with hS₀def
  have hS₀j : S₀ ⊆ stage ends s c e α₀ δ j := layer_Wset_subset_stage j r
  have hS₀T : S₀ ⊆ T := hS₀j.trans (stage_mono hjN)
  have hcl : Closed ends s c T := stage_closed N
  have hel : Elementary ends s c T :=
    elementary_stage hloop hdeg hno he hNB hc hadm hNn
  have hxT : E 0 ∈ T := hE.start
  have hzT : z ∈ T := hS₀T hzS
  have hα'β : α' ≠ β := fun h' => hnoβ _ hxT (h' ▸ hα')
  have hπβ : π ≠ β := fun h' => hnoβ _ hzT (h' ▸ hzπ)
  have hK₀ : KempeClosed ends s c α' π {w | w ∉ T} := hcl.kempeClosed_compl hxT hzT hα' hzπ
  set c₀ := kempeSwap ends c α' π {w | w ∉ T} with hc₀def
  have hc₀ : ProperOn ends s c₀ := hc.kempeSwap hK₀
  have hA₀ : AgreeAt ends s c c₀ T := agreeAt_kempeSwap_of_disjoint hK₀ (fun v hv h => h hv)
  have hE₀ : IsExit ends s c₀ π β T E Eg ME := hE.swap_out hcl hxT hα' hzT hzπ hα'β hπβ
  have hcl₀ : Closed ends s c₀ T := hA₀.closed_iff.mp hcl
  have hel₀ : Elementary ends s c₀ T := hA₀.elementary_iff.mp hel
  have hzπ₀ : Misses ends s c₀ z π := (hA₀.misses_iff hzT π).mp hzπ
  have hnoβ₀ : ∀ w ∈ T, ¬ Misses ends s c₀ w β :=
    fun w hw h' => hnoβ w hw ((hA₀.misses_iff hw β).mpr h')
  have hα'₀ : Misses ends s c₀ (E 0) α' := (hA₀.misses_iff hxT α').mp hα'
  obtain ⟨c₂, hc₂p, hAt₂, hIn₂, hxβ₂, hnoα'₂, huniq₂, -, hJ1, hE1T, hcol₂, hπout₂, hmiss₂,
    hxsame₂, hchg₂⟩ := exit_swap_two hc₀ hloop hcl₀ hel₀ hzT hzπ₀ hπβ hα'β hπα'.symm hnoβ₀ hE₀ hα'₀
  have hsame₂ : ∀ w ∈ T, ∀ d, d ≠ α' → d ≠ β →
      (Misses ends s c₂ w d ↔ Misses ends s c w d) := by
    intro w hw d h1 h2
    rw [hA₀.misses_iff hw d]
    by_cases hwx : w = E 0
    · subst hwx; exact hxsame₂ d h1 h2
    · exact (hAt₂.misses_iff (mem_erase.mpr ⟨hwx, hw⟩) d).symm
  have hzπ₂ : Misses ends s c₂ z π := (hsame₂ z hzT π hπα' hπβ).mpr hzπ
  have hπuniq₂ : ∀ w ∈ T, Misses ends s c₂ w π → w = z := by
    intro w hw hwπ
    by_contra hwz
    exact hel w hw z hzT hwz π ((hsame₂ w hw π hπα' hπβ).mp hwπ) hzπ
  obtain ⟨c₃, p₂, q₂, M₂, L₂, hc₃p, hA₃, hP₂, hM₂, hp₂0, hend₂, hL₂1, hL₂M, -, -, haft₂,
    hcol₃, hmiss₃, he₃, hchg₃⟩ :=
    new_chain_swap hc₂p hloop hπα' hzT hzπ₂ hπuniq₂ hnoα'₂ huniq₂ hJ1 hxT hE1T
  have notFz : ∀ x : Fin k, (x = π ∨ x = α' ∨ x = β) → x ∉ insert ε Fm := by
    rintro x (rfl | rfl | rfl) hx <;> rcases mem_insert.mp hx with h' | h'
    · exact hπε h'
    · exact hπFm h'
    · exact hα'ε h'
    · exact hα'Fm h'
    · exact hβε h'
    · exact hβFm h'
  have hfr₀ : FrozenOn ends s c c₀ (insert ε Fm) := by
    intro i hi hcolI
    by_contra hne
    obtain ⟨hc1, hc2, -⟩ := kempeSwap_ne_cases (Ne.symm hne)
    rcases hcolI with h' | h'
    · exact notFz _ (hc1.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inl h)) h'
    · exact notFz _ (hc2.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inl h)) h'
  have hfr₂ : FrozenOn ends s c₀ c₂ (insert ε Fm) := by
    intro i hi hcolI
    by_contra hne
    obtain ⟨hc1, hc2, -⟩ := hchg₂ i hi (Ne.symm hne)
    rcases hcolI with h' | h'
    · exact notFz _ hc1 h'
    · exact notFz _ hc2 h'
  have hfr₃ : FrozenOn ends s c₂ c₃ (insert ε Fm) := by
    intro i hi hcolI
    by_contra hne
    obtain ⟨hc1, hc2⟩ := hchg₃ i hi (Ne.symm hne)
    rcases hcolI with h' | h'
    · exact notFz _ (hc1.imp_right Or.inl) h'
    · exact notFz _ (hc2.imp_right Or.inl) h'
  have hfr : FrozenOn ends s c c₃ (insert ε Fm) := (hfr₀.trans hfr₂).trans hfr₃
  have hsame : ∀ w ∈ T, ∀ d, d ≠ α' → d ≠ β →
      (Misses ends s c₃ w d ↔ Misses ends s c w d) := fun w hw d h1 h2 =>
    (hA₃.misses_iff hw d).symm.trans (hsame₂ w hw d h1 h2)
  have hAt : AgreeAt ends s c c₃ (T.erase (E 0)) :=
    (hA₀.trans hAt₂ _ (erase_subset _ _) Subset.rfl).trans hA₃ _ Subset.rfl (erase_subset _ _)
  have hIn : AgreeIn ends s c c₃ T := (hA₀.agreeIn.trans hIn₂).trans hA₃.agreeIn
  have hxβ₃ : Misses ends s c₃ (E 0) β := (hA₃.misses_iff hxT β).mp hxβ₂
  have hxj : E 0 ∈ stage ends s c e α₀ δ j := hS₀j hxr
  have hYsub : 1 ≤ j → stage ends s c e α₀ δ (j - 1) ⊆ T.erase (E 0) := fun hj1 w hw =>
    mem_erase.mpr ⟨fun h' => hxj1 hj1 (h' ▸ hw),
      stage_mono ((Nat.sub_le j 1).trans hjN) hw⟩
  have hInj : AgreeIn ends s c c₃ (stage ends s c e α₀ δ j) := fun i hi h1 h2 =>
    hIn i hi (stage_mono hjN h1) (stage_mono hjN h2)
  have hS : layer ends s c₃ (Wset ends s c₃ e α₀ δ j) r = S₀ := by
    have hr : 1 ≤ r → AgreeAt ends s c c₃ (layer ends s c W (r - 1)) := fun hr0 =>
      hAt.mono fun w hw => mem_erase.mpr ⟨fun h' => hxmin (r - 1) (by omega) (h' ▸ hw),
        hS₀T (layer_mono W (Nat.sub_le r 1) hw)⟩
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · subst hj0
      rcases Nat.eq_zero_or_pos r with hr0 | hr0
      · subst hr0; rfl
      · exact layer_congr (hr hr0) r (by omega)
    · obtain ⟨hαE, h7⟩ := hadm.resolve_left (by omega)
      rcases Nat.eq_zero_or_pos r with hr0 | hr0
      · subst hr0
        exact wset_eq_of_agree hc hloop hc₃p hαE h7 hEU (hYsub hj1) hAt hInj
      · exact layer_wset_eq_of_agree hc hloop hc₃p hαE h7 hEU (hYsub hj1) hAt hInj (hr hr0) r
          (by omega)
  have hallowed : ∀ d, (Allowed ends s c S₀ β d ∨ d = π ∨ d = α' ∨ d = β) →
      Allowed ends s c₃ S₀ α' d := by
    rintro d (hA | rfl | rfl | rfl)
    · rcases hA with rfl | ⟨w, hw, hwd⟩
      · exact Or.inr ⟨E 0, hxr, hxβ₃⟩
      · by_cases hd : d = α'
        · exact Or.inl hd
        · have hdβ : d ≠ β := fun h' => hnoβ w (hS₀T hw) (h' ▸ hwd)
          exact Or.inr ⟨w, hw, (hsame w (hS₀T hw) d hd hdβ).mpr hwd⟩
    · exact Or.inr ⟨z, hzS, (hsame z hzT _ hπα' hπβ).mpr hzπ⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨E 0, hxr, hxβ₃⟩
  have hmissT₀ : ∀ x d, Misses ends s c x d → Allowed ends s c S₀ β d →
      ∃ d', Allowed ends s c₃ S₀ α' d' ∧ Misses ends s c₃ x d' := by
    intro x d hxd hd
    obtain ⟨d₀, hd₀, hx₀⟩ := Misses.kempeSwap_exists hK₀ hxd
    obtain ⟨d₁, hd₁, hx₁⟩ := hmiss₂ x d₀ hx₀
    obtain ⟨d₂, hd₂, hx₂⟩ := hmiss₃ x d₁ hx₁
    refine ⟨d₂, hallowed d₂ ?_, hx₂⟩
    rcases hd₂ with h2 | h2 | h2
    · rcases hd₁ with h1 | h1 | h1 | h1
      · rcases hd₀ with h0 | h0 | h0
        · exact Or.inl (by rw [h2, h1, h0]; exact hd)
        · exact Or.inr (Or.inr (Or.inl (h2.trans (h1.trans h0))))
        · exact Or.inr (Or.inl (h2.trans (h1.trans h0)))
      · exact Or.inr (Or.inl (h2.trans h1))
      · exact Or.inr (Or.inr (Or.inl (h2.trans h1)))
      · exact Or.inr (Or.inr (Or.inr (h2.trans h1)))
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h2))
  have hmissT : ∀ x d, Misses ends s c x d → (Allowed ends s c S₀ β d ∨ d = ε) →
      ∃ d', (Allowed ends s c₃ S₀ α' d' ∨ d' = ε) ∧ Misses ends s c₃ x d' := by
    rintro x d hxd (hd | rfl)
    · obtain ⟨d', hd', h'⟩ := hmissT₀ x d hxd hd
      exact ⟨d', Or.inl hd', h'⟩
    · exact ⟨d, Or.inr rfl, (hfr.misses_iff x (mem_insert_self _ _)).mp hxd⟩
  have hadm₃ : Adm ends s e c₃ α₀ j := by
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · exact Or.inl hj0
    obtain ⟨hαE, h7⟩ := hadm.resolve_left (by omega)
    have hends : endsSet ends e ⊆ T.erase (E 0) :=
      (endsSet_subset_stage (j - 1)).trans (hYsub hj1)
    have hαE₃ : MissEnd ends s c₃ e α₀ := by
      rcases hαE with h' | h'
      · exact Or.inl ((hAt.misses_iff (hends (by simp [endsSet])) α₀).mp h')
      · exact Or.inr ((hAt.misses_iff (hends (by simp [endsSet])) α₀).mp h')
    have hbase : clo ends s c₃ (endsSet ends e) = clo ends s c (endsSet ends e) :=
      clo_congr (stage_closed 0) (endsSet_subset_stage 0)
        (hAt.mono ((stage_mono (Nat.zero_le _)).trans (hYsub hj1)))
    exact Or.inr ⟨hαE₃, hbase ▸ h7⟩
  refine ⟨c₃, layer ends s c₃ (Wset ends s c₃ e α₀ δ j) r, α', ⟨hc₃p, hadm₃,
    ⟨r, rfl⟩, hS ▸ hzS, (hsame z hzT _ hπα' hπβ).mpr hzπ, hπα', hS ▸ ha₁, hS ▸ ha₂,
    hS ▸ fun h' => huT (hS₀T h'), hS ▸ fun h' => hvT (hS₀T h'), ?_, ?_, ?_, ?_, hα'ε, hα'Fm,
    ?_, hfr, hS ▸ hωS, ?_⟩, hS⟩
  · rw [hS]
    intro i hiF hi
    rcases hcol₃ i with h3 | h3 | h3
    · rcases hcol₂ i with h2 | h2 | h2 | h2
      · rcases kempeSwap_col_cases (ends := ends) (c := c) (a := α') (b := π)
          (C := {w | w ∉ T}) i with h0 | h0 | h0
        · have h0' : c₀ i = c i := h0
          rcases hcolF i hiF hi with hA | hE'
          · exact Or.inl (hallowed _ (Or.inl (by rw [h3, h2, h0']; exact hA)))
          · exact Or.inr (by rw [h3, h2, h0']; exact hE')
        · exact Or.inl (hallowed _ (Or.inr (Or.inr (Or.inl (h3.trans (h2.trans h0))))))
        · exact Or.inl (hallowed _ (Or.inr (Or.inl (h3.trans (h2.trans h0)))))
      · exact Or.inl (hallowed _ (Or.inr (Or.inl (h3.trans h2))))
      · exact Or.inl (hallowed _ (Or.inr (Or.inr (Or.inl (h3.trans h2)))))
      · exact Or.inl (hallowed _ (Or.inr (Or.inr (Or.inr (h3.trans h2)))))
    · exact Or.inl (hallowed _ (Or.inr (Or.inl h3)))
    · exact Or.inl (hallowed _ (Or.inr (Or.inr (Or.inl h3))))
  · rw [hS]
    obtain ⟨a, ha, hua⟩ := huMiss
    exact hmissT u a hua ha
  · rw [hS]
    obtain ⟨b, hb, hvb⟩ := hvMiss
    exact hmissT v b hvb hb
  · refine ⟨p₂, q₂, M₂, L₂ - 1, hP₂, hM₂, hp₂0, hend₂, fun l hl hlM h' =>
      haft₂ l (by omega) hlM (hS₀T (hS ▸ h')), ?_⟩
    intro i hiF hi hci
    have hπT : c₂ i = π → (ends i).1 ∈ T := by
      intro hπ
      by_contra h1
      have h0 : c₀ i = α' := hπout₂ i hi hπ h1
      have hcπ : c i = π := kempeSwap_eq_left_of_mem (show (ends i).1 ∈ {w | w ∉ T} from h1) h0
      exact houtF i hiF hi (fun h12 => h1 h12.1) hcπ
    have hnin : ¬ ((ends i).1 ∈ T ∧ (ends i).2 ∈ T) := by
      rintro ⟨h1, h2⟩
      exact hinF i hiF hi h1 h2 ((hIn i hi h1 h2).trans hci)
    obtain ⟨l, hl, hlM, hql⟩ := he₃ i hi hci hπT hnin
    exact ⟨l, by omega, hlM, hql⟩
  · intro d hd
    obtain ⟨r', hr', hr'd⟩ := hFmS d hd
    exact ⟨r', hS ▸ hr', (hfr.misses_iff r' (mem_insert_of_mem hd)).mp hr'd⟩
  · rw [hS]
    obtain ⟨d, hd, hωd⟩ := hωMiss
    obtain ⟨d', hd', h'⟩ := hmissT₀ ω d hωd hd
    refine ⟨d', Or.inl hd', h', False.elim, fun _ hd'ε => ?_⟩
    rcases hd' with h1 | ⟨y, hy, hyd⟩
    · exact hα'ε (h1.symm.trans hd'ε)
    · exact hεS y hy ((hfr.misses_iff y (mem_insert_self _ _)).mpr (hd'ε ▸ hyd))
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {j : ℕ}
set_option maxHeartbeats 4000000 in
theorem lemma46S_core [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n N : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjN : j ≤ N)
    (hNn : N ≤ n) {c : ι → Fin k} (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ N)
    {α β : Fin k} {E : ℕ → V} {Eg : ℕ → ι} {ME : ℕ} (hE : IsExit ends s c α β (stage ends s c e α₀ δ N) E Eg ME)
    (hα : Misses ends s c (E 0) α) (hnoβ : ∀ x ∈ stage ends s c e α₀ δ N, ¬ Misses ends s c x β)
    (hxj1 : 1 ≤ j → E 0 ∉ stage ends s c e α₀ δ (j - 1)) {r : ℕ} (hxr : E 0 ∈ layer ends s c (Wset ends s c e α₀ δ j) r)
    (hxmin : ∀ m < r, E 0 ∉ layer ends s c (Wset ends s c e α₀ δ j) m)
    {π τ η : Fin k} {z : V} (hzS : z ∈ layer ends s c (Wset ends s c e α₀ δ j) r)
    (hzπ : Misses ends s c z π)
    (hπα : π ≠ α) (hπβ : π ≠ β) (hπτ : π ≠ τ) (hπη : π ≠ η) (hατ : α ≠ τ) (hαη : α ≠ η)
    (hβτ : β ≠ τ) (hβη : β ≠ η) (hτη : τ ≠ η)
    (hηS : ∀ x ∈ layer ends s c (Wset ends s c e α₀ δ j) r, ¬ Misses ends s c x η)
    {D : ℕ → V} {Dg : ℕ → ι} {MD l₂ : ℕ} (hD : IsChainPath ends s c α β D Dg MD)
    (hD0 : D 0 ∈ layer ends s c (Wset ends s c e α₀ δ j) r) (hDx : D 0 ≠ E 0) (hl₂ : l₂ ≤ MD)
    (hDout : ∀ l, 1 ≤ l → l ≤ l₂ → D l ∉ stage ends s c e α₀ δ N)
    {P : ℕ → V} {Pq : ℕ → ι} {MP mω : ℕ} (hPw : IsWalk ends s P Pq MP)
    (hPinj : ∀ a ≤ MP, ∀ b ≤ MP, P a = P b → a = b) (hPout : ∀ t ≤ MP, P t ∉ stage ends s c e α₀ δ N)
    (hPcol : ∀ t, 1 ≤ t → t ≤ MP → c (Pq t) = τ ∨ c (Pq t) = η ∨ c (Pq t) = β)
    (h0ω : 0 < mω) (hωM : mω < MP) (hωβ : Misses ends s c (P mω) β)
    (hu : Misses ends s c (P 0) η ∨ Misses ends s c (P 0) τ ∨ Misses ends s c (P 0) β)
    (hv : Misses ends s c (P MP) η ∨ Misses ends s c (P MP) τ ∨ Misses ends s c (P MP) β)
    {l₁ m₁ m₂ : ℕ} (hl₁ : l₁ ≤ ME) (hm12 : m₁ < m₂) (hm₂ : m₂ ≤ MP) (hEP : E l₁ = P m₁)
    (hDP : D l₂ = P m₂) (hEfirst : ∀ l < l₁, ∀ t ≤ MP, E l ≠ P t)
    (hDfirst : ∀ l < l₂, ∀ t ≤ MP, D l ≠ P t)
    {p₁ : ℕ → V} {q₁ : ℕ → ι} {M₁ lw : ℕ} (hP₁ : IsChainPath ends s c τ η p₁ q₁ M₁)
    (hM₁ : 1 ≤ M₁) (hend₁ : MissAB ends s c τ η (p₁ M₁))
    (hr₀ : p₁ 0 ∈ layer ends s c (Wset ends s c e α₀ δ j) r) (hr₀τ : Misses ends s c (p₁ 0) τ)
    (hlw : lw ≤ M₁) (hω : p₁ lw = P mω) (hP₁out : ∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ stage ends s c e α₀ δ N)
    (hηP : ∀ t, 1 ≤ t → t ≤ MP → c (Pq t) = η → ∃ l, lw < l ∧ l ≤ M₁ ∧ q₁ l = Pq t) :
    False := by
  set T := stage ends s c e α₀ δ N with hTdef
  set W := Wset ends s c e α₀ δ j with hWdef
  set S₀ := layer ends s c W r with hS₀def
  have hS₀T : S₀ ⊆ T := (layer_Wset_subset_stage j r).trans (stage_mono hjN)
  have hxT : E 0 ∈ T := hE.start
  have hKE : KempeClosed ends s c α β (pathSet E ME) :=
    hE.path.kempeClosed hc hE.one_le (Or.inl hα) hE.last
  have hDE : ∀ a ≤ l₁, ∀ b ≤ l₂, E a ≠ D b := by
    intro a ha b hb h
    have h0 := hD.mem_start_of_kempeClosed hKE b (hb.trans hl₂) ⟨a, by omega, h⟩
    obtain ⟨l', hl', hl'y⟩ := mem_pathSet.mp h0
    rcases Nat.eq_zero_or_pos l' with rfl | hpos
    · exact hDx hl'y.symm
    · exact hE.out l' hpos hl' (hl'y ▸ hS₀T hD0)
  obtain ⟨xu, xv, gu, gv, mu, mv, hXu, hXv, hXu0, hXum, hXv0, hXvm, hXuE, hXvE, hXdis⟩ :=
    jing_three hE.path.isWalk hD.isWalk hPw hPinj hl₁ hl₂ hm12 hm₂ hEP hDP hEfirst hDfirst hDE
  set H := segE Pq 0 MP ∪ segE Eg 0 l₁ ∪ segE Dg 0 l₂ with hHdef
  set F₁ := segE Eg 0 l₁ ∪ segE Pq 0 m₁ with hF₁def
  set F₂ := segE Dg 0 l₂ ∪ segE Pq m₂ MP with hF₂def
  have hA₁ : ∀ i ∈ F₁, i ∈ ({i | ∃ l, 0 < l ∧ l ≤ l₁ ∧ Eg l = i} ∪
      {i | ∃ t, 0 < t ∧ t ≤ m₁ ∧ Pq t = i} : Set ι) := by
    intro i hi
    rcases mem_union.mp hi with h' | h' <;> obtain ⟨l, hl1, hl2, rfl⟩ := mem_segE.mp h'
    · exact Or.inl ⟨l, by omega, hl2, rfl⟩
    · exact Or.inr ⟨l, by omega, hl2, rfl⟩
  have hA₂ : ∀ i ∈ F₂, i ∈ ({i | ∃ l, 0 < l ∧ l ≤ l₂ ∧ Dg l = i} ∪
      {i | ∃ t, m₂ < t ∧ t ≤ MP ∧ Pq t = i} : Set ι) := by
    intro i hi
    rcases mem_union.mp hi with h' | h' <;> obtain ⟨l, hl1, hl2, rfl⟩ := mem_segE.mp h'
    · exact Or.inl ⟨l, by omega, hl2, rfl⟩
    · exact Or.inr ⟨l, by omega, hl2, rfl⟩
  have hdisj : Disjoint F₁ F₂ := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    exact hXdis i (hA₁ i h1) (hA₂ i h2)
  have hR₁ : Reaches ends s F₁ (E 0) (P 0) := by
    have h1 := hE.path.isWalk.reaches_seg (Nat.zero_le l₁) hl₁
    have h2 := (hPw.reaches_seg (Nat.zero_le m₁) (by omega)).symm
    rw [← hEP] at h2
    exact h1.trans h2
  have hR₂ : Reaches ends s F₂ (D 0) (P MP) := by
    have h1 := hD.isWalk.reaches_seg (Nat.zero_le l₂) hl₂
    have h2 := hPw.reaches_seg hm₂ le_rfl
    rw [← hDP] at h2
    exact h1.trans h2
  have hFH : F₁ ∪ F₂ ⊆ H := by
    intro i hi
    simp only [hHdef, hF₁def, hF₂def, mem_union, mem_segE] at hi ⊢
    rcases hi with (⟨l, hl1, hl2, rfl⟩ | ⟨l, hl1, hl2, rfl⟩) | (⟨l, hl1, hl2, rfl⟩ | ⟨l, hl1, hl2, rfl⟩)
    · exact Or.inl (Or.inr ⟨l, hl1, hl2, rfl⟩)
    · exact Or.inl (Or.inl ⟨l, hl1, by omega, rfl⟩)
    · exact Or.inr ⟨l, hl1, hl2, rfl⟩
    · exact Or.inl (Or.inl ⟨l, by omega, hl2, rfl⟩)
  have hPH : ∀ t, 1 ≤ t → t ≤ MP → Pq t ∈ H := fun t h1 h2 =>
    mem_union_left _ (mem_union_left _ (mem_segE.mpr ⟨t, by omega, h2, rfl⟩))
  have hEH : ∀ l, 1 ≤ l → l ≤ l₁ → Eg l ∈ H := fun l h1 h2 =>
    mem_union_left _ (mem_union_right _ (mem_segE.mpr ⟨l, by omega, h2, rfl⟩))
  have hDH : ∀ l, 1 ≤ l → l ≤ l₂ → Dg l ∈ H := fun l h1 h2 =>
    mem_union_right _ (mem_segE.mpr ⟨l, by omega, h2, rfl⟩)
  have hHcol : ∀ i ∈ H, i ∈ s → (c i = τ ∨ c i = η ∨ c i = β ∨ c i = α) ∧
      ¬ ((ends i).1 ∈ T ∧ (ends i).2 ∈ T) := by
    intro i hi hi'
    simp only [hHdef, mem_union, mem_segE] at hi
    rcases hi with (⟨t, ht1, ht2, rfl⟩ | ⟨l, hl1, hl2, rfl⟩) | ⟨l, hl1, hl2, rfl⟩
    · refine ⟨?_, fun hin => ?_⟩
      · rcases hPcol t (by omega) ht2 with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (Or.inl h'))
      · rcases hPw.end_right (l := t) (by omega) ht2 with h' | h'
        · exact hPout t ht2 (by rw [← h']; exact hin.1)
        · exact hPout t ht2 (by rw [← h']; exact hin.2)
    · refine ⟨?_, fun hin => ?_⟩
      · rcases hE.path.col l (by omega) (by omega) with h' | h'
        · exact Or.inr (Or.inr (Or.inr h'))
        · exact Or.inr (Or.inr (Or.inl h'))
      · rcases hE.path.isWalk.end_right (l := l) (by omega) (by omega) with h' | h'
        · exact hE.out l (by omega) (by omega) (by rw [← h']; exact hin.1)
        · exact hE.out l (by omega) (by omega) (by rw [← h']; exact hin.2)
    · refine ⟨?_, fun hin => ?_⟩
      · rcases hD.col l (by omega) (by omega) with h' | h'
        · exact Or.inr (Or.inr (Or.inr h'))
        · exact Or.inr (Or.inr (Or.inl h'))
      · rcases hD.isWalk.end_right (l := l) (by omega) (by omega) with h' | h'
        · exact hDout l (by omega) hl2 (by rw [← h']; exact hin.1)
        · exact hDout l (by omega) hl2 (by rw [← h']; exact hin.2)
  have hallow : ∀ d, (d = τ ∨ d = η ∨ d = β ∨ d = α) →
      Allowed ends s c S₀ β d ∨ d = η := by
    rintro d (rfl | rfl | rfl | rfl)
    · exact Or.inl (Or.inr ⟨p₁ 0, hr₀, hr₀τ⟩)
    · exact Or.inr rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨E 0, hxr, hα⟩)
  have hendM : ∀ y, (Misses ends s c y η ∨ Misses ends s c y τ ∨ Misses ends s c y β) →
      ∃ a, (Allowed ends s c S₀ β a ∨ a = η) ∧ Misses ends s c y a := by
    rintro y (h' | h' | h')
    · exact ⟨η, Or.inr rfl, h'⟩
    · exact ⟨τ, Or.inl (Or.inr ⟨p₁ 0, hr₀, hr₀τ⟩), h'⟩
    · exact ⟨β, Or.inl (Or.inl rfl), h'⟩
  set Fm : Finset (Fin k) := {τ} with hFmdef
  have hτFm : τ ∈ Fm := mem_singleton_self _
  have hnotFm : ∀ d, d ≠ τ → d ∉ Fm := fun d h1 hd => h1 (mem_singleton.mp hd)
  obtain ⟨c₁, S₁, α₁, h₁, hS₁⟩ := FrzStateS.init (H := H) (u := P 0) (v := P MP) (ω := P mω)
    (a₁ := E 0) (a₂ := D 0) (ε := η) (Fm := Fm) (z := z) (π := π) hloop hdeg hno he hNB hEU hjN
    hNn hc hadm hE hα hnoβ hxj1 hxr hxmin hzS hzπ hπα hxr hD0
    (hPout 0 (Nat.zero_le _)) (hPout MP le_rfl)
    (fun i hi hi' => hallow _ (hHcol i hi hi').1)
    (fun i hi hi' h1 h2 => absurd ⟨h1, h2⟩ (hHcol i hi hi').2)
    (fun i hi hi' _ hcπ => by
      rcases (hHcol i hi hi').1 with h' | h' | h' | h' <;> rw [hcπ] at h'
      · exact hπτ h'
      · exact hπη h'
      · exact hπβ h'
      · exact hπα h')
    (hendM _ hu) (hendM _ hv) (fun h' => hPout mω hωM.le (hS₀T h')) hηS
    ⟨β, Or.inl rfl, hωβ⟩ hπη (hnotFm π hπτ) hαη (hnotFm α hατ) hβη (hnotFm β hβτ)
    (by
      intro d hd
      rw [mem_singleton.mp hd]; exact ⟨p₁ 0, hr₀, hr₀τ⟩)
  have hηH : ∀ i ∈ H, i ∈ s → c i = η → ∃ l, lw < l ∧ l ≤ M₁ ∧ q₁ l = i := by
    intro i hi hi' hci
    simp only [hHdef, mem_union, mem_segE] at hi
    rcases hi with (⟨t, ht1, ht2, rfl⟩ | ⟨l, hl1, hl2, rfl⟩) | ⟨l, hl1, hl2, rfl⟩
    · exact hηP t (by omega) ht2 hci
    · rcases hE.path.col l (by omega) (by omega) with h' | h'
      · exact absurd (h'.symm.trans hci) hαη
      · exact absurd (h'.symm.trans hci) hβη
    · rcases hD.col l (by omega) (by omega) with h' | h'
      · exact absurd (h'.symm.trans hci) hαη
      · exact absurd (h'.symm.trans hci) hβη
  have huv : P 0 ≠ P MP := fun h' => by
    have := hPinj 0 (Nat.zero_le _) MP le_rfl h'
    omega
  have huω : P 0 ≠ P mω := fun h' => by
    have := hPinj 0 (Nat.zero_le _) mω hωM.le h'
    omega
  have hvω : P MP ≠ P mω := fun h' => by
    have := hPinj MP le_rfl mω hωM.le h'
    omega
  have hInv₀ : ∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ S₁ := fun l h1 h2 h' =>
    hP₁out l h1 h2 (hS₀T (by rw [hS₁] at h'; exact h'))
  obtain ⟨c₂, S₂, α₂, h₂, hInv₂, hS₁₂, hnC⟩ := h₁.run1 hloop hdeg hno he hNB hEU
    (hjN.trans hNn) huv hR₁ hR₂ hdisj hFH hπη (hnotFm π hπτ) hP₁ hηH hInv₀
  have hr₀S₂ : p₁ 0 ∈ S₂ := hS₁₂ (by rw [hS₁]; exact hr₀)
  by_cases hηT : ∃ x ∈ stage ends s c₂ e α₀ δ j, Misses ends s c₂ x η
  · exact h₂.phase1_eta hloop hdeg hno he hNB (hjN.trans hNn) huv huω hvω hR₁ hR₂ hFH hτFm hP₁
      hlw hω hr₀τ hr₀S₂ hηT
  push Not at hηT
  have hmeet : ∃ l, lw ≤ l ∧ l ≤ M₁ ∧ p₁ l ∈ stage ends s c₂ e α₀ δ j := by
    by_contra hno
    push Not at hno
    exact hnC ⟨hηT, hno⟩
  have hXuH : EdgesIn gu mu H := by
    intro a h1 h2
    rcases hXuE a h1 h2 with ⟨l, hl0, hl1, hq⟩ | ⟨t', ht0, ht1, hq⟩
    · rw [← hq]; exact hEH l hl0 hl1
    · rw [← hq]; exact hPH t' ht0 (by omega)
  have hXvH : EdgesIn gv mv H := by
    intro a h1 h2
    rcases hXvE a h1 h2 with ⟨l, hl0, hl1, hq⟩ | ⟨t', ht0, ht1, hq⟩
    · rw [← hq]; exact hDH l hl0 hl1
    · rw [← hq]; exact hPH t' (by omega) ht1
  have hXpu := hPw.seg (Nat.zero_le mω) hωM.le
  have hXpv := (hPw.seg hωM.le le_rfl).rev
  exact h₂.phase2_false hloop hdeg hno he hNB hEU (hjN.trans hNn) hτη hπη (hnotFm π hπτ) hτFm
    hP₁ hM₁ hend₁ hr₀τ hr₀S₂ hlw hω hInv₂ hηT hmeet hηH huv huω hvω
    hR₁ hR₂ hdisj hFH hXu hXv hXu0 hXum hXv0 hXvm hXuH hXvH
    (fun a b h1 h2 h3 h4 h' => hXdis _ (hXuE a h1 h2) (h' ▸ hXvE b h3 h4))
    hXpu hXpv (by simp) (by simp) (by show P (mω + (MP - mω - 0)) = P MP; congr 1; omega)
    (by show P (mω + (MP - mω - (MP - mω))) = P mω; congr 1; omega)
    (fun a h1 h2 => hPH (0 + a) (by omega) (by omega))
    (fun a h1 h2 => hPH (mω + (MP - mω + 1 - a)) (by omega) (by omega))
theorem lemma46S [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n N : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjN : j ≤ N)
    (hNn : N ≤ n) {c : ι → Fin k} (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ N)
    {α β : Fin k} {E : ℕ → V} {Eg : ℕ → ι} {ME : ℕ} (hE : IsExit ends s c α β (stage ends s c e α₀ δ N) E Eg ME)
    (hα : Misses ends s c (E 0) α) (hnoβ : ∀ x ∈ stage ends s c e α₀ δ N, ¬ Misses ends s c x β)
    (hxj1 : 1 ≤ j → E 0 ∉ stage ends s c e α₀ δ (j - 1)) {r : ℕ} (hxr : E 0 ∈ layer ends s c (Wset ends s c e α₀ δ j) r)
    (hxmin : ∀ m < r, E 0 ∉ layer ends s c (Wset ends s c e α₀ δ j) m)
    {π τ η : Fin k} {z : V} (hzS : z ∈ layer ends s c (Wset ends s c e α₀ δ j) r)
    (hzπ : Misses ends s c z π)
    (hπα : π ≠ α) (hπβ : π ≠ β) (hπτ : π ≠ τ) (hπη : π ≠ η) (hατ : α ≠ τ) (hαη : α ≠ η)
    (hβτ : β ≠ τ) (hβη : β ≠ η) (hτη : τ ≠ η)
    (hηS : ∀ x ∈ layer ends s c (Wset ends s c e α₀ δ j) r, ¬ Misses ends s c x η)
    {D : ℕ → V} {Dg : ℕ → ι} {MD l₂ : ℕ} (hD : IsChainPath ends s c α β D Dg MD)
    (hD0 : D 0 ∈ layer ends s c (Wset ends s c e α₀ δ j) r) (hDx : D 0 ≠ E 0) (hl₂ : l₂ ≤ MD)
    (hDout : ∀ l, 1 ≤ l → l ≤ l₂ → D l ∉ stage ends s c e α₀ δ N)
    {P : ℕ → V} {Pq : ℕ → ι} {MP mω : ℕ} (hPw : IsWalk ends s P Pq MP)
    (hPinj : ∀ a ≤ MP, ∀ b ≤ MP, P a = P b → a = b) (hPout : ∀ t ≤ MP, P t ∉ stage ends s c e α₀ δ N)
    (hPcol : ∀ t, 1 ≤ t → t ≤ MP → c (Pq t) = τ ∨ c (Pq t) = η ∨ c (Pq t) = β)
    (h0ω : 0 < mω) (hωM : mω < MP) (hωβ : Misses ends s c (P mω) β)
    (hu : Misses ends s c (P 0) η ∨ Misses ends s c (P 0) τ ∨ Misses ends s c (P 0) β)
    (hv : Misses ends s c (P MP) η ∨ Misses ends s c (P MP) τ ∨ Misses ends s c (P MP) β)
    {l₁ m₁ m₂ : ℕ} (hl₁ : l₁ ≤ ME) (hm12 : m₁ ≠ m₂) (hm₁ : m₁ ≤ MP) (hm₂ : m₂ ≤ MP) (hEP : E l₁ = P m₁)
    (hDP : D l₂ = P m₂) (hEfirst : ∀ l < l₁, ∀ t ≤ MP, E l ≠ P t)
    (hDfirst : ∀ l < l₂, ∀ t ≤ MP, D l ≠ P t)
    {p₁ : ℕ → V} {q₁ : ℕ → ι} {M₁ lw : ℕ} (hP₁ : IsChainPath ends s c τ η p₁ q₁ M₁)
    (hM₁ : 1 ≤ M₁) (hend₁ : MissAB ends s c τ η (p₁ M₁))
    (hr₀ : p₁ 0 ∈ layer ends s c (Wset ends s c e α₀ δ j) r) (hr₀τ : Misses ends s c (p₁ 0) τ)
    (hlw : lw ≤ M₁) (hω : p₁ lw = P mω) (hP₁out : ∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ stage ends s c e α₀ δ N)
    (hηP : ∀ t, 1 ≤ t → t ≤ MP → c (Pq t) = η → ∃ l, lw < l ∧ l ≤ M₁ ∧ q₁ l = Pq t) :
    False := by
  rcases Nat.lt_or_gt_of_ne hm12 with hlt | hgt
  · exact lemma46S_core hloop hdeg hno he hNB hEU hjN hNn hc hadm hE hα hnoβ hxj1 hxr hxmin hzS
      hzπ hπα hπβ hπτ hπη hατ hαη hβτ hβη hτη hηS hD hD0 hDx hl₂ hDout hPw hPinj hPout hPcol h0ω
      hωM hωβ hu hv hl₁ hlt hm₂ hEP hDP hEfirst hDfirst hP₁ hM₁ hend₁ hr₀ hr₀τ hlw hω hP₁out hηP
  ·
    refine lemma46S_core (P := fun t => P (MP - t)) (Pq := fun t => Pq (MP + 1 - t)) (MP := MP)
      (mω := MP - mω) (m₁ := MP - m₁) (m₂ := MP - m₂) hloop hdeg hno he hNB hEU hjN hNn hc hadm
      hE hα hnoβ hxj1 hxr hxmin hzS hzπ hπα hπβ hπτ hπη hατ hαη hβτ hβη hτη hηS hD hD0 hDx hl₂
      hDout hPw.rev
      (fun a ha b hb h' => by have := hPinj _ (Nat.sub_le _ _) _ (Nat.sub_le _ _) h'; omega)
      (fun t' ht => hPout _ (Nat.sub_le _ _))
      (fun t' h1 h2 => hPcol _ (by omega) (by omega)) (by omega) (by omega)
      (by rw [show MP - (MP - mω) = mω by omega]; exact hωβ)
      (by simpa using hv) (by simpa using hu) hl₁ (by omega) (Nat.sub_le _ _)
      (by rw [show MP - (MP - m₁) = m₁ by omega]; exact hEP)
      (by rw [show MP - (MP - m₂) = m₂ by omega]; exact hDP)
      (fun l hl t' ht => hEfirst l hl _ (Nat.sub_le _ _))
      (fun l hl t' ht => hDfirst l hl _ (Nat.sub_le _ _)) hP₁ hM₁ hend₁ hr₀ hr₀τ hlw
      (by rw [show MP - (MP - mω) = mω by omega]; exact hω) hP₁out
      (fun t' h1 h2 hη => hηP _ (by omega) (by omega) hη)
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
set_option maxHeartbeats 1000000 in
theorem a3_meets_core (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {c' : ι → Fin k} (hc' : ProperOn ends s c') {N : ℕ} (hEUN : ExitUniq ends s e k N)
    (hadm : Adm ends s e c α₀ N) (hadm' : Adm ends s e c' α₀ N)
    (hTT : stage ends s c' e α₀ δ N = stage ends s c e α₀ δ N)
    (hAg : AgreeAt ends s c c' (stage ends s c e α₀ δ N)) {γ δ' : Fin k}
    (hγ : ∃ z ∈ stage ends s c e α₀ δ N, Misses ends s c z γ)
    (hnoδ : ∀ w ∈ stage ends s c e α₀ δ N, ¬ Misses ends s c w δ')
    {P : ℕ → V} {MP : ℕ} (hPout : ∀ l ≤ MP, P l ∉ stage ends s c e α₀ δ N)
    (hdiff : ∀ i ∈ s, c' i ≠ c i → (ends i).1 ∈ pathSet P MP ∧ (ends i).2 ∈ pathSet P MP)
    {E E' : ℕ → V} {Eg Eg' : ℕ → ι} {ME ME' : ℕ}
    (hE : IsExit ends s c γ δ' (stage ends s c e α₀ δ N) E Eg ME)
    (hE' : IsExit ends s c' γ δ' (stage ends s c e α₀ δ N) E' Eg' ME') (hxy : E 0 ≠ E' 0) :
    (∃ l₁ m₁, l₁ ≤ ME ∧ m₁ ≤ MP ∧ E l₁ = P m₁) ∧
    (∃ (D : ℕ → V) (Dg : ℕ → ι) (l₂ m₂ : ℕ), IsChainPath ends s c γ δ' D Dg l₂ ∧ D 0 = E' 0 ∧
      (∀ l, 1 ≤ l → l ≤ l₂ → D l ∉ stage ends s c e α₀ δ N) ∧ m₂ ≤ MP ∧ D l₂ = P m₂) := by
  set T := stage ends s c e α₀ δ N with hTdef
  have hcl : Closed ends s c T := stage_closed N
  have hcl' : Closed ends s c' T := hAg.closed_iff.mp hcl
  obtain ⟨z, hzT, hzγ⟩ := hγ
  have hzγ' : Misses ends s c' z γ := (hAg.misses_iff hzT γ).mp hzγ
  have hγδ : γ ≠ δ' := fun h => hnoδ z hzT (h ▸ hzγ)
  have hTP : ∀ v ∈ T, v ∉ pathSet P MP := by
    rintro v hv ⟨l, hl, rfl⟩
    exact hPout l hl hv
  have hedge : ∀ i ∈ s, ((ends i).1 ∉ pathSet P MP ∨ (ends i).2 ∉ pathSet P MP) → c i = c' i := by
    intro i hi h
    by_contra hne
    obtain ⟨h1, h2⟩ := hdiff i hi (Ne.symm hne)
    rcases h with h | h
    · exact h h1
    · exact h h2
  have hvert : ∀ v, v ∉ pathSet P MP → AgreeAt ends s c c' {v} := by
    intro v hv i hi w hw hinc
    rw [mem_singleton] at hw
    subst hw
    apply hedge i hi
    rcases hinc with h | h
    · exact Or.inl (h ▸ hv)
    · exact Or.inr (h ▸ hv)
  have hpathc' : ∀ {a b : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}, IsChainPath ends s c a b x g m →
      (∀ l ≤ m, x l ∉ pathSet P MP) → IsChainPath ends s c' a b x g m := by
    intro a b x g m hX hoff
    refine hX.of_eq fun l h1 h2 => hedge _ (hX.mem l h1 h2) ?_
    rcases hX.joins l h1 h2 with ⟨e1, -⟩ | ⟨e1, -⟩
    · exact Or.inl (e1 ▸ hoff l h2)
    · exact Or.inl (e1 ▸ hoff (l - 1) (by omega))
  have hEU' : ∀ {x₁ x₂ : ℕ → V} {g₁ g₂ : ℕ → ι} {m₁ m₂ : ℕ},
      IsExit ends s c' γ δ' T x₁ g₁ m₁ → IsExit ends s c' γ δ' T x₂ g₂ m₂ → x₁ 0 = x₂ 0 := by
    intro x₁ x₂ g₁ g₂ m₁ m₂ h₁ h₂
    rw [← hTT] at h₁ h₂
    exact exit_start_eq hc' hEUN hadm' ⟨z, hTT ▸ hzT, hzγ'⟩ h₁ h₂
  have hmeetE : ∃ l, l ≤ ME ∧ E l ∈ pathSet P MP := by
    by_contra hno
    push Not at hno
    have hE₁ : IsExit ends s c' γ δ' T E Eg ME :=
      ⟨hE.one_le, hpathc' hE.path hno, hE.start, hE.out,
        by
          have h := hE.last
          rcases h with h | h
          · exact Or.inl (((hvert _ (hno ME le_rfl)).misses_iff (mem_singleton_self _) _).mp h)
          · exact Or.inr (((hvert _ (hno ME le_rfl)).misses_iff (mem_singleton_self _) _).mp h)⟩
    exact hxy (hEU' hE₁ hE')
  obtain ⟨l₁, hl₁, hl₁P⟩ := hmeetE
  obtain ⟨m₁, hm₁, hm₁eq⟩ := mem_pathSet.mp hl₁P
  have hyT : E' 0 ∈ T := hE'.start
  have hJ1 := hE'.path.joins 1 le_rfl hE'.one_le
  simp only [Nat.sub_self] at hJ1
  have hi₀ : Eg' 1 ∈ s := hE'.path.mem 1 le_rfl hE'.one_le
  have hcol' : c' (Eg' 1) = δ' := hE'.first_colour hcl' ⟨z, hzT, hzγ'⟩
  have hcol : c (Eg' 1) = δ' := by
    rw [hedge _ hi₀ (by
      rcases hJ1 with ⟨-, e2⟩ | ⟨e1, -⟩
      · exact Or.inr (e2 ▸ hTP _ hyT)
      · exact Or.inl (e1 ▸ hTP _ hyT))]
    exact hcol'
  have hb : IsBoundary ends T (Eg' 1) := by
    have h1 := hE'.out 1 le_rfl hE'.one_le
    unfold IsBoundary
    rcases hJ1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · right; rw [e1, e2]; exact ⟨h1, hyT⟩
    · left; rw [e1, e2]; exact ⟨hyT, h1⟩
  have hγX : ∀ i ∈ s, IsBoundary ends T i → c i ≠ γ := fun i hi hbi h =>
    hcl i hi hbi z hzT (h ▸ hzγ)
  obtain ⟨D, Dg, MD, hD, hMD, hD0, hDg1, hret | hex⟩ :=
    exit_or_return hc hloop hγδ hγX hyT hi₀ hb hJ1.incident_right hcol
  swap
  · exact absurd (hD0.symm.trans (exit_start_eq hc hEUN hadm ⟨z, hzT, hzγ⟩ hex hE)) (Ne.symm hxy)
  obtain ⟨hDMT, hDint⟩ := hret
  have hunch : (∀ l, 1 ≤ l → l ≤ MD → c (Dg l) = c' (Dg l)) → False := by
    intro hall
    have hDc' := hD.of_eq hall
    have hag := hDc'.agree_of_first hc' hE'.path hD0 (fun _ _ => hDg1)
    rcases Nat.lt_or_ge ME' MD with hlt | hle
    · have := (hag ME' hlt.le le_rfl).1
      exact hDc'.not_missAB hc' hE'.one_le (by omega) (this ▸ hE'.last)
    · have := (hag MD le_rfl hle).1
      exact hE'.out MD hMD hle (this ▸ hDMT)
  have hmeetD : ∃ l, l ≤ MD ∧ D l ∈ pathSet P MP := by
    by_contra hno
    push Not at hno
    exact hunch fun l h1 h2 => hedge _ (hD.mem l h1 h2) (by
      rcases hD.joins l h1 h2 with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact Or.inl (e1 ▸ hno l h2)
      · exact Or.inl (e1 ▸ hno (l - 1) (by omega)))
  obtain ⟨l₂, ⟨hl₂, hl₂P⟩, hl₂min⟩ : ∃ l, (l ≤ MD ∧ D l ∈ pathSet P MP) ∧
      ∀ l' < l, ¬ (l' ≤ MD ∧ D l' ∈ pathSet P MP) :=
    ⟨Nat.find hmeetD, Nat.find_spec hmeetD, fun l' h => Nat.find_min hmeetD h⟩
  obtain ⟨m₂, hm₂, hm₂eq⟩ := mem_pathSet.mp hl₂P
  have hl₂M : l₂ < MD := by
    rcases Nat.lt_or_ge l₂ MD with h | h
    · exact h
    · obtain rfl : l₂ = MD := by omega
      exact absurd hl₂P (hTP _ hDMT)
  exact ⟨⟨l₁, m₁, hl₁, hm₁, hm₁eq.symm⟩,
    ⟨D, Dg, l₂, m₂, hD.mono hl₂M.le, hD0, fun l h1 h2 => hDint l (by omega) (by omega), hm₂,
      hm₂eq.symm⟩⟩
theorem chain_through (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {a b : Fin k} (hab : a ≠ b) {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c a b x g m) (hm1 : 1 ≤ m) (hend : MissAB ends s c a b (x m))
    (h0 : ¬ MissAB ends s c a b (x 0)) :
    ∃ (X : ℕ → V) (G : ℕ → ι) (MX : ℕ), IsChainPath ends s c a b X G MX ∧ m < MX ∧
      (∀ l ≤ m, X l = x (m - l)) ∧ MissAB ends s c a b (X 0) ∧ MissAB ends s c a b (X MX) := by
  have hR := hP.reverse
  have hi₀ : g m ∈ s := hP.mem m hm1 le_rfl
  have hJ := hP.joins m hm1 le_rfl
  obtain ⟨X, G, MX, hMX1, hX, hX0, hG1, hmax⟩ :=
    exists_maxChainPath_from (c := c) (α := a) (β := b) hloop hi₀ hJ.incident_left
      (hP.col m hm1 le_rfl)
  have hRm0 : (fun n => x (m - n)) 0 = x m := by simp
  have hag := hX.agree_of_first hc hR (by rw [hX0]; simp) (fun _ _ => by rw [hG1]; simp)
  have hXend : MissAB ends s c a b (X MX) := by
    apply hX.end_missAB_of hc hloop hab hMX1 _ hmax
    intro i hi hcolI hJi hne
    rw [hX0] at hJi
    rcases hend with h | h
    · have hcg : c (G 1) = b := by
        rw [hG1]
        rcases hP.col m hm1 le_rfl with h' | h'
        · exact absurd h' (h _ hi₀ hJ.incident_left)
        · exact h'
      rcases hcolI with h' | h'
      · exact h _ hi hJi.incident_left h'
      · exact hne (h'.trans hcg.symm)
    · have hcg : c (G 1) = a := by
        rw [hG1]
        rcases hP.col m hm1 le_rfl with h' | h'
        · exact h'
        · exact absurd h' (h _ hi₀ hJ.incident_left)
      rcases hcolI with h' | h'
      · exact hne (h'.trans hcg.symm)
      · exact h _ hi hJi.incident_left h'
  have hlen : m < MX := by
    rcases Nat.lt_or_ge m MX with h | h
    · exact h
    · exfalso
      have hXm : X MX = x (m - MX) := (hag MX le_rfl h).1
      rcases Nat.eq_or_lt_of_le h with heq | hlt
      · subst heq
        rw [Nat.sub_self] at hXm
        exact h0 (hXm ▸ hXend)
      · exact hP.not_missAB hc (l := m - MX) (by omega) (by omega) (hXm ▸ hXend)
  refine ⟨X, G, MX, hX, hlen, fun l hl => (hag l (by omega) hl).1, hX0 ▸ hend, hXend⟩
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
set_option maxHeartbeats 8000000 in
theorem claim7_subB [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hEUall : ∀ i ≤ n, ExitUniq ends s e k i)
    (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ n)
    {z₀ : V} (hz₀ : z₀ ∈ stage ends s c e α₀ δ n) (hz₀α : Misses ends s c z₀ α₀)
    (hαδ : α₀ ≠ δ n) {Lm : Finset V} (helL : Elementary ends s c Lm)
    (hT₀L : stage ends s c e α₀ δ n ⊆ Lm)
    (hnoδT : ∀ x ∈ stage ends s c e α₀ δ n, ¬ Misses ends s c x (δ n)) {α : Fin k}
    (hα₀α : α₀ ≠ α) {x₃ : ℕ → V} {g₃ : ℕ → ι} {m₃ : ℕ}
    (hE₃ : IsExit ends s c α (δ n) Lm x₃ g₃ m₃) (hx₃0T : x₃ 0 ∉ stage ends s c e α₀ δ n)
    {γ' : Fin k} (hγ'e : Misses ends s c (ends e).1 γ') (hγ'α₀ : γ' ≠ α₀)
    {γ : Fin k} (hγ : Misses ends s c (x₃ 0) γ)
    (hclα : ∀ g ∈ s, IsBoundary ends Lm g → c g ≠ α)
    (hclγ : ∀ g ∈ s, IsBoundary ends Lm g → c g ≠ γ)
    (hclγ' : ∀ g ∈ s, IsBoundary ends Lm g → c g ≠ γ')
    {X : ℕ → V} {G : ℕ → ι} {MX : ℕ}
    (hX : IsChainPath ends s (kempeSwap ends c α γ' {u | u ∉ Lm}) γ' (δ n) X G MX)
    (hmX : m₃ < MX) (hXx : ∀ l ≤ m₃, X l = x₃ (m₃ - l))
    (hXM : MissAB ends s (kempeSwap ends c α γ' {u | u ∉ Lm}) γ' (δ n) (X MX))
    (hXout : ∀ l ≤ MX, X l ∉ stage ends s c e α₀ δ n)
    {E : ℕ → V} {Eg : ℕ → ι} {ME : ℕ}
    (hE : IsExit ends s (kempeSwap ends c α γ {u | u ∉ Lm}) α₀ (δ n) (stage ends s c e α₀ δ n)
      E Eg ME)
    {y : ℕ → V} {h : ℕ → ι} {M' : ℕ}
    (hY : IsExit ends s (kempeSwap ends (kempeSwap ends c α γ {u | u ∉ Lm}) γ (δ n)
      (pathSet x₃ m₃)) α₀ (δ n) (stage ends s c e α₀ δ n) y h M')
    (hv : E 0 ≠ y 0) {j₁ r₁ : ℕ} (hj₁ : j₁ ≤ n)
    (hr₁ : y 0 ∈ layer ends s c (Wset ends s c e α₀ δ j₁) r₁)
    (hmin₁j : 1 ≤ j₁ → y 0 ∉ stage ends s c e α₀ δ (j₁ - 1))
    (hmin₁r : ∀ r' < r₁, y 0 ∉ layer ends s c (Wset ends s c e α₀ δ j₁) r')
    (hB : E 0 ∈ layer ends s c (Wset ends s c e α₀ δ j₁) r₁) : False := by
  set T₀ := stage ends s c e α₀ δ n with hT₀def
  have hEU : ∀ i < n, ExitUniq ends s e k i := fun i hi => hEUall i hi.le
  have hx₃0L : x₃ 0 ∈ Lm := hE₃.start
  have hxeT : (ends e).1 ∈ T₀ := endsSet_subset_stage n (by simp [endsSet])
  have hxeL : (ends e).1 ∈ Lm := hT₀L hxeT
  have hx₃e : x₃ 0 ≠ (ends e).1 := fun h' => hx₃0T (h' ▸ hxeT)
  have hv1T : y 0 ∈ T₀ := hY.start
  have hv2T : E 0 ∈ T₀ := hE.start
  have hfirst₃ : c (g₃ 1) = δ n := hE₃.first_colour_of hclα
  have hfjJ := hE₃.path.joins 1 le_rfl hE₃.one_le
  simp only [Nat.sub_self] at hfjJ
  have hx₃1L : x₃ 1 ∉ Lm := hE₃.out 1 le_rfl hE₃.one_le
  have hb₃ : IsBoundary ends Lm (g₃ 1) := by
    unfold IsBoundary
    rcases hfjJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · right; rw [e1, e2]; exact ⟨hx₃1L, hx₃0L⟩
    · left; rw [e1, e2]; exact ⟨hx₃0L, hx₃1L⟩
  have hg₃1 : g₃ 1 ∈ s := hE₃.path.mem 1 le_rfl hE₃.one_le
  have hnoδx : ¬ Misses ends s c (x₃ 0) (δ n) := fun hm' =>
    hm' _ hg₃1 hfjJ.incident_right hfirst₃
  have hαδn : α ≠ δ n := fun h' => hclα _ hg₃1 hb₃ (hfirst₃.trans h'.symm)
  have hγδn : γ ≠ δ n := fun h' => hnoδx (h' ▸ hγ)
  have hγ'δn : γ' ≠ δ n := fun h' => hnoδT _ hxeT (h' ▸ hγ'e)
  have hγα₀ : γ ≠ α₀ := fun h' =>
    helL _ hx₃0L z₀ (hT₀L hz₀) (fun h'' => hx₃0T (h'' ▸ hz₀)) γ hγ (h' ▸ hz₀α)
  have hγ'γ : γ' ≠ γ := fun h' => helL _ hxeL _ hx₃0L hx₃e.symm γ' hγ'e (h' ▸ hγ)
  have hK₁ : KempeClosed ends s c α γ {u | u ∉ Lm} := kempeClosed_compl_of_colClosed hclα hclγ
  set c₁ := kempeSwap ends c α γ {u | u ∉ Lm} with hc₁def
  have hc₁ : ProperOn ends s c₁ := hc.kempeSwap hK₁
  have hA₁ : AgreeAt ends s c c₁ Lm := agreeAt_kempeSwap_of_disjoint hK₁ (fun v hv h => h hv)
  have hE₃' : IsExit ends s c₁ γ (δ n) Lm x₃ g₃ m₃ :=
    hE₃.swap_compl hK₁ hclα hαδn hγδn
  have hγ₁ : Misses ends s c₁ (x₃ 0) γ := (hA₁.misses_iff hx₃0L γ).mp hγ
  have hK : KempeClosed ends s c₁ γ (δ n) (pathSet x₃ m₃) :=
    hE₃'.path.kempeClosed hc₁ hE₃'.one_le (Or.inl hγ₁) hE₃'.last
  set σ := kempeSwap ends c₁ γ (δ n) (pathSet x₃ m₃) with hσdef
  have hσ : ProperOn ends s σ := hc₁.kempeSwap hK
  have hx₃T : ∀ v ∈ T₀, v ∉ pathSet x₃ m₃ := by
    rintro v hv ⟨l, hl, rfl⟩
    rcases Nat.eq_zero_or_pos l with rfl | hpos
    · exact hx₃0T hv
    · exact hE₃.out l hpos hl (hT₀L hv)
  have hAσ : AgreeAt ends s c₁ σ T₀ := agreeAt_kempeSwap_of_disjoint hK hx₃T
  have hA₁T : AgreeAt ends s c c₁ T₀ := hA₁.mono hT₀L
  have hAcσ : AgreeAt ends s c σ T₀ := hA₁T.trans hAσ T₀ Subset.rfl Subset.rfl
  have hdiff : ∀ i ∈ s, σ i ≠ c₁ i →
      (ends i).1 ∈ pathSet x₃ m₃ ∧ (ends i).2 ∈ pathSet x₃ m₃ := by
    intro i hi hne
    obtain ⟨hcol, -, h1⟩ := kempeSwap_ne_cases hne
    exact ⟨h1, (hK i hi hcol).mp h1⟩
  obtain ⟨α', hα', hα'γ'⟩ : ∃ α', Misses ends s c (y 0) α' ∧ α' ≠ γ' := by
    by_cases hye : y 0 = (ends e).1
    · rw [hye]; exact exists_misses_ne hdeg he c (Or.inl rfl) γ'
    · obtain ⟨a, ha⟩ := exists_misses hdeg s c (y 0)
      exact ⟨a, ha, fun h' => helL _ (hT₀L hv1T) _ hxeL hye a ha (h' ▸ hγ'e)⟩
  have hα'γ : α' ≠ γ := fun h' =>
    helL _ (hT₀L hv1T) _ hx₃0L (fun h'' => hx₃0T (h'' ▸ hv1T)) α' hα' (h' ▸ hγ)
  have hα'δn : α' ≠ δ n := fun h' => hnoδT _ hv1T (h' ▸ hα')
  have hclσ : Closed ends s σ T₀ := hAcσ.closed_iff.mp (stage_closed n)
  have hz₀σ : Misses ends s σ z₀ α₀ := (hAcσ.misses_iff hz₀ α₀).mp hz₀α
  have hα'σ : Misses ends s σ (y 0) α' := (hAcσ.misses_iff hv1T α').mp hα'
  have hKν : KempeClosed ends s σ α₀ α' {u | u ∉ T₀} :=
    hclσ.kempeClosed_compl hz₀ hv1T hz₀σ hα'σ
  set ν := kempeSwap ends σ α₀ α' {u | u ∉ T₀} with hνdef
  have hν : ProperOn ends s ν := hσ.kempeSwap hKν
  have hAν : AgreeAt ends s σ ν T₀ := agreeAt_kempeSwap_of_disjoint hKν (fun v hv h => h hv)
  have hνσ : ∀ i, ∀ d, d ≠ α₀ → d ≠ α' → (ν i = d ↔ σ i = d) := by
    intro i d h1 h2
    constructor
    · intro hi
      by_contra hne
      have hne' : ν i ≠ σ i := fun h' => hne (h' ▸ hi)
      obtain ⟨-, hc2, -⟩ := kempeSwap_ne_cases hne'
      rcases hc2 with h' | h'
      · exact h1 (hi.symm.trans h')
      · exact h2 (hi.symm.trans h')
    · intro hi
      have : ν i = σ i :=
        kempeSwap_eq_of_ne (fun h' => h1 (hi.symm.trans h')) (fun h' => h2 (hi.symm.trans h'))
      exact this.trans hi
  have hmν : ∀ v d, d ≠ α₀ → d ≠ α' → (Misses ends s ν v d ↔ Misses ends s σ v d) :=
    fun v d h1 h2 => misses_kempeSwap_of_ne_iff hKν v h1 h2
  have hmσoff : ∀ v, v ∉ pathSet x₃ m₃ → ∀ d, (Misses ends s σ v d ↔ Misses ends s c₁ v d) := by
    intro v hv d
    rw [misses_kempeSwap_iff hK, if_neg hv]
  have hmσbj : ∀ d, (Misses ends s σ (x₃ 0) d ↔
      Misses ends s c₁ (x₃ 0) (Equiv.swap γ (δ n) d)) := by
    intro d
    rw [misses_kempeSwap_iff hK, if_pos (show x₃ 0 ∈ pathSet x₃ m₃ from ⟨0, Nat.zero_le _, rfl⟩)]
  have hLoff : ∀ v ∈ Lm, v ≠ x₃ 0 → v ∉ pathSet x₃ m₃ := by
    rintro v hv hne ⟨l, hl, rfl⟩
    rcases Nat.eq_zero_or_pos l with rfl | hpos
    · exact hne rfl
    · exact hE₃.out l hpos hl hv
  have hγ'ν : ∀ v ∈ Lm, Misses ends s ν v γ' → v = (ends e).1 := by
    intro v hv hm
    rw [hmν v γ' hγ'α₀ hα'γ'.symm] at hm
    by_cases hvb : v = x₃ 0
    · subst hvb
      rw [hmσbj, Equiv.swap_apply_of_ne_of_ne hγ'γ hγ'δn] at hm
      exact (helL _ hx₃0L _ hxeL hx₃e γ' ((hA₁.misses_iff hx₃0L γ').mpr hm) hγ'e).elim
    · rw [hmσoff v (hLoff v hv hvb)] at hm
      by_contra hne
      exact helL _ hv _ hxeL hne γ' ((hA₁.misses_iff hv γ').mpr hm) hγ'e
  have hγν : ∀ v ∈ Lm, ¬ Misses ends s ν v γ := by
    intro v hv hm
    rw [hmν v γ hγα₀ hα'γ.symm] at hm
    by_cases hvb : v = x₃ 0
    · subst hvb
      rw [hmσbj, Equiv.swap_apply_left] at hm
      exact hnoδx ((hA₁.misses_iff hx₃0L _).mpr hm)
    · rw [hmσoff v (hLoff v hv hvb)] at hm
      exact helL _ hv _ hx₃0L hvb γ ((hA₁.misses_iff hv γ).mpr hm) hγ
  have hfj : ∀ i ∈ s, IsBoundary ends Lm i → (ν i = γ' ∨ ν i = γ) → i = g₃ 1 := by
    intro i hi hb hcol
    have hσcol : σ i = γ' ∨ σ i = γ := by
      rcases hcol with h' | h'
      · exact Or.inl ((hνσ i γ' hγ'α₀ hα'γ'.symm).mp h')
      · exact Or.inr ((hνσ i γ hγα₀ hα'γ.symm).mp h')
    by_cases hch : σ i = c₁ i
    · rw [hch] at hσcol
      have hcc : c₁ i = c i := by
        by_contra hne
        obtain ⟨hc1, -, -⟩ := kempeSwap_ne_cases hne
        rcases hc1 with h' | h'
        · exact hclα i hi hb h'
        · exact hclγ i hi hb h'
      rw [hcc] at hσcol
      rcases hσcol with h' | h'
      · exact (hclγ' i hi hb h').elim
      · exact (hclγ i hi hb h').elim
    · obtain ⟨h1, h2⟩ := hdiff i hi hch
      obtain ⟨hcol₁, -, -⟩ := kempeSwap_ne_cases hch
      have hinc : Incident ends i (x₃ 0) := by
        unfold IsBoundary at hb
        rcases hb with ⟨hin, -⟩ | ⟨-, hin⟩
        · obtain ⟨l, hl, hl'⟩ := h1
          have hl0 : l = 0 := by
            by_contra hl0
            exact hE₃.out l (by omega) hl (hl' ▸ hin)
          subst hl0
          exact Or.inl hl'.symm
        · obtain ⟨l, hl, hl'⟩ := h2
          have hl0 : l = 0 := by
            by_contra hl0
            exact hE₃.out l (by omega) hl (hl' ▸ hin)
          subst hl0
          exact Or.inr hl'.symm
      rcases hE₃'.path.eq_of_incident hc₁ hE₃'.one_le (Or.inl hγ₁) hE₃'.last hi hcol₁
        (Nat.zero_le _) hinc with ⟨h0, -⟩ | ⟨-, h'⟩
      · omega
      · exact h'
  have hfjν : ν (g₃ 1) = γ := by
    have h1 : c₁ (g₃ 1) = δ n := by
      have : c₁ (g₃ 1) = c (g₃ 1) :=
        kempeSwap_eq_of_ne (by rw [hfirst₃]; exact hαδn.symm) (by rw [hfirst₃]; exact hγδn.symm)
      exact this.trans hfirst₃
    have h2 : σ (g₃ 1) = γ := by
      show kempeSwap ends c₁ γ (δ n) (pathSet x₃ m₃) (g₃ 1) = γ
      rw [kempeSwap_mem_or (Or.inr h1), if_pos (hE₃.path.ends_mem le_rfl hE₃.one_le).1, h1,
        Equiv.swap_apply_right]
    exact (hνσ _ γ hγα₀ hα'γ.symm).mpr h2
  have hxeν : Misses ends s ν (ends e).1 γ' :=
    (hmν _ γ' hγ'α₀ hα'γ'.symm).mpr ((hAcσ.misses_iff hxeT γ').mp hγ'e)
  have hxnb := hγν _ hxeL
  unfold Misses at hxnb
  push Not at hxnb
  obtain ⟨i₀, hi₀, hinc₀, hcol₀⟩ := hxnb
  obtain ⟨p₁, q₁, M₁, hM₁, hP₁, hp₁0, hq₁1, hmax⟩ :=
    exists_maxChainPath_from (c := ν) (α := γ') (β := γ) hloop hi₀ hinc₀ (Or.inr hcol₀)
  have hend₁ : MissAB ends s ν γ' γ (p₁ M₁) := by
    apply hP₁.end_missAB_of hν hloop hγ'γ hM₁ _ hmax
    intro i hi hcolI hJi hne
    rw [hp₁0] at hJi
    rw [hq₁1, hcol₀] at hne
    rcases hcolI with h' | h'
    · exact hxeν _ hi hJi.incident_left h'
    · exact hne h'
  have hendL : p₁ M₁ ∉ Lm := by
    intro hin
    rcases hend₁ with h' | h'
    · have h1 := hγ'ν _ hin h'
      have := hP₁.inj M₁ le_rfl 0 (Nat.zero_le _) (h1.trans hp₁0.symm)
      omega
    · exact hγν _ hin h'
  set lw := Nat.findGreatest (fun l => p₁ l ∈ Lm) M₁ with hlwdef
  have hlwL : p₁ lw ∈ Lm :=
    Nat.findGreatest_spec (P := fun l => p₁ l ∈ Lm) (Nat.zero_le _) (hp₁0 ▸ hxeL)
  have hlwM : lw ≤ M₁ := Nat.findGreatest_le M₁
  have hafter : ∀ l, lw < l → l ≤ M₁ → p₁ l ∉ Lm := fun l h1 h2 =>
    Nat.findGreatest_is_greatest h1 h2
  have hlwlt : lw < M₁ := by
    rcases Nat.lt_or_ge lw M₁ with h' | h'
    · exact h'
    · exact absurd (show lw = M₁ by omega ▸ hlwL) hendL
  have hJw := hP₁.joins (lw + 1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at hJw
  have hbw : IsBoundary ends Lm (q₁ (lw + 1)) := by
    have h1 := hafter (lw + 1) (by omega) (by omega)
    unfold IsBoundary
    rcases hJw with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · right; rw [e1, e2]; exact ⟨h1, hlwL⟩
    · left; rw [e1, e2]; exact ⟨hlwL, h1⟩
  have hqw : q₁ (lw + 1) = g₃ 1 :=
    hfj _ (hP₁.mem _ (by omega) (by omega)) hbw (hP₁.col _ (by omega) (by omega))
  have hpw : p₁ lw = x₃ 0 ∧ p₁ (lw + 1) = x₃ 1 := by
    rw [hqw] at hJw
    rcases hJw with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hfjJ with ⟨f1, f2⟩ | ⟨f1, f2⟩
    · exact ⟨e2.symm.trans f2, e1.symm.trans f1⟩
    · exact absurd hlwL (by rw [e2.symm.trans f2]; exact hx₃1L)
    · exact absurd hlwL (by rw [e1.symm.trans f1]; exact hx₃1L)
    · exact ⟨e1.symm.trans f1, e2.symm.trans f2⟩
  have hbefore : ∀ l ≤ lw, p₁ l ∈ Lm := by
    by_contra hno
    push Not at hno
    have hex : ∃ l, l ≤ lw ∧ p₁ l ∉ Lm := hno
    obtain ⟨hl'1, hl'2⟩ := Nat.find_spec hex
    have hl'0 : Nat.find hex ≠ 0 := by
      intro h0
      rw [h0, hp₁0] at hl'2
      exact hl'2 hxeL
    have hprev : p₁ (Nat.find hex - 1) ∈ Lm := by
      by_contra h'
      exact Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega) ⟨by omega, h'⟩
    have hJ' := hP₁.joins (Nat.find hex) (by omega) (by omega)
    have hb' : IsBoundary ends Lm (q₁ (Nat.find hex)) := by
      unfold IsBoundary
      rcases hJ' with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · right; rw [e1, e2]; exact ⟨hl'2, hprev⟩
      · left; rw [e1, e2]; exact ⟨hprev, hl'2⟩
    have h1 := hfj _ (hP₁.mem _ (by omega) (by omega)) hb' (hP₁.col _ (by omega) (by omega))
    have := hP₁.edge_inj (by omega : 1 ≤ Nat.find hex) (by omega) (by omega : 1 ≤ lw + 1)
      (by omega) (h1.trans hqw.symm)
    omega
  set C : Set V := {v | v ∉ Lm ∧ v ∉ chain ends s ν γ' γ (x₃ 1)} with hCdef
  have hKC : KempeClosed ends s ν γ' γ C := by
    intro i hi hcol
    have hch := chain_closed hloop s ν γ' γ (x₃ 1) i hi hcol
    have key : ∀ a b : V, ((ends i).1 = a ∧ (ends i).2 = b ∨ (ends i).1 = b ∧ (ends i).2 = a) →
        (a ∈ chain ends s ν γ' γ (x₃ 1) ↔ b ∈ chain ends s ν γ' γ (x₃ 1)) → a ∈ C → b ∈ C := by
      rintro a b hab hiff ⟨haL, hach⟩
      refine ⟨fun hbL => ?_, fun hb => hach (hiff.mpr hb)⟩
      have hbd : IsBoundary ends Lm i := by
        unfold IsBoundary
        rcases hab with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · right; rw [e1, e2]; exact ⟨haL, hbL⟩
        · left; rw [e1, e2]; exact ⟨hbL, haL⟩
      have hig := hfj i hi hbd hcol
      have ha : a = x₃ 1 := by
        rw [hig] at hab
        rcases hab with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hfjJ with ⟨f1, f2⟩ | ⟨f1, f2⟩
        · exact e1.symm.trans f1
        · exact absurd hbL (by rw [e2.symm.trans f2]; exact hx₃1L)
        · exact absurd hbL (by rw [e1.symm.trans f1]; exact hx₃1L)
        · exact e2.symm.trans f2
      exact hach (by rw [ha]; exact mem_chain_self s ν γ' γ (x₃ 1))
    exact ⟨key _ _ (Or.inl ⟨rfl, rfl⟩) hch, key _ _ (Or.inr ⟨rfl, rfl⟩) hch.symm⟩
  set μ₂ := kempeSwap ends ν γ' γ C with hμ₂def
  have hμ₂ : ProperOn ends s μ₂ := hν.kempeSwap hKC
  have hAμ₂ : AgreeAt ends s ν μ₂ Lm := agreeAt_kempeSwap_of_disjoint hKC (fun v hv h => h.1 hv)
  have hmμ₂ := fun (v : V) (d : Fin k) => misses_kempeSwap_iff hKC v d
  have hmμ₂δ : ∀ v, (Misses ends s μ₂ v (δ n) ↔ Misses ends s ν v (δ n)) :=
    fun v => misses_kempeSwap_of_ne_iff hKC v hγ'δn.symm hγδn.symm
  have hLC : ∀ v ∈ Lm, v ∉ C := fun v hv h => h.1 hv
  have hp₁C : ∀ l ≤ M₁, p₁ l ∉ C := by
    rintro l hl ⟨hL, hch⟩
    rcases Nat.lt_or_ge lw l with h' | h'
    · apply hch
      have r1 := hP₁.reachable (lw + 1) (by omega)
      have r2 := hP₁.reachable l hl
      rw [hpw.2] at r1
      exact r1.symm.trans r2
    · exact hL (hbefore l h')
  have hP₁μ : IsChainPath ends s μ₂ γ' γ p₁ q₁ M₁ := hP₁.of_eq fun l h1 h2 => by
    symm
    apply kempeSwap_of_first_notMem
    rcases hP₁.joins l h1 h2 with ⟨e1, -⟩ | ⟨e1, -⟩
    · rw [e1]; exact hp₁C l h2
    · rw [e1]; exact hp₁C (l - 1) (by omega)
  have hend₁μ : MissAB ends s μ₂ γ' γ (p₁ M₁) := by
    rcases hend₁ with h' | h'
    · exact Or.inl (by rw [hmμ₂, if_neg (hp₁C M₁ le_rfl)]; exact h')
    · exact Or.inr (by rw [hmμ₂, if_neg (hp₁C M₁ le_rfl)]; exact h')
  have hAcμ : AgreeAt ends s c μ₂ T₀ :=
    (hAcσ.trans hAν T₀ Subset.rfl Subset.rfl).trans hAμ₂ T₀ Subset.rfl hT₀L
  have hstμ : ∀ i ≤ n, stage ends s μ₂ e α₀ δ i = stage ends s c e α₀ δ i :=
    stage_eq_of_agree_adm hc hloop hadm hEU hAcμ
  have hLμ : ∀ j ≤ n, ∀ r, layer ends s μ₂ (Wset ends s μ₂ e α₀ δ j) r =
      layer ends s c (Wset ends s c e α₀ δ j) r :=
    fun j hj r => layer_eq_of_agreeT hc hloop hμ₂ hadm hEU hAcμ hj r
  have hadmμ : Adm ends s e μ₂ α₀ j₁ := by
    rcases hadm.of_agreeAt hAcμ with h0 | h'
    · exact Or.inl (by omega)
    · exact Or.inr h'
  have hsub : stage ends s c e α₀ δ j₁ ⊆ T₀ := stage_mono hj₁
  have hS₁T : layer ends s c (Wset ends s c e α₀ δ j₁) r₁ ⊆ T₀ :=
    (layer_Wset_subset_stage j₁ r₁).trans hsub
  have hmT : ∀ v ∈ T₀, ∀ d, (Misses ends s c v d ↔ Misses ends s μ₂ v d) :=
    fun v hv d => hAcμ.misses_iff hv d
  have hKγ' : KempeClosed ends s c α γ' {u | u ∉ Lm} := kempeClosed_compl_of_colClosed hclα hclγ'
  have hσν : ∀ i d, d ≠ α₀ → d ≠ α' → σ i = d → ν i = d := fun i d a b hh =>
    (hνσ i d a b).mpr hh
  have hσc : ∀ i d, c₁ i = d → (d = γ ∨ d = δ n) → (σ i = γ ∨ σ i = δ n) := by
    intro i d hd hdd
    have hcases : σ i = c₁ i ∨ σ i = γ ∨ σ i = δ n := kempeSwap_col_cases i
    rcases hcases with h' | h' | h'
    · rw [h', hd]; exact hdd
    · exact Or.inl h'
    · exact Or.inr h'
  have hedge : ∀ i ∈ s, (kempeSwap ends c α γ' {u | u ∉ Lm} i = γ' ∨
      kempeSwap ends c α γ' {u | u ∉ Lm} i = δ n) →
      (ν i = γ' ∧ (ends i).1 ∈ Lm ∧ (ends i).2 ∈ Lm) ∨
      (ν i = γ ∧ (((ends i).1 ∉ Lm ∧ (ends i).2 ∉ Lm) ∨ i = g₃ 1)) ∨ ν i = δ n := by
    intro i hi hκcol
    rcases hκcol with hκ | hκ
    · by_cases hin : (ends i).1 ∈ Lm
      · have hci : c i = γ' := by
          have : kempeSwap ends c α γ' {u | u ∉ Lm} i = c i :=
            kempeSwap_of_first_notMem (fun h' => h' hin)
          exact this.symm.trans hκ
        have hin2 : (ends i).2 ∈ Lm := by
          by_contra hout
          exact hclγ' i hi (Or.inl ⟨hin, hout⟩) hci
        have hc₁i : c₁ i = γ' := by
          have : c₁ i = c i := kempeSwap_of_first_notMem (fun h' => h' hin)
          exact this.trans hci
        have hσi : σ i = γ' := by
          have : σ i = c₁ i :=
            kempeSwap_eq_of_ne (by rw [hc₁i]; exact hγ'γ) (by rw [hc₁i]; exact hγ'δn)
          exact this.trans hc₁i
        exact Or.inl ⟨hσν i γ' hγ'α₀ hα'γ'.symm hσi, hin, hin2⟩
      · have hci : c i = α := by
          by_cases hcol : c i = α ∨ c i = γ'
          · have hk : kempeSwap ends c α γ' {u | u ∉ Lm} i = Equiv.swap α γ' (c i) := by
              rw [kempeSwap_mem_or hcol, if_pos (show (ends i).1 ∈ {u | u ∉ Lm} from hin)]
            rw [hk] at hκ
            have := congrArg (Equiv.swap α γ') hκ
            rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
          · have hk : kempeSwap ends c α γ' {u | u ∉ Lm} i = c i := kempeSwap_of_not hcol
            exact absurd (Or.inr (hk.symm.trans hκ)) hcol
        have hin2 : (ends i).2 ∉ Lm := by
          intro h2in
          exact hclα i hi (Or.inr ⟨hin, h2in⟩) hci
        have hc₁i : c₁ i = γ := by
          show kempeSwap ends c α γ {u | u ∉ Lm} i = γ
          rw [kempeSwap_mem_or (Or.inl hci), if_pos (show (ends i).1 ∈ {u | u ∉ Lm} from hin),
            hci, Equiv.swap_apply_left]
        rcases hσc i γ hc₁i (Or.inl rfl) with h' | h'
        · exact Or.inr (Or.inl ⟨hσν i γ hγα₀ hα'γ.symm h', Or.inl ⟨hin, hin2⟩⟩)
        · exact Or.inr (Or.inr (hσν i (δ n) hαδ.symm hα'δn.symm h'))
    · have hci : c i = δ n := by
        by_contra hne
        have hne' : kempeSwap ends c α γ' {u | u ∉ Lm} i ≠ c i := fun h' =>
          hne (h'.symm.trans hκ)
        obtain ⟨-, hc2, -⟩ := kempeSwap_ne_cases hne'
        rcases hc2 with h' | h'
        · exact hαδn (h'.symm.trans hκ)
        · exact hγ'δn (h'.symm.trans hκ)
      have hc₁i : c₁ i = δ n := by
        have : c₁ i = c i :=
          kempeSwap_eq_of_ne (by rw [hci]; exact hαδn.symm) (by rw [hci]; exact hγδn.symm)
        exact this.trans hci
      by_cases hch : σ i = c₁ i
      · exact Or.inr (Or.inr (hσν i (δ n) hαδ.symm hα'δn.symm (hch.trans hc₁i)))
      · obtain ⟨hp1, hp2⟩ := hdiff i hi hch
        have hσi : σ i = γ := by
          rcases hσc i (δ n) hc₁i (Or.inr rfl) with h' | h'
          · exact h'
          · exact absurd (h'.trans hc₁i.symm) hch
        refine Or.inr (Or.inl ⟨hσν i γ hγα₀ hα'γ.symm hσi, ?_⟩)
        have hfromL : ∀ a : V, a ∈ pathSet x₃ m₃ → a ∈ Lm → Incident ends i a → i = g₃ 1 := by
          rintro a ⟨t, ht, ht'⟩ haL hinc
          have ht0 : t = 0 := by
            by_contra h0
            exact hE₃.out t (by omega) ht (ht' ▸ haL)
          subst ht0
          rw [← ht'] at hinc
          rcases hE₃'.path.eq_of_incident hc₁ hE₃'.one_le (Or.inl hγ₁) hE₃'.last hi
            (Or.inr hc₁i) (Nat.zero_le _) hinc with ⟨h0, -⟩ | ⟨-, h'⟩
          · omega
          · exact h'
        by_cases hin1 : (ends i).1 ∈ Lm
        · exact Or.inr (hfromL _ hp1 hin1 (Or.inl rfl))
        · by_cases hin2 : (ends i).2 ∈ Lm
          · exact Or.inr (hfromL _ hp2 hin2 (Or.inr rfl))
          · exact Or.inl ⟨hin1, hin2⟩
  have hXcol : ∀ l, 1 ≤ l → l ≤ MX →
      (ν (G l) = γ' ∧ (ends (G l)).1 ∈ Lm ∧ (ends (G l)).2 ∈ Lm) ∨
      (ν (G l) = γ ∧ (((ends (G l)).1 ∉ Lm ∧ (ends (G l)).2 ∉ Lm) ∨ G l = g₃ 1)) ∨
      ν (G l) = δ n := fun l h1 h2 => hedge _ (hX.mem l h1 h2) (hX.col l h1 h2)
  have hPcolμ : ∀ t, 1 ≤ t → t ≤ MX →
      μ₂ (G t) = γ' ∨ μ₂ (G t) = γ ∨ μ₂ (G t) = δ n := by
    intro t h1 h2
    have hcases : μ₂ (G t) = ν (G t) ∨ μ₂ (G t) = γ' ∨ μ₂ (G t) = γ := kempeSwap_col_cases (G t)
    rcases hcases with h' | h' | h'
    · rcases hXcol t h1 h2 with ⟨hh, -⟩ | ⟨hh, -⟩ | hh
      · exact Or.inl (h'.trans hh)
      · exact Or.inr (Or.inl (h'.trans hh))
      · exact Or.inr (Or.inr (h'.trans hh))
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
  have hp₁K : KempeClosed ends s ν γ' γ (pathSet p₁ M₁) :=
    hP₁.kempeClosed hν hM₁ (Or.inl (hp₁0 ▸ hxeν)) hend₁
  have hηP : ∀ t, 1 ≤ t → t ≤ MX → μ₂ (G t) = γ → ∃ l, lw < l ∧ l ≤ M₁ ∧ q₁ l = G t := by
    intro t h1 h2 hcol
    have hi := hX.mem t h1 h2
    by_cases hch : μ₂ (G t) = ν (G t)
    · rw [hch] at hcol
      have hnC : (ends (G t)).1 ∉ C := by
        intro hin
        have hsw : μ₂ (G t) = Equiv.swap γ' γ (ν (G t)) := by
          show kempeSwap ends ν γ' γ C (G t) = _
          rw [kempeSwap_mem_or (Or.inr hcol), if_pos hin]
        rw [hch, hcol, Equiv.swap_apply_right] at hsw
        exact hγ'γ hsw.symm
      rcases hXcol t h1 h2 with ⟨hh, -⟩ | ⟨-, hh⟩ | hh
      · exact absurd (hh.symm.trans hcol) hγ'γ
      · rcases hh with ⟨ho1, ho2⟩ | hg
        · have hch1 : (ends (G t)).1 ∈ chain ends s ν γ' γ (x₃ 1) := by
            by_contra h'
            exact hnC ⟨ho1, h'⟩
          have hx1P : x₃ 1 ∈ pathSet p₁ M₁ := ⟨lw + 1, by omega, hpw.2⟩
          obtain ⟨a, ha, ha'⟩ := chain_subset_of_kempeClosed hp₁K hx1P hch1
          have hinc : Incident ends (G t) (p₁ a) := Or.inl ha'.symm
          rcases hP₁.eq_of_incident hν hM₁ (Or.inl (hp₁0 ▸ hxeν)) hend₁ hi (Or.inr hcol) ha hinc
            with ⟨ha1, hq⟩ | ⟨ha1, hq⟩
          · refine ⟨a, ?_, ha, hq.symm⟩
            by_contra hle
            push Not at hle
            exact ho1 (by rw [← ha']; exact hbefore a hle)
          · refine ⟨a + 1, ?_, ha1, hq.symm⟩
            by_contra hle
            push Not at hle
            exact ho1 (by rw [← ha']; exact hbefore a (by omega))
        · exact ⟨lw + 1, by omega, by omega, hqw.trans hg.symm⟩
      · exact absurd (hh.symm.trans hcol) hγδn.symm
    · obtain ⟨hc1, -, hin⟩ := kempeSwap_ne_cases hch
      rcases hXcol t h1 h2 with ⟨hh, hL1, -⟩ | ⟨hh, -⟩ | hh
      · exact (hin.1 hL1).elim
      · have hsw : μ₂ (G t) = Equiv.swap γ' γ (ν (G t)) := by
          show kempeSwap ends ν γ' γ C (G t) = _
          rw [kempeSwap_mem_or (Or.inr hh), if_pos hin]
        rw [hh, Equiv.swap_apply_right] at hsw
        exact (hγ'γ (hsw.symm.trans hcol)).elim
      · rcases hc1 with h' | h'
        · exact (hγ'δn (h'.symm.trans hh)).elim
        · exact (hγδn (h'.symm.trans hh)).elim
  have hSν : SameOn ends s ν μ₂ α' (δ n) :=
    sameOn_kempeSwap _ hα'γ' hα'γ hγ'δn.symm hγδn.symm
  have hYν : IsExit ends s ν α' (δ n) T₀ y h M' :=
    hY.swap_out hclσ hz₀ hz₀σ hv1T hα'σ hαδ hα'δn
  have hYμ : IsExit ends s μ₂ α' (δ n) T₀ y h M' := hYν.of_sameOn hSν
  have hα'μ : Misses ends s μ₂ (y 0) α' := (hmT _ hv1T α').mp hα'
  have hstσc : stage ends s σ e α₀ δ n = T₀ :=
    stage_eq_of_agree_adm hc hloop hadm hEU hAcσ n le_rfl
  have hadmσ : Adm ends s e σ α₀ n := hadm.of_agreeAt hAcσ
  have hst₁ : stage ends s c₁ e α₀ δ n = T₀ :=
    stage_eq_of_agree_adm hc hloop hadm hEU hA₁T n le_rfl
  have hadm₁ : Adm ends s e c₁ α₀ n := hadm.of_agreeAt hA₁T
  have hnoδσ : ∀ w ∈ T₀, ¬ Misses ends s σ w (δ n) := fun w hw h' =>
    hnoδT w hw ((hAcσ.misses_iff hw _).mpr h')
  obtain ⟨⟨l₁, m₁', hl₁, hm₁', hyx₃⟩, ⟨D, Dg, l₂, m₂', hD, hD0, hDout, hm₂', hDx₃⟩⟩ :=
    a3_meets_core (c := σ) (c' := c₁) hσ hloop hc₁ (hEUall n le_rfl) hadmσ hadm₁
      (by rw [hstσc, hst₁]) (by rw [hstσc]; exact hAσ.symm) ⟨z₀, by rw [hstσc]; exact hz₀, hz₀σ⟩
      (by rw [hstσc]; exact hnoδσ) (P := x₃) (MP := m₃)
      (by rw [hstσc]; exact fun l hl h' => hx₃T _ h' ⟨l, hl, rfl⟩)
      (fun i hi hne => hdiff i hi (Ne.symm hne)) (by rw [hstσc]; exact hY)
      (by rw [hstσc]; exact hE) (Ne.symm hv)
  rw [hstσc] at hDout
  have hDν : IsChainPath ends s ν α' (δ n) D Dg l₂ := by
    have := hD.swap_out hclσ hz₀ hv1T hz₀σ hα'σ (hD.out_of_tail hDout)
    rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hαδ.symm hα'δn.symm] at this
  have hDμ : IsChainPath ends s μ₂ α' (δ n) D Dg l₂ := hDν.of_sameOn hSν
  have hx₃X : ∀ t ≤ m₃, x₃ t ∈ pathSet X MX := fun t ht =>
    ⟨m₃ - t, by omega, by rw [hXx (m₃ - t) (by omega)]; congr 1; omega⟩
  have hmeetY : ∃ l, l ≤ M' ∧ y l ∈ pathSet X MX := ⟨l₁, hl₁, hyx₃ ▸ hx₃X m₁' hm₁'⟩
  have hmeetD : ∃ l, l ≤ l₂ ∧ D l ∈ pathSet X MX := ⟨l₂, le_rfl, hDx₃ ▸ hx₃X m₂' hm₂'⟩
  obtain ⟨a₁, ⟨ha₁, ha₁P⟩, ha₁min⟩ : ∃ l, (l ≤ M' ∧ y l ∈ pathSet X MX) ∧
      ∀ l' < l, ¬ (l' ≤ M' ∧ y l' ∈ pathSet X MX) :=
    ⟨Nat.find hmeetY, Nat.find_spec hmeetY, fun l' h => Nat.find_min hmeetY h⟩
  obtain ⟨b₁, hb₁, hb₁eq⟩ := mem_pathSet.mp ha₁P
  obtain ⟨a₂, ⟨ha₂, ha₂P⟩, ha₂min⟩ : ∃ l, (l ≤ l₂ ∧ D l ∈ pathSet X MX) ∧
      ∀ l' < l, ¬ (l' ≤ l₂ ∧ D l' ∈ pathSet X MX) :=
    ⟨Nat.find hmeetD, Nat.find_spec hmeetD, fun l' h => Nat.find_min hmeetD h⟩
  obtain ⟨b₂, hb₂, hb₂eq⟩ := mem_pathSet.mp ha₂P
  have hb12 : b₁ ≠ b₂ := by
    intro hbb
    have hyD : y a₁ = D a₂ := hb₁eq.symm.trans (by rw [hbb]; exact hb₂eq)
    have hKy : KempeClosed ends s μ₂ α' (δ n) (pathSet y M') :=
      hYμ.path.kempeClosed hμ₂ hYμ.one_le (Or.inl hα'μ) hYμ.last
    have h0 := (hDμ.mono ha₂).mem_start_of_kempeClosed hKy a₂ le_rfl ⟨a₁, ha₁, hyD⟩
    rw [hD0] at h0
    obtain ⟨t, ht, ht'⟩ := mem_pathSet.mp h0
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · exact hv ht'.symm
    · exact hYμ.out t hpos ht (ht' ▸ hv2T)
  have helS : Elementary ends s c (layer ends s c (Wset ends s c e α₀ δ j₁) r₁) :=
    fun a ha b hb => helL a (hT₀L (hS₁T ha)) b (hT₀L (hS₁T hb))
  have hendsS : endsSet ends e ⊆ layer ends s c (Wset ends s c e α₀ δ j₁) r₁ :=
    (endsSet_subset_Wset j₁).trans (subset_layer _ r₁)
  obtain ⟨π, hπγ', hπα', z', hz'S, hz'π⟩ := exists_missing_avoid hloop hdeg he helS hendsS γ' α'
  have hπδ : π ≠ δ n := fun h' => hnoδT z' (hS₁T hz'S) (h' ▸ hz'π)
  have hπγ : π ≠ γ := fun h' =>
    helL _ (hT₀L (hS₁T hz'S)) _ hx₃0L (fun h'' => hx₃0T (h'' ▸ hS₁T hz'S)) π hz'π (h' ▸ hγ)
  have hendμ : ∀ v, (Misses ends s ν v γ ∨ Misses ends s ν v γ' ∨ Misses ends s ν v (δ n)) →
      (Misses ends s μ₂ v γ ∨ Misses ends s μ₂ v γ' ∨ Misses ends s μ₂ v (δ n)) := by
    rintro v (h' | h' | h')
    · by_cases hvC : v ∈ C
      · exact Or.inr (Or.inl (by rw [hmμ₂, if_pos hvC, Equiv.swap_apply_left]; exact h'))
      · exact Or.inl (by rw [hmμ₂, if_neg hvC]; exact h')
    · by_cases hvC : v ∈ C
      · exact Or.inl (by rw [hmμ₂, if_pos hvC, Equiv.swap_apply_right]; exact h')
      · exact Or.inr (Or.inl (by rw [hmμ₂, if_neg hvC]; exact h'))
    · exact Or.inr (Or.inr ((hmμ₂δ v).mpr h'))
  have hmνσ3 : ∀ v, (Misses ends s σ v γ ∨ Misses ends s σ v γ' ∨ Misses ends s σ v (δ n)) →
      (Misses ends s ν v γ ∨ Misses ends s ν v γ' ∨ Misses ends s ν v (δ n)) := by
    rintro v (h' | h' | h')
    · exact Or.inl ((hmν v γ hγα₀ hα'γ.symm).mpr h')
    · exact Or.inr (Or.inl ((hmν v γ' hγ'α₀ hα'γ'.symm).mpr h'))
    · exact Or.inr (Or.inr ((hmν v (δ n) hαδ.symm hα'δn.symm).mpr h'))
  have hX0 : X 0 = x₃ m₃ := by
    have := hXx 0 (Nat.zero_le _)
    simpa using this
  have hXm₃ : X m₃ = x₃ 0 := by
    have := hXx m₃ le_rfl
    simpa using this
  have hu : Misses ends s μ₂ (X 0) γ ∨ Misses ends s μ₂ (X 0) γ' ∨
      Misses ends s μ₂ (X 0) (δ n) := by
    apply hendμ
    apply hmνσ3
    rw [hX0]
    have hin : x₃ m₃ ∈ pathSet x₃ m₃ := ⟨m₃, le_rfl, rfl⟩
    rcases hE₃'.last with h' | h'
    · exact Or.inr (Or.inr (by
        show Misses ends s (kempeSwap ends c₁ γ (δ n) (pathSet x₃ m₃)) (x₃ m₃) (δ n)
        rw [misses_kempeSwap_iff hK, if_pos hin, Equiv.swap_apply_right]; exact h'))
    · exact Or.inl (by
        show Misses ends s (kempeSwap ends c₁ γ (δ n) (pathSet x₃ m₃)) (x₃ m₃) γ
        rw [misses_kempeSwap_iff hK, if_pos hin, Equiv.swap_apply_left]; exact h')
  have hXMoff : X MX ∉ pathSet x₃ m₃ := by
    rintro ⟨t, ht, ht'⟩
    have := hX.inj (m₃ - t) (by omega) MX le_rfl (by
      rw [hXx (m₃ - t) (by omega), show m₃ - (m₃ - t) = t by omega]; exact ht')
    omega
  have hvend : Misses ends s μ₂ (X MX) γ ∨ Misses ends s μ₂ (X MX) γ' ∨
      Misses ends s μ₂ (X MX) (δ n) := by
    apply hendμ
    apply hmνσ3
    rcases hXM with h' | h'
    · rw [misses_kempeSwap_iff hKγ'] at h'
      by_cases hvL : X MX ∈ Lm
      · rw [if_neg (fun hh : X MX ∈ {u | u ∉ Lm} => hh hvL)] at h'
        have hxe : X MX = (ends e).1 := by
          by_contra hne
          exact helL _ hvL _ hxeL hne γ' h' hγ'e
        exact (hXout MX le_rfl (hxe ▸ hxeT)).elim
      · rw [if_pos (show X MX ∈ {u | u ∉ Lm} from hvL), Equiv.swap_apply_right] at h'
        have h1 : Misses ends s c₁ (X MX) γ := by
          show Misses ends s (kempeSwap ends c α γ {u | u ∉ Lm}) (X MX) γ
          rw [misses_kempeSwap_iff hK₁, if_pos (show X MX ∈ {u | u ∉ Lm} from hvL),
            Equiv.swap_apply_right]
          exact h'
        exact Or.inl ((hmσoff _ hXMoff γ).mpr h1)
    · have h1 : Misses ends s c (X MX) (δ n) :=
        (misses_kempeSwap_of_ne_iff hKγ' _ hαδn.symm hγ'δn.symm).mp h'
      have h2 : Misses ends s c₁ (X MX) (δ n) :=
        (misses_kempeSwap_of_ne_iff hK₁ _ hαδn.symm hγδn.symm).mpr h1
      exact Or.inr (Or.inr ((hmσoff _ hXMoff _).mpr h2))
  have hωδ : Misses ends s μ₂ (X m₃) (δ n) := by
    rw [hXm₃, hmμ₂δ, hmν _ _ hαδ.symm hα'δn.symm, hmσbj, Equiv.swap_apply_right]
    exact hγ₁
  refine lemma46S (c := μ₂) (N := j₁) (j := j₁) (α := α') (β := δ n) (τ := γ') (η := γ) (z := z')
    (π := π) (δ := δ) (α₀ := α₀) (E := y) (Eg := h) (ME := M') (D := D) (Dg := Dg) (MD := a₂)
    (l₂ := a₂) (P := X) (Pq := G) (MP := MX) (mω := m₃) (l₁ := a₁) (m₁ := b₁) (m₂ := b₂)
    (p₁ := p₁) (q₁ := q₁) (M₁ := M₁) (lw := lw) hloop hdeg hno he hNB
    (fun i hi => hEUall i (by omega)) le_rfl hj₁ hμ₂ hadmμ
    (by rw [hstμ j₁ hj₁]; exact hYμ.of_subset hsub (layer_Wset_subset_stage j₁ r₁ hr₁)) hα'μ
    (by rw [hstμ j₁ hj₁]; exact fun x hx h' =>
      hnoδT x (hsub hx) ((hmT x (hsub hx) _).mpr h'))
    (fun h1 => by rw [hstμ _ (by omega)]; exact hmin₁j h1)
    (by rw [hLμ j₁ hj₁]; exact hr₁) (fun m hm => by rw [hLμ j₁ hj₁]; exact hmin₁r m hm)
    (by rw [hLμ j₁ hj₁]; exact hz'S) ((hmT _ (hS₁T hz'S) π).mp hz'π) hπα' hπδ hπγ' hπγ hα'γ' hα'γ
    hγ'δn.symm hγδn.symm hγ'γ
    (by
      rw [hLμ j₁ hj₁]
      intro x hx hm
      have hxL := hT₀L (hS₁T hx)
      rw [hmμ₂, if_neg (hLC x hxL)] at hm
      exact hγν x hxL hm)
    (hDμ.mono ha₂) (by rw [hLμ j₁ hj₁, hD0]; exact hB) (by rw [hD0]; exact hv) le_rfl
    (by rw [hstμ j₁ hj₁]; exact fun l h1 h2 h' => hDout l h1 (by omega) (hsub h'))
    hX.isWalk hX.inj (by rw [hstμ j₁ hj₁]; exact fun t ht h' => hXout t ht (hsub h')) hPcolμ
    hE₃.one_le hmX hωδ hu hvend ha₁ hb12 hb₁ hb₂ hb₁eq.symm hb₂eq.symm
    (fun l hl t ht h' => ha₁min l hl ⟨by omega, ⟨t, ht, h'.symm⟩⟩)
    (fun l hl t ht h' => ha₂min l hl ⟨by omega, ⟨t, ht, h'.symm⟩⟩)
    hP₁μ hM₁ hend₁μ
    (by rw [hLμ j₁ hj₁, hp₁0]; exact hendsS (by simp [endsSet]))
    (by rw [hp₁0]; exact (hmT _ hxeT γ').mp hγ'e) hlwM (hpw.1.trans hXm₃.symm)
    (by
      rw [hstμ j₁ hj₁]
      intro l h1 h2 h'
      rcases Nat.eq_or_lt_of_le h1 with heq | hlt
      · rw [← heq, hpw.1] at h'
        exact hx₃0T (hsub h')
      · exact hafter l hlt h2 (hT₀L (hsub h')))
    hηP
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
structure CE3 (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (X : Finset V) (α β : Fin k)
    (x₁ x₂ x₃ : ℕ → V) (g₁ g₂ g₃ : ℕ → ι) (m₁ m₂ m₃ : ℕ) : Prop where
  e₁ : IsExit ends s c α β X x₁ g₁ m₁
  e₂ : IsExit ends s c α β X x₂ g₂ m₂
  e₃ : IsExit ends s c α β X x₃ g₃ m₃
  d₁₂ : x₁ m₁ ≠ x₂ m₂
  d₁₃ : x₁ m₁ ≠ x₃ m₃
  d₂₃ : x₂ m₂ ≠ x₃ m₃
variable {c : ι → Fin k} {X : Finset V} {α β : Fin k} {x₁ x₂ x₃ : ℕ → V} {g₁ g₂ g₃ : ℕ → ι}
  {m₁ m₂ m₃ : ℕ}
theorem CE3.swap₁₂ (h : CE3 ends s c X α β x₁ x₂ x₃ g₁ g₂ g₃ m₁ m₂ m₃) :
    CE3 ends s c X α β x₂ x₁ x₃ g₂ g₁ g₃ m₂ m₁ m₃ :=
  ⟨h.e₂, h.e₁, h.e₃, h.d₁₂.symm, h.d₂₃, h.d₁₃⟩
theorem CE3.swap₁₃ (h : CE3 ends s c X α β x₁ x₂ x₃ g₁ g₂ g₃ m₁ m₂ m₃) :
    CE3 ends s c X α β x₃ x₂ x₁ g₃ g₂ g₁ m₃ m₂ m₁ :=
  ⟨h.e₃, h.e₂, h.e₁, h.d₂₃.symm, h.d₁₃.symm, h.d₁₂.symm⟩
theorem CE3.swap₂₃ (h : CE3 ends s c X α β x₁ x₂ x₃ g₁ g₂ g₃ m₁ m₂ m₃) :
    CE3 ends s c X α β x₁ x₃ x₂ g₁ g₃ g₂ m₁ m₃ m₂ :=
  ⟨h.e₁, h.e₃, h.e₂, h.d₁₃, h.d₁₂, h.d₂₃.symm⟩
theorem EarStep.ne_alpha {α₀ : Fin k} {T Li : Finset V} {v : V} (hTL : T ⊆ Li)
    (hcl : Closed ends s c T) (hαT : ∃ z ∈ T, Misses ends s c z α₀)
    (h : EarStep ends s c α₀ α₀ T Li v) : False := by
  obtain ⟨x, g, M, hP, h0, hM, hint, l, hlM, -, hxv, hvL⟩ := h
  obtain ⟨z, hz, hzα⟩ := hαT
  rcases Nat.lt_or_ge M 2 with h1 | h2
  · obtain rfl : M = 1 := by omega
    obtain rfl : l = 0 := by omega
    exact hvL (hxv ▸ hTL hM)
  · have hJ := hP.joins 1 le_rfl (by omega)
    simp only [Nat.sub_self] at hJ
    have hb : IsBoundary ends T (g 1) := hJ.symm.isBoundary h0 (hint 1 (by omega) (by omega))
    have hcol : c (g 1) = α₀ := by rcases hP.col 1 le_rfl (by omega) with h' | h' <;> exact h'
    exact hcl _ (hP.mem 1 le_rfl (by omega)) hb z hz (hcol ▸ hzα)
theorem pick_max3 {R : V → V → Prop} {A : Finset V} (hrefl : ∀ v, R v v)
    (htrans : ∀ u v w, R u v → R v w → R u w)
    (htot : ∀ u ∈ A, ∀ v ∈ A, R u v ∨ R v u) {b₁ b₂ b₃ : V} (h₁ : b₁ ∈ A) (h₂ : b₂ ∈ A)
    (h₃ : b₃ ∈ A) :
    (R b₂ b₁ ∧ R b₃ b₁) ∨ (R b₁ b₂ ∧ R b₃ b₂) ∨ (R b₁ b₃ ∧ R b₂ b₃) := by
  rcases htot _ h₁ _ h₂ with a | a <;> rcases htot _ h₁ _ h₃ with b | b <;>
    rcases htot _ h₂ _ h₃ with c | c
  all_goals first
    | exact Or.inl ⟨by assumption, by assumption⟩
    | exact Or.inr (Or.inl ⟨by assumption, by assumption⟩)
    | exact Or.inr (Or.inr ⟨by assumption, by assumption⟩)
    | exact Or.inl ⟨by assumption, htrans _ _ _ (by assumption) (by assumption)⟩
    | exact Or.inr (Or.inl ⟨htrans _ _ _ (by assumption) (by assumption), by assumption⟩)
    | exact Or.inr (Or.inl ⟨by assumption, htrans _ _ _ (by assumption) (by assumption)⟩)
    | exact Or.inr (Or.inr ⟨htrans _ _ _ (by assumption) (by assumption), by assumption⟩)
    | exact Or.inr (Or.inr ⟨by assumption, htrans _ _ _ (by assumption) (by assumption)⟩)
    | exact Or.inl ⟨htrans _ _ _ (by assumption) (by assumption), by assumption⟩
variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}
theorem LPre.of_not_mem_layer {σ : ι → Fin k} {i₃ r₃ : ℕ}
    (hL' : IsLevels ends s σ e α₀ δ n
      (fun j => if j ≤ i₃ then L j else clo ends s σ (insert (w i₃) (L i₃))) w (i₃ + 1))
    (hstL : stage ends s σ e α₀ δ n ⊆ layer ends s σ (insert (w i₃) (L i₃)) r₃)
    (hmono : ∀ t < i₃, L (t + 1) ⊆ layer ends s σ (insert (w i₃) (L i₃)) r₃)
    {v y : V} (hv : v ∈ layer ends s σ (insert (w i₃) (L i₃)) r₃)
    (hy : y ∉ layer ends s σ (insert (w i₃) (L i₃)) r₃) :
    LPre ends s σ e α₀ δ n (fun j => if j ≤ i₃ then L j else clo ends s σ (insert (w i₃) (L i₃)))
      w (i₃ + 1) v y := by
  refine ⟨fun hyst => absurd (hstL hyst) hy, fun t ht r hyr => ?_⟩
  dsimp only at hyr ⊢
  rw [if_pos (show t ≤ i₃ by omega)] at hyr ⊢
  rcases Nat.lt_or_ge t i₃ with hti | hti
  · exfalso
    have h1 := hL'.layer_subset_succ ht r
    try dsimp only at h1
    rw [if_pos (show t ≤ i₃ by omega), if_pos (show t + 1 ≤ i₃ by omega)] at h1
    exact hy (hmono t hti (h1 hyr))
  · obtain rfl : t = i₃ := by omega
    rcases Nat.lt_or_ge r₃ r with hr | hr
    · exact layer_mono _ hr.le hv
    · exact absurd (layer_mono _ hr hyr) hy
set_option maxHeartbeats 1600000 in
theorem ce_caseI [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hEU : ∀ i < n, ExitUniq ends s e k i)
    (hEUn : ExitUniq ends s e k n) {M : ℕ}
    (helLev : ∀ c' : ι → Fin k, ProperOn ends s c' → Adm ends s e c' α₀ (n + 1) → ∀ L' w' m',
      m' ≤ M → IsLevels ends s c' e α₀ δ n L' w' m' → Elementary ends s c' (L' m'))
    (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ (n + 1))
    (hαT : ∃ z₀ ∈ stage ends s c e α₀ δ n, Misses ends s c z₀ α₀)
    (hL : IsLevels ends s c e α₀ δ n L w m) (hmM : m ≤ M) (hα₀α : α₀ ≠ α) {z : V}
    (hz : z ∈ L m) (hzα : Misses ends s c z α)
    (hCE : CE3 ends s c (L m) α β x₁ x₂ x₃ g₁ g₂ g₃ m₁ m₂ m₃) (hβδ : β ≠ δ n)
    (hl₁ : LPre ends s c e α₀ δ n L w m (x₁ 0) (x₃ 0))
    (hl₂ : LPre ends s c e α₀ δ n L w m (x₂ 0) (x₃ 0)) :
    ∃ (σ : ι → Fin k) (L' : ℕ → Finset V) (m' : ℕ) (γ : Fin k) (y₁ y₂ y₃ : ℕ → V)
      (h₁ h₂ h₃ : ℕ → ι) (M₁ M₂ M₃ : ℕ),
      ProperOn ends s σ ∧ Adm ends s e σ α₀ (n + 1) ∧
      (∃ z₀ ∈ stage ends s σ e α₀ δ n, Misses ends s σ z₀ α₀) ∧ m' ≤ m ∧
      IsLevels ends s σ e α₀ δ n L' w m' ∧ α₀ ≠ β ∧ (∃ z' ∈ L' m', Misses ends s σ z' β) ∧
      CE3 ends s σ (L' m') β γ y₁ y₂ y₃ h₁ h₂ h₃ M₁ M₂ M₃ ∧ M₁ + M₂ + M₃ < m₁ + m₂ + m₃ ∧
      (∀ v ∈ L m, v ≠ x₃ 0 → LPre ends s c e α₀ δ n L w m v (x₃ 0) →
        Misses ends s c v (δ n) → v ∈ L' m' ∧ Misses ends s σ v (δ n) ∧
        LPre ends s σ e α₀ δ n L' w m' v (y₁ 0) ∧ LPre ends s σ e α₀ δ n L' w m' v (y₂ 0)) := by
  set T₀ := stage ends s c e α₀ δ n with hT₀def
  have hTL : T₀ ⊆ L m := hL.stage_subset m le_rfl
  obtain ⟨z₀, hz₀, hz₀α⟩ := hαT
  have hb₃T : x₃ 0 ∉ T₀ := by
    intro h
    exact level_exits_not_both_in_stage hc hloop hdeg hL hadm.lower hEU hEUn hz hzα hCE.e₁ hCE.e₃
      hCE.d₁₃ ((LPre.iff_stage hL h (x₁ 0)).mp hl₁) h
  obtain hb | ⟨i₃, hi₃, hb₃i, r₃, hb₃, hb₃min⟩ := hL.exists_pos hCE.e₃.start
  · exact absurd hb hb₃T
  have hb₁ := (LPre.iff_layer hL hi₃ hb₃i hb₃ hb₃min (x₁ 0)).mp hl₁
  have hb₂ := (LPre.iff_layer hL hi₃ hb₃i hb₃ hb₃min (x₂ 0)).mp hl₂
  have hαδ : α₀ ≠ δ n := by
    intro h
    have hs := (hL.2 0 (by omega)).1
    rw [← h] at hs
    exact hs.ne_alpha (fun x hx => by rw [hL.1]; exact hx) (stage_closed n) ⟨z₀, hz₀, hz₀α⟩
  have hel := helLev c hc hadm L w m hmM hL
  obtain ⟨γ, hγ⟩ := exists_misses hdeg s c (x₃ 0)
  have helLev' : ∀ σ' : ι → Fin k, ProperOn ends s σ' → Adm ends s e σ' α₀ (n + 1) → ∀ L' w',
      IsLevels ends s σ' e α₀ δ n L' w' (i₃ + 1) → Elementary ends s σ' (L' (i₃ + 1)) :=
    fun σ' h1 h2 L' w' h3 => helLev σ' h1 h2 L' w' (i₃ + 1) (by omega) h3
  obtain ⟨σ, hσ, hadmσ, hstσ, hL', hlay, hmissσ, hb₃T', hβσ, hβα₀, y₁, y₂, y₃, h₁, h₂, h₃,
    M₁, M₂, M₃, hF₁, hF₂, hF₃, e₁, e₂, e₃, hlt, hy₁, hy₂⟩ :=
    level_caseI hc hloop hL hadm hEU ⟨z₀, hz₀, hz₀α⟩ hαδ hel hα₀α hβδ hz hzα hCE.e₁ hCE.e₂
      hCE.e₃ hCE.d₁₂ hCE.d₁₃ hCE.d₂₃ hi₃ hb₃i hb₃ hb₃min hb₁ hb₂ helLev' hγ
  set W := insert (w i₃) (L i₃) with hWdef
  set T' := clo ends s σ W with hT'def
  have hL'm : (if i₃ + 1 ≤ i₃ then L (i₃ + 1) else T') = T' := if_neg (by omega)
  have hlayT' : layer ends s σ W r₃ ⊆ T' := layer_subset_clo W r₃
  have hstL : stage ends s σ e α₀ δ n ⊆ layer ends s σ W r₃ := by
    rw [hstσ, hlay]
    intro x hx
    exact hL.subset_layer (Nat.zero_le _) hi₃.le r₃ (by rw [hL.1]; exact hx)
  have hmono : ∀ t < i₃, L (t + 1) ⊆ layer ends s σ W r₃ := fun t ht => by
    rw [hlay]; exact hL.subset_layer (by omega) hi₃.le r₃
  refine ⟨σ, _, i₃ + 1, γ, y₁, y₂, y₃, h₁, h₂, h₃, M₁, M₂, M₃, hσ, hadmσ,
    ⟨z₀, by rw [hstσ]; exact hz₀, (hmissσ z₀ (hTL hz₀) (fun h => hb₃T (h ▸ hz₀)) α₀).mp hz₀α⟩,
    by omega, hL', hβα₀.symm, ⟨x₃ 0, by rw [hL'm]; exact hb₃T', hβσ⟩, ?_, hlt, ?_⟩
  · refine ⟨by rw [hL'm]; exact hF₁, by rw [hL'm]; exact hF₂, by rw [hL'm]; exact hF₃,
      by rw [e₁, e₂]; exact hCE.d₁₂, by rw [e₁, e₃]; exact hCE.d₁₃,
      by rw [e₂, e₃]; exact hCE.d₂₃⟩
  · intro v hv hvx hlv hvδ
    have hvlay : v ∈ layer ends s c W r₃ := (LPre.iff_layer hL hi₃ hb₃i hb₃ hb₃min v).mp hlv
    have hvlay' : v ∈ layer ends s σ W r₃ := by rw [hlay]; exact hvlay
    refine ⟨by rw [hL'm]; exact hlayT' hvlay', (hmissσ v hv hvx (δ n)).mp hvδ,
      LPre.of_not_mem_layer hL' hstL hmono hvlay' (by rw [hlay]; exact hy₁),
      LPre.of_not_mem_layer hL' hstL hmono hvlay' (by rw [hlay]; exact hy₂)⟩
def Claim7 (ends : ι → V × V) (s : Finset ι) (e : ι) (k n M : ℕ) : Prop :=
  ∀ (c : ι → Fin k) (α₀ : Fin k) (δ : ℕ → Fin k), ProperOn ends s c → Adm ends s e c α₀ (n + 1) →
    (∃ z₀ ∈ stage ends s c e α₀ δ n, Misses ends s c z₀ α₀) → α₀ ≠ δ n →
    ∀ (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ), m ≤ M → IsLevels ends s c e α₀ δ n L w m →
    ∀ α : Fin k, α₀ ≠ α → ∀ z ∈ L m, Misses ends s c z α →
    ∀ (x₁ x₃ : ℕ → V) (g₁ g₃ : ℕ → ι) (m₁ m₃ : ℕ),
      IsExit ends s c α (δ n) (L m) x₁ g₁ m₁ → IsExit ends s c α (δ n) (L m) x₃ g₃ m₃ →
      x₁ m₁ ≠ x₃ m₃ → ∀ i₃ r₃ : ℕ, i₃ < m → x₃ 0 ∉ L i₃ →
      x₃ 0 ∈ layer ends s c (insert (w i₃) (L i₃)) r₃ →
      (∀ r' < r₃, x₃ 0 ∉ layer ends s c (insert (w i₃) (L i₃)) r') →
      x₁ 0 ∈ layer ends s c (insert (w i₃) (L i₃)) r₃ →
      ∀ γ' : Fin k, Misses ends s c (ends e).1 γ' → γ' ≠ α₀ →
      (∀ t ∈ stage ends s c e α₀ δ n, ¬ (kempeGraph ends s
        (kempeSwap ends c α γ' {u | u ∉ L m}) γ' (δ n)).Reachable (x₃ 0) t) →
      ∀ γ : Fin k, Misses ends s c (x₃ 0) γ →
      ∀ (y : ℕ → V) (h : ℕ → ι) (M' : ℕ),
        IsExit ends s (kempeSwap ends (kempeSwap ends c α γ {u | u ∉ L m}) γ (δ n)
          (pathSet x₃ m₃)) α₀ (δ n) (stage ends s c e α₀ δ n) y h M' →
        ∃ (y₁ : ℕ → V) (h₁ : ℕ → ι) (M₁ : ℕ),
          IsExit ends s c α₀ (δ n) (stage ends s c e α₀ δ n) y₁ h₁ M₁ ∧ y₁ 0 = y 0
set_option maxHeartbeats 1600000 in
theorem ce_caseII_core [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hEU : ∀ i < n, ExitUniq ends s e k i) {M : ℕ}
    (helLev : ∀ c' : ι → Fin k, ProperOn ends s c' → Adm ends s e c' α₀ (n + 1) → ∀ L' w' m',
      m' ≤ M → IsLevels ends s c' e α₀ δ n L' w' m' → Elementary ends s c' (L' m'))
    (H7 : Claim7 ends s e k n M)
    (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ (n + 1))
    (hαT : ∃ z₀ ∈ stage ends s c e α₀ δ n, Misses ends s c z₀ α₀)
    (hL : IsLevels ends s c e α₀ δ n L w m) (hmM : m ≤ M) (hα₀α : α₀ ≠ α) {z : V}
    (hz : z ∈ L m) (hzα : Misses ends s c z α)
    (hE₁ : IsExit ends s c α (δ n) (L m) x₁ g₁ m₁) (hE₃ : IsExit ends s c α (δ n) (L m) x₃ g₃ m₃)
    (h13 : x₁ m₁ ≠ x₃ m₃) (hl : LPre ends s c e α₀ δ n L w m (x₁ 0) (x₃ 0))
    {γ' : Fin k} (hγ'e : Misses ends s c (ends e).1 γ') (hγ'α₀ : γ' ≠ α₀)
    (hav : ∀ t ∈ stage ends s c e α₀ δ n, ¬ (kempeGraph ends s
        (kempeSwap ends c α γ' {u | u ∉ L m}) γ' (δ n)).Reachable (x₃ 0) t) :
    ∃ (σ : ι → Fin k) (L' : ℕ → Finset V) (m' : ℕ) (γ : Fin k) (y₁ y₂ y₃ : ℕ → V)
      (h₁ h₂ h₃ : ℕ → ι) (M₁ M₂ M₃ : ℕ),
      ProperOn ends s σ ∧ Adm ends s e σ α₀ (n + 1) ∧
      (∃ z₀ ∈ stage ends s σ e α₀ δ n, Misses ends s σ z₀ α₀) ∧ m' ≤ m ∧
      IsLevels ends s σ e α₀ δ n L' w m' ∧ α₀ ≠ δ n ∧
      (∃ z' ∈ L' m', Misses ends s σ z' (δ n)) ∧
      CE3 ends s σ (L' m') (δ n) γ y₁ y₂ y₃ h₁ h₂ h₃ M₁ M₂ M₃ ∧
      ∃ v ∈ L' m', Misses ends s σ v (δ n) ∧ LPre ends s σ e α₀ δ n L' w m' v (y₁ 0) ∧
        LPre ends s σ e α₀ δ n L' w m' v (y₃ 0) := by
  set T₀ := stage ends s c e α₀ δ n with hT₀def
  have hTL : T₀ ⊆ L m := hL.stage_subset m le_rfl
  obtain ⟨z₀, hz₀, hz₀α⟩ := hαT
  have hb₃T : x₃ 0 ∉ T₀ := fun h => hav _ h (SimpleGraph.Reachable.refl _)
  obtain hb | ⟨i₃, hi₃, hb₃i, r₃, hb₃, hb₃min⟩ := hL.exists_pos hE₃.start
  · exact absurd hb hb₃T
  have hb₁ := (LPre.iff_layer hL hi₃ hb₃i hb₃ hb₃min (x₁ 0)).mp hl
  have hαδ : α₀ ≠ δ n := by
    intro h
    have hs := (hL.2 0 (by omega)).1
    rw [← h] at hs
    exact hs.ne_alpha (fun x hx => by rw [hL.1]; exact hx) (stage_closed n) ⟨z₀, hz₀, hz₀α⟩
  have hel := helLev c hc hadm L w m hmM hL
  obtain ⟨γ, hγ⟩ := exists_misses hdeg s c (x₃ 0)
  have helLev' : ∀ σ' : ι → Fin k, ProperOn ends s σ' → Adm ends s e σ' α₀ (n + 1) → ∀ L' w',
      IsLevels ends s σ' e α₀ δ n L' w' (i₃ + 1) → Elementary ends s σ' (L' (i₃ + 1)) :=
    fun σ' h1 h2 L' w' h3 => helLev σ' h1 h2 L' w' (i₃ + 1) (by omega) h3
  have hEx := H7 c α₀ δ hc hadm ⟨z₀, hz₀, hz₀α⟩ hαδ L w m hmM hL α hα₀α z hz hzα x₁ x₃ g₁ g₃
    m₁ m₃ hE₁ hE₃ h13 i₃ r₃ hi₃ hb₃i hb₃ hb₃min hb₁ γ' hγ'e hγ'α₀ hav γ hγ
  obtain ⟨σ, hσ, hadmσ, hstσ, hL', hlay, hmissσ, hb₃T', hβσ, y₁, y₃, h₁, h₃, M₁, M₃, hF₁, hF₃,
    e₁, e₃, hy₁, hy₃⟩ :=
    level_caseII hc hloop hL hadm hEU ⟨z₀, hz₀, hz₀α⟩ hαδ hel hα₀α hz hzα hE₁ hE₃ h13 hi₃ hb₃i
      hb₃ hb₃min hb₁ helLev' hγ hEx
  set W := insert (w i₃) (L i₃) with hWdef
  set T' := clo ends s σ W with hT'def
  have hL'm : (if i₃ + 1 ≤ i₃ then L (i₃ + 1) else T') = T' := if_neg (by omega)
  have helT' : Elementary ends s σ T' := by
    have := helLev' σ hσ hadmσ _ w hL'
    simpa using this
  have hne13 : y₁ M₁ ≠ y₃ M₃ := by rw [e₁, e₃]; exact h13
  obtain ⟨y₂, h₂, M₂, hF₂, hn21, hn23⟩ :=
    exists_third_exit hσ hloop (clo_closed W) helT' hb₃T' hβσ hF₁ hF₃ hne13
  have hstL : stage ends s σ e α₀ δ n ⊆ layer ends s σ W r₃ := by
    rw [hstσ, hlay]
    intro x hx
    exact hL.subset_layer (Nat.zero_le _) hi₃.le r₃ (by rw [hL.1]; exact hx)
  have hmono : ∀ t < i₃, L (t + 1) ⊆ layer ends s σ W r₃ := fun t ht => by
    rw [hlay]; exact hL.subset_layer (by omega) hi₃.le r₃
  have hb₃lay : x₃ 0 ∈ layer ends s σ W r₃ := by rw [hlay]; exact hb₃
  refine ⟨σ, _, i₃ + 1, γ, y₁, y₂, y₃, h₁, h₂, h₃, M₁, M₂, M₃, hσ, hadmσ,
    ⟨z₀, by rw [hstσ]; exact hz₀, (hmissσ z₀ (hTL hz₀) (fun h => hb₃T (h ▸ hz₀)) α₀).mp hz₀α⟩,
    by omega, hL', hαδ, ⟨x₃ 0, by rw [hL'm]; exact hb₃T', hβσ⟩, ?_,
    x₃ 0, by rw [hL'm]; exact hb₃T', hβσ, ?_, ?_⟩
  · exact ⟨by rw [hL'm]; exact hF₁, by rw [hL'm]; exact hF₂, by rw [hL'm]; exact hF₃,
      hn21.symm, hne13, hn23⟩
  · exact LPre.of_not_mem_layer hL' hstL hmono hb₃lay (by rw [hlay]; exact hy₁)
  · rcases hy₃ with h | h
    · rw [h]; exact LPre.refl _
    · exact LPre.of_not_mem_layer hL' hstL hmono hb₃lay (by rw [hlay]; exact h)
theorem pick_latest_ne {R : V → V → Prop} {A : Finset V} (hrefl : ∀ v, R v v)
    (htrans : ∀ u v w, R u v → R v w → R u w)
    (htot : ∀ u ∈ A, ∀ v ∈ A, R u v ∨ R v u) {b₁ b₂ b₃ : V} (h₁ : b₁ ∈ A) (h₂ : b₂ ∈ A)
    (h₃ : b₃ ∈ A) (h12 : b₁ ≠ b₂) (h13 : b₁ ≠ b₃) (h23 : b₂ ≠ b₃) {v : V}
    (hQ : (R v b₁ ∧ R v b₂) ∨ (R v b₁ ∧ R v b₃) ∨ (R v b₂ ∧ R v b₃)) :
    (R b₂ b₁ ∧ R b₃ b₁ ∧ b₁ ≠ v ∧ R v b₁) ∨ (R b₁ b₂ ∧ R b₃ b₂ ∧ b₂ ≠ v ∧ R v b₂) ∨
      (R b₁ b₃ ∧ R b₂ b₃ ∧ b₃ ≠ v ∧ R v b₃) := by
  have hv : R v b₁ ∨ R v b₂ ∨ R v b₃ := by
    rcases hQ with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  rcases pick_max3 hrefl htrans htot h₁ h₂ h₃ with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩
  · by_cases hb : b₁ = v
    · subst hb
      rcases hQ with ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩
      · exact Or.inr (Or.inl ⟨h, htrans _ _ _ a2 h, h12.symm, h⟩)
      · exact Or.inr (Or.inr ⟨h, htrans _ _ _ a1 h, h13.symm, h⟩)
      · exact Or.inr (Or.inl ⟨h, htrans _ _ _ a2 h, h12.symm, h⟩)
    · refine Or.inl ⟨a1, a2, hb, ?_⟩
      rcases hv with h | h | h
      · exact h
      · exact htrans _ _ _ h a1
      · exact htrans _ _ _ h a2
  · by_cases hb : b₂ = v
    · subst hb
      rcases hQ with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · exact Or.inl ⟨h, htrans _ _ _ a2 h, h12, h⟩
      · exact Or.inr (Or.inr ⟨htrans _ _ _ a1 h, h, h23.symm, h⟩)
      · exact Or.inr (Or.inr ⟨htrans _ _ _ a1 h, h, h23.symm, h⟩)
    · refine Or.inr (Or.inl ⟨a1, a2, hb, ?_⟩)
      rcases hv with h | h | h
      · exact htrans _ _ _ h a1
      · exact h
      · exact htrans _ _ _ h a2
  · by_cases hb : b₃ = v
    · subst hb
      rcases hQ with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact Or.inl ⟨htrans _ _ _ a2 h, h, h13, h⟩
      · exact Or.inl ⟨htrans _ _ _ a2 h, h, h13, h⟩
      · exact Or.inr (Or.inl ⟨htrans _ _ _ a1 h, h, h23, h⟩)
    · refine Or.inr (Or.inr ⟨a1, a2, hb, ?_⟩)
      rcases hv with h | h | h
      · exact htrans _ _ _ h a1
      · exact htrans _ _ _ h a2
      · exact h
theorem CE3.starts_ne (hc : ProperOn ends s c) {z : V} (hcl : Closed ends s c X) (hz : z ∈ X) (hzα : Misses ends s c z α)
    (h : CE3 ends s c X α β x₁ x₂ x₃ g₁ g₂ g₃ m₁ m₂ m₃) :
    x₁ 0 ≠ x₂ 0 ∧ x₁ 0 ≠ x₃ 0 ∧ x₂ 0 ≠ x₃ 0 :=
  ⟨fun h' => h.d₁₂ (h.e₁.eq_end_of_eq_start hc hcl ⟨z, hz, hzα⟩ h.e₂ h'),
    fun h' => h.d₁₃ (h.e₁.eq_end_of_eq_start hc hcl ⟨z, hz, hzα⟩ h.e₃ h'),
    fun h' => h.d₂₃ (h.e₂.eq_end_of_eq_start hc hcl ⟨z, hz, hzα⟩ h.e₃ h')⟩
def Q0 (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (e : ι) (α₀ : Fin k) (δ : ℕ → Fin k)
    (n : ℕ) (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ) (b₁ b₂ b₃ : V) : Prop :=
  ∃ v ∈ L m, Misses ends s c v (δ n) ∧
    ((LPre ends s c e α₀ δ n L w m v b₁ ∧ LPre ends s c e α₀ δ n L w m v b₂) ∨
      (LPre ends s c e α₀ δ n L w m v b₁ ∧ LPre ends s c e α₀ δ n L w m v b₃) ∨
      (LPre ends s c e α₀ δ n L w m v b₂ ∧ LPre ends s c e α₀ δ n L w m v b₃))
theorem noCE_Q0 [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hEU : ∀ i < n, ExitUniq ends s e k i)
    (hEUn : ExitUniq ends s e k n) {M : ℕ}
    (helLev : ∀ c' : ι → Fin k, ProperOn ends s c' → Adm ends s e c' α₀ (n + 1) → ∀ L' w' m',
      m' ≤ M → IsLevels ends s c' e α₀ δ n L' w' m' → Elementary ends s c' (L' m')) (N : ℕ) :
    ∀ (c : ι → Fin k), ProperOn ends s c → Adm ends s e c α₀ (n + 1) →
      (∃ z₀ ∈ stage ends s c e α₀ δ n, Misses ends s c z₀ α₀) →
      ∀ (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ), m ≤ M → IsLevels ends s c e α₀ δ n L w m →
      ∀ α β : Fin k, α₀ ≠ α → ∀ z ∈ L m, Misses ends s c z α →
      ∀ (x₁ x₂ x₃ : ℕ → V) (g₁ g₂ g₃ : ℕ → ι) (m₁ m₂ m₃ : ℕ),
        CE3 ends s c (L m) α β x₁ x₂ x₃ g₁ g₂ g₃ m₁ m₂ m₃ → m₁ + m₂ + m₃ ≤ N →
        Q0 ends s c e α₀ δ n L w m (x₁ 0) (x₂ 0) (x₃ 0) → False := by
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro c hc hadm hαT L w m hmM hL α β hα₀α z hz hzα x₁ x₂ x₃ g₁ g₂ g₃ m₁ m₂ m₃ hCE hN hQ
  obtain ⟨v, hv, hvδ, hQ⟩ := hQ
  have hcl := hL.closed le_rfl
  have hβ := hCE.e₁.notMissing_snd hcl ⟨z, hz, hzα⟩
  have hβδ : β ≠ δ n := fun h => hβ v hv (h ▸ hvδ)
  obtain ⟨n12, n13, n23⟩ := hCE.starts_ne hc hcl hz hzα
  have htot : ∀ u ∈ L m, ∀ u' ∈ L m, LPre ends s c e α₀ δ n L w m u u' ∨
      LPre ends s c e α₀ δ n L w m u' u := fun u hu u' hu' => LPre.total hL hu hu'
  have step : ∀ {y₁ y₂ y₃ : ℕ → V} {h₁ h₂ h₃ : ℕ → ι} {M₁ M₂ M₃ : ℕ},
      CE3 ends s c (L m) α β y₁ y₂ y₃ h₁ h₂ h₃ M₁ M₂ M₃ → M₁ + M₂ + M₃ ≤ N →
      LPre ends s c e α₀ δ n L w m (y₁ 0) (y₃ 0) → LPre ends s c e α₀ δ n L w m (y₂ 0) (y₃ 0) →
      y₃ 0 ≠ v → LPre ends s c e α₀ δ n L w m v (y₃ 0) → False := by
    intro y₁ y₂ y₃ h₁ h₂ h₃ M₁ M₂ M₃ hC hM hl1 hl2 hne hv3
    obtain ⟨σ, L', m', γ, u₁, u₂, u₃, k₁, k₂, k₃, N₁, N₂, N₃, hσ, hadmσ, hαTσ, hm', hL',
      hα₀β, ⟨z', hz', hz'β⟩, hC', hlt, hQt⟩ :=
      ce_caseI hloop hdeg hEU hEUn helLev hc hadm hαT hL hmM hα₀α hz hzα hC hβδ hl1 hl2
    obtain ⟨hvL', hvδ', hp1, hp2⟩ := hQt v hv (Ne.symm hne) hv3 hvδ
    exact IH _ (by omega) σ hσ hadmσ hαTσ L' w m' (hm'.trans hmM) hL' β γ hα₀β z' hz' hz'β
      u₁ u₂ u₃ k₁ k₂ k₃ N₁ N₂ N₃ hC' le_rfl ⟨v, hvL', hvδ', Or.inl ⟨hp1, hp2⟩⟩
  rcases pick_latest_ne (R := LPre ends s c e α₀ δ n L w m) LPre.refl
      (fun _ _ _ h₁ h₂ => h₁.trans h₂) htot hCE.e₁.start hCE.e₂.start hCE.e₃.start n12 n13 n23
      hQ with ⟨a1, a2, hne, hvb⟩ | ⟨a1, a2, hne, hvb⟩ | ⟨a1, a2, hne, hvb⟩
  · exact step hCE.swap₁₃ (by omega) a2 a1 hne hvb
  · exact step hCE.swap₂₃ (by omega) a1 a2 hne hvb
  · exact step hCE (by omega) a1 a2 hne hvb
theorem chain_avoids_stage [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hEU : ∀ i < n, ExitUniq ends s e k i) (hEUn : ExitUniq ends s e k n)
    (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ (n + 1))
    (hL : IsLevels ends s c e α₀ δ n L w m) {z : V} (hz : z ∈ L m) (hzα : Misses ends s c z α)
    {γ' : Fin k} (hγ'e : Misses ends s c (ends e).1 γ')
    {y₁ y₂ : ℕ → V} {h₁ h₂ : ℕ → ι} {M₁ M₂ : ℕ} (hE₁ : IsExit ends s c α (δ n) (L m) y₁ h₁ M₁)
    (hE₂ : IsExit ends s c α (δ n) (L m) y₂ h₂ M₂) (hne : y₁ M₁ ≠ y₂ M₂) :
    (∀ t ∈ stage ends s c e α₀ δ n, ¬ (kempeGraph ends s
        (kempeSwap ends c α γ' {u | u ∉ L m}) γ' (δ n)).Reachable (y₁ 0) t) ∨
      (∀ t ∈ stage ends s c e α₀ δ n, ¬ (kempeGraph ends s
        (kempeSwap ends c α γ' {u | u ∉ L m}) γ' (δ n)).Reachable (y₂ 0) t) := by
  set T₀ := stage ends s c e α₀ δ n with hT₀def
  have hTL : T₀ ⊆ L m := hL.stage_subset m le_rfl
  have hcl := hL.closed le_rfl
  have hu : (ends e).1 ∈ T₀ := endsSet_subset_stage n (by simp [endsSet])
  have hβ := hE₁.notMissing_snd hcl ⟨z, hz, hzα⟩
  have hαβ : α ≠ δ n := fun h => hβ z hz (h ▸ hzα)
  have hγβ : γ' ≠ δ n := fun h => hβ _ (hTL hu) (h ▸ hγ'e)
  have hK : KempeClosed ends s c α γ' {u | u ∉ L m} := hcl.kempeClosed_compl hz (hTL hu) hzα hγ'e
  set c' := kempeSwap ends c α γ' {u | u ∉ L m} with hc'def
  have hc' : ProperOn ends s c' := hc.kempeSwap hK
  have hAg : AgreeAt ends s c c' (L m) := agreeAt_kempeSwap_of_disjoint hK fun v hv h => h hv
  have hst : stage ends s c' e α₀ δ n = T₀ :=
    stage_eq_of_agree_adm hc hloop hadm.lower hEU (hAg.mono hTL) n le_rfl
  have hadm' : Adm ends s e c' α₀ (n + 1) := hadm.of_agreeAt' (hAg.mono hTL)
  have hE₁' := hE₁.swap_out hcl hz hzα (hTL hu) hγ'e hαβ hγβ
  have hE₂' := hE₂.swap_out hcl hz hzα (hTL hu) hγ'e hαβ hγβ
  have hγ'c : Misses ends s c' (ends e).1 γ' := (hAg.misses_iff (hTL hu) γ').mp hγ'e
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨t₁, ht₁, hr₁⟩, ⟨t₂, ht₂, hr₂⟩⟩ := hcon
  have mk : ∀ {y : ℕ → V} {h : ℕ → ι} {M : ℕ} {t : V}, IsExit ends s c' γ' (δ n) (L m) y h M →
      t ∈ T₀ → (kempeGraph ends s c' γ' (δ n)).Reachable (y 0) t →
      ∃ (x : ℕ → V) (g : ℕ → ι) (Mx : ℕ),
        IsExit ends s c' γ' (δ n) (stage ends s c' e α₀ δ n) x g Mx ∧ x Mx = y M := by
    intro y h M t hE ht hr
    have hrM := hE.path.reachable M le_rfl
    obtain ⟨x, g, Mx, hF, hxM⟩ := exists_exit_of_reachable (hrM.symm.trans hr) ht
      (fun h' => hE.out M hE.one_le le_rfl (hTL h')) hE.last
    exact ⟨x, g, Mx, by rw [hst]; exact hF, hxM⟩
  obtain ⟨x₁', g₁', M₁', hF₁, e₁⟩ := mk hE₁' ht₁ hr₁
  obtain ⟨x₂', g₂', M₂', hF₂, e₂⟩ := mk hE₂' ht₂ hr₂
  exact hne (e₁.symm.trans ((hEUn c' α₀ δ hc' hadm'.lower γ' (δ n)
    ⟨(ends e).1, by rw [hst]; exact hu, hγ'c⟩ _ _ _ _ _ _ hF₁ hF₂).trans e₂))
theorem noCE [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (he : e ∉ s) (hEU : ∀ i < n, ExitUniq ends s e k i)
    (hEUn : ExitUniq ends s e k n) {M : ℕ}
    (helLev : ∀ c' : ι → Fin k, ProperOn ends s c' → Adm ends s e c' α₀ (n + 1) → ∀ L' w' m',
      m' ≤ M → IsLevels ends s c' e α₀ δ n L' w' m' → Elementary ends s c' (L' m'))
    (H7 : Claim7 ends s e k n M) (N : ℕ) :
    ∀ (c : ι → Fin k), ProperOn ends s c → Adm ends s e c α₀ (n + 1) →
      (∃ z₀ ∈ stage ends s c e α₀ δ n, Misses ends s c z₀ α₀) →
      ∀ (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ), m ≤ M → IsLevels ends s c e α₀ δ n L w m →
      ∀ α β : Fin k, α₀ ≠ α → ∀ z ∈ L m, Misses ends s c z α →
      ∀ (x₁ x₂ x₃ : ℕ → V) (g₁ g₂ g₃ : ℕ → ι) (m₁ m₂ m₃ : ℕ),
        CE3 ends s c (L m) α β x₁ x₂ x₃ g₁ g₂ g₃ m₁ m₂ m₃ → m₁ + m₂ + m₃ ≤ N → False := by
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro c hc hadm hαT L w m hmM hL α β hα₀α z hz hzα x₁ x₂ x₃ g₁ g₂ g₃ m₁ m₂ m₃ hCE hN
  have htot : ∀ u ∈ L m, ∀ u' ∈ L m, LPre ends s c e α₀ δ n L w m u u' ∨
      LPre ends s c e α₀ δ n L w m u' u := fun u hu u' hu' => LPre.total hL hu hu'
  by_cases hβδ : β = δ n
  · subst hβδ
    obtain ⟨γ', hγ'e, hγ'ne⟩ := exists_misses_ne hdeg he c (x := (ends e).1) (Or.inl rfl) α₀
    have core : ∀ {y₁ y₂ y₃ : ℕ → V} {h₁ h₂ h₃ : ℕ → ι} {M₁ M₂ M₃ : ℕ},
        CE3 ends s c (L m) α (δ n) y₁ y₂ y₃ h₁ h₂ h₃ M₁ M₂ M₃ →
        LPre ends s c e α₀ δ n L w m (y₁ 0) (y₂ 0) →
        LPre ends s c e α₀ δ n L w m (y₁ 0) (y₃ 0) → False := by
      intro y₁ y₂ y₃ h₁ h₂ h₃ M₁ M₂ M₃ hC hl2 hl3
      have fin : ∀ {u : ℕ → V} {hu : ℕ → ι} {Mu : ℕ},
          IsExit ends s c α (δ n) (L m) u hu Mu → y₁ M₁ ≠ u Mu →
          LPre ends s c e α₀ δ n L w m (y₁ 0) (u 0) →
          (∀ t ∈ stage ends s c e α₀ δ n, ¬ (kempeGraph ends s
            (kempeSwap ends c α γ' {u | u ∉ L m}) γ' (δ n)).Reachable (u 0) t) → False := by
        intro u hu Mu hEu hne hl hav
        obtain ⟨σ, L', m', γ, v₁, v₂, v₃, k₁, k₂, k₃, N₁, N₂, N₃, hσ, hadmσ, hαTσ, hm', hL',
          hαδ, ⟨z', hz', hz'δ⟩, hC', v, hv, hvδ, hp1, hp3⟩ :=
          ce_caseII_core hloop hdeg hEU helLev H7 hc hadm hαT hL hmM hα₀α hz hzα hC.e₁ hEu
            hne hl hγ'e hγ'ne hav
        exact noCE_Q0 hloop hdeg hEU hEUn helLev _ σ hσ hadmσ hαTσ L' w m' (hm'.trans hmM)
          hL' (δ n) γ hαδ z' hz' hz'δ v₁ v₂ v₃ k₁ k₂ k₃ N₁ N₂ N₃ hC' le_rfl
          ⟨v, hv, hvδ, Or.inr (Or.inl ⟨hp1, hp3⟩)⟩
      rcases chain_avoids_stage hloop hEU hEUn hc hadm hL hz hzα hγ'e hC.e₂ hC.e₃ hC.d₂₃ with
        hav | hav
      · exact fin hC.e₂ hC.d₁₂ hl2 hav
      · exact fin hC.e₃ hC.d₁₃ hl3 hav
    rcases pick_max3 (R := fun u u' => LPre ends s c e α₀ δ n L w m u' u)
        (fun _ => LPre.refl _) (fun _ _ _ h₁ h₂ => h₂.trans h₁)
        (fun u hu u' hu' => (htot u hu u' hu').symm) hCE.e₁.start hCE.e₂.start hCE.e₃.start with
      ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact core hCE a1 a2
    · exact core hCE.swap₁₂ a1 a2
    · exact core hCE.swap₁₃ a2 a1
  ·
    have step : ∀ {y₁ y₂ y₃ : ℕ → V} {h₁ h₂ h₃ : ℕ → ι} {M₁ M₂ M₃ : ℕ},
        CE3 ends s c (L m) α β y₁ y₂ y₃ h₁ h₂ h₃ M₁ M₂ M₃ → M₁ + M₂ + M₃ ≤ N →
        LPre ends s c e α₀ δ n L w m (y₁ 0) (y₃ 0) →
        LPre ends s c e α₀ δ n L w m (y₂ 0) (y₃ 0) → False := by
      intro y₁ y₂ y₃ h₁ h₂ h₃ M₁ M₂ M₃ hC hM hl1 hl2
      obtain ⟨σ, L', m', γ, u₁, u₂, u₃, k₁, k₂, k₃, N₁, N₂, N₃, hσ, hadmσ, hαTσ, hm', hL',
        hα₀β, ⟨z', hz', hz'β⟩, hC', hlt, -⟩ :=
        ce_caseI hloop hdeg hEU hEUn helLev hc hadm hαT hL hmM hα₀α hz hzα hC hβδ hl1 hl2
      exact IH _ (by omega) σ hσ hadmσ hαTσ L' w m' (hm'.trans hmM) hL' β γ hα₀β z' hz' hz'β
        u₁ u₂ u₃ k₁ k₂ k₃ N₁ N₂ N₃ hC' le_rfl
    rcases pick_max3 (R := LPre ends s c e α₀ δ n L w m) LPre.refl
        (fun _ _ _ h₁ h₂ => h₁.trans h₂) htot hCE.e₁.start hCE.e₂.start hCE.e₃.start with
      ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact step hCE.swap₁₃ (by omega) a2 a1
    · exact step hCE.swap₂₃ (by omega) a1 a2
    · exact step hCE (by omega) a1 a2
theorem levelExitUniq [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (he : e ∉ s) (hEU : ∀ i < n, ExitUniq ends s e k i)
    (hEUn : ExitUniq ends s e k n) {M : ℕ}
    (helLev : ∀ c' : ι → Fin k, ProperOn ends s c' → Adm ends s e c' α₀ (n + 1) → ∀ L' w' m',
      m' ≤ M → IsLevels ends s c' e α₀ δ n L' w' m' → Elementary ends s c' (L' m'))
    (H7 : Claim7 ends s e k n M) (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ (n + 1))
    (hαT : ∃ z₀ ∈ stage ends s c e α₀ δ n, Misses ends s c z₀ α₀)
    (hL : IsLevels ends s c e α₀ δ n L w m) (hmM : m ≤ M) (hα₀α : α₀ ≠ α) {z : V}
    (hz : z ∈ L m) (hzα : Misses ends s c z α)
    (hE₁ : IsExit ends s c α β (L m) x₁ g₁ m₁) (hE₂ : IsExit ends s c α β (L m) x₂ g₂ m₂) :
    x₁ m₁ = x₂ m₂ := by
  by_contra hne
  obtain ⟨x₃, g₃, m₃, hE₃, h31, h32⟩ := exists_third_exit hc hloop (hL.closed le_rfl)
    (helLev c hc hadm L w m hmM hL) hz hzα hE₁ hE₂ hne
  exact noCE hloop hdeg he hEU hEUn helLev H7 _ c hc hadm hαT L w m hmM hL α β hα₀α z hz hzα
    x₁ x₂ x₃ g₁ g₂ g₃ m₁ m₂ m₃ ⟨hE₁, hE₂, hE₃, hne, h31.symm, h32.symm⟩ le_rfl
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι}
theorem exists_set_exit (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {T : Finset V} (hel : Elementary ends s c T) {a b : Fin k} {z₀ : V} (hz₀ : z₀ ∈ T)
    (hz₀a : Misses ends s c z₀ a) (hnob : ∀ x ∈ T, ¬ Misses ends s c x b) (hab : a ≠ b) :
    ∃ (x : ℕ → V) (g : ℕ → ι) (m : ℕ), IsExit ends s c a b T x g m := by
  have hnb := hnob z₀ hz₀
  unfold Misses at hnb
  push Not at hnb
  obtain ⟨i₀, hi₀, hinc, hcol⟩ := hnb
  obtain ⟨X, G, MX, hM1, hX, hX0, hG1, hmax⟩ :=
    exists_maxChainPath_from (c := c) (α := a) (β := b) hloop hi₀ hinc (Or.inr hcol)
  have hend : MissAB ends s c a b (X MX) := by
    apply hX.end_missAB_of hc hloop hab hM1 _ hmax
    intro i hi hcolI hJi hne
    rw [hX0] at hJi
    rw [hG1, hcol] at hne
    rcases hcolI with h' | h'
    · exact hz₀a _ hi hJi.incident_left h'
    · exact hne h'
  have hXT : X MX ∉ T := by
    intro hXT
    rcases hend with h' | h'
    · have hne : X MX ≠ z₀ := fun h'' => by
        have := hX.inj MX le_rfl 0 (Nat.zero_le _) (h''.trans hX0.symm)
        omega
      exact hel _ hXT z₀ hz₀ hne a h' hz₀a
    · exact hnob _ hXT h'
  obtain ⟨l, -, -, -, hex⟩ := exists_exit_suffix hX (hX0 ▸ hz₀) hXT hend
  exact ⟨_, _, _, hex⟩
set_option maxHeartbeats 4000000 in
theorem claim7_set [Fintype ι] {α₀ : Fin k} {δ : ℕ → Fin k}
    (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hEUall : ∀ i ≤ n, ExitUniq ends s e k i)
    (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ n)
    {z₀ : V} (hz₀ : z₀ ∈ stage ends s c e α₀ δ n) (hz₀α : Misses ends s c z₀ α₀)
    (hαδ : α₀ ≠ δ n) {U : Finset V} (helL : Elementary ends s c U)
    (hT₀L : stage ends s c e α₀ δ n ⊆ U)
    (hnoδT : ∀ x ∈ stage ends s c e α₀ δ n, ¬ Misses ends s c x (δ n)) {α : Fin k}
    (hα₀α : α₀ ≠ α) {x₃ : ℕ → V} {g₃ : ℕ → ι} {m₃ : ℕ}
    (hE₃ : IsExit ends s c α (δ n) U x₃ g₃ m₃) (hx₃0T : x₃ 0 ∉ stage ends s c e α₀ δ n)
    {γ' : Fin k} (hγ'e : Misses ends s c (ends e).1 γ') (hγ'α₀ : γ' ≠ α₀)
    (hav : ∀ t ∈ stage ends s c e α₀ δ n, ¬ (kempeGraph ends s
      (kempeSwap ends c α γ' {u | u ∉ U}) γ' (δ n)).Reachable (x₃ 0) t)
    {γ : Fin k} (hγ : Misses ends s c (x₃ 0) γ)
    (hclα : ∀ g ∈ s, IsBoundary ends U g → c g ≠ α)
    (hclγ : ∀ g ∈ s, IsBoundary ends U g → c g ≠ γ)
    (hclγ' : ∀ g ∈ s, IsBoundary ends U g → c g ≠ γ')
    {y : ℕ → V} {h : ℕ → ι} {M' : ℕ}
    (hY : IsExit ends s (kempeSwap ends (kempeSwap ends c α γ {u | u ∉ U}) γ (δ n)
      (pathSet x₃ m₃)) α₀ (δ n) (stage ends s c e α₀ δ n) y h M') :
    ∃ (y₁ : ℕ → V) (h₁ : ℕ → ι) (M₁ : ℕ),
      IsExit ends s c α₀ (δ n) (stage ends s c e α₀ δ n) y₁ h₁ M₁ ∧ y₁ 0 = y 0 := by
  set T₀ := stage ends s c e α₀ δ n with hT₀def
  have hx₃0L : x₃ 0 ∈ U := hE₃.start
  have hxeT : (ends e).1 ∈ T₀ := endsSet_subset_stage n (by simp [endsSet])
  have hxeL : (ends e).1 ∈ U := hT₀L hxeT
  have hfirst₃ : c (g₃ 1) = δ n := hE₃.first_colour_of hclα
  have hb₃ : IsBoundary ends (U) (g₃ 1) := by
    have hJ := hE₃.path.joins 1 le_rfl hE₃.one_le
    simp only [Nat.sub_self] at hJ
    have h1 := hE₃.out 1 le_rfl hE₃.one_le
    unfold IsBoundary
    rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · right; rw [e1, e2]; exact ⟨h1, hx₃0L⟩
    · left; rw [e1, e2]; exact ⟨hx₃0L, h1⟩
  have hg₃1 : g₃ 1 ∈ s := hE₃.path.mem 1 le_rfl hE₃.one_le
  have hnoδx : ¬ Misses ends s c (x₃ 0) (δ n) := fun hm' => by
    have hJ := hE₃.path.joins 1 le_rfl hE₃.one_le
    simp only [Nat.sub_self] at hJ
    exact hm' _ hg₃1 hJ.incident_right hfirst₃
  have hαδn : α ≠ δ n := fun h' => hclα _ hg₃1 hb₃ (hfirst₃.trans h'.symm)
  have hγδn : γ ≠ δ n := fun h' => hnoδx (h' ▸ hγ)
  have hγ'δn : γ' ≠ δ n := fun h' => hnoδT _ hxeT (h' ▸ hγ'e)
  have hγα₀ : γ ≠ α₀ := fun h' =>
    helL _ hx₃0L z₀ (hT₀L hz₀) (fun h'' => hx₃0T (h'' ▸ hz₀)) γ hγ (h' ▸ hz₀α)
  have hK₁ : KempeClosed ends s c α γ {u | u ∉ U} := kempeClosed_compl_of_colClosed hclα hclγ
  set c₁ := kempeSwap ends c α γ {u | u ∉ U} with hc₁def
  have hc₁ : ProperOn ends s c₁ := hc.kempeSwap hK₁
  have hA₁ : AgreeAt ends s c c₁ (U) := agreeAt_kempeSwap_of_disjoint hK₁ (fun v hv h => h hv)
  have hS₁ : SameOn ends s c c₁ α₀ (δ n) :=
    sameOn_kempeSwap _ hα₀α hγα₀.symm hαδn.symm hγδn.symm
  have hE₃' : IsExit ends s c₁ γ (δ n) (U) x₃ g₃ m₃ :=
    hE₃.swap_compl hK₁ hclα hαδn hγδn
  have hγ₁ : Misses ends s c₁ (x₃ 0) γ := (hA₁.misses_iff hx₃0L γ).mp hγ
  have hK : KempeClosed ends s c₁ γ (δ n) (pathSet x₃ m₃) :=
    hE₃'.path.kempeClosed hc₁ hE₃'.one_le (Or.inl hγ₁) hE₃'.last
  set σ := kempeSwap ends c₁ γ (δ n) (pathSet x₃ m₃) with hσdef
  have hσ : ProperOn ends s σ := hc₁.kempeSwap hK
  have hx₃T : ∀ v ∈ T₀, v ∉ pathSet x₃ m₃ := by
    rintro v hv ⟨l, hl, rfl⟩
    rcases Nat.eq_zero_or_pos l with rfl | hpos
    · exact hx₃0T hv
    · exact hE₃.out l hpos hl (hT₀L hv)
  have hAσ : AgreeAt ends s c₁ σ T₀ := agreeAt_kempeSwap_of_disjoint hK hx₃T
  have hA₁T : AgreeAt ends s c c₁ T₀ := hA₁.mono hT₀L
  have hEU : ∀ i < n, ExitUniq ends s e k i := fun i hi => hEUall i hi.le
  have hst₁ : stage ends s c₁ e α₀ δ n = T₀ :=
    stage_eq_of_agree_adm hc hloop hadm hEU hA₁T n le_rfl
  have hadm₁ : Adm ends s e c₁ α₀ n := hadm.of_agreeAt hA₁T
  have hAσ' : AgreeAt ends s c₁ σ (stage ends s c₁ e α₀ δ n) := by rw [hst₁]; exact hAσ
  have hstσ : stage ends s σ e α₀ δ n = stage ends s c₁ e α₀ δ n :=
    stage_eq_of_agree_adm hc₁ hloop hadm₁ hEU hAσ' n le_rfl
  have hadmσ : Adm ends s e σ α₀ n := hadm₁.of_agreeAt hAσ'
  have helT : Elementary ends s c₁ T₀ := by
    rw [← hst₁]; exact elementary_stage hloop hdeg hno he hNB hc₁ hadm₁ le_rfl
  have hz₀α₁ : Misses ends s c₁ z₀ α₀ := (hA₁T.misses_iff hz₀ α₀).mp hz₀α
  have hnoδ₁ : ∀ x ∈ T₀, ¬ Misses ends s c₁ x (δ n) := fun x hx h' =>
    hnoδT x hx ((hA₁T.misses_iff hx _).mpr h')
  obtain ⟨E, Eg, ME, hE⟩ := exists_set_exit hc₁ hloop helT hz₀ hz₀α₁ hnoδ₁ hαδ
  by_cases hv : E 0 = y 0
  · exact ⟨E, Eg, ME, hE.of_sameOn hS₁.symm, hv⟩
  exfalso
  have hdiff : ∀ i ∈ s, σ i ≠ c₁ i →
      (ends i).1 ∈ pathSet x₃ m₃ ∧ (ends i).2 ∈ pathSet x₃ m₃ := by
    intro i hi hne
    obtain ⟨hcol, -, h1⟩ := kempeSwap_ne_cases hne
    exact ⟨h1, (hK i hi hcol).mp h1⟩
  obtain ⟨⟨l₁, m₁', hl₁, hm₁', hEx₃⟩, ⟨D, Dg, l₂, m₂', hD, hD0, hDout, hm₂', hDx₃⟩⟩ :=
    a3_meets_core hc₁ hloop hσ (hEUall n le_rfl) hadm₁ hadmσ hstσ hAσ'
      ⟨z₀, by rw [hst₁]; exact hz₀, hz₀α₁⟩ (by rw [hst₁]; exact hnoδ₁) (P := x₃) (MP := m₃)
      (by rw [hst₁]; exact fun l hl h' => hx₃T _ h' ⟨l, hl, rfl⟩) hdiff (by rw [hst₁]; exact hE)
      (by rw [hst₁]; exact hY) hv
  rw [hst₁] at hDout
  have hKγ' : KempeClosed ends s c α γ' {u | u ∉ U} :=
    kempeClosed_compl_of_colClosed hclα hclγ'
  set κ := kempeSwap ends c α γ' {u | u ∉ U} with hκdef
  have hκ : ProperOn ends s κ := hc.kempeSwap hKγ'
  have hAκ : AgreeAt ends s c κ (U) := agreeAt_kempeSwap_of_disjoint hKγ' (fun v hv h => h hv)
  have hSκ : SameOn ends s c κ α₀ (δ n) :=
    sameOn_kempeSwap _ hα₀α hγ'α₀.symm hαδn.symm hγ'δn.symm
  have hE₃κ : IsExit ends s κ γ' (δ n) (U) x₃ g₃ m₃ :=
    hE₃.swap_compl hKγ' hclα hαδn hγ'δn
  have hx₃e : x₃ 0 ≠ (ends e).1 := fun h' => hx₃0T (h' ▸ hxeT)
  have h0not : ¬ MissAB ends s κ γ' (δ n) (x₃ 0) := by
    rintro (h' | h')
    · exact helL _ hx₃0L _ hxeL hx₃e γ' ((hAκ.misses_iff hx₃0L γ').mpr h') hγ'e
    · exact hnoδx ((hAκ.misses_iff hx₃0L _).mpr h')
  obtain ⟨X, G, MX, hX, hmX, hXx, hX0, hXM⟩ :=
    chain_through hκ hloop hγ'δn hE₃κ.path hE₃κ.one_le hE₃κ.last h0not
  have hXout : ∀ l ≤ MX, X l ∉ T₀ := by
    intro l hl hXT
    have h1 := hX.reachable l hl
    have h2 := hE₃κ.path.reachable m₃ le_rfl
    have h3 : X 0 = x₃ m₃ := by
      have := hXx 0 (Nat.zero_le _)
      simpa using this
    rw [h3] at h1
    exact hav _ hXT (h2.trans h1)
  have hx₃X : ∀ t ≤ m₃, x₃ t ∈ pathSet X MX := fun t ht =>
    ⟨m₃ - t, by omega, by rw [hXx (m₃ - t) (by omega)]; congr 1; omega⟩
  obtain ⟨j₂, hj₂, r₂, hr₂, hmin₂j, hmin₂r⟩ := exists_pos (hE.start : E 0 ∈ T₀)
  obtain ⟨j₁, hj₁, r₁, hr₁, hmin₁j, hmin₁r⟩ := exists_pos (hY.start : y 0 ∈ T₀)
  have horder : y 0 ∈ layer ends s c (Wset ends s c e α₀ δ j₂) r₂ ∨
      E 0 ∈ layer ends s c (Wset ends s c e α₀ δ j₁) r₁ := by
    rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
    · left
      exact subset_layer _ r₂ (stage_pred_subset_Wset (by omega)
        (stage_mono (by omega) (layer_Wset_subset_stage j₁ r₁ hr₁)))
    · subst heq
      rcases le_total r₁ r₂ with h' | h'
      · exact Or.inl (layer_mono _ h' hr₁)
      · exact Or.inr (layer_mono _ h' hr₂)
    · right
      exact subset_layer _ r₁ (stage_pred_subset_Wset (by omega)
        (stage_mono (by omega) (layer_Wset_subset_stage j₂ r₂ hr₂)))
  have hmeetE : ∃ l, l ≤ ME ∧ E l ∈ pathSet X MX := ⟨l₁, hl₁, hEx₃ ▸ hx₃X m₁' hm₁'⟩
  have hmeetD : ∃ l, l ≤ l₂ ∧ D l ∈ pathSet X MX := ⟨l₂, le_rfl, hDx₃ ▸ hx₃X m₂' hm₂'⟩
  rcases horder with hA | hB
  ·
    obtain ⟨a₁, ⟨ha₁, ha₁P⟩, ha₁min⟩ : ∃ l, (l ≤ ME ∧ E l ∈ pathSet X MX) ∧
        ∀ l' < l, ¬ (l' ≤ ME ∧ E l' ∈ pathSet X MX) :=
      ⟨Nat.find hmeetE, Nat.find_spec hmeetE, fun l' h => Nat.find_min hmeetE h⟩
    obtain ⟨b₁, hb₁, hb₁eq⟩ := mem_pathSet.mp ha₁P
    obtain ⟨a₂, ⟨ha₂, ha₂P⟩, ha₂min⟩ : ∃ l, (l ≤ l₂ ∧ D l ∈ pathSet X MX) ∧
        ∀ l' < l, ¬ (l' ≤ l₂ ∧ D l' ∈ pathSet X MX) :=
      ⟨Nat.find hmeetD, Nat.find_spec hmeetD, fun l' h => Nat.find_min hmeetD h⟩
    obtain ⟨b₂, hb₂, hb₂eq⟩ := mem_pathSet.mp ha₂P
    have hAκT : AgreeAt ends s c κ T₀ := hAκ.mono hT₀L
    have hstκ : ∀ i ≤ n, stage ends s κ e α₀ δ i = stage ends s c e α₀ δ i :=
      stage_eq_of_agree_adm hc hloop hadm hEU hAκT
    have hLκ : ∀ j ≤ n, ∀ r, layer ends s κ (Wset ends s κ e α₀ δ j) r =
        layer ends s c (Wset ends s c e α₀ δ j) r :=
      fun j hj r => layer_eq_of_agreeT hc hloop hκ hadm hEU hAκT hj r
    have hsub : stage ends s c e α₀ δ j₂ ⊆ T₀ := stage_mono hj₂
    have hadmκ : Adm ends s e κ α₀ j₂ := by
      rcases hadm.of_agreeAt hAκT with h0 | h'
      · exact Or.inl (by omega)
      · exact Or.inr h'
    have hE2 : E 0 ∈ stage ends s c e α₀ δ j₂ := layer_Wset_subset_stage j₂ r₂ hr₂
    have hα₀2 : ∃ z' ∈ stage ends s c e α₀ δ j₂, Misses ends s c z' α₀ := by
      rcases hadm with h0 | ⟨hME, -⟩
      · have : j₂ = n := by omega
        exact ⟨z₀, this ▸ hz₀, hz₀α⟩
      · exact hME.exists_mem j₂
    obtain ⟨z', hz', hz'α⟩ := hα₀2
    refine a3_tail (c := κ) (N := j₂) (γ := α₀) (δ' := δ n) (α := γ') (β := δ n) (δ := δ)
      (α₀ := α₀) hloop hdeg hno he hNB hj₂ (fun i hi => hEUall i (by omega)) hκ hadmκ
      ⟨z', by rw [hstκ j₂ hj₂]; exact hz', (hAκ.misses_iff (hT₀L (hsub hz')) α₀).mp hz'α⟩
      (by rw [hstκ j₂ hj₂]; exact fun w hw h' =>
        hnoδT w (hsub hw) ((hAκ.misses_iff (hT₀L (hsub hw)) _).mpr h'))
      ⟨(ends e).1, endsSet_subset_stage j₂ (by simp [endsSet]),
        (hAκ.misses_iff hxeL γ').mp hγ'e⟩ hγ'α₀ hX hX0 hXM
      (by rw [hstκ j₂ hj₂]; exact fun l hl h' => hXout l hl (hsub h')) (Or.inr rfl)
      (E := E) (Eg := Eg) (ME := ME)
      (by rw [hstκ j₂ hj₂]; exact ((hE.of_sameOn hS₁.symm).of_sameOn hSκ).of_subset hsub hE2)
      (y := y 0) hv le_rfl (fun h1 => by rw [hstκ _ (by omega)]; exact hmin₂j h1)
      (by rw [hLκ j₂ hj₂]; exact hr₂) (fun r' hr' => by rw [hLκ j₂ hj₂]; exact hmin₂r r' hr')
      (by rw [hLκ j₂ hj₂]; exact hA) ha₁ hb₁ hb₁eq.symm
      (fun l hl h' => ha₁min l hl ⟨by omega, h'⟩)
      (D := D) (Dg := Dg) (l₂ := a₂) (m₂ := b₂)
      (((hD.mono ha₂).of_sameOn hS₁.symm).of_sameOn hSκ) hD0
      (by rw [hstκ j₂ hj₂]; exact fun l h1 h2 h' => hDout l h1 (by omega) (hsub h'))
      hb₂ hb₂eq.symm (fun l hl h' => ha₂min l hl ⟨by omega, h'⟩)
  ·
    exact claim7_subB hloop hdeg hno he hNB hEUall hc hadm hz₀ hz₀α hαδ helL hT₀L hnoδT hα₀α hE₃
      hx₃0T hγ'e hγ'α₀ hγ hclα hclγ hclγ' hX hmX hXx hXM hXout hE hY hv hj₁ hr₁ hmin₁j hmin₁r hB
theorem claim7 [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n M : ℕ}
    (hNB : NoBad ends s e k n) (hEUall : ∀ i ≤ n, ExitUniq ends s e k i)
    (helLev : ∀ (c' : ι → Fin k) (α₀ : Fin k) (δ : ℕ → Fin k), ProperOn ends s c' →
      Adm ends s e c' α₀ (n + 1) → ∀ L' w' m', m' ≤ M → IsLevels ends s c' e α₀ δ n L' w' m' →
      Elementary ends s c' (L' m')) :
    Claim7 ends s e k n M := by
  rintro c α₀ δ hc hadm ⟨z₀, hz₀, hz₀α⟩ hαδ L w m hmM hL α hα₀α z hz hzα x₁ x₃ g₁ g₃ m₁ m₃ hE₁ hE₃
    h13 i₃ r₃ hi₃ hx₃j hx₃r hx₃min hx₁r γ' hγ'e hγ'α₀ hav γ hγ y h M' hY
  have hclL : Closed ends s c (L m) := hL.closed le_rfl
  have hT₀L : stage ends s c e α₀ δ n ⊆ L m := hL.stage_subset m le_rfl
  have hfirst₃ : c (g₃ 1) = δ n := hE₃.first_colour hclL ⟨z, hz, hzα⟩
  have hb₃ : IsBoundary ends (L m) (g₃ 1) := by
    have hJ := hE₃.path.joins 1 le_rfl hE₃.one_le
    simp only [Nat.sub_self] at hJ
    exact hJ.symm.isBoundary hE₃.start (hE₃.out 1 le_rfl hE₃.one_le)
  exact claim7_set hloop hdeg hno he hNB hEUall hc hadm.lower hz₀ hz₀α hαδ
    (helLev c α₀ δ hc hadm L w m hmM hL) hT₀L
    (fun x hx hm' => hclL _ (hE₃.path.mem 1 le_rfl hE₃.one_le) hb₃ x (hT₀L hx)
      (by rw [hfirst₃]; exact hm'))
    hα₀α hE₃ (fun h' => hx₃j (hL.stage_subset i₃ hi₃.le h')) hγ'e hγ'α₀ hav hγ
    (fun g hg hb h' => hclL g hg hb z hz (h' ▸ hzα))
    (fun g hg hb h' => hclL g hg hb _ hE₃.start (h' ▸ hγ))
    (fun g hg hb h' => hclL g hg hb _
      (hT₀L (endsSet_subset_stage n (by simp [endsSet]))) (h' ▸ hγ'e)) hY
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c c' : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {B : Finset V} {y : ℕ → V} {f : ℕ → ι}
  {Dn : Finset (Fin k)} {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q : ℕ}
def ExitCond (ends : ι → V × V) (s : Finset ι) (c c' : ι → Fin k) (e : ι) (α₀ : Fin k)
    (δ : ℕ → Fin k) (n : ℕ) : Prop :=
  ∀ (y : ℕ → V) (h : ℕ → ι) (M : ℕ),
    IsExit ends s c' α₀ (δ n) (stage ends s c e α₀ δ n) y h M →
    ∃ (y₁ : ℕ → V) (h₁ : ℕ → ι) (M₁ : ℕ),
      IsExit ends s c α₀ (δ n) (stage ends s c e α₀ δ n) y₁ h₁ M₁ ∧ y₁ 0 = y 0
omit [Fintype ι] in
theorem IsExit.of_agreeAt_inside {a b : Fin k} {X U : Finset V} (hXU : X ⊆ U)
    (hAg : AgreeAt ends s c c' U) (ha : ∀ g ∈ s, IsBoundary ends U g → c' g ≠ a)
    (hb : ∀ g ∈ s, IsBoundary ends U g → c' g ≠ b) {x : ℕ → V} {g : ℕ → ι} {M : ℕ}
    (hE : IsExit ends s c' a b X x g M) : IsExit ends s c a b X x g M := by
  have hin : ∀ l ≤ M, x l ∈ U := by
    intro l
    induction l with
    | zero => intro _; exact hXU hE.start
    | succ l ih =>
      intro hl
      have hxl := ih (by omega)
      by_contra hout
      have hJ := hE.path.joins (l + 1) (by omega) hl
      rw [Nat.add_sub_cancel] at hJ
      have hbd : IsBoundary ends U (g (l + 1)) := hJ.symm.isBoundary hxl hout
      rcases hE.path.col (l + 1) (by omega) hl with h | h
      · exact ha _ (hE.path.mem (l + 1) (by omega) hl) hbd h
      · exact hb _ (hE.path.mem (l + 1) (by omega) hl) hbd h
  refine ⟨hE.one_le, hE.path.of_agreeAt hAg.symm hin, hE.start, hE.out, ?_⟩
  rcases hE.last with h | h
  · exact Or.inl ((hAg.misses_iff (hin M le_rfl) a).mpr h)
  · exact Or.inr ((hAg.misses_iff (hin M le_rfl) b).mpr h)
omit [Fintype ι] in
theorem IsLow.closed_of_min (h : IsLow ends s c α₀ γ Dn B y f pb Γ q)
    (hB : Closed ends s c B) {r : ℕ} (hr : r ≤ q) {x : Fin k}
    (hx : ∃ v ∈ TV B y (pb r), Misses ends s c v x)
    (hmin : ∀ r' < r, ∀ v ∈ TV B y (pb r'), ¬ Misses ends s c v x) :
    ∀ g ∈ s, IsBoundary ends (TV B y (pb r)) g → c g ≠ x := by
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · rw [h.zero, TV_zero] at hx ⊢
    obtain ⟨v, hv, hm⟩ := hx
    intro g hg hb hcg
    exact hB g hg hb v hv (hcg ▸ hm)
  · obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    refine h.closed_of_not_gamOf (by omega) hx (fun hG => ?_)
    obtain ⟨-, -, v, hv, hm⟩ :=
      (h.lvl r (by omega)).gamOf (hG.mono (TV_mono (h.lt r (by omega)).le))
    exact hmin r (by omega) v hv hm
theorem exitCond_path (G : GSCtx ends s e k n) (hB : Base ends s c e α₀ γ δ n L w m)
    (hLow : IsLow ends s c α₀ γ Dn (L m) y f pb Γ q)
    {j : ℕ} (hj : j ≤ q) {α β : Fin k} (hαα₀ : α ≠ α₀) (hαβ : α ≠ β)
    (hαU : ∃ a ∈ TV (L m) y (pb j), Misses ends s c a α)
    {P : ℕ → V} {Q : ℕ → ι} {MP : ℕ} (hP : IsChainPath ends s c α β P Q MP) (hM1 : 1 ≤ MP)
    (hP0 : MissAB ends s c α β (P 0)) (hPM : MissAB ends s c α β (P MP))
    (hPout : ∀ l ≤ MP, P l ∉ TV (L m) y (pb j)) :
    ExitCond ends s c (kempeSwap ends c α β (pathSet P MP)) e α₀ δ n := by
  obtain ⟨z₀, hz₀, hz₀α⟩ := hB.exα
  have hsub := hB.stage_sub
  have hnoδT : ∀ x ∈ stage ends s c e α₀ δ n, ¬ Misses ends s c x (δ n) :=
    fun x hx => hB.delta_not_missing x (hsub hx)
  have hK : KempeClosed ends s c α β (pathSet P MP) := hP.kempeClosed hB.proper hM1 hP0 hPM
  have helT : Elementary ends s c (stage ends s c e α₀ δ n) :=
    elementary_stage G.hloop G.hdeg G.hno G.he G.hNB hB.proper hB.adm le_rfl
  obtain ⟨E, Eg, ME, hE⟩ := exists_set_exit hB.proper G.hloop helT hz₀ hz₀α hnoδT hB.ne
  have hUsub : ∀ i, stage ends s c e α₀ δ n ⊆ TV (L m) y i :=
    fun i => hsub.trans (base_subset_TV i)
  have hex : ∃ r, ∃ a ∈ TV (L m) y (pb r), Misses ends s c a α := ⟨j, hαU⟩
  let r := Nat.find hex
  have hrj : r ≤ j := Nat.find_min' hex hαU
  have hrU : ∃ a ∈ TV (L m) y (pb r), Misses ends s c a α := Nat.find_spec hex
  have hmin : ∀ r' < r, ∀ v ∈ TV (L m) y (pb r'), ¬ Misses ends s c v α :=
    fun r' hr' v hv hm => Nat.find_min hex hr' ⟨v, hv, hm⟩
  have hαcl := hLow.closed_of_min hB.closed (hrj.trans hj) hrU hmin
  have hpbr : pb r ≤ pb j := hLow.pb_mono hrj hj
  have hPoutr : ∀ l ≤ MP, P l ∉ TV (L m) y (pb r) :=
    fun l hl h' => hPout l hl (TV_mono hpbr h')
  have hα₀cl := hLow.closed_α₀ hB.closed hB.exαL (hrj.trans hj)
  intro E' Eg' ME' hE'
  by_cases hαδ : α = δ n
  ·
    have hdisj : ∀ v ∈ TV (L m) y (pb r), v ∉ pathSet P MP := by
      rintro v hv ⟨l, hl, rfl⟩
      exact hPoutr l hl hv
    have hAg := agreeAt_kempeSwap_of_disjoint hK hdisj
    have hsame : ∀ g ∈ s, IsBoundary ends (TV (L m) y (pb r)) g →
        c g = kempeSwap ends c α β (pathSet P MP) g := by
      intro g hg hb
      unfold IsBoundary at hb
      rcases hb with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact hAg g hg _ h1 (Or.inl rfl)
      · exact hAg g hg _ h2 (Or.inr rfl)
    refine ⟨E', Eg', ME', hE'.of_agreeAt_inside (hUsub (pb r)) hAg ?_ ?_, rfl⟩
    · intro g hg hb hcg
      exact hα₀cl g hg hb ((hsame g hg hb).trans hcg)
    · intro g hg hb hcg
      exact hαcl g hg hb (((hsame g hg hb).trans hcg).trans hαδ.symm)
  · by_cases hβ : β = α₀ ∨ β = δ n
    · by_cases hαT : ∃ w ∈ stage ends s c e α₀ δ n, Misses ends s c w α
      · exact ⟨E, Eg, ME, hE, a3_stage G.hloop G.hdeg G.hno G.he G.hNB le_rfl hB.proper hB.adm
          ⟨z₀, hz₀, hz₀α⟩ hnoδT hαT hαα₀ hP hM1 hP0 hPM
          (fun l hl h' => hPout l hl (hUsub _ h')) hE hE'⟩
      · obtain ⟨wγ, hwγ, hmγ⟩ := hB.exγ
        have hγα₀ := hB.gne
        have hγα : γ ≠ α := fun h' => hαT ⟨wγ, hwγ, h' ▸ hmγ⟩
        have hγβ : γ ≠ β := by
          rcases hβ with h' | h'
          · rw [h']; exact hγα₀
          · rw [h']; exact fun h'' => hnoδT wγ hwγ (h'' ▸ hmγ)
        have hγcl := hLow.closed_γ hB.closed ⟨wγ, hsub hwγ, hmγ⟩ (hrj.trans hj)
        have hK₁ := kempeClosed_compl_of_colClosed hαcl hγcl
        exact ⟨E, Eg, ME, hE, a35_core G.hloop G.hdeg G.hno G.he G.hNB hB.proper hB.adm hz₀ hz₀α
          (hUsub (pb r)) hnoδT hK₁ hαα₀ hαβ hαδ hγβ hγα₀ hγα hwγ hmγ hP hM1 hP0 hPM hPoutr hE
          hE'⟩
    · push Not at hβ
      exact ⟨E', Eg', ME', hE'.of_sameOn (sameOn_kempeSwap _ (Ne.symm hαα₀) (Ne.symm hβ.1)
        (Ne.symm hαδ) (Ne.symm hβ.2)).symm, rfl⟩
theorem Base.kempe_path (G : GSCtx ends s e k n) (hB : Base ends s c e α₀ γ δ n L w m)
    (hLow : IsLow ends s c α₀ γ Dn (L m) y f pb Γ q)
    {j : ℕ} (hj : j ≤ q) {α β : Fin k} (hαα₀ : α ≠ α₀) (hαβ : α ≠ β)
    (hαU : ∃ a ∈ TV (L m) y (pb j), Misses ends s c a α)
    {P : ℕ → V} {Q : ℕ → ι} {MP : ℕ} (hP : IsChainPath ends s c α β P Q MP) (hM1 : 1 ≤ MP)
    (hP0 : MissAB ends s c α β (P 0)) (hPM : MissAB ends s c α β (P MP))
    (hPout : ∀ l ≤ MP, P l ∉ TV (L m) y (pb j)) :
    Base ends s (kempeSwap ends c α β (pathSet P MP)) e α₀ γ δ n L w m :=
  hB.kempe_out G (hP.kempeClosed hB.proper hM1 hP0 hPM)
    (by rintro v hv ⟨l, hl, rfl⟩; exact hPout l hl (base_subset_TV _ hv))
    (exitCond_path G hB hLow hj hαα₀ hαβ hαU hP hM1 hP0 hPM hPout)
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {B : Finset V} {y y' : ℕ → V} {f f' : ℕ → ι} {Dn : Finset (Fin k)}
  {G : Fin k → Finset (Fin k)} {α₀ γ : Fin k}
theorem TV_congr {i : ℕ} (h : ∀ j, 1 ≤ j → j ≤ i → y' j = y j) : TV B y' i = TV B y i := by
  ext v
  rw [mem_TV, mem_TV]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨j, h1, h2, h3⟩
    exact ⟨j, h1, h2, (h j h1 h2) ▸ h3⟩
  · rintro ⟨j, h1, h2, h3⟩
    exact ⟨j, h1, h2, (h j h1 h2).symm ▸ h3⟩
theorem IsLvl.congr_seq {a b : ℕ} (h : IsLvl ends s c α₀ γ Dn B y f a b G)
    (hy : ∀ j, 1 ≤ j → j ≤ b → y' j = y j) (hf : ∀ j, 1 ≤ j → j ≤ b → f' j = f j) :
    IsLvl ends s c α₀ γ Dn B y' f' a b G := by
  have hTV : ∀ i ≤ b, TV B y' i = TV B y i := fun i hi =>
    TV_congr fun j h1 h2 => hy j h1 (by omega)
  refine ⟨h.le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hTV a h.le]; exact h.gsub
  · rw [hTV a h.le]; exact h.gcard
  · rw [hTV a h.le]; exact h.gdisj
  · intro i hai hib
    rw [hf i (by omega) hib]; exact h.mem i hai hib
  · intro i hai hib
    rw [hTV (i - 1) (by omega), hy i (by omega) hib]; exact h.new i hai hib
  · intro i hai hib
    rw [hTV (i - 1) (by omega), hy i (by omega) hib, hf i (by omega) hib]
    exact h.joins i hai hib
  · intro i hai hib h2
    rw [hTV (i - 1) (by omega), hf i (by omega) hib]; exact h.taa i hai hib h2
  · intro i hai hib
    rw [hTV (i - 1) (by omega), hTV a h.le, hf i (by omega) hib]; exact h.use i hai hib
theorem IsLvl.take {a b b' : ℕ} (h : IsLvl ends s c α₀ γ Dn B y f a b G) (hab : a ≤ b')
    (hb : b' ≤ b) : IsLvl ends s c α₀ γ Dn B y f a b' G :=
  ⟨hab, h.gsub, h.gcard, h.gdisj, fun i h1 h2 => h.mem i h1 (by omega),
    fun i h1 h2 => h.new i h1 (by omega), fun i h1 h2 => h.joins i h1 (by omega),
    fun i h1 h2 => h.taa i h1 (by omega), fun i h1 h2 => h.use i h1 (by omega)⟩
theorem IsLvl.extend {a b : ℕ} (h : IsLvl ends s c α₀ γ Dn B y f a b G) {g : ι} (hg : g ∈ s)
    {v u : V} (hv : v ∉ TV B y b) (hu : u ∈ TV B y b) (hJ : Joins ends g v u)
    (hmiss : 1 ≤ b → ∃ z ∈ TV B y b, Misses ends s c z (c g))
    (huse : ∀ d, Dang ends s c Dn (TV B y a) d → c g ∈ G d →
      ∃ z ∈ TV B y b, Misses ends s c z d) :
    IsLvl ends s c α₀ γ Dn B (fun i => if i = b + 1 then v else y i)
      (fun i => if i = b + 1 then g else f i) a (b + 1) G := by
  set y₁ : ℕ → V := fun i => if i = b + 1 then v else y i with hy₁
  set f₁ : ℕ → ι := fun i => if i = b + 1 then g else f i with hf₁
  have hy : ∀ j, 1 ≤ j → j ≤ b → y₁ j = y j := fun j _ h2 => by
    simp only [hy₁]; rw [if_neg (by omega)]
  have hf : ∀ j, 1 ≤ j → j ≤ b → f₁ j = f j := fun j _ h2 => by
    simp only [hf₁]; rw [if_neg (by omega)]
  have hyb : y₁ (b + 1) = v := by simp [hy₁]
  have hfb : f₁ (b + 1) = g := by simp [hf₁]
  have hTV : ∀ i ≤ b, TV B y₁ i = TV B y i := fun i hi =>
    TV_congr fun j h1 h2 => hy j h1 (by omega)
  have h' := h.congr_seq hy hf
  refine ⟨by have := h.le; omega, h'.gsub, h'.gcard, h'.gdisj, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hai hib
    rcases Nat.eq_or_lt_of_le hib with rfl | hlt
    · rw [hfb]; exact hg
    · exact h'.mem i hai (by omega)
  · intro i hai hib
    rcases Nat.eq_or_lt_of_le hib with rfl | hlt
    · rw [hyb, Nat.add_sub_cancel, hTV b le_rfl]; exact hv
    · exact h'.new i hai (by omega)
  · intro i hai hib
    rcases Nat.eq_or_lt_of_le hib with rfl | hlt
    · rw [hyb, hfb, Nat.add_sub_cancel, hTV b le_rfl]; exact ⟨u, hu, hJ⟩
    · exact h'.joins i hai (by omega)
  · intro i hai hib h2
    rcases Nat.eq_or_lt_of_le hib with rfl | hlt
    · rw [hfb, Nat.add_sub_cancel, hTV b le_rfl]; exact hmiss (by omega)
    · exact h'.taa i hai (by omega) h2
  · intro i hai hib d hd hG
    rcases Nat.eq_or_lt_of_le hib with rfl | hlt
    · rw [hfb] at hG
      rw [Nat.add_sub_cancel, hTV b le_rfl]
      rw [hTV a h.le] at hd
      exact huse d hd hG
    · exact h'.use i hai (by omega) d hd hG
theorem IsLvl.exists_gclosed {a : ℕ} :
    ∀ (N : ℕ) (y : ℕ → V) (f : ℕ → ι) (b : ℕ), 1 ≤ b →
      Fintype.card V - (TV B y b).card ≤ N → IsLvl ends s c α₀ γ Dn B y f a b G →
      ∃ (y' : ℕ → V) (f' : ℕ → ι) (b' : ℕ), b ≤ b' ∧ (∀ i ≤ b, y' i = y i ∧ f' i = f i) ∧
        IsLvl ends s c α₀ γ Dn B y' f' a b' G ∧ GClosed ends s c Dn G (TV B y' b') := by
  intro N
  induction N with
  | zero =>
    intro y f b hb1 hN h
    have hall : TV B y b = univ := by
      apply eq_univ_of_card
      have := card_le_univ (TV B y b)
      omega
    refine ⟨y, f, b, le_rfl, fun i _ => ⟨rfl, rfl⟩, h, ?_⟩
    intro g hg hb
    exfalso
    unfold IsBoundary at hb
    rw [hall] at hb
    rcases hb with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact h2 (mem_univ _)
    · exact h1 (mem_univ _)
  | succ N ih =>
    intro y f b hb1 hN h
    by_cases hcl : GClosed ends s c Dn G (TV B y b)
    · exact ⟨y, f, b, le_rfl, fun i _ => ⟨rfl, rfl⟩, h, hcl⟩
    unfold GClosed at hcl
    push Not at hcl
    obtain ⟨g, hg, hb, hmiss, hnotG⟩ := hcl
    obtain ⟨v, u, hv, hu, hJ⟩ : ∃ v u, v ∉ TV B y b ∧ u ∈ TV B y b ∧ Joins ends g v u := by
      unfold IsBoundary at hb
      rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨_, _, h2, h1, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨_, _, h1, h2, Or.inl ⟨rfl, rfl⟩⟩
    have hext := h.extend hg hv hu hJ (fun _ => hmiss) (fun d hd hG => by
      by_contra hno
      push Not at hno
      exact hnotG ⟨d, ⟨hd.1, hno⟩, hG⟩)
    set y₁ : ℕ → V := fun i => if i = b + 1 then v else y i with hy₁
    set f₁ : ℕ → ι := fun i => if i = b + 1 then g else f i with hf₁
    have hy : ∀ j, j ≤ b → y₁ j = y j := fun j h2 => by
      simp only [hy₁]; rw [if_neg (by omega)]
    have hf : ∀ j, j ≤ b → f₁ j = f j := fun j h2 => by
      simp only [hf₁]; rw [if_neg (by omega)]
    have hTVb : TV B y₁ b = TV B y b := TV_congr fun j _ h2 => hy j h2
    have hcard : (TV B y₁ (b + 1)).card = (TV B y b).card + 1 := by
      rw [TV_succ, hTVb]
      have : y₁ (b + 1) = v := by simp [hy₁]
      rw [this, card_insert_of_notMem hv]
    obtain ⟨y', f', b', hbb', hagree, hlvl, hclosed⟩ :=
      ih y₁ f₁ (b + 1) (by omega) (by rw [hcard]; omega) hext
    refine ⟨y', f', b', by omega, fun i hi => ?_, hlvl, hclosed⟩
    obtain ⟨h1, h2⟩ := hagree i (by omega)
    exact ⟨h1.trans (hy i hi), h2.trans (hf i hi)⟩
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}
theorem exists_third_exit_of [Fintype ι] (hc : ProperOn ends s c)
    (hloop : ∀ i, (ends i).1 ≠ (ends i).2) {T : Finset V}
    (hel : Elementary ends s c T) {α β : Fin k} {z : V} (hz : z ∈ T) (hzα : Misses ends s c z α)
    (hβT : ∀ v ∈ T, ¬ Misses ends s c v β)
    {x₁ x₂ : ℕ → V} {g₁ g₂ : ℕ → ι} {m₁ m₂ : ℕ} (hE₁ : IsExit ends s c α β T x₁ g₁ m₁)
    (hE₂ : IsExit ends s c α β T x₂ g₂ m₂) (hne : x₁ m₁ ≠ x₂ m₂) :
    ∃ (x₃ : ℕ → V) (g₃ : ℕ → ι) (m₃ : ℕ), IsExit ends s c α β T x₃ g₃ m₃ ∧ x₃ m₃ ≠ x₁ m₁ ∧
      x₃ m₃ ≠ x₂ m₂ := by
  have hαβ : α ≠ β := fun h => hβT z hz (h ▸ hzα)
  have inT : ∀ v ∈ T, MissAB ends s c α β v → v = z := by
    intro v hv hm
    rcases hm with hm | hm
    · by_contra hvz
      exact hel v hv z hz hvz α hm hzα
    · exact absurd hm (hβT v hv)
  have ha₁ : x₁ m₁ ∉ T := hE₁.out m₁ hE₁.one_le le_rfl
  have ha₂ : x₂ m₂ ∉ T := hE₂.out m₂ hE₂.one_le le_rfl
  have hr₁ : (kempeGraph ends s c α β).Reachable (x₁ 0) (x₁ m₁) := hE₁.path.reachable m₁ le_rfl
  have hr₂ : (kempeGraph ends s c α β).Reachable (x₂ 0) (x₂ m₂) := hE₂.path.reachable m₂ le_rfl
  have hzMiss : MissAB ends s c α β z := Or.inl hzα
  have hza₁ : z ≠ x₁ m₁ := fun h => ha₁ (h ▸ hz)
  have hza₂ : z ≠ x₂ m₂ := fun h => ha₂ (h ▸ hz)
  have three : (kempeGraph ends s c α β).Reachable z (x₁ m₁) →
      (kempeGraph ends s c α β).Reachable z (x₂ m₂) → False := fun h1 h2 =>
    not_three_missing_in_chain hc hza₁ hza₂ hne hzMiss hE₁.last hE₂.last h1 h2
  have mk : ∀ {w v : V}, (kempeGraph ends s c α β).Reachable w v → v ∈ T → w ∉ T →
      MissAB ends s c α β w → w ≠ x₁ m₁ → w ≠ x₂ m₂ →
      ∃ (x₃ : ℕ → V) (g₃ : ℕ → ι) (m₃ : ℕ), IsExit ends s c α β T x₃ g₃ m₃ ∧ x₃ m₃ ≠ x₁ m₁ ∧
        x₃ m₃ ≠ x₂ m₂ := by
    intro w v hr hv hw hwm h1 h2
    obtain ⟨x, g, m, hE, hxm⟩ := exists_exit_of_reachable hr hv hw hwm
    exact ⟨x, g, m, hE, hxm ▸ h1, hxm ▸ h2⟩
  obtain ⟨hi₂, hI₂, hc₂⟩ := hE₂.last_edge
  obtain ⟨w₂, hw₂a, hw₂m, hr₂w⟩ := exists_other_end hc hloop hαβ hE₂.last hi₂ hI₂ hc₂
  by_cases hw₂T : w₂ ∈ T
  · have hw₂z : w₂ = z := inT w₂ hw₂T hw₂m
    rw [hw₂z] at hr₂w
    obtain ⟨hi₁, hI₁, hc₁⟩ := hE₁.last_edge
    obtain ⟨w₁, hw₁a, hw₁m, hr₁w⟩ := exists_other_end hc hloop hαβ hE₁.last hi₁ hI₁ hc₁
    by_cases hw₁T : w₁ ∈ T
    · have hw₁z : w₁ = z := inT w₁ hw₁T hw₁m
      rw [hw₁z] at hr₁w
      exact (three hr₁w.symm hr₂w.symm).elim
    · refine mk (hr₁w.symm.trans hr₁.symm) hE₁.start hw₁T hw₁m hw₁a (fun h => ?_)
      rw [h] at hr₁w
      exact three (hr₂w.symm.trans hr₁w.symm) hr₂w.symm
  · by_cases hw₂a₁ : w₂ = x₁ m₁
    · rw [hw₂a₁] at hr₂w
      have hzβ : ∃ i ∈ s, Incident ends i z ∧ c i = β := by
        have h := hβT z hz
        unfold Misses at h
        push Not at h
        exact h
      obtain ⟨i₀, hi₀, hI₀, hc₀⟩ := hzβ
      obtain ⟨w, hwz, hwm, hrz⟩ := exists_other_end hc hloop hαβ hzMiss hi₀ hI₀ (Or.inr hc₀)
      have hwT : w ∉ T := fun h => hwz (inT w h hwm)
      refine mk hrz.symm hz hwT hwm (fun h => ?_) (fun h => ?_)
      · rw [h] at hrz
        exact three hrz (hrz.trans hr₂w.symm)
      · rw [h] at hrz
        exact three (hrz.trans hr₂w) hrz
    · exact mk (hr₂w.symm.trans hr₂.symm) hE₂.start hw₂T hw₂m hw₂a₁ hw₂a
theorem no_exit_of_both_missing [Fintype ι] (hc : ProperOn ends s c)
    (hloop : ∀ i, (ends i).1 ≠ (ends i).2) {W : Finset V}
    (hel : Elementary ends s c W) {γ β : Fin k} (hγβ : γ ≠ β) {zγ vβ : V} (hzW : zγ ∈ W)
    (hvW : vβ ∈ W) (hzγ : Misses ends s c zγ γ) (hvβ : Misses ends s c vβ β)
    (hzβ : ¬ Misses ends s c zγ β)
    (hI : ∀ (x₁ x₂ : ℕ → V) (g₁ g₂ : ℕ → ι) (m₁ m₂ : ℕ), IsExit ends s c γ β W x₁ g₁ m₁ →
      IsExit ends s c γ β W x₂ g₂ m₂ → x₁ m₁ = x₂ m₂)
    {x : ℕ → V} {g : ℕ → ι} {m : ℕ} (hE : IsExit ends s c γ β W x g m) : False := by
  have hne : zγ ≠ vβ := fun h => hzβ (h ▸ hvβ)
  have hvγ : ¬ Misses ends s c vβ γ := fun h => hel vβ hvW zγ hzW hne.symm γ h hzγ
  have inW : ∀ v ∈ W, MissAB ends s c γ β v → v = zγ ∨ v = vβ := by
    intro v hv hm
    rcases hm with hm | hm
    · left
      by_contra hvz
      exact hel v hv zγ hzW hvz γ hm hzγ
    · right
      by_contra hvz
      exact hel v hv vβ hvW hvz β hm hvβ
  set a := x m with ha
  have haW : a ∉ W := hE.out m hE.one_le le_rfl
  have hra : (kempeGraph ends s c γ β).Reachable (x 0) a := hE.path.reachable m le_rfl
  have uniq : ∀ {w v : V}, (kempeGraph ends s c γ β).Reachable w v → v ∈ W → w ∉ W →
      MissAB ends s c γ β w → w = a := by
    intro w v hr hv hw hwm
    obtain ⟨x', g', m', hE', hxm⟩ := exists_exit_of_reachable hr hv hw hwm
    rw [← hxm]
    exact hI _ _ _ _ _ _ hE' hE
  obtain ⟨hi, hI', hcol⟩ := hE.last_edge
  obtain ⟨z₂, hz₂a, hz₂m, hrz₂⟩ := exists_other_end hc hloop hγβ hE.last hi hI' hcol
  by_cases hz₂W : z₂ ∈ W
  ·
    have core : ∀ u ∈ W, u ≠ z₂ → MissAB ends s c γ β u →
        (∃ i ∈ s, Incident ends i u ∧ (c i = γ ∨ c i = β)) → False := by
      rintro u hu huz hum ⟨i, hi', hIu, hcu⟩
      have hua : a ≠ u := fun h => haW (h ▸ hu)
      obtain ⟨wu, hwu, hwum, hru⟩ := exists_other_end hc hloop hγβ hum hi' hIu hcu
      have hrau : (kempeGraph ends s c γ β).Reachable a u := by
        by_cases hwuW : wu ∈ W
        · have : wu = z₂ := by
            rcases inW wu hwuW hwum with h | h <;> rcases inW u hu hum with h' | h' <;>
              rcases inW z₂ hz₂W hz₂m with h'' | h'' <;>
              first
                | exact absurd (h.trans h'.symm) hwu
                | exact absurd (h'.trans h''.symm) huz
                | exact h.trans h''.symm
          rw [this] at hru
          exact hrz₂.trans hru.symm
        · have : wu = a := uniq hru.symm hu hwuW hwum
          rw [this] at hru
          exact hru.symm
      exact not_three_missing_in_chain hc hz₂a.symm hua huz.symm hE.last hz₂m hum hrz₂ hrau
    rcases inW z₂ hz₂W hz₂m with h | h
    ·
      have hγedge : ∃ i ∈ s, Incident ends i vβ ∧ c i = γ := by
        have h' := hvγ
        unfold Misses at h'
        push Not at h'
        exact h'
      obtain ⟨i, hi', hIu, hcu⟩ := hγedge
      exact core vβ hvW (fun h' => hne (h.symm.trans h'.symm)) (Or.inr hvβ)
        ⟨i, hi', hIu, Or.inl hcu⟩
    ·
      have hβedge : ∃ i ∈ s, Incident ends i zγ ∧ c i = β := by
        have h' := hzβ
        unfold Misses at h'
        push Not at h'
        exact h'
      obtain ⟨i, hi', hIu, hcu⟩ := hβedge
      exact core zγ hzW (fun h' => hne (h'.trans h)) (Or.inl hzγ) ⟨i, hi', hIu, Or.inr hcu⟩
  ·
    exact hz₂a (uniq (hrz₂.symm.trans hra.symm) hE.start hz₂W hz₂m)
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {B : Finset V} {y y' : ℕ → V} {f f' : ℕ → ι} {Dn : Finset (Fin k)}
  {G : Fin k → Finset (Fin k)} {α₀ γ : Fin k} {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)}
  {q P : ℕ}
def FirstE (c : ι → Fin k) (δn : Fin k) (wm : V) (y : ℕ → V) (f : ℕ → ι) (P : ℕ) : Prop :=
  1 ≤ P → y 1 = wm ∧ c (f 1) = δn
def StmtA [Fintype ι] (ends : ι → V × V) (s : Finset ι) (e : ι) (k n M q : ℕ) : Prop :=
  ∀ (c : ι → Fin k) (α₀ γ : Fin k) (δ : ℕ → Fin k) (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ)
    (y : ℕ → V) (f : ℕ → ι) (pb : ℕ → ℕ) (Γ : ℕ → Fin k → Finset (Fin k)) (P : ℕ), m ≤ M →
    Base ends s c e α₀ γ δ n L w m →
    IsHier ends s c α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ q P →
    FirstE c (δ n) (w m) y f P → Elementary ends s c (TV (L m) y P)
def StmtI [Fintype ι] (ends : ι → V × V) (s : Finset ι) (e : ι) (k n M j : ℕ) : Prop :=
  ∀ (c : ι → Fin k) (α₀ γ : Fin k) (δ : ℕ → Fin k) (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ)
    (y : ℕ → V) (f : ℕ → ι) (pb : ℕ → ℕ) (Γ : ℕ → Fin k → Finset (Fin k)), m ≤ M →
    Base ends s c e α₀ γ δ n L w m →
    IsLow ends s c α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ j →
    FirstE c (δ n) (w m) y f (pb j) → ∀ α β : Fin k, α ≠ α₀ →
    (∃ v ∈ TV (L m) y (pb j), Misses ends s c v α) →
    (∀ g ∈ s, IsBoundary ends (TV (L m) y (pb j)) g → c g ≠ α) →
    ∀ (x₁ x₂ : ℕ → V) (g₁ g₂ : ℕ → ι) (m₁ m₂ : ℕ),
      IsExit ends s c α β (TV (L m) y (pb j)) x₁ g₁ m₁ →
      IsExit ends s c α β (TV (L m) y (pb j)) x₂ g₂ m₂ → x₁ m₁ = x₂ m₂
theorem IsLvl.ends_mem {a b : ℕ} (h : IsLvl ends s c α₀ γ Dn B y f a b G) {i : ℕ} (hai : a < i)
    (hib : i ≤ b) : (ends (f i)).1 ∈ TV B y b ∧ (ends (f i)).2 ∈ TV B y b := by
  obtain ⟨u, hu, hJ⟩ := h.joins i hai hib
  have hy : y i ∈ TV B y b := mem_TV_self (by omega) hib
  have hu' : u ∈ TV B y b := TV_mono (by omega) hu
  rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact ⟨e1 ▸ hy, e2 ▸ hu'⟩
  · exact ⟨e1 ▸ hu', e2 ▸ hy⟩
theorem IsLow.exists_lvl {i : ℕ} (h1 : 1 ≤ i) :
    ∀ q, IsLow ends s c α₀ γ Dn B y f pb Γ q → i ≤ pb q →
      ∃ j < q, pb j < i ∧ i ≤ pb (j + 1) := by
  intro q
  induction q with
  | zero =>
    intro h hi
    rw [h.zero] at hi
    omega
  | succ q ih =>
    intro h hi
    by_cases hq : i ≤ pb q
    · obtain ⟨j, hj, h2, h3⟩ := ih (h.mono (Nat.le_succ q)) hq
      exact ⟨j, by omega, h2, h3⟩
    · exact ⟨q, Nat.lt_succ_self q, by omega, hi⟩
theorem IsLow.edge_mem (h : IsLow ends s c α₀ γ Dn B y f pb Γ q) {i : ℕ} (h1 : 1 ≤ i)
    (hi : i ≤ pb q) : f i ∈ s := by
  obtain ⟨j, hj, h2, h3⟩ := IsLow.exists_lvl h1 q h hi
  exact (h.lvl j hj).mem i h2 h3
theorem IsLow.ends_mem (h : IsLow ends s c α₀ γ Dn B y f pb Γ q) {i : ℕ} (h1 : 1 ≤ i)
    (hi : i ≤ pb q) : (ends (f i)).1 ∈ TV B y (pb q) ∧ (ends (f i)).2 ∈ TV B y (pb q) := by
  obtain ⟨j, hj, h2, h3⟩ := IsLow.exists_lvl h1 q h hi
  obtain ⟨e1, e2⟩ := (h.lvl j hj).ends_mem h2 h3
  have hsub : TV B y (pb (j + 1)) ⊆ TV B y (pb q) :=
    TV_mono (h.pb_mono (i := j + 1) (j := q) (by omega) le_rfl)
  exact ⟨hsub e1, hsub e2⟩
theorem IsLow.congr_seq (h : IsLow ends s c α₀ γ Dn B y f pb Γ q)
    (hy : ∀ j, 1 ≤ j → j ≤ pb q → y' j = y j) (hf : ∀ j, 1 ≤ j → j ≤ pb q → f' j = f j) :
    IsLow ends s c α₀ γ Dn B y' f' pb Γ q := by
  have hTV : ∀ i ≤ pb q, TV B y' i = TV B y i := fun i hi =>
    TV_congr fun j h1 h2 => hy j h1 (by omega)
  have hpb : ∀ j ≤ q, pb j ≤ pb q := fun j hj => h.pb_mono hj le_rfl
  refine ⟨h.zero, h.lt, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · exact (h.lvl j hj).congr_seq (fun i h1 h2 => hy i h1 (h2.trans (hpb (j + 1) (by omega))))
      (fun i h1 h2 => hf i h1 (h2.trans (hpb (j + 1) (by omega))))
  · rw [hTV _ (hpb (j + 1) (by omega))]; exact h.closed j hj
  · rw [hTV _ (hpb j (by omega)), hTV _ (hpb (j + 1) (by omega))]; exact h.fresh j hj
theorem IsHier.isLow_of (h : IsHier ends s c α₀ γ Dn B y f pb Γ q P) {pb' : ℕ → ℕ}
    (h1 : ∀ i ≤ q, pb' i = pb i) (h2 : pb' (q + 1) = P) (hlt : pb q < P)
    (hcl : GClosed ends s c Dn (Γ q) (TV B y P)) :
    IsLow ends s c α₀ γ Dn B y f pb' Γ (q + 1) := by
  refine ⟨by rw [h1 0 (Nat.zero_le _)]; exact h.low.zero, fun j hj => ?_, fun j hj => ?_,
    fun j hj => ?_, fun j hj => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj'
    · rw [h1 j (by omega), h1 (j + 1) (by omega)]; exact h.low.lt j hj'
    · rw [hj', h1 q le_rfl, h2]; exact hlt
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj'
    · rw [h1 j (by omega), h1 (j + 1) (by omega)]; exact h.low.lvl j hj'
    · rw [hj', h1 q le_rfl, h2]; exact h.top
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj'
    · rw [h1 (j + 1) (by omega)]; exact h.low.closed j hj'
    · rw [hj', h2]; exact hcl
  · rw [h1 j (by omega), h1 (j + 1) (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj'
    · exact h.low.fresh j hj'
    · exact h.fresh j hj'
theorem IsHier.isLow_update (h : IsHier ends s c α₀ γ Dn B y f pb Γ q P) (hlt : pb q < P)
    (hcl : GClosed ends s c Dn (Γ q) (TV B y P)) :
    IsLow ends s c α₀ γ Dn B y f (fun i => if i = q + 1 then P else pb i) Γ (q + 1) :=
  h.isLow_of (fun i hi => if_neg (by omega)) (if_pos rfl) hlt hcl
omit [Fintype V] in
theorem kempeClosed_of_colClosed {T : Finset V} {p q : Fin k}
    (hp : ∀ g ∈ s, IsBoundary ends T g → c g ≠ p)
    (hq : ∀ g ∈ s, IsBoundary ends T g → c g ≠ q) :
    KempeClosed ends s c p q {v | v ∈ T} := by
  intro i hi hcol
  have h := kempeClosed_compl_of_colClosed hp hq i hi hcol
  exact not_iff_not.mp h
omit [Fintype V] in
theorem IsExit.symm {α β : Fin k} {X : Finset V} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hE : IsExit ends s c α β X x g m) : IsExit ends s c β α X x g m :=
  ⟨hE.one_le, hE.path.symm, hE.start, hE.out, hE.last.symm⟩
omit [Fintype V] in
theorem IsExit.disjoint_of_ne_end (hc : ProperOn ends s c) {α β : Fin k} {X : Finset V}
    {x₁ x₂ : ℕ → V} {g₁ g₂ : ℕ → ι} {m₁ m₂ : ℕ} (hE₁ : IsExit ends s c α β X x₁ g₁ m₁)
    (hE₂ : IsExit ends s c α β X x₂ g₂ m₂) (h0 : MissAB ends s c α β (x₂ 0))
    (hne : x₁ m₁ ≠ x₂ m₂) : ∀ l ≤ m₁, x₁ l ∉ pathSet x₂ m₂ := by
  have hK := hE₂.path.kempeClosed hc hE₂.one_le h0 hE₂.last
  intro l hl hmem
  have h1 : x₁ m₁ ∈ pathSet x₂ m₂ :=
    (hE₁.path.mem_iff_of_closed hK m₁ le_rfl).mpr ((hE₁.path.mem_iff_of_closed hK l hl).mp hmem)
  obtain ⟨l', hl', heq⟩ := mem_pathSet.mp h1
  rcases Nat.eq_zero_or_pos l' with rfl | hpos
  · exact hE₁.out m₁ hE₁.one_le le_rfl (heq ▸ hE₂.start)
  · rcases Nat.eq_or_lt_of_le hl' with rfl | hlt
    · exact hne heq.symm
    · exact hE₂.path.not_missAB hc hpos (by omega) (heq ▸ hE₁.last)
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {B : Finset V} {y : ℕ → V} {f : ℕ → ι} {Dn : Finset (Fin k)}
  {α₀ γ : Fin k} {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
theorem exists_path_from (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {α β : Fin k} (hαβ : α ≠ β) {z : V} (hz : MissAB ends s c α β z) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hiz : Incident ends i₀ z) (hcol₀ : c i₀ = α ∨ c i₀ = β) :
    ∃ (x : ℕ → V) (g : ℕ → ι) (m : ℕ), 1 ≤ m ∧ IsChainPath ends s c α β x g m ∧ x 0 = z ∧
      MissAB ends s c α β (x m) := by
  obtain ⟨x, g, m, hm1, hP, hx0, hmax⟩ := exists_maxChainPath hloop hi₀ hiz hcol₀
  exact ⟨x, g, m, hm1, hP, hx0, hP.end_missAB hc hloop hαβ hm1 (hx0 ▸ hz) hmax⟩
theorem chain_avoids_of_uniq [Fintype ι] (hc : ProperOn ends s c)
    (hloop : ∀ i, (ends i).1 ≠ (ends i).2) {W : Finset V} (hel : Elementary ends s c W)
    {α β : Fin k} (hαβ : α ≠ β) {u : V} (huW : u ∈ W) (huα : Misses ends s c u α)
    (hI : ∀ (x₁ x₂ : ℕ → V) (g₁ g₂ : ℕ → ι) (m₁ m₂ : ℕ), IsExit ends s c α β W x₁ g₁ m₁ →
      IsExit ends s c α β W x₂ g₂ m₂ → x₁ m₁ = x₂ m₂)
    {a : V} (haW : a ∉ W) (ham : MissAB ends s c α β a)
    (hua : ¬ (kempeGraph ends s c α β).Reachable a u) :
    ∀ t ∈ W, ¬ (kempeGraph ends s c α β).Reachable a t := by
  intro t ht hr
  obtain ⟨x, g, m, hE, hxm⟩ := exists_exit_of_reachable hr ht haW ham
  have uniq : ∀ {w v : V}, (kempeGraph ends s c α β).Reachable w v → v ∈ W → w ∉ W →
      MissAB ends s c α β w → w = a := by
    intro w v hr' hv hw hwm
    obtain ⟨x', g', m', hE', hxm'⟩ := exists_exit_of_reachable hr' hv hw hwm
    rw [← hxm', ← hxm]
    exact hI _ _ _ _ _ _ hE' hE
  obtain ⟨hi, hI', hcol⟩ := hE.last_edge
  rw [hxm] at hI'
  obtain ⟨z₂, hz₂a, hz₂m, hrz₂⟩ := exists_other_end hc hloop hαβ ham hi hI' hcol
  by_cases hz₂W : z₂ ∈ W
  · rcases hz₂m with hz₂α | hz₂β
    ·
      have : z₂ = u := by
        by_contra hne
        exact hel z₂ hz₂W u huW hne α hz₂α huα
      exact hua (this ▸ hrz₂)
    · have hz₂u : z₂ ≠ u := fun h => hua (h ▸ hrz₂)
      have huβ : ¬ Misses ends s c u β := fun h => hel z₂ hz₂W u huW hz₂u β hz₂β h
      have hβedge : ∃ i ∈ s, Incident ends i u ∧ c i = β := by
        unfold Misses at huβ
        push Not at huβ
        exact huβ
      obtain ⟨i, hi', hIu, hcu⟩ := hβedge
      obtain ⟨wu, hwu, hwum, hru⟩ :=
        exists_other_end hc hloop hαβ (Or.inl huα) hi' hIu (Or.inr hcu)
      by_cases hwuW : wu ∈ W
      · rcases hwum with h | h
        · exact hwu (by
            by_contra hne
            exact hel wu hwuW u huW hne α h huα)
        · have : wu = z₂ := by
            by_contra hne
            exact hel wu hwuW z₂ hz₂W hne β h hz₂β
          rw [this] at hru
          exact hua (hrz₂.trans hru.symm)
      · have : wu = a := uniq hru.symm huW hwuW hwum
        rw [this] at hru
        exact hua hru.symm
  · exact hz₂a (uniq (hrz₂.symm.trans hr) ht hz₂W hz₂m)
theorem IsHier.kempe_top {α β : Fin k} {C : Set V}
    (H : IsHier ends s c α₀ γ Dn B y f pb Γ q P) (hK : KempeClosed ends s c α β C)
    (hqP : pb q < P)
    (hLow : IsLow ends s (kempeSwap ends c α β C) α₀ γ Dn B y f pb Γ q)
    (hm : ∀ v ∈ TV B y (P - 1), v ∈ C → ¬ Misses ends s c v α ∧ ¬ Misses ends s c v β)
    {i₀ : ℕ} (hi₀ : pb q ≤ i₀)
    (hu : i₀ < P → ∃ u ∈ TV B y i₀, Misses ends s c u α)
    (hw : i₀ < P → ∃ w ∈ TV B y i₀, Misses ends s c w β)
    (hun : ∀ i, pb q < i → i ≤ i₀ → kempeSwap ends c α β C (f i) = c (f i))
    (hΓ : i₀ < P → ∀ x, (x = α ∨ x = β) → ∀ d, Dang ends s c Dn (TV B y (pb q)) d →
      x ∈ Γ q d → ∃ v ∈ TV B y i₀, Misses ends s c v d) :
    IsHier ends s (kempeSwap ends c α β C) α₀ γ Dn B y f pb Γ q P := by
  have hm' : ∀ v ∈ TV B y (P - 1), ∀ d,
      Misses ends s (kempeSwap ends c α β C) v d ↔ Misses ends s c v d :=
    fun v hv d => misses_kempeSwap_of_clean hK (hm v hv) d
  have hTVq : TV B y (pb q) ⊆ TV B y (P - 1) := TV_mono (by omega)
  have hmq : ∀ v ∈ TV B y (pb q), ∀ d,
      Misses ends s (kempeSwap ends c α β C) v d ↔ Misses ends s c v d :=
    fun v hv d => hm' v (hTVq hv) d
  have hD : ∀ d, Dang ends s (kempeSwap ends c α β C) Dn (TV B y (pb q)) d ↔
      Dang ends s c Dn (TV B y (pb q)) d := fun d => dang_congr hmq
  have htop := H.top
  have hchg : ∀ i, pb q < i → i ≤ P → kempeSwap ends c α β C (f i) ≠ c (f i) →
      i₀ < i ∧ (kempeSwap ends c α β C (f i) = α ∨ kempeSwap ends c α β C (f i) = β) := by
    intro i hai hib hne
    obtain ⟨-, hcol', -⟩ := kempeSwap_ne_cases hne
    refine ⟨?_, hcol'⟩
    by_contra hle
    push Not at hle
    exact hne (hun i hai hle)
  refine ⟨hLow, ⟨htop.le, ?_, ?_, ?_, htop.mem, htop.new, htop.joins, ?_, ?_⟩, ?_⟩
  · intro d hd x hx
    obtain ⟨h1, h2, v, hv, hmv⟩ := htop.gsub d ((hD d).mp hd) x hx
    exact ⟨h1, h2, v, hv, (hmq v hv x).mpr hmv⟩
  · exact fun d hd => htop.gcard d ((hD d).mp hd)
  · exact fun d d' hd hd' => htop.gdisj d d' ((hD d).mp hd) ((hD d').mp hd')
  · intro i hai hib h2
    by_cases hch : kempeSwap ends c α β C (f i) = c (f i)
    · obtain ⟨v, hv, hmv⟩ := htop.taa i hai hib h2
      rw [hch]
      exact ⟨v, hv, (hm' v (TV_mono (by omega) hv) _).mpr hmv⟩
    · obtain ⟨hi, hcol⟩ := hchg i hai hib hch
      rcases hcol with h | h
      · obtain ⟨u, huT, huα⟩ := hu (by omega)
        rw [h]
        exact ⟨u, TV_mono (by omega) huT, (hm' u (TV_mono (by omega) huT) α).mpr huα⟩
      · obtain ⟨w, hwT, hwβ⟩ := hw (by omega)
        rw [h]
        exact ⟨w, TV_mono (by omega) hwT, (hm' w (TV_mono (by omega) hwT) β).mpr hwβ⟩
  · intro i hai hib d hd hG
    have hd' := (hD d).mp hd
    by_cases hch : kempeSwap ends c α β C (f i) = c (f i)
    · rw [hch] at hG
      obtain ⟨v, hv, hmv⟩ := htop.use i hai hib d hd' hG
      exact ⟨v, hv, (hm' v (TV_mono (by omega) hv) _).mpr hmv⟩
    · obtain ⟨hi, hcol⟩ := hchg i hai hib hch
      have hx : kempeSwap ends c α β C (f i) = α ∨ kempeSwap ends c α β C (f i) = β := hcol
      obtain ⟨v, hv, hmv⟩ := hΓ (by omega) _ hx d hd' hG
      exact ⟨v, TV_mono (by omega) hv, (hm' v (TV_mono (by omega) hv) d).mpr hmv⟩
  · intro j hj
    have hpb : pb j ≤ pb q := hLow.pb_mono (i := j) (j := q) (by omega) le_rfl
    have h1 : pb (j + 1) = pb q := by rw [hj]
    exact (H.fresh j hj).congr (TV_mono (by rw [h1]; exact hpb))
      (fun v hv d => hmq v (h1 ▸ hv) d)
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
omit [Fintype ι] in
theorem card_TV_of_new {B : Finset V} :
    ∀ t, (∀ i, 1 ≤ i → i ≤ t → y i ∉ TV B y (i - 1)) → (TV B y t).card = B.card + t := by
  intro t
  induction t with
  | zero => intro _; rw [TV_zero]; rfl
  | succ t ih =>
    intro hnew
    have h1 := hnew (t + 1) (by omega) le_rfl
    rw [Nat.add_sub_cancel] at h1
    rw [TV_succ, card_insert_of_notMem h1, ih (fun i h1 h2 => hnew i h1 (by omega))]
    omega
omit [Fintype ι] in
theorem IsHier.new_all {Dn : Finset (Fin k)} {B : Finset V}
    (H : IsHier ends s c α₀ γ Dn B y f pb Γ q P) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ P) :
    y i ∉ TV B y (i - 1) := by
  by_cases hq : i ≤ pb q
  · obtain ⟨j, hj, h2, h3⟩ := IsLow.exists_lvl h1 q H.low hq
    exact (H.low.lvl j hj).new i h2 h3
  · exact H.top.new i (by omega) hi
set_option maxHeartbeats 1000000 in
theorem exists_free_colour_hier (G : GSCtx ends s e k n)
    (hB : Base ends s c e α₀ γ δ n L w m)
    (H : IsHier ends s c α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ q P) {t : ℕ}
    (ht : pb q ≤ t) (htP : t ≤ P) (hel : Elementary ends s c (TV (L m) y t))
    (F : Finset (Fin k)) (hF : F.card ≤ 5) :
    ∃ β, (∃ v ∈ TV (L m) y t, Misses ends s c v β) ∧ β ≠ α₀ ∧ β ∉ F ∧
      (∀ i, pb q < i → i ≤ t → c (f i) ≠ β) ∧
      ¬ Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) β ∧
      ∀ d, Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d → β ∈ Γ q d →
        ∃ v ∈ TV (L m) y t, Misses ends s c v d := by
  set Dn := (range (n + 1)).image δ with hDn
  have hcardTV : (TV (L m) y t).card = (L m).card + t :=
    card_TV_of_new t fun i h1 h2 => H.new_all h1 (h2.trans htP)
  have hst := card_stage_nondeg G.hloop G.hdeg G.hno G.he G.hNB hB.proper hB.miss hB.seven
    hB.nd n le_rfl
  have hLcard : 7 + 2 * n ≤ (L m).card := hst.trans (card_le_card hB.stage_sub)
  have hends : endsSet ends e ⊆ TV (L m) y t :=
    (endsSet_subset_stage (ends := ends) (s := s) (c := c) (e := e) (α₀ := α₀) (δ := δ) n).trans
      (hB.stage_sub.trans (base_subset_TV _))
  have hA : 9 + 2 * n + t ≤ (missSet ends s c (TV (L m) y t)).card := by
    have := card_missSet_ge G.hloop G.hdeg G.he hel hends
    omega
  set used : Finset (Fin k) := (Icc (pb q + 1) t).image fun i => c (f i) with hused_def
  have hused : used.card ≤ t - pb q := by
    refine card_image_le.trans ?_
    rw [Nat.card_Icc]; omega
  set bad : Fin k → Finset (Fin k) :=
    fun d => if (∃ v ∈ TV (L m) y t, Misses ends s c v d) then {d} else Γ q d with hbad_def
  set DD := Dn.filter fun d => Dang ends s c Dn (TV (L m) y (pb q)) d with hDD
  have hbad : ∀ d ∈ DD, (bad d).card ≤ 2 := by
    intro d hd
    by_cases hmiss : ∃ v ∈ TV (L m) y t, Misses ends s c v d
    · have : bad d = {d} := if_pos hmiss
      rw [this, card_singleton]; omega
    · have : bad d = Γ q d := if_neg hmiss
      rw [this]
      exact (H.top.gcard d (mem_filter.mp hd).2).le
  have hDcard : Dn.card ≤ n + 1 := by
    have := card_image_le (s := range (n + 1)) (f := δ)
    rwa [card_range] at this
  have hBadD : (DD.biUnion bad).card ≤ 2 * (n + 1) := by
    refine card_biUnion_le.trans ?_
    have h1 : ∑ d ∈ DD, (bad d).card ≤ ∑ _d ∈ DD, 2 := Finset.sum_le_sum hbad
    have h2 : ∑ _d ∈ DD, 2 = DD.card * 2 := by rw [sum_const, smul_eq_mul]
    have h3 : DD.card ≤ Dn.card := card_filter_le _ _
    omega
  have hR : (insert α₀ (F ∪ used ∪ DD.biUnion bad)).card <
      (missSet ends s c (TV (L m) y t)).card := by
    have h1 := card_insert_le α₀ (F ∪ used ∪ DD.biUnion bad)
    have h2 := card_union_le (F ∪ used) (DD.biUnion bad)
    have h3 := card_union_le F used
    omega
  obtain ⟨β, hβA, hβR⟩ := exists_mem_notMem_of_card_lt_card hR
  have hβmiss := mem_missSet.mp hβA
  refine ⟨β, hβmiss, fun h => hβR (h ▸ mem_insert_self _ _),
    fun h => hβR (mem_insert_of_mem (mem_union_left _ (mem_union_left _ h))),
    fun i h1 h2 hc => hβR (mem_insert_of_mem (mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨i, mem_Icc.mpr ⟨by omega, h2⟩, hc⟩)))), fun hD => ?_, fun d hd hβΓ => ?_⟩
  · refine hβR (mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr
      ⟨β, mem_filter.mpr ⟨hD.1, hD⟩, ?_⟩)))
    have : bad β = {β} := if_pos hβmiss
    rw [this]; exact mem_singleton_self _
  · by_contra hno
    refine hβR (mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr
      ⟨d, mem_filter.mpr ⟨hd.1, hd⟩, ?_⟩)))
    have : bad d = Γ q d := if_neg hno
    rw [this]; exact hβΓ
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
omit [DecidableEq V] [Fintype V] [Fintype ι] in
theorem kempeSwap_comm (c : ι → Fin k) (a b : Fin k) (C : Set V) :
    kempeSwap ends c b a C = kempeSwap ends c a b C := by
  funext i
  by_cases h : c i = a ∨ c i = b
  · rw [kempeSwap_mem_or (Or.symm h), kempeSwap_mem_or h, Equiv.swap_comm]
  · rw [kempeSwap_of_not h, kempeSwap_of_not (fun h' => h (Or.symm h'))]
omit [Fintype ι] in
theorem IsHier.joins_all {Dn : Finset (Fin k)} {B : Finset V}
    (H : IsHier ends s c α₀ γ Dn B y f pb Γ q P) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ P) :
    f i ∈ s ∧ ∃ u ∈ TV B y (i - 1), Joins ends (f i) (y i) u := by
  by_cases hq : i ≤ pb q
  · obtain ⟨j, hj, h2, h3⟩ := IsLow.exists_lvl h1 q H.low hq
    exact ⟨(H.low.lvl j hj).mem i h2 h3, (H.low.lvl j hj).joins i h2 h3⟩
  · exact ⟨H.top.mem i (by omega) hi, H.top.joins i (by omega) hi⟩
omit [Fintype ι] in
theorem IsHier.taa_all {Dn : Finset (Fin k)} {B : Finset V}
    (H : IsHier ends s c α₀ γ Dn B y f pb Γ q P) {i : ℕ} (h2 : 2 ≤ i) (hi : i ≤ P) :
    ∃ v ∈ TV B y (i - 1), Misses ends s c v (c (f i)) := by
  by_cases hq : i ≤ pb q
  · obtain ⟨j, hj, h2', h3⟩ := IsLow.exists_lvl (by omega : 1 ≤ i) q H.low hq
    exact (H.low.lvl j hj).taa i h2' h3 h2
  · exact H.top.taa i (by omega) hi h2
structure AState (ends : ι → V × V) (s : Finset ι) (e : ι) (n : ℕ) (c : ι → Fin k)
    (α₀ γ : Fin k) (δ : ℕ → Fin k) (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ) (y : ℕ → V)
    (f : ℕ → ι) (pb : ℕ → ℕ) (Γ : ℕ → Fin k → Finset (Fin k)) (q P : ℕ) : Prop where
  base : Base ends s c e α₀ γ δ n L w m
  hier : IsHier ends s c α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ q P
  first : FirstE c (δ n) (w m) y f P
  lt : pb q < P
  el : Elementary ends s c (TV (L m) y (P - 1))
set_option maxHeartbeats 2000000 in
theorem AState.swap_out (G : GSCtx ends s e k n)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) {a b : Fin k} (hab : a ≠ b)
    {X : ℕ → V} {Xg : ℕ → ι} {MX : ℕ} (hX : IsChainPath ends s c a b X Xg MX)
    (hM1 : 1 ≤ MX) (hX0 : MissAB ends s c a b (X 0)) (hXM : MissAB ends s c a b (X MX))
    (hm : ∀ v ∈ TV (L m) y (P - 1), v ∈ pathSet X MX →
      ¬ Misses ends s c v a ∧ ¬ Misses ends s c v b)
    {i₀ : ℕ} (hi₀ : pb q ≤ i₀)
    (hu : i₀ < P → ∃ u ∈ TV (L m) y i₀, Misses ends s c u a)
    (hw : i₀ < P → ∃ u ∈ TV (L m) y i₀, Misses ends s c u b)
    (hun : ∀ i, pb q < i → i ≤ i₀ → kempeSwap ends c a b (pathSet X MX) (f i) = c (f i))
    (hΓ : i₀ < P → ∀ x, (x = a ∨ x = b) → ∀ d,
      Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d → x ∈ Γ q d →
      ∃ v ∈ TV (L m) y i₀, Misses ends s c v d)
    {r : ℕ} (hr : r ≤ q) {x : Fin k} (hx : x = a ∨ x = b) (hxα₀ : x ≠ α₀)
    (hxU : ∃ v ∈ TV (L m) y (pb r), Misses ends s c v x)
    (hdisj : ∀ l ≤ MX, X l ∉ TV (L m) y (pb r))
    (hres : ∀ j, r ≤ j → j < q → ∀ z, (z = a ∨ z = b) →
      (∃ v ∈ TV (L m) y (pb (j + 1)), Misses ends s c v z) →
      GamOf ends s c ((range (n + 1)).image δ) (Γ j) (TV (L m) y (pb (j + 1))) z)
    (hunlow : ∀ i, pb r < i → i ≤ pb q →
      kempeSwap ends c a b (pathSet X MX) (f i) = c (f i)) :
    AState ends s e n (kempeSwap ends c a b (pathSet X MX)) α₀ γ δ L w m y f pb Γ q P ∧
      ∀ v ∈ TV (L m) y (P - 1), ∀ d,
        Misses ends s (kempeSwap ends c a b (pathSet X MX)) v d ↔ Misses ends s c v d := by
  have hK : KempeClosed ends s c a b (pathSet X MX) :=
    hX.kempeClosed S.base.proper hM1 hX0 hXM
  have hLow := S.hier.low
  have hpbr : pb r ≤ pb q := hLow.pb_mono hr le_rfl
  have hUr : TV (L m) y (pb r) ⊆ TV (L m) y (pb q) := TV_mono hpbr
  have hUq : TV (L m) y (pb q) ⊆ TV (L m) y (P - 1) := TV_mono (by have := S.lt; omega)
  have hdisj' : ∀ v ∈ TV (L m) y (pb r), v ∉ pathSet X MX := by
    rintro v hv ⟨l, hl, rfl⟩
    exact hdisj l hl hv
  have hBπ : Base ends s (kempeSwap ends c a b (pathSet X MX)) e α₀ γ δ n L w m := by
    rcases hx with rfl | rfl
    · exact S.base.kempe_path G hLow hr hxα₀ hab hxU hX hM1 hX0 hXM hdisj
    · have h1 := S.base.kempe_path G hLow hr hxα₀ hab.symm hxU hX.symm hM1 hX0.symm hXM.symm
        hdisj
      rwa [kempeSwap_comm] at h1
  have he : ∀ i, 1 ≤ i → i ≤ pb q → kempeSwap ends c a b (pathSet X MX) (f i) = c (f i) := by
    intro i h1 hi
    by_cases hir : i ≤ pb r
    · exact kempeSwap_of_first_notMem (hdisj' _ ((hLow.mono hr).ends_mem h1 hir).1)
    · exact hunlow i (by omega) hi
  have hLowπ : IsLow ends s (kempeSwap ends c a b (pathSet X MX)) α₀ γ
      ((range (n + 1)).image δ) (L m) y f pb Γ q := by
    refine hLow.kempe hK (fun v hv hC => hm v (hUq hv) hC) he (fun j hj => ?_)
    by_cases hjr : j + 1 ≤ r
    · exact Or.inl fun v hv hC =>
        hdisj' v (TV_mono (hLow.pb_mono (i := j + 1) (j := r) hjr hr) hv) hC
    · exact Or.inr (hres j (by omega) hj)
  have hHπ := S.hier.kempe_top hK S.lt hLowπ hm hi₀ hu hw hun hΓ
  have hm' : ∀ v ∈ TV (L m) y (P - 1), ∀ d,
      Misses ends s (kempeSwap ends c a b (pathSet X MX)) v d ↔ Misses ends s c v d :=
    fun v hv d => misses_kempeSwap_of_clean hK (hm v hv) d
  refine ⟨⟨hBπ, hHπ, fun h1 => ?_, S.lt, fun u hu' v hv huv d h1 h2 =>
    S.el u hu' v hv huv d ((hm' u hu' d).mp h1) ((hm' v hv d).mp h2)⟩, hm'⟩
  obtain ⟨hy1, hf1⟩ := S.first h1
  refine ⟨hy1, ?_⟩
  obtain ⟨hmem, u, hu', hJ⟩ := S.hier.joins_all le_rfl h1
  rw [Nat.sub_self, TV_zero] at hu'
  have huP : u ∉ pathSet X MX := hdisj' u (base_subset_TV _ hu')
  have : kempeSwap ends c a b (pathSet X MX) (f 1) = c (f 1) := by
    by_contra hne
    obtain ⟨hcol, -, hC1⟩ := kempeSwap_ne_cases hne
    exact huP ((hK.mem_of_incident hmem hcol hJ.incident_right).mpr hC1)
  rw [this]; exact hf1
set_option maxHeartbeats 2000000 in
theorem AState.swap_through (G : GSCtx ends s e k n)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) {a b : Fin k}
    {X : ℕ → V} {Xg : ℕ → ι} {MX : ℕ} (hX : IsChainPath ends s c a b X Xg MX)
    (hM1 : 1 ≤ MX) (hX0 : MissAB ends s c a b (X 0)) (hXM : MissAB ends s c a b (X MX))
    (hm : ∀ v ∈ TV (L m) y (P - 1), v ∈ pathSet X MX →
      ¬ Misses ends s c v a ∧ ¬ Misses ends s c v b)
    {i₀ : ℕ} (hi₀ : pb q ≤ i₀)
    (hu : i₀ < P → ∃ u ∈ TV (L m) y i₀, Misses ends s c u a)
    (hw : i₀ < P → ∃ u ∈ TV (L m) y i₀, Misses ends s c u b)
    (hun : ∀ i, pb q < i → i ≤ i₀ → kempeSwap ends c a b (pathSet X MX) (f i) = c (f i))
    (hΓ : i₀ < P → ∀ x, (x = a ∨ x = b) → ∀ d,
      Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d → x ∈ Γ q d →
      ∃ v ∈ TV (L m) y i₀, Misses ends s c v d)
    (ha : ∀ v ∈ TV (L m) y (pb q), ¬ Misses ends s c v a)
    (hb : ∀ v ∈ TV (L m) y (pb q), ¬ Misses ends s c v b)
    (haD : ∀ i ≤ n, δ i ≠ a) (hbD : ∀ i ≤ n, δ i ≠ b) :
    AState ends s e n (kempeSwap ends c a b (pathSet X MX)) α₀ γ δ L w m y f pb Γ q P ∧
      ∀ v ∈ TV (L m) y (P - 1), ∀ d,
        Misses ends s (kempeSwap ends c a b (pathSet X MX)) v d ↔ Misses ends s c v d := by
  have hK : KempeClosed ends s c a b (pathSet X MX) :=
    hX.kempeClosed S.base.proper hM1 hX0 hXM
  have hLow := S.hier.low
  have hUq : TV (L m) y (pb q) ⊆ TV (L m) y (P - 1) := TV_mono (by have := S.lt; omega)
  have hBU : L m ⊆ TV (L m) y (pb q) := base_subset_TV _
  have hBπ : Base ends s (kempeSwap ends c a b (pathSet X MX)) e α₀ γ δ n L w m :=
    S.base.kempe_same G hK (fun v hv => ha v (hBU hv)) (fun v hv => hb v (hBU hv)) haD hbD
  have hcol : ∀ i, 1 ≤ i → i ≤ pb q → c (f i) ≠ a ∧ c (f i) ≠ b := by
    intro i h1 hi
    rcases Nat.eq_or_lt_of_le h1 with rfl | h2
    · obtain ⟨-, hf1⟩ := S.first (by have := S.lt; omega)
      rw [hf1]; exact ⟨haD n le_rfl, hbD n le_rfl⟩
    · obtain ⟨v, hv, hmv⟩ := S.hier.taa_all (by omega : 2 ≤ i) (by have := S.lt; omega)
      have hvU : v ∈ TV (L m) y (pb q) := TV_mono (by omega) hv
      exact ⟨fun h => ha v hvU (h ▸ hmv), fun h => hb v hvU (h ▸ hmv)⟩
  have he : ∀ i, 1 ≤ i → i ≤ pb q → kempeSwap ends c a b (pathSet X MX) (f i) = c (f i) :=
    fun i h1 hi => kempeSwap_eq_of_ne (hcol i h1 hi).1 (hcol i h1 hi).2
  have hLowπ : IsLow ends s (kempeSwap ends c a b (pathSet X MX)) α₀ γ
      ((range (n + 1)).image δ) (L m) y f pb Γ q := by
    refine hLow.kempe hK (fun v hv hC => hm v (hUq hv) hC) he (fun j hj => Or.inr ?_)
    rintro z (rfl | rfl) ⟨v, hv, hmv⟩
    · exact absurd hmv (ha v (TV_mono (hLow.pb_mono (i := j + 1) (j := q) (by omega) le_rfl) hv))
    · exact absurd hmv (hb v (TV_mono (hLow.pb_mono (i := j + 1) (j := q) (by omega) le_rfl) hv))
  have hHπ := S.hier.kempe_top hK S.lt hLowπ hm hi₀ hu hw hun hΓ
  have hm' : ∀ v ∈ TV (L m) y (P - 1), ∀ d,
      Misses ends s (kempeSwap ends c a b (pathSet X MX)) v d ↔ Misses ends s c v d :=
    fun v hv d => misses_kempeSwap_of_clean hK (hm v hv) d
  refine ⟨⟨hBπ, hHπ, fun h1 => ?_, S.lt, fun u hu' v hv huv d h1 h2 =>
    S.el u hu' v hv huv d ((hm' u hu' d).mp h1) ((hm' v hv d).mp h2)⟩, hm'⟩
  obtain ⟨hy1, hf1⟩ := S.first h1
  refine ⟨hy1, ?_⟩
  have : kempeSwap ends c a b (pathSet X MX) (f 1) = c (f 1) :=
    kempeSwap_eq_of_ne (by rw [hf1]; exact haD n le_rfl) (by rw [hf1]; exact hbD n le_rfl)
  rw [this]; exact hf1
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)}
set_option maxHeartbeats 4000000 in
theorem hier_step (G : GSCtx ends s e k n) {M j : ℕ} (hA : StmtA ends s e k n M j)
    (hmM : m ≤ M) (hB : Base ends s c e α₀ γ δ n L w m)
    (hLow : IsLow ends s c α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ (j + 1))
    (hF : FirstE c (δ n) (w m) y f (pb (j + 1))) {α β η : Fin k}
    (hclα : ∀ g ∈ s, IsBoundary ends (TV (L m) y (pb (j + 1))) g → c g ≠ α)
    {x₁ x₂ : ℕ → V} {g₁ g₂ : ℕ → ι} {m₁ m₂ : ℕ}
    (hE₁ : IsExit ends s c α β (TV (L m) y (pb (j + 1))) x₁ g₁ m₁)
    (hE₂ : IsExit ends s c α β (TV (L m) y (pb (j + 1))) x₂ g₂ m₂) (hne : x₁ m₁ ≠ x₂ m₂)
    {t₂ : ℕ} (ht₂ : pb j < t₂) (ht₂' : t₂ ≤ pb (j + 1)) (hx₂ : x₂ 0 = y t₂)
    (hx₁ : x₁ 0 ∈ TV (L m) y (t₂ - 1)) (hη : Misses ends s c (y t₂) η)
    {σ : ι → Fin k}
    (hσeq : σ = kempeSwap ends (kempeSwap ends c α η {u | u ∉ TV (L m) y (pb (j + 1))}) η β
      (pathSet x₂ m₂))
    (hσ : Base ends s σ e α₀ γ δ n L w m) :
    (∀ v ∈ TV (L m) y (t₂ - 1), ¬ Misses ends s c v β) ∧
    ∃ (y' : ℕ → V) (f' : ℕ → ι) (P' : ℕ) (y₁ y₂ : ℕ → V) (h₁ h₂ : ℕ → ι) (M₁ M₂ : ℕ),
      (∀ i ≤ t₂, y' i = y i) ∧ t₂ < P' ∧
      IsLow ends s σ α₀ γ ((range (n + 1)).image δ) (L m) y' f'
        (fun i => if i = j + 1 then P' else pb i) Γ (j + 1) ∧
      FirstE σ (δ n) (w m) y' f' P' ∧
      (∀ v ∈ TV (L m) y (t₂ - 1), ∀ d, Misses ends s σ v d ↔ Misses ends s c v d) ∧
      Misses ends s σ (y t₂) β ∧ β ≠ α₀ ∧
      (∀ g ∈ s, IsBoundary ends (TV (L m) y' P') g → σ g ≠ β) ∧
      IsExit ends s σ β η (TV (L m) y' P') y₁ h₁ M₁ ∧
      IsExit ends s σ β η (TV (L m) y' P') y₂ h₂ M₂ ∧ y₁ M₁ ≠ y₂ M₂ ∧
      M₁ + M₂ < m₁ + m₂ ∧ (∃ t, t₂ < t ∧ t ≤ P' ∧ y₁ 0 = y' t) ∧
      y₂ 0 ∉ TV (L m) y (t₂ - 1) := by
  set Dn := (range (n + 1)).image δ with hDn
  set U := TV (L m) y (pb (j + 1)) with hU
  set W := TV (L m) y (pb j) with hW
  have hlvl := hLow.lvl j (Nat.lt_succ_self j)
  have hlt := hLow.lt j (Nat.lt_succ_self j)
  have hWU : W ⊆ U := TV_mono hlt.le
  have helU : Elementary ends s c U :=
    hA c α₀ γ δ L w m y f pb Γ (pb (j + 1)) hmM hB hLow.isHier hF
  have hb2U : y t₂ ∈ U := mem_TV_self (by omega) ht₂'
  have hb2new : y t₂ ∉ TV (L m) y (t₂ - 1) := hlvl.new t₂ ht₂ ht₂'
  have hT2U : TV (L m) y (t₂ - 1) ⊆ U := TV_mono (by omega)
  have hWT2 : W ⊆ TV (L m) y (t₂ - 1) := TV_mono (by omega)
  have hb2W : y t₂ ∉ W := fun h => hb2new (hWT2 h)
  have hBW : L m ⊆ W := base_subset_TV _
  obtain ⟨z₀, hz₀, hz₀α⟩ := hB.exαL
  have hηnotW : ∀ v ∈ W, ¬ Misses ends s c v η := fun v hv hm =>
    helU v (hWU hv) (y t₂) hb2U (fun h' => hb2W (h' ▸ hv)) η hm hη
  have hclη : ∀ g ∈ s, IsBoundary ends U g → c g ≠ η := by
    refine hLow.closed_of_not_gamOf (Nat.lt_succ_self j) ⟨y t₂, hb2U, hη⟩ (fun hG => ?_)
    obtain ⟨-, -, v, hv, hm⟩ := hlvl.gamOf (hG.mono hWU)
    exact hηnotW v hv hm
  have hclα₀ := hLow.closed_α₀ hB.closed hB.exαL (le_refl (j + 1))
  have hfirst₁ : c (g₁ 1) = β := hE₁.first_colour_of hclα
  have hfirst₂ : c (g₂ 1) = β := hE₂.first_colour_of hclα
  have hJ₂ := hE₂.path.joins 1 le_rfl hE₂.one_le
  simp only [Nat.sub_self] at hJ₂
  have hbd₂ : IsBoundary ends U (g₂ 1) :=
    hJ₂.symm.isBoundary hE₂.start (hE₂.out 1 le_rfl hE₂.one_le)
  have hg₂1 := hE₂.path.mem 1 le_rfl hE₂.one_le
  have hαβ : α ≠ β := fun h => hclα _ hg₂1 hbd₂ (hfirst₂.trans h.symm)
  have hηβ : η ≠ β := fun h => hclη _ hg₂1 hbd₂ (hfirst₂.trans h.symm)
  have hβα₀ : β ≠ α₀ := fun h => hclα₀ _ hg₂1 hbd₂ (hfirst₂.trans h)
  have hK₁ : KempeClosed ends s c α η {u | u ∉ U} := kempeClosed_compl_of_colClosed hclα hclη
  set φ := kempeSwap ends c α η {u | u ∉ U} with hφdef
  have hφ : ProperOn ends s φ := hB.proper.kempeSwap hK₁
  have hAφ : AgreeAt ends s c φ U := agreeAt_kempeSwap_of_disjoint hK₁ (fun v hv h => h hv)
  have hE₁φ : IsExit ends s φ η β U x₁ g₁ m₁ := hE₁.swap_compl hK₁ hclα hαβ hηβ
  have hE₂φ : IsExit ends s φ η β U x₂ g₂ m₂ := hE₂.swap_compl hK₁ hclα hαβ hηβ
  have hηφ : Misses ends s φ (x₂ 0) η := by
    rw [hx₂]; exact (hAφ.misses_iff hb2U η).mp hη
  have hK₂ : KempeClosed ends s φ η β (pathSet x₂ m₂) :=
    hE₂φ.path.kempeClosed hφ hE₂φ.one_le (Or.inl hηφ) hE₂φ.last
  subst hσeq
  set σ := kempeSwap ends φ η β (pathSet x₂ m₂) with hσdef
  have hP2U : ∀ v ∈ U, v ∈ pathSet x₂ m₂ → v = y t₂ := by
    rintro v hv ⟨l, hl, rfl⟩
    rcases Nat.eq_zero_or_pos l with rfl | hpos
    · exact hx₂
    · exact absurd hv (hE₂.out l hpos hl)
  have hb2P : y t₂ ∈ pathSet x₂ m₂ := mem_pathSet.mpr ⟨0, Nat.zero_le _, hx₂⟩
  have hmissσout : ∀ v, v ∉ pathSet x₂ m₂ → ∀ d,
      Misses ends s σ v d ↔ Misses ends s φ v d :=
    fun v hv d => misses_kempeSwap_of_notMem_iff hK₂ hv d
  have hmissσ : ∀ v ∈ U, v ≠ y t₂ → ∀ d, Misses ends s σ v d ↔ Misses ends s c v d :=
    fun v hv hne' d => (hmissσout v (fun h => hne' (hP2U v hv h)) d).trans
      (hAφ.misses_iff hv d).symm
  have hσb2β : Misses ends s σ (y t₂) β := by
    have h1 : Misses ends s σ (y t₂) β ↔ Misses ends s φ (y t₂) (Equiv.swap η β β) :=
      misses_kempeSwap_of_mem_iff hK₂ hb2P β
    rw [Equiv.swap_apply_right] at h1
    exact h1.mpr ((hAφ.misses_iff hb2U η).mp hη)
  have hedgeφ : ∀ i, (ends i).1 ∈ U → φ i = c i := fun i h1 =>
    kempeSwap_of_first_notMem (fun h => h h1)
  have hedgeσφ : ∀ i ∈ s, (ends i).1 ∈ U → (ends i).2 ∈ U → σ i = φ i := by
    intro i hi h1 h2
    by_contra hne'
    obtain ⟨hcol, -, hC1⟩ := kempeSwap_ne_cases hne'
    have hC2 := (hK₂ i hi hcol).mp hC1
    exact G.hloop i ((hP2U _ h1 hC1).trans (hP2U _ h2 hC2).symm)
  have htree : ∀ i, 1 ≤ i → i ≤ pb (j + 1) → σ (f i) = c (f i) := by
    intro i h1 hi
    obtain ⟨e1, e2⟩ := hLow.ends_mem h1 hi
    exact (hedgeσφ _ (hLow.edge_mem h1 hi) e1 e2).trans (hedgeφ _ e1)
  have hLowj := hLow.mono (Nat.le_succ j)
  have hLowφ : IsLow ends s φ α₀ γ Dn (L m) y f pb Γ j :=
    hLowj.kempe hK₁ (fun v hv hC => absurd (hWU hv) hC)
      (fun i h1 hi => hedgeφ _ (hLow.ends_mem h1 (hi.trans hlt.le)).1)
      (fun j' hj' => Or.inl fun v hv hC =>
        hC (TV_mono (hLow.pb_mono (i := j' + 1) (j := j + 1) (by omega) le_rfl) hv))
  have hLowσ : IsLow ends s σ α₀ γ Dn (L m) y f pb Γ j :=
    hLowφ.kempe hK₂ (fun v hv hC => absurd ((hP2U v (hWU hv) hC) ▸ hv) hb2W)
      (fun i h1 hi => by
        obtain ⟨e1, e2⟩ := hLow.ends_mem h1 (hi.trans hlt.le)
        exact hedgeσφ _ (hLow.edge_mem h1 (hi.trans hlt.le)) e1 e2)
      (fun j' hj' => Or.inl fun v hv hC => by
        have hvW : v ∈ W :=
          TV_mono (hLowj.pb_mono (i := j' + 1) (j := j) (by omega) le_rfl) hv
        exact hb2W ((hP2U v (hWU hvW) hC) ▸ hvW))
  have hmissT : ∀ v ∈ TV (L m) y (t₂ - 1), ∀ d,
      Misses ends s σ v d ↔ Misses ends s c v d :=
    fun v hv d => hmissσ v (hT2U hv) (fun h => hb2new (h ▸ hv)) d
  have htopσ : IsLvl ends s σ α₀ γ Dn (L m) y f (pb j) t₂ (Γ j) :=
    (hlvl.take (by omega) ht₂').congr (t := t₂ - 1) (by omega) (by omega) hmissT
      (fun i hai hib => htree i (by omega) (by omega))
  have hfreshσ : ∀ j', j' + 1 = j → Fresh ends s σ Dn (Γ j') (Γ (j' + 1))
      (TV (L m) y (pb j')) (TV (L m) y (pb (j' + 1))) := by
    intro j' hj'
    refine (hLow.fresh j' (by omega)).congr (TV_mono (hLow.lt j' (by omega)).le)
      (fun v hv d => hmissT v (TV_mono ?_ hv) d)
    rw [hj']; omega
  have hFσ : FirstE σ (δ n) (w m) y f t₂ := fun _ => by
    obtain ⟨hy1, hf1⟩ := hF (by omega)
    exact ⟨hy1, (htree 1 le_rfl (by omega)).trans hf1⟩
  have hel₂ : Elementary ends s σ (TV (L m) y t₂) :=
    hA σ α₀ γ δ L w m y f pb Γ t₂ hmM hσ ⟨hLowσ, htopσ, hfreshσ⟩ hFσ
  have hβT : ∀ v ∈ TV (L m) y (t₂ - 1), ¬ Misses ends s c v β := fun v hv hm =>
    hel₂ v (TV_mono (by omega) hv) (y t₂) (mem_TV_self (by omega) le_rfl)
      (fun h => hb2new (h ▸ hv)) β ((hmissT v hv β).mpr hm) hσb2β
  refine ⟨hβT, ?_⟩
  have hβnotW : ∀ v ∈ W, ¬ Misses ends s c v β := fun v hv => hβT v (hWT2 hv)
  have hJ₁ := hE₁.path.joins 1 le_rfl hE₁.one_le
  simp only [Nat.sub_self] at hJ₁
  have hg₁1 := hE₁.path.mem 1 le_rfl hE₁.one_le
  have hx₁1U : x₁ 1 ∉ U := hE₁.out 1 le_rfl hE₁.one_le
  have hφg₁ : φ (g₁ 1) = β := by
    have h1 : φ (g₁ 1) = Equiv.swap α η (c (g₁ 1)) :=
      kempeSwap_compl_apply hK₁ hg₁1 (hE₁.path.out_of_tail hE₁.out 1 le_rfl hE₁.one_le)
    rw [hfirst₁, Equiv.swap_apply_of_ne_of_ne hαβ.symm hηβ.symm] at h1
    exact h1
  have hdisj := hE₁φ.disjoint_of_ne_end hφ hE₂φ (Or.inl hηφ) hne
  have hσx₁ : ∀ l, 1 ≤ l → l ≤ m₁ → σ (g₁ l) = φ (g₁ l) := by
    intro l h1 h2
    by_contra hne'
    obtain ⟨hcol, -, hC1⟩ := kempeSwap_ne_cases hne'
    exact hdisj l h2 ((hK₂.mem_of_incident (hE₁.path.mem l h1 h2) hcol
      (hE₁.path.joins l h1 h2).incident_left).mpr hC1)
  have hσg₁ : σ (g₁ 1) = β := (hσx₁ 1 le_rfl hE₁.one_le).trans hφg₁
  have hext := htopσ.extend hg₁1 (v := x₁ 1) (u := x₁ 0)
    (fun h => hx₁1U (TV_mono ht₂' h)) (TV_mono (by omega) hx₁) hJ₁
    (fun _ => ⟨y t₂, mem_TV_self (by omega) le_rfl, by rw [hσg₁]; exact hσb2β⟩)
    (fun d hd hG => by
      exfalso
      rw [hσg₁] at hG
      obtain ⟨-, -, v, hv, hm⟩ := htopσ.gsub d hd β hG
      exact hβnotW v hv ((hmissT v (hWT2 hv) β).mp hm))
  obtain ⟨y', f', P', hP', hagree, hlvl', hcl'⟩ :=
    IsLvl.exists_gclosed (Fintype.card V) _ _ (t₂ + 1) (by omega) (Nat.sub_le _ _) hext
  have hy'y : ∀ i ≤ t₂, y' i = y i := fun i hi =>
    (hagree i (by omega)).1.trans (if_neg (by omega))
  have hf'f : ∀ i ≤ t₂, f' i = f i := fun i hi =>
    (hagree i (by omega)).2.trans (if_neg (by omega))
  have hy'new : y' (t₂ + 1) = x₁ 1 := (hagree (t₂ + 1) le_rfl).1.trans (if_pos rfl)
  have hTV' : ∀ i ≤ t₂, TV (L m) y' i = TV (L m) y i := fun i hi =>
    TV_congr fun j _ h2 => hy'y j (by omega)
  set U' := TV (L m) y' P' with hU'
  have hT2U' : TV (L m) y t₂ ⊆ U' := by
    rw [← hTV' t₂ le_rfl]; exact TV_mono (by omega)
  have hLowσ' : IsLow ends s σ α₀ γ Dn (L m) y' f' pb Γ j :=
    hLowσ.congr_seq (fun i _ h2 => hy'y i (by omega)) (fun i _ h2 => hf'f i (by omega))
  have hfreshσ' : ∀ j', j' + 1 = j → Fresh ends s σ Dn (Γ j') (Γ (j' + 1))
      (TV (L m) y' (pb j')) (TV (L m) y' (pb (j' + 1))) := by
    intro j' hj'
    have h1 := hLow.lt j' (by omega)
    rw [hj'] at h1
    rw [hTV' (pb j') (by omega), hTV' (pb (j' + 1)) (by rw [hj']; omega)]
    exact hfreshσ j' hj'
  have hHier' : IsHier ends s σ α₀ γ Dn (L m) y' f' pb Γ j P' := ⟨hLowσ', hlvl', hfreshσ'⟩
  have hLow' := hHier'.isLow_update (by omega) hcl'
  have hFσ' : FirstE σ (δ n) (w m) y' f' P' := fun _ => by
    obtain ⟨h1, h2⟩ := hFσ (by omega)
    exact ⟨(hy'y 1 (by omega)).trans h1, by rw [hf'f 1 (by omega)]; exact h2⟩
  have helU' : Elementary ends s σ U' :=
    hA σ α₀ γ δ L w m y' f' pb Γ P' hmM hσ hHier' hFσ'
  have hb2U' : y t₂ ∈ U' := hT2U' (mem_TV_self (by omega) le_rfl)
  have hnotG : ∀ x, (∀ v ∈ W, ¬ Misses ends s c v x) → ¬ GamOf ends s σ Dn (Γ j) U' x := by
    intro x hx hG
    have hG' := hG.mono (show TV (L m) y' (pb j) ⊆ U' from TV_mono (by omega))
    obtain ⟨-, -, v, hv, hm⟩ := hlvl'.gamOf hG'
    rw [hTV' (pb j) (by omega)] at hv
    exact hx v hv ((hmissT v (hWT2 hv) x).mp hm)
  have hclβ' : ∀ g ∈ s, IsBoundary ends U' g → σ g ≠ β := by
    intro g hg hb hcg
    have h1 := hcl' g hg hb ⟨y t₂, hb2U', by rw [hcg]; exact hσb2β⟩
    rw [hcg] at h1
    exact hnotG β hβnotW h1
  have hP₁σ : IsChainPath ends s σ η β x₁ g₁ m₁ :=
    hE₁φ.path.of_eq (fun l h1 h2 => (hσx₁ l h1 h2).symm)
  have hP₂σ : IsChainPath ends s σ η β x₂ g₂ m₂ := hE₂φ.path.kempeSwap_same _
  have ha₁σ : MissAB ends s σ η β (x₁ m₁) :=
    hE₁φ.last.imp (hmissσout _ (hdisj m₁ le_rfl) η).mpr (hmissσout _ (hdisj m₁ le_rfl) β).mpr
  have ha₂σ : MissAB ends s σ η β (x₂ m₂) := hE₂φ.last.kempeSwap hK₂
  have hb1U' : x₁ 0 ∈ U' := hT2U' (TV_mono (by omega) hx₁)
  have key : ∀ a, a ∈ U' → a ∉ U → MissAB ends s σ η β a → Misses ends s σ a η := by
    intro a haU' haU hm
    rcases hm with h | h
    · exact h
    · exact absurd hσb2β (helU' a haU' (y t₂) hb2U' (fun h' => haU (h' ▸ hb2U)) β h)
  have ha₁U : x₁ m₁ ∉ U := hE₁.out m₁ hE₁.one_le le_rfl
  have ha₂U : x₂ m₂ ∉ U := hE₂.out m₂ hE₂.one_le le_rfl
  have hout : x₁ m₁ ∉ U' ∧ x₂ m₂ ∉ U' := by
    by_contra hcon
    have hηU' : ∃ v ∈ U', Misses ends s σ v η := by
      by_cases h1 : x₁ m₁ ∈ U'
      · exact ⟨_, h1, key _ h1 ha₁U ha₁σ⟩
      · have h2 : x₂ m₂ ∈ U' := by
          by_contra h2
          exact hcon ⟨h1, h2⟩
        exact ⟨_, h2, key _ h2 ha₂U ha₂σ⟩
    have hclη' : ∀ g ∈ s, IsBoundary ends U' g → σ g ≠ η := by
      intro g hg hb hcg
      have h1 := hcl' g hg hb (by rw [hcg]; exact hηU')
      rw [hcg] at h1
      exact hnotG η hηnotW h1
    have hKU' : KempeClosed ends s σ η β {v | v ∈ U'} := kempeClosed_of_colClosed hclη' hclβ'
    have h1 : x₁ m₁ ∈ U' := (hP₁σ.mem_iff_of_closed hKU' m₁ le_rfl).mpr hb1U'
    have h2 : x₂ m₂ ∈ U' :=
      (hP₂σ.mem_iff_of_closed hKU' m₂ le_rfl).mpr (by rw [hx₂]; exact hb2U')
    exact helU' _ h1 _ h2 hne η (key _ h1 ha₁U ha₁σ) (key _ h2 ha₂U ha₂σ)
  obtain ⟨l₁, hl₁, hl₁U, hl₁last, hL₁⟩ := exists_exit_suffix hP₁σ hb1U' hout.1 ha₁σ
  obtain ⟨l₂, hl₂, hl₂U, hl₂last, hL₂⟩ :=
    exists_exit_suffix hP₂σ (by rw [hx₂]; exact hb2U') hout.2 ha₂σ
  have hx₁1U' : x₁ 1 ∈ U' := by
    rw [← hy'new]; exact mem_TV_self (by omega) hP'
  have hl₁pos : 1 ≤ l₁ := by
    by_contra h0
    obtain rfl : l₁ = 0 := by omega
    exact hl₁last 1 (by omega) hE₁.one_le hx₁1U'
  refine ⟨y', f', P', fun n => x₁ (l₁ + n), fun n => x₂ (l₂ + n), fun n => g₁ (l₁ + n),
    fun n => g₂ (l₂ + n), m₁ - l₁, m₂ - l₂, hy'y, by omega, hLow', hFσ', hmissT, hσb2β, hβα₀,
    hclβ', hL₁.symm, hL₂.symm, ?_, by omega, ?_, ?_⟩
  · show x₁ (l₁ + (m₁ - l₁)) ≠ x₂ (l₂ + (m₂ - l₂))
    rw [show l₁ + (m₁ - l₁) = m₁ by omega, show l₂ + (m₂ - l₂) = m₂ by omega]
    exact hne
  · show ∃ t, t₂ < t ∧ t ≤ P' ∧ x₁ (l₁ + 0) = y' t
    rw [Nat.add_zero]
    have hxl₁U : x₁ l₁ ∉ U := hE₁.out l₁ hl₁pos hl₁.le
    rcases mem_TV.mp hl₁U with h | ⟨t, ht1, htP, hyt⟩
    · exact absurd (base_subset_TV _ h) hxl₁U
    · refine ⟨t, ?_, htP, hyt.symm⟩
      by_contra hle
      push Not at hle
      have : y' t ∈ U := by
        rw [hy'y t hle]; exact mem_TV_self ht1 (hle.trans ht₂')
      exact hxl₁U (hyt ▸ this)
  · show x₂ (l₂ + 0) ∉ TV (L m) y (t₂ - 1)
    rw [Nat.add_zero]
    rcases Nat.eq_zero_or_pos l₂ with rfl | hpos
    · rw [hx₂]; exact hb2new
    · exact fun h => hE₂.out l₂ hpos hl₂.le (hT2U h)
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)}
theorem Base.swap_level (G : GSCtx ends s e k n) (hB : Base ends s c e α₀ γ δ n L w m)
    {U : Finset V} (hLU : L m ⊆ U) {α p : Fin k} (hαα₀ : α ≠ α₀) (hpα₀ : p ≠ α₀)
    (hclα : ∀ g ∈ s, IsBoundary ends U g → c g ≠ α)
    (hclp : ∀ g ∈ s, IsBoundary ends U g → c g ≠ p)
    (hclα₀ : ∀ g ∈ s, IsBoundary ends U g → c g ≠ α₀) :
    Base ends s (kempeSwap ends c α p {u | u ∉ U}) e α₀ γ δ n L w m := by
  have hK := kempeClosed_compl_of_colClosed hclα hclp
  refine hB.kempe_out G hK (fun v hv hC => hC (hLU hv)) ?_
  intro y h M hE
  by_cases hδ : α = δ n ∨ p = δ n
  · have hclδ : ∀ g ∈ s, IsBoundary ends U g → c g ≠ δ n := by
      rcases hδ with h' | h'
      · rw [← h']; exact hclα
      · rw [← h']; exact hclp
    have hAg : AgreeAt ends s c (kempeSwap ends c α p {u | u ∉ U}) U :=
      agreeAt_kempeSwap_of_disjoint hK (fun v hv hC => hC hv)
    have hsame : ∀ g ∈ s, IsBoundary ends U g →
        kempeSwap ends c α p {u | u ∉ U} g = c g :=
      fun g hg hb => kempeSwap_eq_of_ne (hclα g hg hb) (hclp g hg hb)
    exact ⟨y, h, M, hE.of_agreeAt_inside (hB.stage_sub.trans hLU) hAg
      (fun g hg hb hcg => hclα₀ g hg hb ((hsame g hg hb).symm.trans hcg))
      (fun g hg hb hcg => hclδ g hg hb ((hsame g hg hb).symm.trans hcg)), rfl⟩
  · push Not at hδ
    exact ⟨y, h, M, hE.of_sameOn (sameOn_kempeSwap _ (Ne.symm hαα₀) (Ne.symm hpα₀)
      (Ne.symm hδ.1) (Ne.symm hδ.2)).symm, rfl⟩
omit [Fintype ι] in
theorem IsLow.swap_level {Dn : Finset (Fin k)} {B : Finset V} {q : ℕ}
    (hLow : IsLow ends s c α₀ γ Dn B y f pb Γ q) {α p : Fin k}
    (hclα : ∀ g ∈ s, IsBoundary ends (TV B y (pb q)) g → c g ≠ α)
    (hclp : ∀ g ∈ s, IsBoundary ends (TV B y (pb q)) g → c g ≠ p) :
    IsLow ends s (kempeSwap ends c α p {u | u ∉ TV B y (pb q)}) α₀ γ Dn B y f pb Γ q :=
  hLow.kempe (kempeClosed_compl_of_colClosed hclα hclp) (fun v hv hC => absurd hv hC)
    (fun i h1 hi => kempeSwap_of_first_notMem (fun h => h (hLow.ends_mem h1 hi).1))
    (fun j hj => Or.inl fun v hv hC =>
      hC (TV_mono (hLow.pb_mono (i := j + 1) (j := q) (by omega) le_rfl) hv))
omit [Fintype V] [Fintype ι] in
theorem IsExit.end_eq_of_start_eq (hc : ProperOn ends s c) {α β : Fin k} {X : Finset V}
    (hclα : ∀ g ∈ s, IsBoundary ends X g → c g ≠ α) {x x' : ℕ → V} {g g' : ℕ → ι} {M M' : ℕ}
    (hE : IsExit ends s c α β X x g M) (hE' : IsExit ends s c α β X x' g' M')
    (h0 : x 0 = x' 0) : x M = x' M' := by
  have hg : g 1 = g' 1 := by
    by_contra hne
    have hJ := hE.path.joins 1 le_rfl hE.one_le
    simp only [Nat.sub_self] at hJ
    have hJ' := hE'.path.joins 1 le_rfl hE'.one_le
    simp only [Nat.sub_self] at hJ'
    exact hc _ (hE.path.mem 1 le_rfl hE.one_le) _ (hE'.path.mem 1 le_rfl hE'.one_le) hne
      ⟨x 0, hJ.incident_right, by rw [h0]; exact hJ'.incident_right⟩
      ((hE.first_colour_of hclα).trans (hE'.first_colour_of hclα).symm)
  have agree := hE.path.agree_of_first hc hE'.path h0 (fun _ _ => hg)
  rcases lt_trichotomy M M' with hlt | heq | hgt
  · exfalso
    have h1 := (agree M le_rfl hlt.le).1
    exact hE'.path.not_missAB hc hE.one_le (by omega) (h1 ▸ hE.last)
  · subst heq
    exact (agree M le_rfl le_rfl).1
  · exfalso
    have h1 := (agree M' hgt.le le_rfl).1
    exact hE.path.not_missAB hc hE'.one_le (by omega) (h1.symm ▸ hE'.last)
noncomputable def stepCol (ends : ι → V × V) (c : ι → Fin k) (U : Finset V) (α β η : Fin k)
    (x₂ : ℕ → V) (m₂ : ℕ) : ι → Fin k :=
  kempeSwap ends (kempeSwap ends c α η {u | u ∉ U}) η β (pathSet x₂ m₂)
structure CEH (ends : ι → V × V) (s : Finset ι) (e : ι) (n : ℕ) (c : ι → Fin k)
    (α₀ γ : Fin k) (δ : ℕ → Fin k) (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ) (y : ℕ → V)
    (f : ℕ → ι) (pb : ℕ → ℕ) (Γ : ℕ → Fin k → Finset (Fin k)) (j : ℕ) (α β : Fin k)
    (x₁ x₂ : ℕ → V) (g₁ g₂ : ℕ → ι) (m₁ m₂ t₂ : ℕ) : Prop where
  base : Base ends s c e α₀ γ δ n L w m
  low : IsLow ends s c α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ (j + 1)
  first : FirstE c (δ n) (w m) y f (pb (j + 1))
  hα : α ≠ α₀
  mα : ∃ z ∈ TV (L m) y (pb (j + 1)), Misses ends s c z α
  clα : ∀ g ∈ s, IsBoundary ends (TV (L m) y (pb (j + 1))) g → c g ≠ α
  e₁ : IsExit ends s c α β (TV (L m) y (pb (j + 1))) x₁ g₁ m₁
  e₂ : IsExit ends s c α β (TV (L m) y (pb (j + 1))) x₂ g₂ m₂
  ne : x₁ m₁ ≠ x₂ m₂
  t₂lo : pb j < t₂
  t₂hi : t₂ ≤ pb (j + 1)
  x₂0 : x₂ 0 = y t₂
  x₁0 : x₁ 0 ∈ TV (L m) y (t₂ - 1)
variable {j : ℕ} {α β η : Fin k} {x₁ x₂ : ℕ → V} {g₁ g₂ : ℕ → ι} {m₁ m₂ t₂ : ℕ}
theorem CEH.pre (G : GSCtx ends s e k n) {M : ℕ} (hA : StmtA ends s e k n M j) (hmM : m ≤ M)
    (H : CEH ends s e n c α₀ γ δ L w m y f pb Γ j α β x₁ x₂ g₁ g₂ m₁ m₂ t₂)
    (hη : Misses ends s c (y t₂) η) :
    Elementary ends s c (TV (L m) y (pb (j + 1))) ∧ η ≠ α₀ ∧
      (∀ g ∈ s, IsBoundary ends (TV (L m) y (pb (j + 1))) g → c g ≠ η) ∧ α ≠ β ∧ η ≠ β ∧
      β ≠ α₀ ∧ y t₂ ∉ TV (L m) y (t₂ - 1) := by
  have hLow := H.low
  have hlvl := hLow.lvl j (Nat.lt_succ_self j)
  have hlt := hLow.lt j (Nat.lt_succ_self j)
  have ht₂ := H.t₂lo
  have ht₂' := H.t₂hi
  have hWU : TV (L m) y (pb j) ⊆ TV (L m) y (pb (j + 1)) := TV_mono hlt.le
  have helU : Elementary ends s c (TV (L m) y (pb (j + 1))) :=
    hA c α₀ γ δ L w m y f pb Γ (pb (j + 1)) hmM H.base hLow.isHier H.first
  have hb2U : y t₂ ∈ TV (L m) y (pb (j + 1)) := mem_TV_self (by omega) ht₂'
  have hb2new : y t₂ ∉ TV (L m) y (t₂ - 1) := hlvl.new t₂ ht₂ ht₂'
  have hWT2 : TV (L m) y (pb j) ⊆ TV (L m) y (t₂ - 1) := TV_mono (by omega)
  have hb2W : y t₂ ∉ TV (L m) y (pb j) := fun h => hb2new (hWT2 h)
  obtain ⟨z₀, hz₀, hz₀α⟩ := H.base.exαL
  have hz₀W : z₀ ∈ TV (L m) y (pb j) := base_subset_TV _ hz₀
  have hηα₀ : η ≠ α₀ := fun h =>
    helU (y t₂) hb2U z₀ (hWU hz₀W) (fun h' => hb2W (h' ▸ hz₀W)) η hη (h ▸ hz₀α)
  have hclη : ∀ g ∈ s, IsBoundary ends (TV (L m) y (pb (j + 1))) g → c g ≠ η := by
    refine hLow.closed_of_not_gamOf (Nat.lt_succ_self j) ⟨y t₂, hb2U, hη⟩ (fun hG => ?_)
    obtain ⟨-, -, v, hv, hm⟩ := hlvl.gamOf (hG.mono hWU)
    exact helU v (hWU hv) (y t₂) hb2U (fun h' => hb2W (h' ▸ hv)) η hm hη
  have hclα₀ := hLow.closed_α₀ H.base.closed H.base.exαL (le_refl (j + 1))
  have hfirst₂ : c (g₂ 1) = β := H.e₂.first_colour_of H.clα
  have hJ₂ := H.e₂.path.joins 1 le_rfl H.e₂.one_le
  simp only [Nat.sub_self] at hJ₂
  have hbd₂ : IsBoundary ends (TV (L m) y (pb (j + 1))) (g₂ 1) :=
    hJ₂.symm.isBoundary H.e₂.start (H.e₂.out 1 le_rfl H.e₂.one_le)
  have hg₂1 := H.e₂.path.mem 1 le_rfl H.e₂.one_le
  exact ⟨helU, hηα₀, hclη, fun h => H.clα _ hg₂1 hbd₂ (hfirst₂.trans h.symm),
    fun h => hclη _ hg₂1 hbd₂ (hfirst₂.trans h.symm),
    fun h => hclα₀ _ hg₂1 hbd₂ (hfirst₂.trans h), hb2new⟩
set_option maxHeartbeats 1000000 in
theorem base_caseI (G : GSCtx ends s e k n) {M : ℕ} (hA : StmtA ends s e k n M j)
    (hmM : m ≤ M)
    (H : CEH ends s e n c α₀ γ δ L w m y f pb Γ j α β x₁ x₂ g₁ g₂ m₁ m₂ t₂)
    (hη : Misses ends s c (y t₂) η) (hβδ : β ≠ δ n) :
    Base ends s (stepCol ends c (TV (L m) y (pb (j + 1))) α β η x₂ m₂) e α₀ γ δ n L w m := by
  obtain ⟨helU, hηα₀, hclη, hαβ, hηβ, hβα₀, hb2new⟩ := H.pre G hA hmM hη
  have hclα₀ := H.low.closed_α₀ H.base.closed H.base.exαL (le_refl (j + 1))
  have hBφ := H.base.swap_level G (base_subset_TV (pb (j + 1))) H.hα hηα₀ H.clα hclη hclα₀
  have hK₁ := kempeClosed_compl_of_colClosed H.clα hclη
  unfold stepCol
  set U := TV (L m) y (pb (j + 1)) with hU
  set φ := kempeSwap ends c α η {u | u ∉ U} with hφdef
  have hAφ : AgreeAt ends s c φ U := agreeAt_kempeSwap_of_disjoint hK₁ (fun v hv h => h hv)
  have hb2U : y t₂ ∈ U := mem_TV_self (by have := H.t₂lo; omega) H.t₂hi
  have hE₂φ : IsExit ends s φ η β U x₂ g₂ m₂ := H.e₂.swap_compl hK₁ H.clα hαβ hηβ
  have hηφ : Misses ends s φ (x₂ 0) η := by
    rw [H.x₂0]; exact (hAφ.misses_iff hb2U η).mp hη
  have hK₂ := hE₂φ.path.kempeClosed hBφ.proper hE₂φ.one_le (Or.inl hηφ) hE₂φ.last
  have hP2U : ∀ v ∈ U, v ∈ pathSet x₂ m₂ → v = y t₂ := by
    rintro v hv ⟨l, hl, rfl⟩
    rcases Nat.eq_zero_or_pos l with rfl | hpos
    · exact H.x₂0
    · exact absurd hv (H.e₂.out l hpos hl)
  have hLU : L m ⊆ U := base_subset_TV _
  have hb2L : y t₂ ∉ L m := fun h => hb2new (base_subset_TV _ h)
  refine hBφ.kempe_out G hK₂ (fun v hv hC => hb2L ((hP2U v (hLU hv) hC) ▸ hv)) ?_
  intro y' h M' hE
  by_cases hηδ : η = δ n
  ·
    have hsame : ∀ g ∈ s, IsBoundary ends U g → φ g = c g :=
      fun g hg hb => kempeSwap_eq_of_ne (H.clα g hg hb) (hclη g hg hb)
    have hclφα₀ : ∀ g ∈ s, IsBoundary ends U g → φ g ≠ α₀ :=
      fun g hg hb hcg => hclα₀ g hg hb ((hsame g hg hb).symm.trans hcg)
    have hclφδ : ∀ g ∈ s, IsBoundary ends U g → φ g ≠ δ n :=
      fun g hg hb hcg => hclη g hg hb (((hsame g hg hb).symm.trans hcg).trans hηδ.symm)
    have hKU : KempeClosed ends s φ α₀ (δ n) {v | v ∈ U} :=
      kempeClosed_of_colClosed hclφα₀ hclφδ
    have hstU : stage ends s φ e α₀ δ n ⊆ U := hBφ.stage_sub.trans hLU
    have hears : EarsIn ends s φ α₀ (δ n) (stage ends s φ e α₀ δ n) U := by
      intro x g M'' hP _ h0 _ _ l hl
      exact (hP.mem_iff_of_closed hKU l hl).mpr (hstU h0)
    have hAgT : AgreeAt ends s φ (kempeSwap ends φ η β (pathSet x₂ m₂))
        (stage ends s φ e α₀ δ n) :=
      agreeAt_kempeSwap_of_disjoint hK₂
        (fun v hv hC => hb2L ((hP2U v (hstU hv) hC) ▸ hBφ.stage_sub hv))
    have hAgZ : AgreeCols ends s φ (kempeSwap ends φ η β (pathSet x₂ m₂)) U α₀ (δ n) := by
      intro i hi h1 h2 _
      by_contra hne'
      obtain ⟨hcol, -, hC1⟩ := kempeSwap_ne_cases (fun h => hne' h.symm)
      have hC2 := (hK₂ i hi hcol).mp hC1
      exact G.hloop i ((hP2U _ h1 hC1).trans (hP2U _ h2 hC2).symm)
    have hclT : Closed ends s φ (stage ends s φ e α₀ δ n) := stage_closed n
    exact exitStart_of_earsIn hBφ.proper G.hloop (hBφ.proper.kempeSwap hK₂) hclT
      (hAgT.closed_iff.mp hclT) hBφ.exα hBφ.ne hAgT hAgZ hears y' h M' hE
  · exact ⟨y', h, M', hE.of_sameOn (sameOn_kempeSwap _ (Ne.symm hηα₀) (Ne.symm hβα₀)
      (Ne.symm hηδ) (Ne.symm hβδ)).symm, rfl⟩
set_option maxHeartbeats 1000000 in
theorem base_caseII (G : GSCtx ends s e k n) {M : ℕ} (hA : StmtA ends s e k n M j)
    (hmM : m ≤ M)
    (H : CEH ends s e n c α₀ γ δ L w m y f pb Γ j α (δ n) x₁ x₂ g₁ g₂ m₁ m₂ t₂)
    (hη : Misses ends s c (y t₂) η)
    (hav : ∀ t ∈ stage ends s c e α₀ δ n, ¬ (kempeGraph ends s
      (kempeSwap ends c α γ {u | u ∉ TV (L m) y (pb (j + 1))}) γ (δ n)).Reachable (x₂ 0) t) :
    Base ends s (stepCol ends c (TV (L m) y (pb (j + 1))) α (δ n) η x₂ m₂) e α₀ γ δ n L w m := by
  obtain ⟨helU, hηα₀, hclη, hαβ, hηβ, hβα₀, hb2new⟩ := H.pre G hA hmM hη
  have hclγ := H.low.closed_γ H.base.closed H.base.exγL (le_refl (j + 1))
  have hK₁ := kempeClosed_compl_of_colClosed H.clα hclη
  obtain ⟨z₀, hz₀, hz₀α⟩ := H.base.exα
  have hLU : L m ⊆ TV (L m) y (pb (j + 1)) := base_subset_TV _
  have hb2L : y t₂ ∉ L m := fun h => hb2new (base_subset_TV _ h)
  have hx₂0T : x₂ 0 ∉ stage ends s c e α₀ δ n := by
    rw [H.x₂0]; exact fun h => hb2L (H.base.stage_sub h)
  have hEx := fun (y' : ℕ → V) (h : ℕ → ι) (M' : ℕ) hY =>
    claim7_set G.hloop G.hdeg G.hno G.he G.hNB (fun i hi => G.exitUniq hi) H.base.proper
      H.base.adm hz₀ hz₀α H.base.ne helU (H.base.stage_sub.trans hLU)
      (fun x hx => H.base.delta_not_missing x (H.base.stage_sub hx)) (Ne.symm H.hα) H.e₂ hx₂0T
      H.base.gmiss H.base.gne hav (by rw [H.x₂0]; exact hη) H.clα hclη hclγ
      (y := y') (h := h) (M' := M') hY
  unfold stepCol
  set U := TV (L m) y (pb (j + 1)) with hU
  set φ := kempeSwap ends c α η {u | u ∉ U} with hφdef
  have hφ : ProperOn ends s φ := H.base.proper.kempeSwap hK₁
  have hAφ : AgreeAt ends s c φ U := agreeAt_kempeSwap_of_disjoint hK₁ (fun v hv h => h hv)
  have hb2U : y t₂ ∈ U := mem_TV_self (by have := H.t₂lo; omega) H.t₂hi
  have hE₂φ : IsExit ends s φ η (δ n) U x₂ g₂ m₂ := H.e₂.swap_compl hK₁ H.clα hαβ hηβ
  have hηφ : Misses ends s φ (x₂ 0) η := by
    rw [H.x₂0]; exact (hAφ.misses_iff hb2U η).mp hη
  have hK₂ := hE₂φ.path.kempeClosed hφ hE₂φ.one_le (Or.inl hηφ) hE₂φ.last
  have hP2U : ∀ v ∈ U, v ∈ pathSet x₂ m₂ → v = y t₂ := by
    rintro v hv ⟨l, hl, rfl⟩
    rcases Nat.eq_zero_or_pos l with rfl | hpos
    · exact H.x₂0
    · exact absurd hv (H.e₂.out l hpos hl)
  have hAσ : AgreeAt ends s φ (kempeSwap ends φ η (δ n) (pathSet x₂ m₂)) (L m) :=
    agreeAt_kempeSwap_of_disjoint hK₂ (fun v hv hC => hb2L ((hP2U v (hLU hv) hC) ▸ hv))
  have hAg : AgreeAt ends s c (kempeSwap ends φ η (δ n) (pathSet x₂ m₂)) (L m) :=
    hAφ.trans hAσ (L m) hLU subset_rfl
  exact H.base.of_wAgree G (hφ.kempeSwap hK₂) (hAg.wAgree Set.univ)
    (fun _ _ _ _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _) hEx
set_option maxHeartbeats 2000000 in
theorem ceh_step (G : GSCtx ends s e k n) {M : ℕ} (hA : StmtA ends s e k n M j) (hmM : m ≤ M)
    (H : CEH ends s e n c α₀ γ δ L w m y f pb Γ j α β x₁ x₂ g₁ g₂ m₁ m₂ t₂)
    (hη : Misses ends s c (y t₂) η)
    (hσ : Base ends s (stepCol ends c (TV (L m) y (pb (j + 1))) α β η x₂ m₂) e α₀ γ δ n L w
      m) :
    ∃ (y' : ℕ → V) (f' : ℕ → ι) (pb' : ℕ → ℕ) (x₁' x₂' : ℕ → V) (g₁' g₂' : ℕ → ι)
      (M₁ M₂ t' : ℕ),
      CEH ends s e n (stepCol ends c (TV (L m) y (pb (j + 1))) α β η x₂ m₂) α₀ γ δ L w m y' f'
        pb' Γ j β η x₁' x₂' g₁' g₂' M₁ M₂ t' ∧ M₁ + M₂ < m₁ + m₂ ∧
      (((∃ v ∈ TV (L m) y (t₂ - 1), Misses ends s c v (δ n)) ∨ β = δ n) →
        ∃ v ∈ TV (L m) y' (t' - 1),
          Misses ends s (stepCol ends c (TV (L m) y (pb (j + 1))) α β η x₂ m₂) v (δ n)) := by
  obtain ⟨-, y', f', P', y₁, y₂, h₁, h₂, M₁, M₂, hy'y, hP', hLow', hF', hmissT, hσβ, hβα₀,
    hclβ', hL₁, hL₂, hne', hlen, ⟨t, htt, htP, hy₁t⟩, hy₂⟩ :=
    hier_step G hA hmM H.base H.low H.first H.clα H.e₁ H.e₂ H.ne H.t₂lo H.t₂hi H.x₂0 H.x₁0 hη
      (σ := stepCol ends c (TV (L m) y (pb (j + 1))) α β η x₂ m₂) rfl hσ
  have ht₂ := H.t₂lo
  set σ := stepCol ends c (TV (L m) y (pb (j + 1))) α β η x₂ m₂ with hσdef
  have hpj : (fun i => if i = j + 1 then P' else pb i) j = pb j := if_neg (by omega)
  have hpj1 : (fun i => if i = j + 1 then P' else pb i) (j + 1) = P' := if_pos rfl
  generalize (fun i => if i = j + 1 then P' else pb i) = pb' at hLow' hpj hpj1
  have hTV' : ∀ i ≤ t₂, TV (L m) y' i = TV (L m) y i := fun i hi =>
    TV_congr fun l _ h2 => hy'y l (by omega)
  obtain ⟨t', ht't, ht'P, hy₂t⟩ : ∃ t', t₂ ≤ t' ∧ t' ≤ P' ∧ y₂ 0 = y' t' := by
    rcases mem_TV.mp hL₂.start with h | ⟨t', h1, h2, h3⟩
    · exact absurd (base_subset_TV _ h) hy₂
    · refine ⟨t', ?_, h2, h3.symm⟩
      by_contra hlt
      push Not at hlt
      apply hy₂
      rw [← h3, hy'y t' (by omega)]
      exact mem_TV_self h1 (by omega)
  have htt' : t ≠ t' := by
    intro heq
    exact hne' (hL₁.end_eq_of_start_eq hσ.proper hclβ' hL₂ (by rw [hy₁t, hy₂t, heq]))
  have hb2' : y t₂ ∈ TV (L m) y' P' := by
    rw [← hy'y t₂ le_rfl]; exact mem_TV_self (by omega) (by omega)
  have hQ : ((∃ v ∈ TV (L m) y (t₂ - 1), Misses ends s c v (δ n)) ∨ β = δ n) → ∀ t'',
      t₂ < t'' → ∃ v ∈ TV (L m) y' (t'' - 1), Misses ends s σ v (δ n) := by
    rintro (⟨v, hv, hm⟩ | hβ) t'' ht''
    · refine ⟨v, TV_mono (show t₂ - 1 ≤ t'' - 1 by omega) ?_, (hmissT v hv _).mpr hm⟩
      rw [hTV' (t₂ - 1) (by omega)]; exact hv
    · refine ⟨y t₂, ?_, hβ ▸ hσβ⟩
      rw [← hy'y t₂ le_rfl]; exact mem_TV_self (by omega) (by omega)
  rcases lt_or_gt_of_ne htt' with hlt | hgt
  ·
    refine ⟨y', f', pb', y₁, y₂, h₁, h₂, M₁, M₂, t', ⟨hσ, hLow', by rw [hpj1]; exact hF',
      hβα₀, ⟨y t₂, by rw [hpj1]; exact hb2', hσβ⟩, by rw [hpj1]; exact hclβ',
      by rw [hpj1]; exact hL₁, by rw [hpj1]; exact hL₂, hne', by rw [hpj]; omega,
      by rw [hpj1]; exact ht'P, hy₂t, ?_⟩, hlen, fun h => hQ h t' (by omega)⟩
    rw [hy₁t]; exact mem_TV_self (by omega) (by omega)
  ·
    refine ⟨y', f', pb', y₂, y₁, h₂, h₁, M₂, M₁, t, ⟨hσ, hLow', by rw [hpj1]; exact hF',
      hβα₀, ⟨y t₂, by rw [hpj1]; exact hb2', hσβ⟩, by rw [hpj1]; exact hclβ',
      by rw [hpj1]; exact hL₂, by rw [hpj1]; exact hL₁, hne'.symm, by rw [hpj]; omega,
      by rw [hpj1]; exact htP, hy₁t, ?_⟩, by omega, fun h => hQ h t (by omega)⟩
    rw [hy₂t]; exact mem_TV_self (by omega) (by omega)
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {j : ℕ} {α β : Fin k}
set_option maxHeartbeats 1000000 in
theorem kappa_facts (G : GSCtx ends s e k n) {M : ℕ} (hI : StmtI ends s e k n M j)
    (hA : StmtA ends s e k n M j) (hmM : m ≤ M) (hB : Base ends s c e α₀ γ δ n L w m)
    (hLow : IsLow ends s c α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ (j + 1))
    (hF : FirstE c (δ n) (w m) y f (pb (j + 1))) (hαα₀ : α ≠ α₀)
    (hclα : ∀ g ∈ s, IsBoundary ends (TV (L m) y (pb (j + 1))) g → c g ≠ α)
    {x₀ : ℕ → V} {g₀ : ℕ → ι} {M₀ : ℕ}
    (hE₀ : IsExit ends s c α β (TV (L m) y (pb (j + 1))) x₀ g₀ M₀) :
    (∀ (x₁ x₂ : ℕ → V) (g₁ g₂ : ℕ → ι) (m₁ m₂ : ℕ),
      IsExit ends s (kempeSwap ends c α γ {u | u ∉ TV (L m) y (pb (j + 1))}) γ β
        (TV (L m) y (pb j)) x₁ g₁ m₁ →
      IsExit ends s (kempeSwap ends c α γ {u | u ∉ TV (L m) y (pb (j + 1))}) γ β
        (TV (L m) y (pb j)) x₂ g₂ m₂ → x₁ m₁ = x₂ m₂) ∧
    (∀ (x : ℕ → V) (g : ℕ → ι) (M' : ℕ),
      IsExit ends s c α β (TV (L m) y (pb (j + 1))) x g M' →
      (∃ t ∈ TV (L m) y (pb j), (kempeGraph ends s
        (kempeSwap ends c α γ {u | u ∉ TV (L m) y (pb (j + 1))}) γ β).Reachable (x 0) t) →
      ∃ (x' : ℕ → V) (g' : ℕ → ι) (m' : ℕ),
        IsExit ends s (kempeSwap ends c α γ {u | u ∉ TV (L m) y (pb (j + 1))}) γ β
          (TV (L m) y (pb j)) x' g' m' ∧ x' m' = x M') ∧
    ((∃ v ∈ TV (L m) y (pb (j + 1)), Misses ends s c v β) →
      ¬ Misses ends s c (ends e).1 β → ∀ (x' : ℕ → V) (g' : ℕ → ι) (m' : ℕ),
        ¬ IsExit ends s (kempeSwap ends c α γ {u | u ∉ TV (L m) y (pb (j + 1))}) γ β
          (TV (L m) y (pb j)) x' g' m') := by
  have hlvl := hLow.lvl j (Nat.lt_succ_self j)
  have hlt := hLow.lt j (Nat.lt_succ_self j)
  have hWU : TV (L m) y (pb j) ⊆ TV (L m) y (pb (j + 1)) := TV_mono hlt.le
  have hclγ := hLow.closed_γ hB.closed hB.exγL (le_refl (j + 1))
  have hclα₀ := hLow.closed_α₀ hB.closed hB.exαL (le_refl (j + 1))
  have hK := kempeClosed_compl_of_colClosed hclα hclγ
  have hBκ := hB.swap_level G (base_subset_TV (pb (j + 1))) hαα₀ hB.gne hclα hclγ hclα₀
  have hLowκ := (hLow.swap_level hclα hclγ).mono (Nat.le_succ j)
  have helU : Elementary ends s c (TV (L m) y (pb (j + 1))) :=
    hA c α₀ γ δ L w m y f pb Γ (pb (j + 1)) hmM hB hLow.isHier hF
  have hfirst₀ : c (g₀ 1) = β := hE₀.first_colour_of hclα
  have hJ₀ := hE₀.path.joins 1 le_rfl hE₀.one_le
  simp only [Nat.sub_self] at hJ₀
  have hbd₀ : IsBoundary ends (TV (L m) y (pb (j + 1))) (g₀ 1) :=
    hJ₀.symm.isBoundary hE₀.start (hE₀.out 1 le_rfl hE₀.one_le)
  have hg₀1 := hE₀.path.mem 1 le_rfl hE₀.one_le
  have hαβ : α ≠ β := fun h => hclα _ hg₀1 hbd₀ (hfirst₀.trans h.symm)
  have hγβ : γ ≠ β := fun h => hclγ _ hg₀1 hbd₀ (hfirst₀.trans h.symm)
  set U := TV (L m) y (pb (j + 1)) with hU
  set W := TV (L m) y (pb j) with hW
  set κ := kempeSwap ends c α γ {u | u ∉ U} with hκdef
  have hAκ : AgreeAt ends s c κ U := agreeAt_kempeSwap_of_disjoint hK (fun v hv h => h hv)
  have hFκ : FirstE κ (δ n) (w m) y f (pb j) := fun h1 => by
    obtain ⟨a, b⟩ := hF (by omega)
    have h2 : κ (f 1) = c (f 1) :=
      kempeSwap_of_first_notMem (fun h => h (hLow.ends_mem le_rfl (by omega)).1)
    exact ⟨a, h2.trans b⟩
  have hxeW : (ends e).1 ∈ W :=
    base_subset_TV _ (hB.stage_sub (endsSet_subset_stage n (by simp [endsSet])))
  have huniq : ∀ (x₁ x₂ : ℕ → V) (g₁ g₂ : ℕ → ι) (m₁ m₂ : ℕ),
      IsExit ends s κ γ β W x₁ g₁ m₁ → IsExit ends s κ γ β W x₂ g₂ m₂ → x₁ m₁ = x₂ m₂ :=
    hI κ α₀ γ δ L w m y f pb Γ hmM hBκ hLowκ hFκ γ β hB.gne ⟨_, hxeW, hBκ.gmiss⟩
      (hLowκ.closed_γ hBκ.closed hBκ.exγL le_rfl)
  refine ⟨huniq, ?_, ?_⟩
  · rintro x g M' hE ⟨t, ht, hr⟩
    have hEκ : IsExit ends s κ γ β U x g M' := hE.swap_compl hK hclα hαβ hγβ
    exact exists_exit_of_reachable ((hEκ.path.reachable M' le_rfl).symm.trans hr) ht
      (fun h => hEκ.out M' hEκ.one_le le_rfl (hWU h)) hEκ.last
  · rintro ⟨v, hv, hvβ⟩ hxeβ x' g' m' hE'
    have hG : GamOf ends s c ((range (n + 1)).image δ) (Γ j) U β := by
      have h1 := hLow.closed j (Nat.lt_succ_self j) (g₀ 1) hg₀1 hbd₀
        ⟨v, hv, by rw [hfirst₀]; exact hvβ⟩
      rwa [hfirst₀] at h1
    obtain ⟨-, -, v', hv', hm'⟩ := hlvl.gamOf (hG.mono hWU)
    have helW : Elementary ends s κ W := fun a ha b hb hab d h1 h2 =>
      helU a (hWU ha) b (hWU hb) hab d ((hAκ.misses_iff (hWU ha) d).mpr h1)
        ((hAκ.misses_iff (hWU hb) d).mpr h2)
    exact no_exit_of_both_missing hBκ.proper G.hloop helW hγβ hxeW hv' hBκ.gmiss
      ((hAκ.misses_iff (hWU hv') β).mp hm')
      (fun h => hxeβ ((hAκ.misses_iff (hWU hxeW) β).mpr h)) huniq hE'
theorem ceh_of_exits (G : GSCtx ends s e k n) {M : ℕ} (hI : StmtI ends s e k n M j)
    (hA : StmtA ends s e k n M j) (hmM : m ≤ M) (hB : Base ends s c e α₀ γ δ n L w m)
    (hLow : IsLow ends s c α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ (j + 1))
    (hF : FirstE c (δ n) (w m) y f (pb (j + 1))) (hαα₀ : α ≠ α₀)
    (hmα : ∃ z ∈ TV (L m) y (pb (j + 1)), Misses ends s c z α)
    (hclα : ∀ g ∈ s, IsBoundary ends (TV (L m) y (pb (j + 1))) g → c g ≠ α)
    {x₁ x₂ : ℕ → V} {g₁ g₂ : ℕ → ι} {m₁ m₂ : ℕ}
    (hE₁ : IsExit ends s c α β (TV (L m) y (pb (j + 1))) x₁ g₁ m₁)
    (hE₂ : IsExit ends s c α β (TV (L m) y (pb (j + 1))) x₂ g₂ m₂) (hne : x₁ m₁ ≠ x₂ m₂) :
    ∃ (x₁' x₂' : ℕ → V) (g₁' g₂' : ℕ → ι) (m₁' m₂' t₂ : ℕ),
      CEH ends s e n c α₀ γ δ L w m y f pb Γ j α β x₁' x₂' g₁' g₂' m₁' m₂' t₂ := by
  obtain ⟨huniq, hbad, -⟩ := kappa_facts G hI hA hmM hB hLow hF hαα₀ hclα hE₁
  have hlt := hLow.lt j (Nat.lt_succ_self j)
  have hne0 : x₁ 0 ≠ x₂ 0 := fun h => hne (hE₁.end_eq_of_start_eq hB.proper hclα hE₂ h)
  have hnotW : x₁ 0 ∈ TV (L m) y (pb j) → x₂ 0 ∈ TV (L m) y (pb j) → False := by
    intro h1 h2
    obtain ⟨x₁', g₁', m₁', hE₁', he₁⟩ := hbad x₁ g₁ m₁ hE₁ ⟨_, h1, SimpleGraph.Reachable.refl _⟩
    obtain ⟨x₂', g₂', m₂', hE₂', he₂⟩ := hbad x₂ g₂ m₂ hE₂ ⟨_, h2, SimpleGraph.Reachable.refl _⟩
    exact hne (he₁.symm.trans ((huniq _ _ _ _ _ _ hE₁' hE₂').trans he₂))
  have pos : ∀ v ∈ TV (L m) y (pb (j + 1)), v ∈ TV (L m) y (pb j) ∨
      ∃ t, pb j < t ∧ t ≤ pb (j + 1) ∧ v = y t := by
    intro v hv
    rcases mem_TV.mp hv with h | ⟨t, h1, h2, h3⟩
    · exact Or.inl (base_subset_TV _ h)
    · by_cases ht : t ≤ pb j
      · exact Or.inl (h3 ▸ mem_TV_self h1 ht)
      · exact Or.inr ⟨t, by omega, h2, h3.symm⟩
  rcases pos _ hE₁.start with h1 | ⟨t₁, h1a, h1b, h1c⟩ <;>
    rcases pos _ hE₂.start with h2 | ⟨t₂, h2a, h2b, h2c⟩
  · exact (hnotW h1 h2).elim
  · exact ⟨x₁, x₂, g₁, g₂, m₁, m₂, t₂, hB, hLow, hF, hαα₀, hmα, hclα, hE₁, hE₂, hne, h2a, h2b,
      h2c, TV_mono (by omega) h1⟩
  · exact ⟨x₂, x₁, g₂, g₁, m₂, m₁, t₁, hB, hLow, hF, hαα₀, hmα, hclα, hE₂, hE₁, hne.symm, h1a,
      h1b, h1c, TV_mono (by omega) h2⟩
  · rcases lt_trichotomy t₁ t₂ with hlt' | heq | hgt
    · exact ⟨x₁, x₂, g₁, g₂, m₁, m₂, t₂, hB, hLow, hF, hαα₀, hmα, hclα, hE₁, hE₂, hne, h2a,
        h2b, h2c, h1c ▸ mem_TV_self (by omega) (by omega)⟩
    · exact (hne0 (h1c.trans (heq ▸ h2c.symm))).elim
    · exact ⟨x₂, x₁, g₂, g₁, m₂, m₁, t₁, hB, hLow, hF, hαα₀, hmα, hclα, hE₂, hE₁, hne.symm,
        h1a, h1b, h1c, h2c ▸ mem_TV_self (by omega) (by omega)⟩
variable {x₁ x₂ : ℕ → V} {g₁ g₂ : ℕ → ι} {m₁ m₂ t₂ : ℕ}
set_option maxHeartbeats 1000000 in
theorem noCEH_Q0 (G : GSCtx ends s e k n) {M : ℕ} (hI : StmtI ends s e k n M j)
    (hA : StmtA ends s e k n M j) :
    ∀ (N : ℕ) (c : ι → Fin k) (α₀ γ : Fin k) (δ : ℕ → Fin k) (L : ℕ → Finset V) (w : ℕ → V)
      (m : ℕ) (y : ℕ → V) (f : ℕ → ι) (pb : ℕ → ℕ) (Γ : ℕ → Fin k → Finset (Fin k))
      (α β : Fin k) (x₁ x₂ : ℕ → V) (g₁ g₂ : ℕ → ι) (m₁ m₂ t₂ : ℕ), m ≤ M →
      CEH ends s e n c α₀ γ δ L w m y f pb Γ j α β x₁ x₂ g₁ g₂ m₁ m₂ t₂ → m₁ + m₂ ≤ N →
      (∃ v ∈ TV (L m) y (t₂ - 1), Misses ends s c v (δ n)) → False := by
  intro N
  induction N with
  | zero =>
    intro c α₀ γ δ L w m y f pb Γ α β x₁ x₂ g₁ g₂ m₁ m₂ t₂ _ H hN _
    have := H.e₁.one_le
    omega
  | succ N ih =>
    intro c α₀ γ δ L w m y f pb Γ α β x₁ x₂ g₁ g₂ m₁ m₂ t₂ hmM H hN hQ
    obtain ⟨η, hη⟩ := exists_misses G.hdeg s c (y t₂)
    by_cases hβ : β = δ n
    · subst hβ
      obtain ⟨v, hv, hvδ⟩ := hQ
      obtain ⟨-, hbad, hnoexit⟩ :=
        kappa_facts G hI hA hmM H.base H.low H.first H.hα H.clα H.e₂
      have hT2U : TV (L m) y (t₂ - 1) ⊆ TV (L m) y (pb (j + 1)) :=
        TV_mono (by have := H.t₂hi; omega)
      have hxeL : (ends e).1 ∈ L m :=
        H.base.stage_sub (endsSet_subset_stage n (by simp [endsSet]))
      have hno := hnoexit ⟨v, hT2U hv, hvδ⟩ (H.base.delta_not_missing _ hxeL)
      have hav : ∀ t ∈ stage ends s c e α₀ δ n, ¬ (kempeGraph ends s
          (kempeSwap ends c α γ {u | u ∉ TV (L m) y (pb (j + 1))}) γ (δ n)).Reachable
          (x₂ 0) t := by
        intro t ht hr
        obtain ⟨x', g', m', hE', -⟩ :=
          hbad x₂ g₂ m₂ H.e₂ ⟨t, base_subset_TV _ (H.base.stage_sub ht), hr⟩
        exact hno x' g' m' hE'
      have hσ := base_caseII G hA hmM H hη hav
      exact (hier_step G hA hmM H.base H.low H.first H.clα H.e₁ H.e₂ H.ne H.t₂lo H.t₂hi H.x₂0
        H.x₁0 hη (σ := stepCol ends c (TV (L m) y (pb (j + 1))) α (δ n) η x₂ m₂) rfl hσ).1
        v hv hvδ
    · have hσ := base_caseI G hA hmM H hη hβ
      obtain ⟨y', f', pb', x₁', x₂', g₁', g₂', M₁, M₂, t', H', hlen, hQ'⟩ :=
        ceh_step G hA hmM H hη hσ
      exact ih _ α₀ γ δ L w m y' f' pb' Γ β η x₁' x₂' g₁' g₂' M₁ M₂ t' hmM H' (by omega)
        (hQ' (Or.inl hQ))
theorem caseII_good (G : GSCtx ends s e k n) {M : ℕ} (hI : StmtI ends s e k n M j)
    (hA : StmtA ends s e k n M j) (hmM : m ≤ M)
    (H : CEH ends s e n c α₀ γ δ L w m y f pb Γ j α (δ n) x₁ x₂ g₁ g₂ m₁ m₂ t₂)
    (hav : ∀ t ∈ stage ends s c e α₀ δ n, ¬ (kempeGraph ends s
      (kempeSwap ends c α γ {u | u ∉ TV (L m) y (pb (j + 1))}) γ (δ n)).Reachable (x₂ 0) t) :
    False := by
  obtain ⟨η, hη⟩ := exists_misses G.hdeg s c (y t₂)
  have hσ := base_caseII G hA hmM H hη hav
  obtain ⟨y', f', pb', x₁', x₂', g₁', g₂', M₁, M₂, t', H', -, hQ'⟩ :=
    ceh_step G hA hmM H hη hσ
  exact noCEH_Q0 G hI hA _ _ α₀ γ δ L w m y' f' pb' Γ (δ n) η x₁' x₂' g₁' g₂' M₁ M₂ t' hmM H'
    le_rfl (hQ' (Or.inr rfl))
set_option maxHeartbeats 2000000 in
theorem noCE_hier (G : GSCtx ends s e k n) {M : ℕ} (hI : StmtI ends s e k n M j)
    (hA : StmtA ends s e k n M j) :
    ∀ (N : ℕ) (c : ι → Fin k) (α₀ γ : Fin k) (δ : ℕ → Fin k) (L : ℕ → Finset V) (w : ℕ → V)
      (m : ℕ) (y : ℕ → V) (f : ℕ → ι) (pb : ℕ → ℕ) (Γ : ℕ → Fin k → Finset (Fin k))
      (α β : Fin k) (x₁ x₂ : ℕ → V) (g₁ g₂ : ℕ → ι) (m₁ m₂ t₂ : ℕ), m ≤ M →
      CEH ends s e n c α₀ γ δ L w m y f pb Γ j α β x₁ x₂ g₁ g₂ m₁ m₂ t₂ → m₁ + m₂ ≤ N →
      False := by
  intro N
  induction N with
  | zero =>
    intro c α₀ γ δ L w m y f pb Γ α β x₁ x₂ g₁ g₂ m₁ m₂ t₂ _ H hN
    have := H.e₁.one_le
    omega
  | succ N ih =>
    intro c α₀ γ δ L w m y f pb Γ α β x₁ x₂ g₁ g₂ m₁ m₂ t₂ hmM H hN
    by_cases hβ : β = δ n
    · subst hβ
      obtain ⟨huniq, hbad, hnoexit⟩ :=
        kappa_facts G hI hA hmM H.base H.low H.first H.hα H.clα H.e₂
      have hstW : stage ends s c e α₀ δ n ⊆ TV (L m) y (pb j) :=
        H.base.stage_sub.trans (base_subset_TV _)
      by_cases hb₂ : ∃ t ∈ TV (L m) y (pb j), (kempeGraph ends s
          (kempeSwap ends c α γ {u | u ∉ TV (L m) y (pb (j + 1))}) γ (δ n)).Reachable (x₂ 0) t
      ·
        obtain ⟨x₂', g₂', m₂', hE₂', he₂⟩ := hbad x₂ g₂ m₂ H.e₂ hb₂
        have hgood : ∀ (x : ℕ → V) (g : ℕ → ι) (M' : ℕ),
            IsExit ends s c α (δ n) (TV (L m) y (pb (j + 1))) x g M' → x M' ≠ x₂ m₂ →
            ∀ t ∈ TV (L m) y (pb j), ¬ (kempeGraph ends s
              (kempeSwap ends c α γ {u | u ∉ TV (L m) y (pb (j + 1))}) γ (δ n)).Reachable
              (x 0) t := by
          intro x g M' hE hxne t ht hr
          obtain ⟨x', g', m', hE', he'⟩ := hbad x g M' hE ⟨t, ht, hr⟩
          exact hxne (he'.symm.trans ((huniq _ _ _ _ _ _ hE' hE₂').trans he₂))
        have hxeL : (ends e).1 ∈ L m :=
          H.base.stage_sub (endsSet_subset_stage n (by simp [endsSet]))
        have hβU : ∀ v ∈ TV (L m) y (pb (j + 1)), ¬ Misses ends s c v (δ n) := fun v hv hvδ =>
          hnoexit ⟨v, hv, hvδ⟩ (H.base.delta_not_missing _ hxeL) x₂' g₂' m₂' hE₂'
        have helU : Elementary ends s c (TV (L m) y (pb (j + 1))) :=
          hA c α₀ γ δ L w m y f pb Γ (pb (j + 1)) hmM H.base H.low.isHier H.first
        obtain ⟨z, hz, hzα⟩ := H.mα
        obtain ⟨x₃, g₃, m₃, hE₃, h31, h32⟩ :=
          exists_third_exit_of H.base.proper G.hloop helU hz hzα hβU H.e₁ H.e₂ H.ne
        have hg₁ := hgood x₁ g₁ m₁ H.e₁ H.ne
        have hg₃ := hgood x₃ g₃ m₃ hE₃ h32
        have h1W : x₁ 0 ∉ TV (L m) y (pb j) := fun h =>
          hg₁ _ h (SimpleGraph.Reachable.refl _)
        have h3W : x₃ 0 ∉ TV (L m) y (pb j) := fun h =>
          hg₃ _ h (SimpleGraph.Reachable.refl _)
        have hne0 : x₁ 0 ≠ x₃ 0 := fun h =>
          h31 (hE₃.end_eq_of_start_eq H.base.proper H.clα H.e₁ h.symm)
        have pos : ∀ v ∈ TV (L m) y (pb (j + 1)), v ∉ TV (L m) y (pb j) →
            ∃ t, pb j < t ∧ t ≤ pb (j + 1) ∧ v = y t := by
          intro v hv hvW
          rcases mem_TV.mp hv with h | ⟨t, h1, h2, h3⟩
          · exact absurd (base_subset_TV _ h) hvW
          · refine ⟨t, ?_, h2, h3.symm⟩
            by_contra ht
            push Not at ht
            exact hvW (h3 ▸ mem_TV_self h1 ht)
        obtain ⟨t₁, h1a, h1b, h1c⟩ := pos _ H.e₁.start h1W
        obtain ⟨t₃, h3a, h3b, h3c⟩ := pos _ hE₃.start h3W
        rcases lt_trichotomy t₁ t₃ with hlt | heq | hgt
        · exact caseII_good G hI hA hmM
            (⟨H.base, H.low, H.first, H.hα, ⟨z, hz, hzα⟩, H.clα, H.e₁, hE₃, h31.symm, h3a, h3b,
              h3c, h1c ▸ mem_TV_self (by omega) (by omega)⟩ :
              CEH ends s e n c α₀ γ δ L w m y f pb Γ j α (δ n) x₁ x₃ g₁ g₃ m₁ m₃ t₃)
            (fun t ht => hg₃ t (hstW ht))
        · exact (hne0 (h1c.trans (heq ▸ h3c.symm))).elim
        · exact caseII_good G hI hA hmM
            (⟨H.base, H.low, H.first, H.hα, ⟨z, hz, hzα⟩, H.clα, hE₃, H.e₁, h31, h1a, h1b,
              h1c, h3c ▸ mem_TV_self (by omega) (by omega)⟩ :
              CEH ends s e n c α₀ γ δ L w m y f pb Γ j α (δ n) x₃ x₁ g₃ g₁ m₃ m₁ t₁)
            (fun t ht => hg₁ t (hstW ht))
      ·
        exact caseII_good G hI hA hmM H (fun t ht hr => hb₂ ⟨t, hstW ht, hr⟩)
    · obtain ⟨η, hη⟩ := exists_misses G.hdeg s c (y t₂)
      have hσ := base_caseI G hA hmM H hη hβ
      obtain ⟨y', f', pb', x₁', x₂', g₁', g₂', M₁, M₂, t', H', hlen, -⟩ :=
        ceh_step G hA hmM H hη hσ
      exact ih _ α₀ γ δ L w m y' f' pb' Γ β η x₁' x₂' g₁' g₂' M₁ M₂ t' hmM H' (by omega)
theorem stmtI_succ (G : GSCtx ends s e k n) {M : ℕ} (hI : StmtI ends s e k n M j)
    (hA : StmtA ends s e k n M j) : StmtI ends s e k n M (j + 1) := by
  intro c α₀ γ δ L w m y f pb Γ hmM hB hLow hF α β hαα₀ hmα hclα x₁ x₂ g₁ g₂ m₁ m₂ hE₁ hE₂
  by_contra hne
  obtain ⟨x₁', x₂', g₁', g₂', m₁', m₂', t₂, H⟩ :=
    ceh_of_exits G hI hA hmM hB hLow hF hαα₀ hmα hclα hE₁ hE₂ hne
  exact noCE_hier G hI hA _ c α₀ γ δ L w m y f pb Γ α β x₁' x₂' g₁' g₂' m₁' m₂' t₂ hmM H le_rfl
theorem stmtI_zero (G : GSCtx ends s e k n) {M : ℕ}
    (helLev : ∀ (c' : ι → Fin k) (α₀ : Fin k) (δ : ℕ → Fin k), ProperOn ends s c' →
      Adm ends s e c' α₀ (n + 1) → ∀ L' w' m', m' ≤ M → IsLevels ends s c' e α₀ δ n L' w' m' →
      Elementary ends s c' (L' m')) : StmtI ends s e k n M 0 := by
  intro c α₀ γ δ L w m y f pb Γ hmM hB hLow hF α β hαα₀ hmα hclα x₁ x₂ g₁ g₂ m₁ m₂ hE₁ hE₂
  obtain ⟨z, hz, hzα⟩ := hmα
  rw [hLow.zero, TV_zero] at hz hE₁ hE₂
  exact levelExitUniq G.hloop G.hdeg G.he (fun i hi => G.exitUniq hi.le) (G.exitUniq le_rfl)
    (fun c' hc' hadm' L' w' m' hm' hL' => helLev c' α₀ δ hc' hadm' L' w' m' hm' hL')
    (claim7 G.hloop G.hdeg G.hno G.he G.hNB (fun i hi => G.exitUniq hi) helLev) hB.proper
    (Adm.of_pos hB.miss hB.seven) hB.exα hB.lev hmM (Ne.symm hαα₀) hz hzα hE₁ hE₂
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q : ℕ}
theorem same_chain_level (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {W : Finset V} (hel : Elementary ends s c W) {a b : Fin k} (hab : a ≠ b) {u w' : V}
    (huW : u ∈ W) (hwW : w' ∈ W) (hua : Misses ends s c u a) (hwb : Misses ends s c w' b)
    (hI : ∀ (x₁ x₂ : ℕ → V) (g₁ g₂ : ℕ → ι) (m₁ m₂ : ℕ), IsExit ends s c a b W x₁ g₁ m₁ →
      IsExit ends s c a b W x₂ g₂ m₂ → x₁ m₁ = x₂ m₂) :
    (kempeGraph ends s c a b).Reachable u w' := by
  by_contra hnr
  have huw : u ≠ w' := fun h => hnr (h ▸ SimpleGraph.Reachable.refl _)
  have hub : ¬ Misses ends s c u b := fun h => hel u huW w' hwW huw b h hwb
  have hbedge : ∃ i ∈ s, Incident ends i u ∧ c i = b := by
    unfold Misses at hub
    push Not at hub
    exact hub
  obtain ⟨i, hi, hIu, hcu⟩ := hbedge
  obtain ⟨zu, hzu, hzum, hru⟩ :=
    exists_other_end hc hloop hab (Or.inl hua) hi hIu (Or.inr hcu)
  have hzuW : zu ∉ W := by
    intro h
    rcases hzum with h' | h'
    · exact hzu (by
        by_contra hne
        exact hel zu h u huW hne a h' hua)
    · have : zu = w' := by
        by_contra hne
        exact hel zu h w' hwW hne b h' hwb
      exact hnr (this ▸ hru)
  obtain ⟨x₁, g₁, m₁, hE₁, he₁⟩ := exists_exit_of_reachable hru.symm huW hzuW hzum
  have hwa : ¬ Misses ends s c w' a := fun h => hel w' hwW u huW huw.symm a h hua
  have haedge : ∃ i ∈ s, Incident ends i w' ∧ c i = a := by
    unfold Misses at hwa
    push Not at hwa
    exact hwa
  obtain ⟨i', hi', hIw, hcw⟩ := haedge
  obtain ⟨zw, hzw, hzwm, hrw⟩ :=
    exists_other_end hc hloop hab (Or.inr hwb) hi' hIw (Or.inl hcw)
  have hzwW : zw ∉ W := by
    intro h
    rcases hzwm with h' | h'
    · have : zw = u := by
        by_contra hne
        exact hel zw h u huW hne a h' hua
      exact hnr (this ▸ hrw).symm
    · exact hzw (by
        by_contra hne
        exact hel zw h w' hwW hne b h' hwb)
  obtain ⟨x₂, g₂, m₂, hE₂, he₂⟩ := exists_exit_of_reachable hrw.symm hwW hzwW hzwm
  have heq : zu = zw := he₁.symm.trans ((hI _ _ _ _ _ _ hE₁ hE₂).trans he₂)
  exact hnr (hru.trans (heq ▸ hrw.symm))
set_option maxHeartbeats 1000000 in
theorem claim56_low (G : GSCtx ends s e k n) {M : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M)
    (hB : Base ends s c e α₀ γ δ n L w m)
    (hLow : IsLow ends s c α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ q)
    (hF : FirstE c (δ n) (w m) y f (pb q))
    (helU : Elementary ends s c (TV (L m) y (pb q))) {a b : Fin k} (hab : a ≠ b) {u w' : V}
    (hu : u ∈ TV (L m) y (pb q)) (hw : w' ∈ TV (L m) y (pb q)) (hua : Misses ends s c u a)
    (hwb : Misses ends s c w' b)
    (hord : ∀ j ≤ q, w' ∈ TV (L m) y (pb j) → u ∈ TV (L m) y (pb j)) :
    (kempeGraph ends s c a b).Reachable u w' := by
  have hsub : ∀ j ≤ q, TV (L m) y (pb j) ⊆ TV (L m) y (pb q) := fun j hj =>
    TV_mono (hLow.pb_mono hj le_rfl)
  have helj : ∀ j ≤ q, Elementary ends s c (TV (L m) y (pb j)) := fun j hj x hx z hz =>
    helU x (hsub j hj hx) z (hsub j hj hz)
  by_cases hb0 : b = α₀
  ·
    subst hb0
    have hex : ∃ j, ∃ v ∈ TV (L m) y (pb j), Misses ends s c v a := ⟨q, u, hu, hua⟩
    have hjq : Nat.find hex ≤ q := Nat.find_min' hex ⟨u, hu, hua⟩
    obtain ⟨v, hv, hva⟩ := Nat.find_spec hex
    have hvu : v = u := by
      by_contra hne
      exact helU v (hsub _ hjq hv) u hu hne a hva hua
    have hcla := hLow.closed_of_min hB.closed hjq ⟨v, hv, hva⟩
      (fun r' hr' v' hv' hm' => Nat.find_min hex hr' ⟨v', hv', hm'⟩)
    have hclα₀ := hLow.closed_α₀ hB.closed hB.exαL hjq
    obtain ⟨z₀, hz₀, hz₀α⟩ := hB.exαL
    have hwz : w' = z₀ := by
      by_contra hne
      exact helU w' hw z₀ (base_subset_TV _ hz₀) hne b hwb hz₀α
    refine same_chain_level hB.proper G.hloop (helj _ hjq) hab (hvu ▸ hv)
      (hwz ▸ base_subset_TV _ hz₀) hua hwb ?_
    intro x₁ x₂ g₁ g₂ m₁ m₂ hE₁ _
    exfalso
    have hJ := hE₁.path.joins 1 le_rfl hE₁.one_le
    simp only [Nat.sub_self] at hJ
    have hbd := hJ.symm.isBoundary hE₁.start (hE₁.out 1 le_rfl hE₁.one_le)
    have hmem := hE₁.path.mem 1 le_rfl hE₁.one_le
    rcases hE₁.path.col 1 le_rfl hE₁.one_le with h | h
    · exact hcla _ hmem hbd h
    · exact hclα₀ _ hmem hbd h
  ·
    have hex : ∃ j, ∃ v ∈ TV (L m) y (pb j), Misses ends s c v b := ⟨q, w', hw, hwb⟩
    have hjq : Nat.find hex ≤ q := Nat.find_min' hex ⟨w', hw, hwb⟩
    obtain ⟨v, hv, hvb⟩ := Nat.find_spec hex
    have hvw : v = w' := by
      by_contra hne
      exact helU v (hsub _ hjq hv) w' hw hne b hvb hwb
    have hclb := hLow.closed_of_min hB.closed hjq ⟨v, hv, hvb⟩
      (fun r' hr' v' hv' hm' => Nat.find_min hex hr' ⟨v', hv', hm'⟩)
    have hwj : w' ∈ TV (L m) y (pb (Nat.find hex)) := hvw ▸ hv
    have hFj : FirstE c (δ n) (w m) y f (pb (Nat.find hex)) := fun h1 =>
      hF (h1.trans (hLow.pb_mono hjq le_rfl))
    have huniq := hI _ hjq c α₀ γ δ L w m y f pb Γ hmM hB (hLow.mono hjq) hFj b a hb0
      ⟨w', hwj, hwb⟩ hclb
    exact same_chain_level hB.proper G.hloop (helj _ hjq) hab (hord _ hjq hwj) hwj hua hwb
      (fun x₁ x₂ g₁ g₂ m₁ m₂ hE₁ hE₂ => huniq _ _ _ _ _ _ hE₁.symm hE₂.symm)
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
set_option maxHeartbeats 4000000 in
theorem claim56_top (G : GSCtx ends s e k n) {M : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (hIH : ∀ (c' : ι → Fin k) (t : ℕ), pb q < t → t < P →
      Base ends s c' e α₀ γ δ n L w m →
      IsHier ends s c' α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ q t →
      FirstE c' (δ n) (w m) y f t → Elementary ends s c' (TV (L m) y t))
    {a b : Fin k} (hab : a ≠ b) {u : V} {t : ℕ} (ht : pb q < t) (htP : t < P)
    (hu : u ∈ TV (L m) y (t - 1)) (hua : Misses ends s c u a)
    (hwb : Misses ends s c (y t) b) (ha0 : a ≠ α₀)
    (hun : ∀ i, pb q < i → 2 ≤ i → i ≤ t → c (f i) ≠ a)
    (hnd : u ∉ TV (L m) y (pb q) →
      ¬ Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) a ∧
      ¬ Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) b) :
    (kempeGraph ends s c a b).Reachable u (y t) := by
  by_contra hnr
  set Dn := (range (n + 1)).image δ with hDn
  have hc := S.base.proper
  have hLow := S.hier.low
  have hTt : TV (L m) y t ⊆ TV (L m) y (P - 1) := TV_mono (by omega)
  have hTt1 : TV (L m) y (t - 1) ⊆ TV (L m) y (P - 1) := TV_mono (by omega)
  have hUqt : TV (L m) y (pb q) ⊆ TV (L m) y (t - 1) := TV_mono (by omega)
  have hytT : y t ∈ TV (L m) y t := mem_TV_self (by omega) le_rfl
  have hytnew : y t ∉ TV (L m) y (t - 1) := S.hier.new_all (by omega) htP.le
  have huyt : u ≠ y t := fun h => hytnew (h ▸ hu)
  have honlya : ∀ v ∈ TV (L m) y (P - 1), Misses ends s c v a → v = u := by
    intro v hv hm
    by_contra hne
    exact S.el v hv u (hTt1 hu) hne a hm hua
  have honlyb : ∀ v ∈ TV (L m) y (P - 1), Misses ends s c v b → v = y t := by
    intro v hv hm
    by_contra hne
    exact S.el v hv (y t) (hTt hytT) hne b hm hwb
  have hbnotU : ∀ v ∈ TV (L m) y (t - 1), ¬ Misses ends s c v b := fun v hv hm =>
    hytnew ((honlyb v (hTt1 hv) hm) ▸ hv)
  have hyta : ¬ Misses ends s c (y t) a := fun h => huyt (honlya _ (hTt hytT) h).symm
  have haedge : ∃ i ∈ s, Incident ends i (y t) ∧ c i = a := by
    unfold Misses at hyta
    push Not at hyta
    exact hyta
  obtain ⟨i₀, hi₀, hIy, hci₀⟩ := haedge
  obtain ⟨X, Xg, MX, hM1, hX, hX0, hXM⟩ :=
    exists_path_from hc G.hloop hab (Or.inr hwb) hi₀ hIy (Or.inl hci₀)
  have hX0' : MissAB ends s c a b (X 0) := by rw [hX0]; exact Or.inr hwb
  have hK : KempeClosed ends s c a b (pathSet X MX) := hX.kempeClosed hc hM1 hX0' hXM
  have hreach : ∀ l ≤ MX, (kempeGraph ends s c a b).Reachable (y t) (X l) := fun l hl => by
    have := hX.reachable l hl
    rwa [hX0] at this
  have huX : u ∉ pathSet X MX := by
    rintro ⟨l, hl, hl'⟩
    exact hnr (hl' ▸ hreach l hl).symm
  have hytX : y t ∈ pathSet X MX := mem_pathSet.mpr ⟨0, Nat.zero_le _, hX0⟩
  have S' : AState ends s e n c α₀ γ δ L w m y f pb Γ q t :=
    ⟨S.base, ⟨hLow, S.hier.top.take ht.le htP.le, S.hier.fresh⟩, fun h1 => S.first (by omega),
      ht, fun x hx z hz => S.el x (hTt1 hx) z (hTt1 hz)⟩
  have hm : ∀ v ∈ TV (L m) y (t - 1), v ∈ pathSet X MX →
      ¬ Misses ends s c v a ∧ ¬ Misses ends s c v b := fun v hv hC =>
    ⟨fun h => huX ((honlya v (hTt1 hv) h) ▸ hC), hbnotU v hv⟩
  have hcolb : ∀ i, 2 ≤ i → i ≤ t → c (f i) ≠ b := by
    intro i h2 hi hcb
    obtain ⟨v, hv, hmv⟩ := S.hier.taa_all h2 (by omega)
    exact hbnotU v (TV_mono (by omega) hv) (hcb ▸ hmv)
  have hfin : AState ends s e n (kempeSwap ends c a b (pathSet X MX)) α₀ γ δ L w m y f pb Γ q t ∧
      (∀ v ∈ TV (L m) y (t - 1), ∀ d,
        Misses ends s (kempeSwap ends c a b (pathSet X MX)) v d ↔ Misses ends s c v d) →
      False := by
    rintro ⟨Sπ, hm'⟩
    have hel := hIH _ t ht htP Sπ.base Sπ.hier Sπ.first
    have h1 : Misses ends s (kempeSwap ends c a b (pathSet X MX)) (y t) a := by
      have h2 := misses_kempeSwap_of_mem_iff hK hytX a
      rw [Equiv.swap_apply_left] at h2
      exact h2.mpr hwb
    exact hel u (TV_mono (by omega) hu) (y t) hytT huyt a ((hm' u hu a).mpr hua) h1
  by_cases huU : u ∈ TV (L m) y (pb q)
  ·
    have helj : ∀ j ≤ q, Elementary ends s c (TV (L m) y (pb j)) := fun j hj x hx z hz =>
      S.el x (hTt1 (hUqt (TV_mono (hLow.pb_mono hj le_rfl) hx))) z
        (hTt1 (hUqt (TV_mono (hLow.pb_mono hj le_rfl) hz)))
    have hex : ∃ j, ∃ v ∈ TV (L m) y (pb j), Misses ends s c v a := ⟨q, u, huU, hua⟩
    have hjq : Nat.find hex ≤ q := Nat.find_min' hex ⟨u, huU, hua⟩
    have hclmin := hLow.closed_of_min S.base.closed hjq (Nat.find_spec hex)
      (fun r' hr' v' hv' hm'' => Nat.find_min hex hr' ⟨v', hv', hm''⟩)
    set Pr : ℕ → Prop := fun r => (∃ v ∈ TV (L m) y (pb r), Misses ends s c v a) ∧
      ∀ g ∈ s, IsBoundary ends (TV (L m) y (pb r)) g → c g ≠ a with hPr
    have hPr0 : Pr (Nat.find hex) := ⟨Nat.find_spec hex, hclmin⟩
    set r := Nat.findGreatest Pr q with hr
    have hrq : r ≤ q := Nat.findGreatest_le q
    obtain ⟨⟨v, hv, hva⟩, hclr⟩ : Pr r := Nat.findGreatest_spec hjq hPr0
    have hvu : v = u :=
      honlya v (hTt1 (hUqt (TV_mono (hLow.pb_mono hrq le_rfl) hv))) hva
    have huUr : u ∈ TV (L m) y (pb r) := hvu ▸ hv
    have hmax : ∀ j, r < j → j ≤ q → ¬ Pr j := fun j hj hjq' =>
      Nat.findGreatest_is_greatest hj hjq'
    have hUrq : TV (L m) y (pb r) ⊆ TV (L m) y (pb q) := TV_mono (hLow.pb_mono hrq le_rfl)
    have hytUr : y t ∉ TV (L m) y (pb r) := fun h => hytnew (hUqt (hUrq h))
    have hFr : FirstE c (δ n) (w m) y f (pb r) := fun h1 =>
      S.first (by have := hLow.pb_mono hrq le_rfl; have := S.lt; omega)
    have huniq := hI r hrq c α₀ γ δ L w m y f pb Γ hmM S.base (hLow.mono hrq) hFr a b ha0
      ⟨u, huUr, hua⟩ hclr
    have havoid := chain_avoids_of_uniq hc G.hloop (helj r hrq) hab huUr hua huniq hytUr
      (Or.inr hwb) (fun h => hnr h.symm)
    have hdisj : ∀ l ≤ MX, X l ∉ TV (L m) y (pb r) := fun l hl h => havoid _ h (hreach l hl)
    have hdisj' : ∀ v ∈ TV (L m) y (pb r), v ∉ pathSet X MX := by
      rintro v hv ⟨l, hl, rfl⟩
      exact hdisj l hl hv
    have hres : ∀ j, r ≤ j → j < q → ∀ z, (z = a ∨ z = b) →
        (∃ v ∈ TV (L m) y (pb (j + 1)), Misses ends s c v z) →
        GamOf ends s c Dn (Γ j) (TV (L m) y (pb (j + 1))) z := by
      rintro j hrj hjq' z (rfl | rfl) ⟨v', hv', hm''⟩
      · by_contra hnG
        exact hmax (j + 1) (by omega) (by omega)
          ⟨⟨v', hv', hm''⟩, hLow.closed_of_not_gamOf hjq' ⟨v', hv', hm''⟩ hnG⟩
      · exact absurd hm'' (hbnotU v' (hUqt (TV_mono (hLow.pb_mono (i := j + 1) (j := q)
          (by omega) le_rfl) hv')))
    have hfirstedge : 1 ≤ t → kempeSwap ends c a b (pathSet X MX) (f 1) = c (f 1) := by
      intro h1
      obtain ⟨hmem, u₁, hu₁, hJ⟩ := S.hier.joins_all le_rfl (by omega : 1 ≤ P)
      rw [Nat.sub_self, TV_zero] at hu₁
      by_contra hne
      obtain ⟨hcol, -, hC1⟩ := kempeSwap_ne_cases hne
      exact hdisj' u₁ (base_subset_TV _ hu₁)
        ((hK.mem_of_incident hmem hcol hJ.incident_right).mpr hC1)
    have hunlow : ∀ i, pb r < i → i ≤ pb q →
        kempeSwap ends c a b (pathSet X MX) (f i) = c (f i) := by
      intro i hir hiq
      rcases Nat.lt_or_ge i 2 with hi1 | hi2
      · obtain rfl : i = 1 := by omega
        exact hfirstedge (by omega)
      · obtain ⟨j, hj, h2, h3⟩ := IsLow.exists_lvl (by omega : 1 ≤ i) q hLow hiq
        have hrj : r ≤ j := by
          by_contra hlt
          push Not at hlt
          have := hLow.pb_mono (i := j + 1) (j := r) (by omega) hrq
          omega
        refine kempeSwap_eq_of_ne (fun hca => ?_) (hcolb i hi2 (by omega))
        have hUrj : TV (L m) y (pb r) ⊆ TV (L m) y (pb (j + 1)) :=
          TV_mono (hLow.pb_mono (i := r) (j := j + 1) (by omega) (by omega))
        obtain ⟨d, hd, hΓd⟩ := hres j hrj hj a (Or.inl rfl) ⟨u, hUrj huUr, hua⟩
        have hlvl := hLow.lvl j hj
        obtain ⟨v', hv', hm''⟩ := hlvl.use i h2 h3 d (hd.mono (TV_mono (hLow.lt j hj).le))
          (by rw [hca]; exact hΓd)
        exact hd.2 v' (TV_mono (by omega) hv') hm''
    have hun' : ∀ i, pb q < i → i ≤ t →
        kempeSwap ends c a b (pathSet X MX) (f i) = c (f i) := by
      intro i hiq hit
      rcases Nat.lt_or_ge i 2 with hi1 | hi2
      · obtain rfl : i = 1 := by omega
        exact hfirstedge (by omega)
      · exact kempeSwap_eq_of_ne (hun i hiq hi2 hit) (hcolb i hi2 hit)
    exact hfin (S'.swap_out G hab hX hM1 hX0' hXM hm (i₀ := t) ht.le
      (fun h => absurd h (lt_irrefl t)) (fun h => absurd h (lt_irrefl t)) hun'
      (fun h => absurd h (lt_irrefl t)) hrq (Or.inl rfl) ha0 ⟨u, huUr, hua⟩ hdisj hres hunlow)
  ·
    obtain ⟨hnda, hndb⟩ := hnd huU
    have haU : ∀ v ∈ TV (L m) y (pb q), ¬ Misses ends s c v a := fun v hv hm'' =>
      huU ((honlya v (hTt1 (hUqt hv)) hm'') ▸ hv)
    have hbU : ∀ v ∈ TV (L m) y (pb q), ¬ Misses ends s c v b := fun v hv =>
      hbnotU v (hUqt hv)
    have haD : ∀ i ≤ n, δ i ≠ a := fun i hi h =>
      hnda ⟨h ▸ mem_image_of_mem δ (mem_range.mpr (by omega)), haU⟩
    have hbD : ∀ i ≤ n, δ i ≠ b := fun i hi h =>
      hndb ⟨h ▸ mem_image_of_mem δ (mem_range.mpr (by omega)), hbU⟩
    have hun' : ∀ i, pb q < i → i ≤ t →
        kempeSwap ends c a b (pathSet X MX) (f i) = c (f i) := by
      intro i hiq hit
      rcases Nat.lt_or_ge i 2 with hi1 | hi2
      · obtain rfl : i = 1 := by omega
        obtain ⟨-, hf1⟩ := S.first (by omega)
        exact kempeSwap_eq_of_ne (by rw [hf1]; exact haD n le_rfl) (by rw [hf1]; exact hbD n le_rfl)
      · exact kempeSwap_eq_of_ne (hun i hiq hi2 hit) (hcolb i hi2 hit)
    exact hfin (S'.swap_through G hX hM1 hX0' hXM hm (i₀ := t) ht.le
      (fun h => absurd h (lt_irrefl t)) (fun h => absurd h (lt_irrefl t)) hun'
      (fun h => absurd h (lt_irrefl t)) haU hbU haD hbD)
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
theorem chain_last_avoids (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) {a b : Fin k}
    {u w' : V} (hu : u ∈ TV (L m) y (P - 1)) (hw : w' ∈ TV (L m) y (P - 1))
    (hua : Misses ends s c u a) (hwb : Misses ends s c w' b)
    (hR : (kempeGraph ends s c a b).Reachable u w')
    {X : ℕ → V} {Xg : ℕ → ι} {MX : ℕ} (hX : IsChainPath ends s c a b X Xg MX)
    (hX0 : X 0 = y P) (hyP : MissAB ends s c a b (y P)) :
    ∀ v ∈ TV (L m) y (P - 1), v ∈ pathSet X MX →
      ¬ Misses ends s c v a ∧ ¬ Misses ends s c v b := by
  have hc := S.base.proper
  have hyPnew : y P ∉ TV (L m) y (P - 1) :=
    S.hier.new_all (by have := S.lt; omega) le_rfl
  have huP : u ≠ y P := fun h => hyPnew (h ▸ hu)
  have hwP : w' ≠ y P := fun h => hyPnew (h ▸ hw)
  have hreach : ∀ l ≤ MX, (kempeGraph ends s c a b).Reachable (y P) (X l) := fun l hl => by
    have := hX.reachable l hl
    rwa [hX0] at this
  have key : ∀ z, z ∈ pathSet X MX → z ≠ u ∧ z ≠ w' := by
    rintro z ⟨l, hl, rfl⟩
    by_cases huw : u = w'
    ·
      have hne : X l ≠ u := by
        intro h
        rcases Nat.eq_zero_or_pos l with rfl | hpos
        · exact huP (h.symm.trans hX0)
        · have hinc := (hX.joins l hpos hl).incident_left
          rw [h] at hinc
          rcases hX.col l hpos hl with h' | h'
          · exact hua _ (hX.mem l hpos hl) hinc h'
          · exact (huw ▸ hwb) _ (hX.mem l hpos hl) hinc h'
      exact ⟨hne, huw ▸ hne⟩
    · have three : (kempeGraph ends s c a b).Reachable u (y P) → False := fun h =>
        not_three_missing_in_chain hc huw huP hwP (Or.inl hua) (Or.inr hwb) hyP hR h
      exact ⟨fun h => three (h ▸ hreach l hl).symm,
        fun h => three (hR.trans (h ▸ hreach l hl).symm)⟩
  intro v hv hC
  obtain ⟨h1, h2⟩ := key v hC
  refine ⟨fun h => h1 ?_, fun h => h2 ?_⟩
  · by_contra hne
    exact S.el v hv u hu hne a h hua
  · by_contra hne
    exact S.el v hv w' hw hne b h hwb
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι}
def PathTop (ends : ι → V × V) (y : ℕ → V) (f : ℕ → ι) (j P : ℕ) : Prop :=
  ∀ l, j < l → l ≤ P → Joins ends (f l) (y l) (y (l - 1))
theorem PathTop.self (ends : ι → V × V) (y : ℕ → V) (f : ℕ → ι) (P : ℕ) :
    PathTop ends y f P P := fun l h1 h2 => absurd h2 (by omega)
theorem PathTop.mono {y : ℕ → V} {f : ℕ → ι} {j P P' : ℕ} (h : PathTop ends y f j P)
    (hP : P' ≤ P) : PathTop ends y f j P' := fun l h1 h2 => h l h1 (h2.trans hP)
def AStep (ends : ι → V × V) (s : Finset ι) (e : ι) (k n M q j d : ℕ) : Prop :=
  ∀ (c : ι → Fin k) (α₀ γ : Fin k) (δ : ℕ → Fin k) (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ)
    (y : ℕ → V) (f : ℕ → ι) (pb : ℕ → ℕ) (Γ : ℕ → Fin k → Finset (Fin k)) (P : ℕ), m ≤ M →
    Base ends s c e α₀ γ δ n L w m → Elementary ends s c (L m) →
    IsHier ends s c α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ q P →
    FirstE c (δ n) (w m) y f P → P = pb q + d → pb q ≤ j → j ≤ P →
    PathTop ends y f j P → Elementary ends s c (TV (L m) y P)
def AIH (ends : ι → V × V) (s : Finset ι) (e : ι) (k n M q j d : ℕ) : Prop :=
  (∀ j' < j, ∀ d', AStep ends s e k n M q j' d') ∧ ∀ d' < d, AStep ends s e k n M q j d'
theorem stmtA_of_steps {n M q : ℕ}
    (hstep : ∀ j d, AIH ends s e k n M q j d → AStep ends s e k n M q j d) :
    ∀ (c : ι → Fin k) (α₀ γ : Fin k) (δ : ℕ → Fin k) (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ)
      (y : ℕ → V) (f : ℕ → ι) (pb : ℕ → ℕ) (Γ : ℕ → Fin k → Finset (Fin k)) (P : ℕ), m ≤ M →
      Base ends s c e α₀ γ δ n L w m → Elementary ends s c (L m) →
      IsHier ends s c α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ q P →
      FirstE c (δ n) (w m) y f P → Elementary ends s c (TV (L m) y P) := by
  have hall : ∀ j d, AStep ends s e k n M q j d := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ihj =>
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ihd => exact hstep j d ⟨fun j' hj' d' => ihj j' hj' d', fun d' hd' => ihd d' hd'⟩
  intro c α₀ γ δ L w m y f pb Γ P hmM hB helB H hF
  have hle := H.top.le
  exact hall P (P - pb q) c α₀ γ δ L w m y f pb Γ P hmM hB helB H hF (by omega) hle le_rfl
    (PathTop.self ends y f P)
variable {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
omit [Fintype ι] in
theorem IsHier.take {Dn : Finset (Fin k)} {B : Finset V}
    (H : IsHier ends s c α₀ γ Dn B y f pb Γ q P) {t : ℕ} (ht : pb q ≤ t) (htP : t ≤ P) :
    IsHier ends s c α₀ γ Dn B y f pb Γ q t :=
  ⟨H.low, H.top.take ht htP, H.fresh⟩
theorem AIH.initialSegment {M j d : ℕ} (hIH : AIH ends s e k n M q j d) (hmM : m ≤ M)
    (hP : P = pb q + d) (hj : pb q ≤ j) (hjP : j ≤ P) (hpath : PathTop ends y f j P)
    (c' : ι → Fin k) (t : ℕ) (ht : pb q ≤ t) (htP : t < P)
    (hB : Base ends s c' e α₀ γ δ n L w m) (helB : Elementary ends s c' (L m))
    (H : IsHier ends s c' α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ q t)
    (hF : FirstE c' (δ n) (w m) y f t) : Elementary ends s c' (TV (L m) y t) := by
  by_cases hjt : j ≤ t
  · exact hIH.2 (t - pb q) (by omega) c' α₀ γ δ L w m y f pb Γ t hmM hB helB H hF (by omega)
      hj hjt (hpath.mono htP.le)
  · exact hIH.1 t (by omega) (t - pb q) c' α₀ γ δ L w m y f pb Γ t hmM hB helB H hF (by omega)
      ht le_rfl (PathTop.self ends y f t)
theorem AIH.state {M j d : ℕ} (hIH : AIH ends s e k n M q j d) (hmM : m ≤ M)
    (hB : Base ends s c e α₀ γ δ n L w m) (helB : Elementary ends s c (L m))
    (H : IsHier ends s c α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ q P)
    (hF : FirstE c (δ n) (w m) y f P) (hP : P = pb q + d) (hj : pb q ≤ j) (hjP : j ≤ P)
    (hpath : PathTop ends y f j P) (hlt : pb q < P)
    (hnot : ¬ Elementary ends s c (TV (L m) y P)) :
    AState ends s e n c α₀ γ δ L w m y f pb Γ q P ∧
      ∃ α, ∃ v ∈ TV (L m) y (P - 1), Misses ends s c v α ∧ Misses ends s c (y P) α := by
  have hel : Elementary ends s c (TV (L m) y (P - 1)) :=
    hIH.initialSegment hmM hP hj hjP hpath c (P - 1) (by omega) (by omega) hB helB
      (H.take (by omega) (by omega)) (fun h1 => hF (by omega))
  refine ⟨⟨hB, H, hF, hlt, hel⟩, ?_⟩
  unfold Elementary at hnot
  push Not at hnot
  obtain ⟨x, hx, z, hz, hxz, α, hxα, hzα⟩ := hnot
  have hTV : TV (L m) y P = insert (y P) (TV (L m) y (P - 1)) := by
    obtain ⟨P', rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
    rw [TV_succ, Nat.add_sub_cancel]
  rw [hTV] at hx hz
  rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hz with rfl | hz'
  · exact absurd rfl hxz
  · exact ⟨α, z, hz', hzα, hxα⟩
  · exact ⟨α, x, hx', hxα, hzα⟩
  · exact absurd hzα (hel x hx' z hz' hxz α hxα)
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
set_option maxHeartbeats 2000000 in
theorem AState.claim58 (G : GSCtx ends s e k n) {M : ℕ} (hI : ∀ j ≤ q, StmtI ends s e k n M j)
    (hmM : m ≤ M) (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (hyα : Misses ends s c (y P) α₀) :
    ∃ c' : ι → Fin k, AState ends s e n c' α₀ γ δ L w m y f pb Γ q P ∧
      (∀ v ∈ TV (L m) y (P - 1), ∀ d, Misses ends s c' v d ↔ Misses ends s c v d) ∧
      Misses ends s c' (ends e).1 γ ∧ Misses ends s c' (y P) γ := by
  have hc := S.base.proper
  have hLow := S.hier.low
  have hlt := S.lt
  have hxeL : (ends e).1 ∈ L m :=
    S.base.stage_sub (endsSet_subset_stage n (by simp [endsSet]))
  have hxeγ := S.base.gmiss
  have hγα₀ := S.base.gne
  obtain ⟨z₀, hz₀, hz₀α⟩ := S.base.exαL
  have hUP : TV (L m) y (pb q) ⊆ TV (L m) y (P - 1) := TV_mono (by omega)
  have hxeU : (ends e).1 ∈ TV (L m) y (pb q) := base_subset_TV _ hxeL
  have hz₀U : z₀ ∈ TV (L m) y (pb q) := base_subset_TV _ hz₀
  by_cases hyγ : Misses ends s c (y P) γ
  · exact ⟨c, S, fun _ _ _ => Iff.rfl, hxeγ, hyγ⟩
  have hγedge : ∃ i ∈ s, Incident ends i (y P) ∧ c i = γ := by
    unfold Misses at hyγ
    push Not at hyγ
    exact hyγ
  obtain ⟨i₀, hi₀, hIy, hci₀⟩ := hγedge
  obtain ⟨X, Xg, MX, hM1, hX, hX0, hXM⟩ :=
    exists_path_from hc G.hloop hγα₀ (Or.inr hyα) hi₀ hIy (Or.inl hci₀)
  have hX0' : MissAB ends s c γ α₀ (X 0) := by rw [hX0]; exact Or.inr hyα
  have hK : KempeClosed ends s c γ α₀ (pathSet X MX) := hX.kempeClosed hc hM1 hX0' hXM
  have hyX : y P ∈ pathSet X MX := mem_pathSet.mpr ⟨0, Nat.zero_le _, hX0⟩
  have helU : Elementary ends s c (TV (L m) y (pb q)) := fun a ha b hb =>
    S.el a (hUP ha) b (hUP hb)
  have hFq : FirstE c (δ n) (w m) y f (pb q) := fun h1 => S.first (by omega)
  have hR := claim56_low G hI hmM S.base hLow hFq helU hγα₀ hxeU hz₀U hxeγ hz₀α
    (fun j _ _ => base_subset_TV _ hxeL)
  have hm := chain_last_avoids S (hUP hxeU) (hUP hz₀U) hxeγ hz₀α hR hX hX0 (Or.inr hyα)
  have hclγ := hLow.closed_γ S.base.closed S.base.exγL (le_refl q)
  have huniq := hI q le_rfl c α₀ γ δ L w m y f pb Γ hmM S.base hLow hFq γ α₀ hγα₀
    ⟨_, hxeU, hxeγ⟩ hclγ
  have hyU : y P ∉ TV (L m) y (pb q) := fun h =>
    S.hier.new_all (by omega) le_rfl (TV_mono (by omega) h)
  have hnr : ¬ (kempeGraph ends s c γ α₀).Reachable (y P) (ends e).1 := fun hr =>
    (hm _ (hUP hxeU) (KempeClosed.mem_of_reachable hK hyX hr)).1 hxeγ
  have havoid := chain_avoids_of_uniq hc G.hloop helU hγα₀ hxeU hxeγ huniq hyU (Or.inr hyα) hnr
  have hdisj : ∀ l ≤ MX, X l ∉ TV (L m) y (pb q) := fun l hl h =>
    havoid _ h (by have := hX.reachable l hl; rwa [hX0] at this)
  obtain ⟨Sπ, hm'⟩ := S.swap_out G hγα₀ hX hM1 hX0' hXM hm (i₀ := pb q) le_rfl
    (fun _ => ⟨_, hxeU, hxeγ⟩) (fun _ => ⟨z₀, hz₀U, hz₀α⟩) (fun i h1 h2 => absurd h2 (by omega))
    (fun _ x hx d hd hxΓ => by
      obtain ⟨h1, h2, -⟩ := S.hier.top.gsub d hd x hxΓ
      rcases hx with rfl | rfl
      · exact absurd rfl h2
      · exact absurd rfl h1)
    le_rfl (Or.inl rfl) hγα₀ ⟨_, hxeU, hxeγ⟩ hdisj (fun j h1 h2 => absurd h2 (by omega))
    (fun i h1 h2 => absurd h2 (by omega))
  refine ⟨_, Sπ, hm', (hm' _ (hUP hxeU) γ).mpr hxeγ, ?_⟩
  have h2 := misses_kempeSwap_of_mem_iff hK hyX γ
  rw [Equiv.swap_apply_left] at h2
  exact h2.mpr hyα
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
omit [DecidableEq V] [Fintype V] [Fintype ι] in
theorem kempeGraph_comm (c : ι → Fin k) (a b : Fin k) :
    kempeGraph ends s c a b = kempeGraph ends s c b a := by
  ext u v
  constructor <;> rintro ⟨h1, i, hi, hc, h2⟩ <;> exact ⟨h1, i, hi, hc.symm, h2⟩
theorem AState.last_chain (G : GSCtx ends s e k n)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) {a b : Fin k} (hab : a ≠ b)
    (hya : Misses ends s c (y P) a) (hyb : ¬ Misses ends s c (y P) b) :
    ∃ (X : ℕ → V) (Xg : ℕ → ι) (MX : ℕ), 1 ≤ MX ∧ IsChainPath ends s c a b X Xg MX ∧
      X 0 = y P ∧ MissAB ends s c a b (X 0) ∧ MissAB ends s c a b (X MX) := by
  have hbedge : ∃ i ∈ s, Incident ends i (y P) ∧ c i = b := by
    unfold Misses at hyb
    push Not at hyb
    exact hyb
  obtain ⟨i₀, hi₀, hIy, hci₀⟩ := hbedge
  obtain ⟨X, Xg, MX, hM1, hX, hX0, hXM⟩ :=
    exists_path_from S.base.proper G.hloop hab (Or.inl hya) hi₀ hIy (Or.inr hci₀)
  exact ⟨X, Xg, MX, hM1, hX, hX0, by rw [hX0]; exact Or.inl hya, hXM⟩
theorem kempeSwap_keep {a b : Fin k} {C : Set V} (hK : KempeClosed ends s c a b C) {i : ι}
    (hi : i ∈ s) (h : (c i ≠ a ∧ c i ≠ b) ∨ ∃ v, v ∉ C ∧ Incident ends i v) :
    kempeSwap ends c a b C i = c i := by
  rcases h with ⟨h1, h2⟩ | ⟨v, hv, hI⟩
  · exact kempeSwap_eq_of_ne h1 h2
  · by_contra hne
    obtain ⟨hcol, -, hC1⟩ := kempeSwap_ne_cases hne
    exact hv ((hK.mem_of_incident hi hcol hI).mpr hC1)
omit [Fintype ι] in
theorem kempeSwap_stay {a b : Fin k} {C : Set V} :
    ∀ i, kempeSwap ends c a b C i = c i ∨ ((c i = a ∨ c i = b) ∧
      (kempeSwap ends c a b C i = a ∨ kempeSwap ends c a b C i = b)) := by
  intro i
  by_cases h : kempeSwap ends c a b C i = c i
  · exact Or.inl h
  · obtain ⟨h1, h2, -⟩ := kempeSwap_ne_cases h
    exact Or.inr ⟨h1, h2⟩
set_option maxHeartbeats 4000000 in
theorem AState.swap_last_out (G : GSCtx ends s e k n) {M : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) {a b : Fin k} (hab : a ≠ b)
    (hya : Misses ends s c (y P) a) {u w' : V} (hu : u ∈ TV (L m) y (P - 1))
    (hw : w' ∈ TV (L m) y (P - 1)) (hua : Misses ends s c u a) (hwb : Misses ends s c w' b)
    (hR : (kempeGraph ends s c a b).Reachable u w') {r : ℕ} (hr : r ≤ q) (ha0 : a ≠ α₀)
    (huUr : u ∈ TV (L m) y (pb r))
    (hcla : ∀ g ∈ s, IsBoundary ends (TV (L m) y (pb r)) g → c g ≠ a)
    (hres : ∀ j, r ≤ j → j < q → ∀ z, (z = a ∨ z = b) →
      (∃ v ∈ TV (L m) y (pb (j + 1)), Misses ends s c v z) →
      GamOf ends s c ((range (n + 1)).image δ) (Γ j) (TV (L m) y (pb (j + 1))) z)
    (hunlow : ∀ i, pb r < i → i ≤ pb q →
      (c (f i) ≠ a ∧ c (f i) ≠ b) ∨ ∃ v ∈ TV (L m) y (pb r), Incident ends (f i) v)
    {i₀ : ℕ} (hi₀ : pb q ≤ i₀) (hi₀P : i₀ ≤ P)
    (hu₀ : i₀ < P → ∃ u ∈ TV (L m) y i₀, Misses ends s c u a)
    (hw₀ : i₀ < P → ∃ u ∈ TV (L m) y i₀, Misses ends s c u b)
    (hun : ∀ i, pb q < i → i ≤ i₀ →
      (c (f i) ≠ a ∧ c (f i) ≠ b) ∨ ∃ v ∈ TV (L m) y (pb r), Incident ends (f i) v)
    (hΓ : i₀ < P → ∀ x, (x = a ∨ x = b) → ∀ d,
      Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d → x ∈ Γ q d →
      ∃ v ∈ TV (L m) y i₀, Misses ends s c v d) :
    ∃ c' : ι → Fin k, AState ends s e n c' α₀ γ δ L w m y f pb Γ q P ∧
      (∀ v ∈ TV (L m) y (P - 1), ∀ d, Misses ends s c' v d ↔ Misses ends s c v d) ∧
      Misses ends s c' (y P) b ∧ (∀ i, c i ≠ a → c i ≠ b → c' i = c i) ∧
      (∀ i ∈ s, ∀ v ∈ TV (L m) y (pb r), Incident ends i v → c' i = c i) ∧
      (∀ i, c' i = c i ∨ ((c i = a ∨ c i = b) ∧ (c' i = a ∨ c' i = b))) := by
  by_cases hyb : Misses ends s c (y P) b
  · exact ⟨c, S, fun _ _ _ => Iff.rfl, hyb, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl,
      fun _ => Or.inl rfl⟩
  have hc := S.base.proper
  have hLow := S.hier.low
  obtain ⟨X, Xg, MX, hM1, hX, hX0, hX0', hXM⟩ := S.last_chain G hab hya hyb
  have hK : KempeClosed ends s c a b (pathSet X MX) := hX.kempeClosed hc hM1 hX0' hXM
  have hyX : y P ∈ pathSet X MX := mem_pathSet.mpr ⟨0, Nat.zero_le _, hX0⟩
  have hm := chain_last_avoids S hu hw hua hwb hR hX hX0 (Or.inl hya)
  have hUrP : TV (L m) y (pb r) ⊆ TV (L m) y (P - 1) :=
    TV_mono (by have := hLow.pb_mono hr le_rfl; have := S.lt; omega)
  have helr : Elementary ends s c (TV (L m) y (pb r)) := fun x hx z hz =>
    S.el x (hUrP hx) z (hUrP hz)
  have hFr : FirstE c (δ n) (w m) y f (pb r) := fun h1 =>
    S.first (by have := hLow.pb_mono hr le_rfl; have := S.lt; omega)
  have huniq := hI r hr c α₀ γ δ L w m y f pb Γ hmM S.base (hLow.mono hr) hFr a b ha0
    ⟨u, huUr, hua⟩ hcla
  have hyUr : y P ∉ TV (L m) y (pb r) := fun h =>
    S.hier.new_all (by have := S.lt; omega) le_rfl (hUrP h)
  have hnr : ¬ (kempeGraph ends s c a b).Reachable (y P) u := fun hr' =>
    (hm u hu (KempeClosed.mem_of_reachable hK hyX hr')).1 hua
  have havoid := chain_avoids_of_uniq hc G.hloop helr hab huUr hua huniq hyUr (Or.inl hya) hnr
  have hdisj : ∀ l ≤ MX, X l ∉ TV (L m) y (pb r) := fun l hl h =>
    havoid _ h (by have := hX.reachable l hl; rwa [hX0] at this)
  have hdisj' : ∀ v ∈ TV (L m) y (pb r), v ∉ pathSet X MX := by
    rintro v hv ⟨l, hl, rfl⟩
    exact hdisj l hl hv
  have hkeep : ∀ i, 1 ≤ i → i ≤ P → ((c (f i) ≠ a ∧ c (f i) ≠ b) ∨
      ∃ v ∈ TV (L m) y (pb r), Incident ends (f i) v) →
      kempeSwap ends c a b (pathSet X MX) (f i) = c (f i) := by
    intro i h1 hi h
    refine kempeSwap_keep hK (S.hier.joins_all h1 hi).1 ?_
    rcases h with h | ⟨v, hv, hI'⟩
    · exact Or.inl h
    · exact Or.inr ⟨v, hdisj' v hv, hI'⟩
  obtain ⟨Sπ, hm'⟩ := S.swap_out G hab hX hM1 hX0' hXM hm hi₀ hu₀ hw₀
    (fun i h1 h2 => hkeep i (by omega) (by have := S.lt; omega) (hun i h1 h2)) hΓ hr
    (Or.inl rfl) ha0 ⟨u, huUr, hua⟩ hdisj hres
    (fun i h1 h2 => hkeep i (by omega) (by have := S.lt; omega) (hunlow i h1 h2))
  refine ⟨_, Sπ, hm', ?_, fun i h1 h2 => kempeSwap_eq_of_ne h1 h2,
    fun i hi v hv hIv => kempeSwap_keep hK hi (Or.inr ⟨v, hdisj' v hv, hIv⟩),
    kempeSwap_stay⟩
  have h2 := misses_kempeSwap_of_mem_iff hK hyX b
  rw [Equiv.swap_apply_right] at h2
  exact h2.mpr hya
set_option maxHeartbeats 4000000 in
theorem AState.swap_last_outb (G : GSCtx ends s e k n) {M : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) {a b : Fin k} (hab : a ≠ b)
    (hya : Misses ends s c (y P) a) {u w' : V} (hu : u ∈ TV (L m) y (P - 1))
    (hw : w' ∈ TV (L m) y (P - 1)) (hua : Misses ends s c u a) (hwb : Misses ends s c w' b)
    (hR : (kempeGraph ends s c a b).Reachable u w') {r : ℕ} (hr : r ≤ q) (hb0 : b ≠ α₀)
    (hwUr : w' ∈ TV (L m) y (pb r))
    (hclb : ∀ g ∈ s, IsBoundary ends (TV (L m) y (pb r)) g → c g ≠ b)
    (hres : ∀ j, r ≤ j → j < q → ∀ z, (z = a ∨ z = b) →
      (∃ v ∈ TV (L m) y (pb (j + 1)), Misses ends s c v z) →
      GamOf ends s c ((range (n + 1)).image δ) (Γ j) (TV (L m) y (pb (j + 1))) z)
    (hunlow : ∀ i, pb r < i → i ≤ pb q →
      (c (f i) ≠ a ∧ c (f i) ≠ b) ∨ ∃ v ∈ TV (L m) y (pb r), Incident ends (f i) v)
    {i₀ : ℕ} (hi₀ : pb q ≤ i₀) (hi₀P : i₀ ≤ P)
    (hu₀ : i₀ < P → ∃ u ∈ TV (L m) y i₀, Misses ends s c u a)
    (hw₀ : i₀ < P → ∃ u ∈ TV (L m) y i₀, Misses ends s c u b)
    (hun : ∀ i, pb q < i → i ≤ i₀ →
      (c (f i) ≠ a ∧ c (f i) ≠ b) ∨ ∃ v ∈ TV (L m) y (pb r), Incident ends (f i) v)
    (hΓ : i₀ < P → ∀ x, (x = a ∨ x = b) → ∀ d,
      Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d → x ∈ Γ q d →
      ∃ v ∈ TV (L m) y i₀, Misses ends s c v d) :
    ∃ c' : ι → Fin k, AState ends s e n c' α₀ γ δ L w m y f pb Γ q P ∧
      (∀ v ∈ TV (L m) y (P - 1), ∀ d, Misses ends s c' v d ↔ Misses ends s c v d) ∧
      Misses ends s c' (y P) b ∧ (∀ i, c i ≠ a → c i ≠ b → c' i = c i) ∧
      (∀ i ∈ s, ∀ v ∈ TV (L m) y (pb r), Incident ends i v → c' i = c i) ∧
      (∀ i, c' i = c i ∨ ((c i = a ∨ c i = b) ∧ (c' i = a ∨ c' i = b))) := by
  by_cases hyb : Misses ends s c (y P) b
  · exact ⟨c, S, fun _ _ _ => Iff.rfl, hyb, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl,
      fun _ => Or.inl rfl⟩
  have hc := S.base.proper
  have hLow := S.hier.low
  obtain ⟨X, Xg, MX, hM1, hX, hX0, hX0', hXM⟩ := S.last_chain G hab hya hyb
  have hK : KempeClosed ends s c a b (pathSet X MX) := hX.kempeClosed hc hM1 hX0' hXM
  have hyX : y P ∈ pathSet X MX := mem_pathSet.mpr ⟨0, Nat.zero_le _, hX0⟩
  have hm := chain_last_avoids S hu hw hua hwb hR hX hX0 (Or.inl hya)
  have hUrP : TV (L m) y (pb r) ⊆ TV (L m) y (P - 1) :=
    TV_mono (by have := hLow.pb_mono hr le_rfl; have := S.lt; omega)
  have helr : Elementary ends s c (TV (L m) y (pb r)) := fun x hx z hz =>
    S.el x (hUrP hx) z (hUrP hz)
  have hFr : FirstE c (δ n) (w m) y f (pb r) := fun h1 =>
    S.first (by have := hLow.pb_mono hr le_rfl; have := S.lt; omega)
  have huniq := hI r hr c α₀ γ δ L w m y f pb Γ hmM S.base (hLow.mono hr) hFr b a hb0
    ⟨w', hwUr, hwb⟩ hclb
  have hyUr : y P ∉ TV (L m) y (pb r) := fun h =>
    S.hier.new_all (by have := S.lt; omega) le_rfl (hUrP h)
  have hnr : ¬ (kempeGraph ends s c b a).Reachable (y P) w' := fun hr' => by
    rw [← kempeGraph_comm] at hr'
    exact (hm w' hw (KempeClosed.mem_of_reachable hK hyX hr')).2 hwb
  have havoid := chain_avoids_of_uniq hc G.hloop helr hab.symm hwUr hwb huniq hyUr
    (Or.inr hya) hnr
  have hdisj : ∀ l ≤ MX, X l ∉ TV (L m) y (pb r) := fun l hl h => by
    apply havoid _ h
    rw [← kempeGraph_comm]
    have := hX.reachable l hl
    rwa [hX0] at this
  have hdisj' : ∀ v ∈ TV (L m) y (pb r), v ∉ pathSet X MX := by
    rintro v hv ⟨l, hl, rfl⟩
    exact hdisj l hl hv
  have hkeep : ∀ i, 1 ≤ i → i ≤ P → ((c (f i) ≠ a ∧ c (f i) ≠ b) ∨
      ∃ v ∈ TV (L m) y (pb r), Incident ends (f i) v) →
      kempeSwap ends c a b (pathSet X MX) (f i) = c (f i) := by
    intro i h1 hi h
    refine kempeSwap_keep hK (S.hier.joins_all h1 hi).1 ?_
    rcases h with h | ⟨v, hv, hI'⟩
    · exact Or.inl h
    · exact Or.inr ⟨v, hdisj' v hv, hI'⟩
  obtain ⟨Sπ, hm'⟩ := S.swap_out G hab hX hM1 hX0' hXM hm hi₀ hu₀ hw₀
    (fun i h1 h2 => hkeep i (by omega) (by have := S.lt; omega) (hun i h1 h2)) hΓ hr
    (Or.inr rfl) hb0 ⟨w', hwUr, hwb⟩ hdisj hres
    (fun i h1 h2 => hkeep i (by omega) (by have := S.lt; omega) (hunlow i h1 h2))
  refine ⟨_, Sπ, hm', ?_, fun i h1 h2 => kempeSwap_eq_of_ne h1 h2,
    fun i hi v hv hIv => kempeSwap_keep hK hi (Or.inr ⟨v, hdisj' v hv, hIv⟩),
    kempeSwap_stay⟩
  have h2 := misses_kempeSwap_of_mem_iff hK hyX b
  rw [Equiv.swap_apply_right] at h2
  exact h2.mpr hya
set_option maxHeartbeats 4000000 in
theorem AState.swap_last_through (G : GSCtx ends s e k n)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) {a b : Fin k} (hab : a ≠ b)
    (hya : Misses ends s c (y P) a) {u w' : V} (hu : u ∈ TV (L m) y (P - 1))
    (hw : w' ∈ TV (L m) y (P - 1)) (hua : Misses ends s c u a) (hwb : Misses ends s c w' b)
    (hR : (kempeGraph ends s c a b).Reachable u w')
    (ha : ∀ v ∈ TV (L m) y (pb q), ¬ Misses ends s c v a)
    (hb : ∀ v ∈ TV (L m) y (pb q), ¬ Misses ends s c v b)
    (haD : ∀ i ≤ n, δ i ≠ a) (hbD : ∀ i ≤ n, δ i ≠ b)
    {i₀ : ℕ} (hi₀ : pb q ≤ i₀)
    (hu₀ : i₀ < P → ∃ u ∈ TV (L m) y i₀, Misses ends s c u a)
    (hw₀ : i₀ < P → ∃ u ∈ TV (L m) y i₀, Misses ends s c u b)
    (hun : ∀ i, pb q < i → i ≤ i₀ → c (f i) ≠ a ∧ c (f i) ≠ b)
    (hΓ : i₀ < P → ∀ x, (x = a ∨ x = b) → ∀ d,
      Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d → x ∈ Γ q d →
      ∃ v ∈ TV (L m) y i₀, Misses ends s c v d) :
    ∃ c' : ι → Fin k, AState ends s e n c' α₀ γ δ L w m y f pb Γ q P ∧
      (∀ v ∈ TV (L m) y (P - 1), ∀ d, Misses ends s c' v d ↔ Misses ends s c v d) ∧
      Misses ends s c' (y P) b ∧ (∀ i, c i ≠ a → c i ≠ b → c' i = c i) ∧
      (∀ i, c' i = c i ∨ ((c i = a ∨ c i = b) ∧ (c' i = a ∨ c' i = b))) := by
  by_cases hyb : Misses ends s c (y P) b
  · exact ⟨c, S, fun _ _ _ => Iff.rfl, hyb, fun _ _ _ => rfl, fun _ => Or.inl rfl⟩
  have hc := S.base.proper
  obtain ⟨X, Xg, MX, hM1, hX, hX0, hX0', hXM⟩ := S.last_chain G hab hya hyb
  have hK : KempeClosed ends s c a b (pathSet X MX) := hX.kempeClosed hc hM1 hX0' hXM
  have hyX : y P ∈ pathSet X MX := mem_pathSet.mpr ⟨0, Nat.zero_le _, hX0⟩
  have hm := chain_last_avoids S hu hw hua hwb hR hX hX0 (Or.inl hya)
  obtain ⟨Sπ, hm'⟩ := S.swap_through G hX hM1 hX0' hXM hm hi₀ hu₀ hw₀
    (fun i h1 h2 => kempeSwap_eq_of_ne (hun i h1 h2).1 (hun i h1 h2).2) hΓ ha hb haD hbD
  refine ⟨_, Sπ, hm', ?_, fun i h1 h2 => kempeSwap_eq_of_ne h1 h2, kempeSwap_stay⟩
  have h2 := misses_kempeSwap_of_mem_iff hK hyX b
  rw [Equiv.swap_apply_right] at h2
  exact h2.mpr hya
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}
omit [Fintype V] [Fintype ι] in
theorem ProperOn.update_of_misses (hc : ProperOn ends s c) {g : ι} {a b : V}
    (hJ : Joins ends g a b) {α : Fin k} (ha : Misses ends s c a α) (hb : Misses ends s c b α) :
    ProperOn ends s (Function.update c g α) := by
  have key : ∀ j ∈ s, j ≠ g → ∀ v, Incident ends g v → Incident ends j v → c j ≠ α := by
    intro j hj _ v hgv hjv
    rcases hJ.eq_or_eq_of_incident hgv with h | h
    · rw [h] at hjv; exact ha j hj hjv
    · rw [h] at hjv; exact hb j hj hjv
  intro i hi j hj hij ⟨v, hiv, hjv⟩
  by_cases hig : i = g
  · subst hig
    have hji : j ≠ i := fun h => hij h.symm
    rw [Function.update_self, Function.update_of_ne hji]
    exact fun h => key j hj hji v hiv hjv h.symm
  · by_cases hjg : j = g
    · subst hjg
      rw [Function.update_self, Function.update_of_ne hig]
      exact key i hi hig v hjv hiv
    · rw [Function.update_of_ne hig, Function.update_of_ne hjg]
      exact hc i hi j hj hij ⟨v, hiv, hjv⟩
omit [Fintype V] [Fintype ι] in
theorem misses_update_self (hc : ProperOn ends s c) {g : ι} (hg : g ∈ s) {α : Fin k}
    (hgα : c g ≠ α) {x : V} (hx : Incident ends g x) :
    Misses ends s (Function.update c g α) x (c g) := by
  intro i hi hI
  by_cases hig : i = g
  · subst hig; rw [Function.update_self]; exact fun h => hgα h.symm
  · rw [Function.update_of_ne hig]; exact hc i hi g hg hig ⟨x, hI, hx⟩
set_option maxHeartbeats 8000000 in
theorem Base.update_edge (G : GSCtx ends s e k n) (hB : Base ends s c e α₀ γ δ n L w m)
    {g : ι} (hg : g ∈ s) {a b : V} (hJ : Joins ends g a b) (haL : a ∉ L m) (hbL : b ∉ L m)
    {α : Fin k} (ha : Misses ends s c a α) (hb : Misses ends s c b α) (hαα₀ : α ≠ α₀) :
    Base ends s (Function.update c g α) e α₀ γ δ n L w m := by
  have hc := hB.proper
  have hπ : ProperOn ends s (Function.update c g α) := ProperOn.update_of_misses hc hJ ha hb
  have hnotL : ∀ v ∈ L m, ¬ Incident ends g v := fun v hv hI => by
    rcases hJ.eq_or_eq_of_incident hI with h | h
    · exact haL (h ▸ hv)
    · exact hbL (h ▸ hv)
  have hAg : AgreeAt ends s c (Function.update c g α) (L m) := fun i _ v hv hI => by
    by_cases hig : i = g
    · subst hig; exact absurd hI (hnotL v hv)
    · exact (Function.update_of_ne hig α c).symm
  have hTL := hB.stage_sub
  have hAgT := hAg.mono hTL
  have hcgα : c g ≠ α := fun h => ha g hg hJ.incident_left h
  have hclT : Closed ends s c (stage ends s c e α₀ δ n) := stage_closed n
  have hclT' : Closed ends s (Function.update c g α) (stage ends s c e α₀ δ n) :=
    hAgT.closed_iff.mp hclT
  refine hB.of_wAgree G hπ (hAg.wAgree Set.univ) (fun _ _ _ _ => Set.mem_univ _)
    (fun _ _ => Set.mem_univ _) ?_
  intro y h M hE
  by_cases hαδ : α = δ n
  ·
    refine exitStart_of_earsIn hc G.hloop hπ hclT hclT' hB.exα hB.ne hAgT
      (Z := univ.erase a) ?_ ?_ y h M hE
    · intro i _ h1 h2 _
      by_cases hig : i = g
      · exfalso
        subst hig
        rcases hJ with ⟨e1, -⟩ | ⟨-, e2⟩
        · exact (mem_erase.mp h1).1 e1
        · exact (mem_erase.mp h2).1 e2
      · exact (Function.update_of_ne hig α c).symm
    · intro x g' M' hP _ h0 hM _ l hl
      refine mem_erase.mpr ⟨fun hxa => ?_, mem_univ _⟩
      rcases Nat.eq_zero_or_pos l with rfl | hpos
      · exact haL (hTL (by rw [← hxa]; exact h0))
      · rcases Nat.eq_or_lt_of_le hl with rfl | hlt
        · exact haL (hTL (by rw [← hxa]; exact hM))
        · exact hP.not_missAB hc hpos hlt (Or.inr (by rw [hxa, ← hαδ]; exact ha))
  by_cases hθ : c g = α₀ ∨ c g = δ n
  swap
  ·
    push Not at hθ
    have hS : SameOn ends s (Function.update c g α) c α₀ (δ n) := by
      intro i _ hcol
      by_cases hig : i = g
      · exfalso
        subst hig
        rw [Function.update_self] at hcol
        rcases hcol with h' | h' | h' | h'
        · exact hαα₀ h'
        · exact hαδ h'
        · exact hθ.1 h'
        · exact hθ.2 h'
      · exact Function.update_of_ne hig α c
    exact ⟨y, h, M, hE.of_sameOn hS, rfl⟩
  have hstep : ∀ i, (Function.update c g α i = α₀ ∨ Function.update c g α i = δ n) →
      c i = Function.update c g α i := by
    intro i hcol
    by_cases hig : i = g
    · exfalso
      subst hig
      rw [Function.update_self] at hcol
      rcases hcol with h' | h'
      · exact hαα₀ h'
      · exact hαδ h'
    · exact (Function.update_of_ne hig α c).symm
  have hPc : IsChainPath ends s c α₀ (δ n) y h M :=
    hE.path.of_eq (fun l h1 h2 => (hstep _ (hE.path.col l h1 h2)).symm)
  by_cases hMc : MissAB ends s c α₀ (δ n) (y M)
  · exact ⟨y, h, M, ⟨hE.one_le, hPc, hE.start, hE.out, hMc⟩, rfl⟩
  have hyM : Incident ends g (y M) := by
    by_contra hnI
    exact hMc (hE.last.imp (fun h' => (misses_update_iff hnI α₀).mp h')
      (fun h' => (misses_update_iff hnI _).mp h'))
  obtain ⟨p', hJp⟩ : ∃ p', Joins ends g (y M) p' := by
    rcases hJ.eq_or_eq_of_incident hyM with h' | h'
    · exact ⟨b, h' ▸ hJ⟩
    · exact ⟨a, h' ▸ hJ.symm⟩
  have hp'L : p' ∉ L m := by
    rcases hJ.eq_or_eq_of_incident hJp.incident_right with h' | h'
    · rw [h']; exact haL
    · rw [h']; exact hbL
  obtain ⟨z₀, hz₀, hz₀α⟩ := hB.exα
  have hαX : ∀ i ∈ s, IsBoundary ends (stage ends s c e α₀ δ n) i → c i ≠ α₀ :=
    fun i hi hbd h' => hclT i hi hbd z₀ hz₀ (h' ▸ hz₀α)
  have hJ1 := hE.path.joins 1 le_rfl hE.one_le
  simp only [Nat.sub_self] at hJ1
  have hbd1 : IsBoundary ends (stage ends s c e α₀ δ n) (h 1) :=
    hJ1.symm.isBoundary hE.start (hE.out 1 le_rfl hE.one_le)
  have hz₀π : Misses ends s (Function.update c g α) z₀ α₀ := (hAgT.misses_iff hz₀ α₀).mp hz₀α
  have hcol1 : c (h 1) = δ n :=
    (hstep _ (Or.inr (hE.first_colour hclT' ⟨z₀, hz₀, hz₀π⟩))).trans
      (hE.first_colour hclT' ⟨z₀, hz₀, hz₀π⟩)
  obtain ⟨x, g', m', hX, hm'1, hx0, hg1, hcase⟩ :=
    exit_or_return hc G.hloop hB.ne hαX hE.start (hE.path.mem 1 le_rfl hE.one_le) hbd1
      hJ1.incident_right hcol1
  have agree := hPc.agree_of_first hc hX hx0.symm (fun _ _ => hg1.symm)
  rcases hcase with ⟨hxT, hxint⟩ | hEx
  swap
  · exact ⟨x, g', m', hEx, hx0⟩
  exfalso
  have hMm : M < m' := by
    by_contra hle
    push Not at hle
    have h' := (agree m' hle le_rfl).1
    exact hE.out m' hm'1 hle (by rw [h']; exact hxT)
  have hyxM := (agree M le_rfl hMm.le).1
  have hhM := (agree M le_rfl hMm.le).2 hE.one_le
  have hhMg : h M ≠ g := by
    intro heq
    have h' := hE.path.col M hE.one_le le_rfl
    rw [heq, Function.update_self] at h'
    rcases h' with h' | h'
    · exact hαα₀ h'
    · exact hαδ h'
  have hneθ : c (g' M) ≠ c g := by
    rw [← hhM]
    exact hc _ (hE.path.mem M hE.one_le le_rfl) g hg hhMg
      ⟨y M, (hE.path.joins M hE.one_le le_rfl).incident_left, hyM⟩
  have hne12 : c (g' M) ≠ c (g' (M + 1)) := hX.col_ne_succ hc hE.one_le (by omega)
  have hcolM1 : c (g' (M + 1)) = c g := by
    rcases hX.col (M + 1) (by omega) (by omega) with h1 | h1 <;>
      rcases hX.col M hE.one_le hMm.le with h2 | h2 <;> rcases hθ with h3 | h3 <;>
      first
        | exact h1.trans h3.symm
        | exact absurd (h2.trans h1.symm) hne12
        | exact absurd (h2.trans h3.symm) hneθ
  have hJM1 := hX.joins (M + 1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at hJM1
  have hnext : g' (M + 1) = g := by
    by_contra hne
    exact hc _ (hX.mem (M + 1) (by omega) (by omega)) g hg hne
      ⟨y M, by rw [hyxM]; exact hJM1.incident_right, hyM⟩ hcolM1
  have hxM1 : x (M + 1) = p' := by
    rw [hnext, ← hyxM] at hJM1
    exact hJM1.symm.eq_right hJp
  have hR := hX.reverse.mono (show m' - (M + 1) ≤ m' by omega)
  have hRne : ∀ l, 1 ≤ l → l ≤ m' - (M + 1) → g' (m' + 1 - l) ≠ g := by
    intro l h1 h2 heq
    have hJl := hX.joins (m' + 1 - l) (by omega) (by omega)
    rw [heq] at hJl
    have hI := hJl.incident_left
    rcases (hJp.eq_or_eq_of_incident hI) with h' | h'
    · rw [hyxM] at h'
      have := hX.inj _ (by omega) M (by omega) h'
      omega
    · rw [← hxM1] at h'
      have := hX.inj _ (by omega) (M + 1) (by omega) h'
      omega
  have hRπ := hR.of_eq (c' := Function.update c g α)
    (fun l h1 h2 => (Function.update_of_ne (hRne l h1 h2) α c).symm)
  have hR0 : x (m' - 0) ∈ stage ends s c e α₀ δ n := by rw [Nat.sub_zero]; exact hxT
  have hRend : x (m' - (m' - (M + 1))) = p' := by
    rw [show m' - (m' - (M + 1)) = M + 1 by omega]; exact hxM1
  have hp'T : p' ∉ stage ends s c e α₀ δ n := fun h' => hp'L (hTL h')
  have hp'miss : MissAB ends s (Function.update c g α) α₀ (δ n) p' := by
    have := misses_update_self hc hg hcgα hJp.incident_right
    rcases hθ with h' | h'
    · exact Or.inl (h' ▸ this)
    · exact Or.inr (h' ▸ this)
  obtain ⟨l₀, hl₀, -, -, hE₂⟩ := exists_exit_suffix hRπ hR0 (by rw [hRend]; exact hp'T)
    (by rw [hRend]; exact hp'miss)
  have hstπ : stage ends s (Function.update c g α) e α₀ δ n = stage ends s c e α₀ δ n :=
    stage_eq_of_agree_adm hc G.hloop hB.adm (fun i hi => G.exitUniq hi.le) hAgT n le_rfl
  have hadmπ : Adm ends s e (Function.update c g α) α₀ n := hB.adm.of_agreeAt hAgT
  have heq := G.exitUniq le_rfl (Function.update c g α) α₀ δ hπ hadmπ α₀ (δ n)
    ⟨z₀, by rw [hstπ]; exact hz₀, hz₀π⟩ _ _ _ _ _ _ (by rw [hstπ]; exact hE)
    (by rw [hstπ]; exact hE₂)
  have hend : x (m' - (l₀ + (m' - (M + 1) - l₀))) = p' := by
    rw [show m' - (l₀ + (m' - (M + 1) - l₀)) = M + 1 by omega]; exact hxM1
  have heq' : y M = p' := heq.trans hend
  apply G.hloop g
  rcases hJp with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2, heq']
  · rw [e1, e2, heq']
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c c' : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
omit [Fintype ι] in
theorem GClosed.congr {Dn : Finset (Fin k)} {G : Fin k → Finset (Fin k)} {X : Finset V}
    (h : GClosed ends s c Dn G X)
    (hm : ∀ v ∈ X, ∀ d, Misses ends s c' v d ↔ Misses ends s c v d)
    (he : ∀ i ∈ s, ∀ v ∈ X, Incident ends i v → c' i = c i) : GClosed ends s c' Dn G X := by
  intro g hg hb ⟨v, hv, hmv⟩
  have hcg : c' g = c g := by
    unfold IsBoundary at hb
    rcases hb with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact he g hg _ h1 (Or.inl rfl)
    · exact he g hg _ h2 (Or.inr rfl)
  rw [gamOf_congr hm, hcg]
  exact h g hg hb ⟨v, hv, by rw [← hcg]; exact (hm v hv _).mp hmv⟩
omit [Fintype ι] in
theorem IsLow.congr {Dn : Finset (Fin k)} {B : Finset V}
    (h : IsLow ends s c α₀ γ Dn B y f pb Γ q)
    (hm : ∀ v ∈ TV B y (pb q), ∀ d, Misses ends s c' v d ↔ Misses ends s c v d)
    (he : ∀ i ∈ s, ∀ v ∈ TV B y (pb q), Incident ends i v → c' i = c i)
    (ht : ∀ i, 1 ≤ i → i ≤ pb q → c' (f i) = c (f i)) :
    IsLow ends s c' α₀ γ Dn B y f pb Γ q := by
  have hpb : ∀ j ≤ q, TV B y (pb j) ⊆ TV B y (pb q) := fun j hj => TV_mono (h.pb_mono hj le_rfl)
  refine ⟨h.zero, h.lt, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · have hle : pb (j + 1) ≤ pb q := h.pb_mono (i := j + 1) (j := q) (by omega) le_rfl
    exact (h.lvl j hj).congr (t := pb q) ((h.lt j hj).le.trans hle) (by omega) hm
      (fun i hai hib => ht i (by omega) (by omega))
  · exact (h.closed j hj).congr (fun v hv => hm v (hpb (j + 1) (by omega) hv))
      (fun i hi v hv => he i hi v (hpb (j + 1) (by omega) hv))
  · exact (h.fresh j hj).congr (TV_mono (h.lt j (by omega)).le)
      (fun v hv => hm v (hpb (j + 1) (by omega) hv))
omit [Fintype ι] in
theorem IsHier.congr {Dn : Finset (Fin k)} {B : Finset V}
    (H : IsHier ends s c α₀ γ Dn B y f pb Γ q P) (hlt : pb q < P)
    (hm : ∀ v ∈ TV B y (P - 1), ∀ d, Misses ends s c' v d ↔ Misses ends s c v d)
    (he : ∀ i ∈ s, ∀ v ∈ TV B y (pb q), Incident ends i v → c' i = c i)
    (ht : ∀ i, 1 ≤ i → i ≤ P → c' (f i) = c (f i)) :
    IsHier ends s c' α₀ γ Dn B y f pb Γ q P := by
  have hUq : TV B y (pb q) ⊆ TV B y (P - 1) := TV_mono (by omega)
  refine ⟨H.low.congr (fun v hv => hm v (hUq hv)) he (fun i h1 h2 => ht i h1 (by omega)),
    H.top.congr (t := P - 1) (by omega) (by omega) hm (fun i h1 h2 => ht i (by omega) h2),
    fun j hj => ?_⟩
  have hpj : pb j ≤ pb q := H.low.pb_mono (i := j) (j := q) (by omega) le_rfl
  have h1 : pb (j + 1) = pb q := by rw [hj]
  exact (H.fresh j hj).congr (TV_mono (by rw [h1]; exact hpj))
    (fun v hv d => hm v (hUq (h1 ▸ hv)) d)
set_option maxHeartbeats 4000000 in
theorem AState.case1_final (G : GSCtx ends s e k n) {M j d : ℕ}
    (hIH : AIH ends s e k n M q j d) (hmM : m ≤ M)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) (helB : Elementary ends s c (L m))
    (hP : P = pb q + d) (hj : pb q ≤ j) (hjP : j ≤ P) (hpath : PathTop ends y f j P)
    (h2 : pb q + 2 ≤ P) (hJ : Joins ends (f P) (y P) (y (P - 1))) {α : Fin k}
    (hαα₀ : α ≠ α₀) (hα1 : Misses ends s c (y (P - 1)) α) (hα2 : Misses ends s c (y P) α) :
    False := by
  have hc := S.base.proper
  have hfP : f P ∈ s := (S.hier.joins_all (by omega) le_rfl).1
  have hyP : y P ∉ TV (L m) y (P - 1) := S.hier.new_all (by omega) le_rfl
  have hyP1 : y (P - 1) ∉ TV (L m) y (P - 1 - 1) := S.hier.new_all (by omega) (by omega)
  have hyPL : y P ∉ L m := fun h => hyP (base_subset_TV _ h)
  have hyP1L : y (P - 1) ∉ L m := fun h => hyP1 (base_subset_TV _ h)
  have hθα : c (f P) ≠ α := fun h => hα2 (f P) hfP hJ.incident_left h
  have hBπ := S.base.update_edge G hfP hJ hyPL hyP1L hα2 hα1 hαα₀
  set π := Function.update c (f P) α with hπdef
  have hnotI : ∀ v ∈ TV (L m) y (P - 1 - 1), ¬ Incident ends (f P) v := by
    intro v hv hI
    rcases hJ.eq_or_eq_of_incident hI with h | h
    · exact hyP (TV_mono (by omega) (h ▸ hv))
    · exact hyP1 (h ▸ hv)
  have hm : ∀ v ∈ TV (L m) y (P - 1 - 1), ∀ d, Misses ends s π v d ↔ Misses ends s c v d :=
    fun v hv d => misses_update_iff (hnotI v hv) d
  have hUq : TV (L m) y (pb q) ⊆ TV (L m) y (P - 1 - 1) := TV_mono (by omega)
  have he : ∀ i ∈ s, ∀ v ∈ TV (L m) y (pb q), Incident ends i v → π i = c i := by
    intro i _ v hv hI
    by_cases hig : i = f P
    · subst hig; exact absurd hI (hnotI v (hUq hv))
    · exact Function.update_of_ne hig α c
  have ht : ∀ i, 1 ≤ i → i ≤ P - 1 → π (f i) = c (f i) := by
    intro i h1 hi
    by_cases hig : f i = f P
    · exfalso
      obtain ⟨-, u, hu, hJi⟩ := S.hier.joins_all h1 (by omega)
      rw [hig] at hJi
      rcases hJi.eq_or_eq_of_incident hJ.incident_left with h' | h'
      · exact hyP (by rw [h']; exact mem_TV_self h1 hi)
      · exact hyP (by rw [h']; exact TV_mono (by omega) hu)
    · exact Function.update_of_ne hig α c
  have hH' : IsHier ends s π α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ q (P - 1) :=
    (S.hier.take (by omega) (by omega)).congr (by omega) hm he ht
  have hF' : FirstE π (δ n) (w m) y f (P - 1) := fun h1 => by
    obtain ⟨hy1, hf1⟩ := S.first (by omega)
    exact ⟨hy1, (ht 1 le_rfl h1).trans hf1⟩
  have hLsub : L m ⊆ TV (L m) y (P - 1 - 1) := base_subset_TV _
  have helB' : Elementary ends s π (L m) := fun x hx z hz hxz d h1 h2 =>
    helB x hx z hz hxz d ((hm x (hLsub hx) d).mp h1) ((hm z (hLsub hz) d).mp h2)
  have hel := hIH.initialSegment hmM hP hj hjP hpath π (P - 1) (by omega) (by omega) hBπ helB' hH' hF'
  have hθ1 : Misses ends s π (y (P - 1)) (c (f P)) :=
    misses_update_self hc hfP hθα hJ.incident_right
  obtain ⟨v, hv, hvθ⟩ := S.hier.taa_all (by omega : 2 ≤ P) le_rfl
  have hvne : v ≠ y (P - 1) := fun h => (h ▸ hvθ) (f P) hfP hJ.incident_right rfl
  have hv' : v ∈ TV (L m) y (P - 1 - 1) := by
    have hTV : TV (L m) y (P - 1) = insert (y (P - 1)) (TV (L m) y (P - 1 - 1)) := by
      obtain ⟨P', hP'⟩ : ∃ P', P - 1 = P' + 1 := ⟨P - 2, by omega⟩
      rw [hP', TV_succ, Nat.add_sub_cancel]
    rw [hTV] at hv
    exact (mem_insert.mp hv).resolve_left hvne
  exact hel v (TV_mono (by omega) hv') (y (P - 1)) (mem_TV_self (by omega) le_rfl) hvne
    (c (f P)) ((hm v hv' _).mpr hvθ) hθ1
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
omit [Fintype ι] in
theorem IsLow.last_closed {Dn : Finset (Fin k)} {B : Finset V}
    (hLow : IsLow ends s c α₀ γ Dn B y f pb Γ q) (hB : Closed ends s c B)
    (helU : Elementary ends s c (TV B y (pb q))) {a : Fin k} {u : V}
    (huU : u ∈ TV B y (pb q)) (hua : Misses ends s c u a) :
    ∃ r ≤ q, u ∈ TV B y (pb r) ∧ (∀ g ∈ s, IsBoundary ends (TV B y (pb r)) g → c g ≠ a) ∧
      (∀ j, r ≤ j → j < q → (∃ v ∈ TV B y (pb (j + 1)), Misses ends s c v a) →
        GamOf ends s c Dn (Γ j) (TV B y (pb (j + 1))) a) ∧
      ∀ i, pb r < i → i ≤ pb q → c (f i) ≠ a := by
  have hsub : ∀ j ≤ q, TV B y (pb j) ⊆ TV B y (pb q) := fun j hj =>
    TV_mono (hLow.pb_mono hj le_rfl)
  have hex : ∃ j, ∃ v ∈ TV B y (pb j), Misses ends s c v a := ⟨q, u, huU, hua⟩
  have hjq : Nat.find hex ≤ q := Nat.find_min' hex ⟨u, huU, hua⟩
  have hcl0 := hLow.closed_of_min hB hjq (Nat.find_spec hex)
    (fun r' hr' v' hv' hm' => Nat.find_min hex hr' ⟨v', hv', hm'⟩)
  set Pr : ℕ → Prop := fun r => (∃ v ∈ TV B y (pb r), Misses ends s c v a) ∧
    ∀ g ∈ s, IsBoundary ends (TV B y (pb r)) g → c g ≠ a with hPr
  have hPr0 : Pr (Nat.find hex) := ⟨Nat.find_spec hex, hcl0⟩
  set r := Nat.findGreatest Pr q with hr
  have hrq : r ≤ q := Nat.findGreatest_le q
  obtain ⟨⟨v, hv, hva⟩, hclr⟩ : Pr r := Nat.findGreatest_spec hjq hPr0
  have hvu : v = u := by
    by_contra hne
    exact helU v (hsub r hrq hv) u huU hne a hva hua
  have huUr : u ∈ TV B y (pb r) := hvu ▸ hv
  have hres : ∀ j, r ≤ j → j < q → (∃ v ∈ TV B y (pb (j + 1)), Misses ends s c v a) →
      GamOf ends s c Dn (Γ j) (TV B y (pb (j + 1))) a := by
    intro j hrj hjq' hmiss
    by_contra hnG
    exact Nat.findGreatest_is_greatest (show r < j + 1 by omega) (by omega)
      ⟨hmiss, hLow.closed_of_not_gamOf hjq' hmiss hnG⟩
  refine ⟨r, hrq, huUr, hclr, hres, fun i hir hiq hca => ?_⟩
  obtain ⟨j, hj, h2, h3⟩ := IsLow.exists_lvl (by omega : 1 ≤ i) q hLow hiq
  have hrj : r ≤ j := by
    by_contra hlt
    push Not at hlt
    have := hLow.pb_mono (i := j + 1) (j := r) (by omega) hrq
    omega
  have hUrj : TV B y (pb r) ⊆ TV B y (pb (j + 1)) :=
    TV_mono (hLow.pb_mono (i := r) (j := j + 1) (by omega) (by omega))
  obtain ⟨d, hd, hΓd⟩ := hres j hrj hj ⟨u, hUrj huUr, hua⟩
  have hlvl := hLow.lvl j hj
  obtain ⟨v', hv', hm'⟩ := hlvl.use i h2 h3 d (hd.mono (TV_mono (hLow.lt j hj).le))
    (by rw [hca]; exact hΓd)
  exact hd.2 v' (TV_mono (by omega) hv') hm'
theorem AState.first_end (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) :
    ∃ v ∈ L m, Incident ends (f 1) v := by
  obtain ⟨-, u, hu, hJ⟩ := S.hier.joins_all le_rfl (by have := S.lt; omega)
  rw [Nat.sub_self, TV_zero] at hu
  exact ⟨u, hu, hJ.incident_right⟩
theorem AState.only_at (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) {t : ℕ}
    (ht : 1 ≤ t) (htP : t < P) {β : Fin k} (hβ : Misses ends s c (y t) β) :
    ∀ v ∈ TV (L m) y (t - 1), ¬ Misses ends s c v β := by
  intro v hv hm
  have hnew := S.hier.new_all ht htP.le
  exact S.el v (TV_mono (by omega) hv) (y t) (mem_TV_self ht (by omega))
    (fun h => hnew (h ▸ hv)) β hm hβ
theorem AState.not_col_of_only (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) {t : ℕ}
    (ht : 1 ≤ t) (htP : t < P) {β : Fin k} (hβ : Misses ends s c (y t) β) {i : ℕ}
    (h2 : 2 ≤ i) (hit : i ≤ t) : c (f i) ≠ β := by
  intro hcb
  obtain ⟨v, hv, hmv⟩ := S.hier.taa_all h2 (by omega)
  exact S.only_at ht htP hβ v (TV_mono (by omega) hv) (hcb ▸ hmv)
set_option maxHeartbeats 8000000 in
theorem AState.claim510_core (G : GSCtx ends s e k n) {M : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (hIH : ∀ (c' : ι → Fin k) (t : ℕ), pb q < t → t < P →
      Base ends s c' e α₀ γ δ n L w m →
      IsHier ends s c' α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ q t →
      FirstE c' (δ n) (w m) y f t → Elementary ends s c' (TV (L m) y t))
    (h2 : pb q + 2 ≤ P) (hJP : Joins ends (f P) (y P) (y (P - 1)))
    {α : Fin k} (hαα₀ : α ≠ α₀) {u : V} (huU : u ∈ TV (L m) y (pb q))
    (hua : Misses ends s c u α) (hyα : Misses ends s c (y P) α)
    (hf1 : c (f (pb q + 1)) ≠ α) :
    ∃ (c' : ι → Fin k) (β : Fin k) (i : ℕ), AState ends s e n c' α₀ γ δ L w m y f pb Γ q P ∧
      β ≠ α₀ ∧ pb q < i ∧ i < P ∧ Misses ends s c' (y i) β ∧ Misses ends s c' (y P) β := by
  have hLow := S.hier.low
  have hUP : TV (L m) y (pb q) ⊆ TV (L m) y (P - 1) := TV_mono (by omega)
  have helU : Elementary ends s c (TV (L m) y (pb q)) := fun x hx z hz =>
    S.el x (hUP hx) z (hUP hz)
  obtain ⟨r, hrq, huUr, hclr, hresa, hunla⟩ := hLow.last_closed S.base.closed helU huU hua
  obtain ⟨z₀, hz₀, hz₀α⟩ := S.base.exαL
  have hz₀P : z₀ ∈ TV (L m) y (P - 1) := hUP (base_subset_TV _ hz₀)
  obtain ⟨vb, hvb, hvbI⟩ := S.first_end
  have hvbUr : vb ∈ TV (L m) y (pb r) := base_subset_TV _ hvb
  have hfP : f P ∈ s := (S.hier.joins_all (by omega) le_rfl).1
  have key : ∀ t, pb q < t → t < P → (∀ i, pb q < i → i ≤ t → c (f i) ≠ α) →
      ∀ β, Misses ends s c (y t) β → ∀ i₀, t ≤ i₀ → i₀ ≤ P →
      (∀ i, pb q < i → i ≤ i₀ → (c (f i) ≠ α ∧ c (f i) ≠ β) ∨ i = 1) →
      (i₀ < P → ∀ d, Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d →
        α ∈ Γ q d → ∃ v ∈ TV (L m) y i₀, Misses ends s c v d) →
      ∃ (c' : ι → Fin k) (β' : Fin k) (i : ℕ),
        AState ends s e n c' α₀ γ δ L w m y f pb Γ q P ∧ β' ≠ α₀ ∧ pb q < i ∧ i < P ∧
        Misses ends s c' (y i) β' ∧ Misses ends s c' (y P) β' := by
    intro t ht htP hunt β hβ i₀ hti₀ hi₀P hun hΓα
    have hyt : y t ∈ TV (L m) y (P - 1) := mem_TV_self (by omega) (by omega)
    have honly := S.only_at (by omega) htP hβ
    have hβα₀ : β ≠ α₀ := fun h => honly z₀ (base_subset_TV _ hz₀)
      (h ▸ hz₀α)
    have hβα : β ≠ α := fun h => honly u (TV_mono (by omega) huU) (h ▸ hua)
    have hβU : ∀ v ∈ TV (L m) y (pb q), ¬ Misses ends s c v β := fun v hv =>
      honly v (TV_mono (by omega) hv)
    have hR := claim56_top G hI hmM S hIH (Ne.symm hβα) ht htP (TV_mono (by omega) huU) hua
      hβ hαα₀ (fun i h1 _ h2 => hunt i h1 h2) (fun h => absurd huU h)
    obtain ⟨c', S', hm', hyβ, -, -, -⟩ := S.swap_last_out G hI hmM (Ne.symm hβα) hyα
      (TV_mono (by omega) huU) hyt hua hβ hR hrq hαα₀ huUr hclr
      (fun j hrj hjq z hz hmz => by
        rcases hz with rfl | rfl
        · exact hresa j hrj hjq hmz
        · obtain ⟨v, hv, hmv⟩ := hmz
          exact absurd hmv (hβU v (TV_mono (hLow.pb_mono (i := j + 1) (j := q) (by omega)
            le_rfl) hv)))
      (fun i hir hiq => by
        rcases Nat.lt_or_ge i 2 with hi1 | hi2
        · obtain rfl : i = 1 := by omega
          exact Or.inr ⟨vb, hvbUr, hvbI⟩
        · exact Or.inl ⟨hunla i hir hiq, S.not_col_of_only (by omega) htP hβ hi2 (by omega)⟩)
      (i₀ := i₀) (by omega) (by omega) (fun _ => ⟨u, TV_mono (by omega) huU, hua⟩)
      (fun _ => ⟨y t, mem_TV_self (by omega) hti₀, hβ⟩)
      (fun i hiq hii => by
        rcases hun i hiq hii with h | h
        · exact Or.inl h
        · exact Or.inr ⟨vb, hvbUr, by rw [h]; exact hvbI⟩)
      (fun hlt x hx d hd hxΓ => by
        rcases hx with rfl | rfl
        · exact hΓα hlt d hd hxΓ
        · obtain ⟨-, -, v, hv, hmv⟩ := S.hier.top.gsub d hd x hxΓ
          exact absurd hmv (hβU v hv))
    exact ⟨c', β, t, S', hβα₀, ht, htP, (hm' _ hyt β).mpr hβ, hyβ⟩
  have hfPα : c (f P) ≠ α := fun h => hyα (f P) hfP hJP.incident_left h
  by_cases hunused : ∀ i, pb q < i → i ≤ P → c (f i) ≠ α
  ·
    obtain ⟨β, hβ⟩ := exists_misses G.hdeg s c (y (P - 1))
    refine key (P - 1) (by omega) (by omega) (fun i h1 h2 => hunused i h1 (by omega)) β hβ P
      (by omega) le_rfl (fun i hiq hiP => ?_) (fun h => absurd h (lt_irrefl P))
    rcases Nat.lt_or_ge i 2 with hi1 | hi2
    · exact Or.inr (by omega)
    · rcases Nat.eq_or_lt_of_le hiP with rfl | hlt
      · exact Or.inl ⟨hfPα, fun h => hβ (f i) hfP hJP.incident_right h⟩
      · exact Or.inl ⟨hunused i hiq hiP,
          S.not_col_of_only (by omega) (by omega) hβ hi2 (by omega)⟩
  ·
    push Not at hunused
    have hex : ∃ i, pb q < i ∧ i ≤ P ∧ c (f i) = α := hunused
    set j₀ := Nat.find hex with hj₀
    obtain ⟨hj₀q, hj₀P, hcj₀⟩ := Nat.find_spec hex
    have hmin : ∀ i, pb q < i → i < j₀ → c (f i) ≠ α := fun i h1 h2 h3 =>
      Nat.find_min hex h2 ⟨h1, by omega, h3⟩
    have hj₀1 : j₀ ≠ pb q + 1 := fun h => hf1 (h ▸ hcj₀)
    have hj₀P' : j₀ ≠ P := fun h => hfPα (h ▸ hcj₀)
    obtain ⟨β, hβ⟩ := exists_misses G.hdeg s c (y (j₀ - 1))
    refine key (j₀ - 1) (by omega) (by omega) (fun i h1 h2 => hmin i h1 (by omega)) β hβ
      (j₀ - 1) le_rfl (by omega) (fun i hiq hii => ?_) (fun _ d hd hΓ => ?_)
    · rcases Nat.lt_or_ge i 2 with hi1 | hi2
      · exact Or.inr (by omega)
      · exact Or.inl ⟨hmin i hiq (by omega),
          S.not_col_of_only (by omega) (by omega) hβ hi2 hii⟩
    · exact S.hier.top.use j₀ hj₀q hj₀P d hd (by rw [hcj₀]; exact hΓ)
set_option maxHeartbeats 8000000 in
theorem AState.claim510 (G : GSCtx ends s e k n) {M : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (hIH : ∀ (c' : ι → Fin k) (t : ℕ), pb q < t → t < P →
      Base ends s c' e α₀ γ δ n L w m →
      IsHier ends s c' α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ q t →
      FirstE c' (δ n) (w m) y f t → Elementary ends s c' (TV (L m) y t))
    (h2 : pb q + 2 ≤ P) (hJP : Joins ends (f P) (y P) (y (P - 1)))
    {α : Fin k} (hαα₀ : α ≠ α₀) {u : V} (huU : u ∈ TV (L m) y (pb q))
    (hua : Misses ends s c u α) (hyα : Misses ends s c (y P) α) :
    ∃ (c' : ι → Fin k) (β : Fin k) (i : ℕ), AState ends s e n c' α₀ γ δ L w m y f pb Γ q P ∧
      β ≠ α₀ ∧ pb q < i ∧ i < P ∧ Misses ends s c' (y i) β ∧ Misses ends s c' (y P) β := by
  by_cases hf1 : c (f (pb q + 1)) ≠ α
  · exact S.claim510_core G hI hmM hIH h2 hJP hαα₀ huU hua hyα hf1
  push Not at hf1
  have hLow := S.hier.low
  have hUP : TV (L m) y (pb q) ⊆ TV (L m) y (P - 1) := TV_mono (by omega)
  have helU : Elementary ends s c (TV (L m) y (pb q)) := fun x hx z hz =>
    S.el x (hUP hx) z (hUP hz)
  have hxeL : (ends e).1 ∈ L m :=
    S.base.stage_sub (endsSet_subset_stage n (by simp [endsSet]))
  have hxeU : (ends e).1 ∈ TV (L m) y (pb q) := base_subset_TV _ hxeL
  obtain ⟨hmem1, u1, hu1, hJ1⟩ := S.hier.joins_all (by omega : 1 ≤ pb q + 1) (by omega)
  rw [Nat.add_sub_cancel] at hu1
  have hy1U : y (pb q + 1) ∉ TV (L m) y (pb q) := by
    have := S.hier.new_all (by omega : 1 ≤ pb q + 1) (by omega)
    rwa [Nat.add_sub_cancel] at this
  have hbd : IsBoundary ends (TV (L m) y (pb q)) (f (pb q + 1)) := hJ1.symm.isBoundary hu1 hy1U
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := by
    rcases Nat.eq_zero_or_pos q with hq0 | hq
    · exfalso
      subst hq0
      obtain ⟨-, hδ⟩ := S.first (by omega)
      have hpb0 : pb 0 = 0 := hLow.zero
      rw [hpb0, zero_add] at hf1
      rw [hpb0] at huU
      rw [TV_zero] at huU
      exact S.base.delta_not_missing u huU (by rw [← hδ, hf1]; exact hua)
    · exact ⟨q - 1, by omega⟩
  have hG := hLow.closed q' (Nat.lt_succ_self q') (f (pb (q' + 1) + 1)) hmem1 hbd
    ⟨u, huU, by rw [hf1]; exact hua⟩
  rw [hf1] at hG
  obtain ⟨-, hαγ, -⟩ :=
    (hLow.lvl q' (Nat.lt_succ_self q')).gamOf (hG.mono (TV_mono (hLow.lt q' (by omega)).le))
  have hαΓ : ∀ d, Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb (q' + 1))) d →
      α ∉ Γ (q' + 1) d := fun d hd hΓ => by
    obtain ⟨v, hv, hmv⟩ := S.hier.top.use (pb (q' + 1) + 1) (by omega) (by omega) d hd
      (by rw [hf1]; exact hΓ)
    rw [Nat.add_sub_cancel] at hv
    exact hd.2 v hv hmv
  have hFq : FirstE c (δ n) (w m) y f (pb (q' + 1)) := fun h1 => S.first (by omega)
  have hR : (kempeGraph ends s c α γ).Reachable u (ends e).1 := by
    have h := claim56_low G hI hmM S.base hLow hFq helU (Ne.symm hαγ) hxeU huU S.base.gmiss hua
      (fun j _ _ => base_subset_TV _ hxeL)
    rw [kempeGraph_comm] at h
    exact h.symm
  obtain ⟨c', S', hm', hyγ, -, hkeepU, -⟩ := S.swap_last_outb G hI hmM hαγ hyα (hUP huU)
    (hUP hxeU) hua S.base.gmiss hR le_rfl S.base.gne hxeU
    (hLow.closed_γ S.base.closed S.base.exγL le_rfl)
    (fun j h1 h2 => absurd h2 (by omega)) (fun i h1 h2 => absurd h2 (by omega))
    (i₀ := pb (q' + 1) + 1) (by omega) (by omega) (fun _ => ⟨u, TV_mono (by omega) huU, hua⟩)
    (fun _ => ⟨_, TV_mono (by omega) hxeU, S.base.gmiss⟩)
    (fun i hiq hii => by
      obtain rfl : i = pb (q' + 1) + 1 := by omega
      exact Or.inr ⟨u1, hu1, hJ1.incident_right⟩)
    (fun _ x hx d hd hxΓ => by
      rcases hx with rfl | rfl
      · exact absurd hxΓ (hαΓ d hd)
      · obtain ⟨-, h', -⟩ := S.hier.top.gsub d hd x hxΓ
        exact absurd rfl h')
  have hf1' : c' (f (pb (q' + 1) + 1)) ≠ γ := by
    rw [hkeepU _ hmem1 u1 hu1 hJ1.incident_right, hf1]
    exact hαγ
  exact S'.claim510_core G hI hmM hIH h2 hJP S'.base.gne hxeU
    ((hm' _ (hUP hxeU) γ).mpr S.base.gmiss) hyγ hf1'
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
def PrefixIH (ends : ι → V × V) (s : Finset ι) (e : ι) (n : ℕ) (α₀ γ : Fin k)
    (δ : ℕ → Fin k) (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ) (y : ℕ → V) (f : ℕ → ι)
    (pb : ℕ → ℕ) (Γ : ℕ → Fin k → Finset (Fin k)) (q P : ℕ) : Prop :=
  ∀ (c' : ι → Fin k) (t : ℕ), pb q < t → t < P →
    Base ends s c' e α₀ γ δ n L w m →
    IsHier ends s c' α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ q t →
    FirstE c' (δ n) (w m) y f t → Elementary ends s c' (TV (L m) y t)
set_option maxHeartbeats 8000000 in
theorem AState.swap_to_reserved (G : GSCtx ends s e k n) {M : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (hIH : PrefixIH ends s e n α₀ γ δ L w m y f pb Γ q P) {a : Fin k} (ha0 : a ≠ α₀) {t T : ℕ}
    (ht : pb q < t) (htT : t ≤ T) (hTP : T < P) (hat : Misses ends s c (y t) a)
    (haP : Misses ends s c (y P) a)
    (hunA : ∀ j, pb q < j → 2 ≤ j → j ≤ T → c (f j) ≠ a) {d₀ x : Fin k}
    (hd₀ : Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d₀) (hx : x ∈ Γ q d₀)
    (hd₀T : ∃ v ∈ TV (L m) y T, Misses ends s c v d₀)
    (hunX : ∀ j, pb q < j → j ≤ T → c (f j) ≠ x) :
    ∃ c' : ι → Fin k, AState ends s e n c' α₀ γ δ L w m y f pb Γ q P ∧
      (∀ v ∈ TV (L m) y (P - 1), ∀ d, Misses ends s c' v d ↔ Misses ends s c v d) ∧
      Misses ends s c' (y P) x ∧ (∀ j, c j ≠ a → c j ≠ x → c' j = c j) ∧
      (∀ j ∈ s, ∀ v ∈ L m, Incident ends j v → c' j = c j) ∧
      (∀ j, c' j = c j ∨ ((c j = a ∨ c j = x) ∧ (c' j = a ∨ c' j = x))) := by
  have hLow := S.hier.low
  have hUP : TV (L m) y (pb q) ⊆ TV (L m) y (P - 1) := TV_mono (by omega)
  have helU : Elementary ends s c (TV (L m) y (pb q)) := fun z hz z' hz' =>
    S.el z (hUP hz) z' (hUP hz')
  obtain ⟨hx0, -, w', hw'U, hw'x⟩ := S.hier.top.gsub d₀ hd₀ x hx
  have honlyA := S.only_at (by omega) (by omega) hat
  have haU : ∀ v ∈ TV (L m) y (pb q), ¬ Misses ends s c v a := fun v hv =>
    honlyA v (TV_mono (by omega) hv)
  have hxa : x ≠ a := fun h => haU w' hw'U (h ▸ hw'x)
  have hR : (kempeGraph ends s c a x).Reachable (y t) w' := by
    have h := claim56_top G hI hmM S hIH hxa ht (by omega) (TV_mono (by omega) hw'U) hw'x hat
      hx0 (fun j h1 _ h2 => hunX j h1 (by omega)) (fun h => absurd hw'U h)
    rw [kempeGraph_comm] at h
    exact h.symm
  obtain ⟨r, hrq, hw'Ur, hclx, hresx, hunlx⟩ := hLow.last_closed S.base.closed helU hw'U hw'x
  obtain ⟨vb, hvb, hvbI⟩ := S.first_end
  have hvbUr : vb ∈ TV (L m) y (pb r) := base_subset_TV _ hvb
  obtain ⟨c', S', hm', hyx, hkab, hkU, hst⟩ := S.swap_last_outb G hI hmM (Ne.symm hxa) haP
    (mem_TV_self (by omega) (by omega)) (hUP hw'U) hat hw'x hR hrq hx0 hw'Ur hclx
    (fun j hrj hjq z hz hmz => by
      rcases hz with rfl | rfl
      · obtain ⟨v, hv, hmv⟩ := hmz
        exact absurd hmv (haU v (TV_mono (hLow.pb_mono (i := j + 1) (j := q) (by omega)
          le_rfl) hv))
      · exact hresx j hrj hjq hmz)
    (fun j hjr hjq => by
      rcases Nat.lt_or_ge j 2 with hj1 | hj2
      · obtain rfl : j = 1 := by omega
        exact Or.inr ⟨vb, hvbUr, hvbI⟩
      · exact Or.inl ⟨S.not_col_of_only (by omega) (by omega) hat hj2 (by omega),
          hunlx j hjr hjq⟩)
    (i₀ := T) (by omega) (by omega) (fun _ => ⟨y t, mem_TV_self (by omega) htT, hat⟩)
    (fun _ => ⟨w', TV_mono (by omega) hw'U, hw'x⟩)
    (fun j hjq hjT => by
      rcases Nat.lt_or_ge j 2 with hj1 | hj2
      · obtain rfl : j = 1 := by omega
        exact Or.inr ⟨vb, hvbUr, hvbI⟩
      · exact Or.inl ⟨hunA j hjq hj2 hjT, hunX j hjq hjT⟩)
    (fun _ z hz d hd hzΓ => by
      rcases hz with rfl | rfl
      · obtain ⟨-, -, v, hv, hmv⟩ := S.hier.top.gsub d hd z hzΓ
        exact absurd hmv (haU v hv)
      · by_cases hdd : d = d₀
        · rw [hdd]; exact hd₀T
        · exact absurd hx (Finset.disjoint_left.mp (S.hier.top.gdisj d d₀ hd hd₀ hdd) hzΓ))
  exact ⟨c', S', hm', hyx, hkab, fun j hj v hv hIv => hkU j hj v (base_subset_TV _ hv) hIv,
    hst⟩
set_option maxHeartbeats 8000000 in
theorem AState.swap_from_reserved (G : GSCtx ends s e k n) {M : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (hIH : PrefixIH ends s e n α₀ γ δ L w m y f pb Γ q P) {d₀ x : Fin k}
    (hd₀ : Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d₀) (hx : x ∈ Γ q d₀)
    (hxP : Misses ends s c (y P) x) {b : Fin k} {t T : ℕ} (ht : pb q < t) (htT : t ≤ T)
    (hTP : T < P) (hbt : Misses ends s c (y t) b)
    (hd₀T : ∃ v ∈ TV (L m) y T, Misses ends s c v d₀)
    (hunX : ∀ j, pb q < j → j ≤ T → c (f j) ≠ x)
    (hunB : ∀ j, pb q < j → 2 ≤ j → j ≤ T → c (f j) ≠ b) :
    ∃ c' : ι → Fin k, AState ends s e n c' α₀ γ δ L w m y f pb Γ q P ∧
      (∀ v ∈ TV (L m) y (P - 1), ∀ d, Misses ends s c' v d ↔ Misses ends s c v d) ∧
      Misses ends s c' (y P) b ∧ (∀ j, c j ≠ x → c j ≠ b → c' j = c j) ∧
      (∀ j ∈ s, ∀ v ∈ L m, Incident ends j v → c' j = c j) ∧
      (∀ j, c' j = c j ∨ ((c j = x ∨ c j = b) ∧ (c' j = x ∨ c' j = b))) := by
  have hLow := S.hier.low
  have hUP : TV (L m) y (pb q) ⊆ TV (L m) y (P - 1) := TV_mono (by omega)
  have helU : Elementary ends s c (TV (L m) y (pb q)) := fun z hz z' hz' =>
    S.el z (hUP hz) z' (hUP hz')
  obtain ⟨hx0, -, w', hw'U, hw'x⟩ := S.hier.top.gsub d₀ hd₀ x hx
  have honlyB := S.only_at (by omega) (by omega) hbt
  have hbU : ∀ v ∈ TV (L m) y (pb q), ¬ Misses ends s c v b := fun v hv =>
    honlyB v (TV_mono (by omega) hv)
  have hxb : x ≠ b := fun h => hbU w' hw'U (h ▸ hw'x)
  have hR := claim56_top G hI hmM S hIH hxb ht (by omega) (TV_mono (by omega) hw'U) hw'x hbt
    hx0 (fun j h1 _ h2 => hunX j h1 (by omega)) (fun h => absurd hw'U h)
  obtain ⟨r, hrq, hw'Ur, hclx, hresx, hunlx⟩ := hLow.last_closed S.base.closed helU hw'U hw'x
  obtain ⟨vb, hvb, hvbI⟩ := S.first_end
  have hvbUr : vb ∈ TV (L m) y (pb r) := base_subset_TV _ hvb
  obtain ⟨c', S', hm', hyb, hkab, hkU, hst⟩ := S.swap_last_out G hI hmM hxb hxP (hUP hw'U)
    (mem_TV_self (by omega) (by omega)) hw'x hbt hR hrq hx0 hw'Ur hclx
    (fun j hrj hjq z hz hmz => by
      rcases hz with rfl | rfl
      · exact hresx j hrj hjq hmz
      · obtain ⟨v, hv, hmv⟩ := hmz
        exact absurd hmv (hbU v (TV_mono (hLow.pb_mono (i := j + 1) (j := q) (by omega)
          le_rfl) hv)))
    (fun j hjr hjq => by
      rcases Nat.lt_or_ge j 2 with hj1 | hj2
      · obtain rfl : j = 1 := by omega
        exact Or.inr ⟨vb, hvbUr, hvbI⟩
      · exact Or.inl ⟨hunlx j hjr hjq,
          S.not_col_of_only (by omega) (by omega) hbt hj2 (by omega)⟩)
    (i₀ := T) (by omega) (by omega) (fun _ => ⟨w', TV_mono (by omega) hw'U, hw'x⟩)
    (fun _ => ⟨y t, mem_TV_self (by omega) htT, hbt⟩)
    (fun j hjq hjT => by
      rcases Nat.lt_or_ge j 2 with hj1 | hj2
      · obtain rfl : j = 1 := by omega
        exact Or.inr ⟨vb, hvbUr, hvbI⟩
      · exact Or.inl ⟨hunX j hjq hjT, hunB j hjq hj2 hjT⟩)
    (fun _ z hz d hd hzΓ => by
      rcases hz with rfl | rfl
      · by_cases hdd : d = d₀
        · rw [hdd]; exact hd₀T
        · exact absurd hx (Finset.disjoint_left.mp (S.hier.top.gdisj d d₀ hd hd₀ hdd) hzΓ)
      · obtain ⟨-, -, v, hv, hmv⟩ := S.hier.top.gsub d hd z hzΓ
        exact absurd hmv (hbU v hv))
  exact ⟨c', S', hm', hyb, hkab, fun j hj v hv hIv => hkU j hj v (base_subset_TV _ hv) hIv,
    hst⟩
set_option maxHeartbeats 8000000 in
theorem AState.claim511_step (G : GSCtx ends s e k n) {M : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (hIH : PrefixIH ends s e n α₀ γ δ L w m y f pb Γ q P)
    {j₀ : ℕ} (hpath : ∀ l, j₀ < l → l ≤ P → Joins ends (f l) (y l) (y (l - 1)))
    {α : Fin k} (hαα₀ : α ≠ α₀) {i : ℕ} (hi : pb q < i) (hj₀i : j₀ ≤ i) (hiP : i + 1 < P)
    (hαi : Misses ends s c (y i) α) (hαP : Misses ends s c (y P) α) :
    ∃ (c' : ι → Fin k) (β : Fin k), AState ends s e n c' α₀ γ δ L w m y f pb Γ q P ∧
      β ≠ α₀ ∧ Misses ends s c' (y (i + 1)) β ∧ Misses ends s c' (y P) β := by
  obtain ⟨β, hβ⟩ := exists_misses G.hdeg s c (y (i + 1))
  have hJ1 : Joins ends (f (i + 1)) (y (i + 1)) (y i) := by
    have := hpath (i + 1) (by omega) (by omega)
    rwa [Nat.add_sub_cancel] at this
  have hfi1 : f (i + 1) ∈ s := (S.hier.joins_all (by omega) (by omega)).1
  have hyi1P : y (i + 1) ∈ TV (L m) y (P - 1) := mem_TV_self (by omega) (by omega)
  have hyiP : y i ∈ TV (L m) y (P - 1) := mem_TV_self (by omega) (by omega)
  have honlyα := S.only_at (by omega) (by omega) hαi
  have honlyβ := S.only_at (by omega) (by omega) hβ
  rw [Nat.add_sub_cancel] at honlyβ
  have hUi : TV (L m) y (pb q) ⊆ TV (L m) y (i - 1) := TV_mono (by omega)
  have hαU : ∀ v ∈ TV (L m) y (pb q), ¬ Misses ends s c v α := fun v hv => honlyα v (hUi hv)
  have hβU : ∀ v ∈ TV (L m) y (pb q), ¬ Misses ends s c v β := fun v hv =>
    honlyβ v (TV_mono (by omega) hv)
  obtain ⟨z₀, hz₀, hz₀α⟩ := S.base.exαL
  have hβα₀ : β ≠ α₀ := fun h => hβU z₀ (base_subset_TV _ hz₀) (h ▸ hz₀α)
  have hunα : ∀ j, pb q < j → 2 ≤ j → j ≤ i + 1 → c (f j) ≠ α := by
    intro j h1 h2 h3
    rcases Nat.eq_or_lt_of_le h3 with rfl | hlt
    · exact fun h => hαi (f (i + 1)) hfi1 hJ1.incident_right h
    · exact S.not_col_of_only (by omega) (by omega) hαi h2 (by omega)
  have hunβ : ∀ j, pb q < j → 2 ≤ j → j ≤ i + 1 → c (f j) ≠ β := fun j _ h2 h3 =>
    S.not_col_of_only (by omega) (by omega) hβ h2 h3
  obtain ⟨vb, hvb, hvbI⟩ := S.first_end
  have hkeep : ∀ (c₁ : ι → Fin k) (a x : Fin k),
      (∀ j, pb q < j → 2 ≤ j → j ≤ i + 1 → c (f j) ≠ a) →
      (∀ j, pb q < j → j ≤ i + 1 → c (f j) ≠ x) →
      (∀ j, c j ≠ a → c j ≠ x → c₁ j = c j) →
      (∀ j ∈ s, ∀ v ∈ L m, Incident ends j v → c₁ j = c j) →
      ∀ j, pb q < j → j ≤ i + 1 → c₁ (f j) = c (f j) := by
    intro c₁ a x ha hx hk hkL j h1 h2
    rcases Nat.lt_or_ge j 2 with hj1 | hj2
    · obtain rfl : j = 1 := by omega
      exact hkL (f 1) (S.hier.joins_all le_rfl (by omega)).1 vb hvb hvbI
    · exact hk (f j) (ha j h1 hj2 h2) (hx j h1 h2)
  by_cases hβD : β ∈ (range (n + 1)).image δ
  ·
    have hdβ : Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) β := ⟨hβD, hβU⟩
    obtain ⟨x, hx⟩ : (Γ q β).Nonempty := by
      rw [← Finset.card_pos, S.hier.top.gcard β hdβ]; omega
    have hunX : ∀ j, pb q < j → j ≤ i + 1 → c (f j) ≠ x := by
      intro j h1 h2 hcx
      obtain ⟨v, hv, hmv⟩ := S.hier.top.use j h1 (by omega) β hdβ (by rw [hcx]; exact hx)
      exact honlyβ v (TV_mono (by omega) hv) hmv
    obtain ⟨c₁, S₁, hm₁, hyx, hk₁, hkL₁, -⟩ := S.swap_to_reserved G hI hmM hIH hαα₀ (t := i)
      (T := i + 1) hi (by omega) hiP hαi hαP hunα hdβ hx
      ⟨y (i + 1), mem_TV_self (by omega) le_rfl, hβ⟩ hunX
    have hU1 : ∀ v ∈ TV (L m) y (pb q), ∀ d,
        Misses ends s c₁ v d ↔ Misses ends s c v d := fun v hv =>
      hm₁ v (TV_mono (by omega) hv)
    have hk := hkeep c₁ α x hunα hunX hk₁ hkL₁
    have hβ₁ : Misses ends s c₁ (y (i + 1)) β := (hm₁ _ hyi1P β).mpr hβ
    obtain ⟨c₂, S₂, hm₂, hyβ, -, -⟩ := S₁.swap_from_reserved G hI hmM hIH
      ((dang_congr hU1).mpr hdβ) hx hyx (t := i + 1) (T := i + 1) (by omega) le_rfl hiP hβ₁
      ⟨y (i + 1), mem_TV_self (by omega) le_rfl, hβ₁⟩
      (fun j h1 h2 => by rw [hk j h1 h2]; exact hunX j h1 h2)
      (fun j h1 h2 h3 => by rw [hk j h1 h3]; exact hunβ j h1 h2 h3)
    exact ⟨c₂, β, S₂, hβα₀, (hm₂ _ hyi1P β).mpr hβ₁, hyβ⟩
  by_cases hαD : α ∈ (range (n + 1)).image δ
  ·
    have hdα : Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) α := ⟨hαD, hαU⟩
    obtain ⟨x, hx, hxne⟩ := Finset.exists_mem_ne
      (show 1 < (Γ q α).card by rw [S.hier.top.gcard α hdα]; omega) (c (f (i + 1)))
    have hunX : ∀ j, pb q < j → j ≤ i + 1 → c (f j) ≠ x := by
      intro j h1 h2 hcx
      rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
      · exact hxne hcx.symm
      · obtain ⟨v, hv, hmv⟩ := S.hier.top.use j h1 (by omega) α hdα (by rw [hcx]; exact hx)
        exact honlyα v (TV_mono (by omega) hv) hmv
    obtain ⟨c₁, S₁, hm₁, hyx, hk₁, hkL₁, -⟩ := S.swap_to_reserved G hI hmM hIH hαα₀ (t := i)
      (T := i + 1) hi (by omega) hiP hαi hαP hunα hdα hx
      ⟨y i, mem_TV_self (by omega) (by omega), hαi⟩ hunX
    have hU1 : ∀ v ∈ TV (L m) y (pb q), ∀ d,
        Misses ends s c₁ v d ↔ Misses ends s c v d := fun v hv =>
      hm₁ v (TV_mono (by omega) hv)
    have hk := hkeep c₁ α x hunα hunX hk₁ hkL₁
    have hβ₁ : Misses ends s c₁ (y (i + 1)) β := (hm₁ _ hyi1P β).mpr hβ
    have hαi₁ : Misses ends s c₁ (y i) α := (hm₁ _ hyiP α).mpr hαi
    obtain ⟨c₂, S₂, hm₂, hyβ, -, -⟩ := S₁.swap_from_reserved G hI hmM hIH
      ((dang_congr hU1).mpr hdα) hx hyx (t := i + 1) (T := i + 1) (by omega) le_rfl hiP hβ₁
      ⟨y i, mem_TV_self (by omega) (by omega), hαi₁⟩
      (fun j h1 h2 => by rw [hk j h1 h2]; exact hunX j h1 h2)
      (fun j h1 h2 h3 => by rw [hk j h1 h3]; exact hunβ j h1 h2 h3)
    exact ⟨c₂, β, S₂, hβα₀, (hm₂ _ hyi1P β).mpr hβ₁, hyβ⟩
  have haD : ∀ j ≤ n, δ j ≠ α := fun j hj h =>
    hαD (by rw [← h]; exact mem_image_of_mem δ (mem_range.mpr (by omega)))
  have hbD : ∀ j ≤ n, δ j ≠ β := fun j hj h =>
    hβD (by rw [← h]; exact mem_image_of_mem δ (mem_range.mpr (by omega)))
  have hαβ : α ≠ β := fun h => honlyβ (y i) (mem_TV_self (by omega) le_rfl) (h ▸ hαi)
  have hR := claim56_top G hI hmM S hIH hαβ (t := i + 1) (by omega) hiP
    (by rw [Nat.add_sub_cancel]; exact mem_TV_self (by omega) le_rfl) hαi hβ hαα₀ hunα
    (fun _ => ⟨fun hd => hαD hd.1, fun hd => hβD hd.1⟩)
  have hf1 : 1 ≤ P → c (f 1) = δ n := fun h => (S.first h).2
  obtain ⟨c', S', hm', hyβ, -, -⟩ := S.swap_last_through G hαβ hαP hyiP hyi1P hαi hβ hR hαU hβU
    haD hbD (i₀ := i + 1) (by omega) (fun _ => ⟨y i, mem_TV_self (by omega) (by omega), hαi⟩)
    (fun _ => ⟨y (i + 1), mem_TV_self (by omega) le_rfl, hβ⟩)
    (fun j h1 h2 => by
      rcases Nat.lt_or_ge j 2 with hj1 | hj2
      · obtain rfl : j = 1 := by omega
        rw [hf1 (by omega)]
        exact ⟨haD n le_rfl, hbD n le_rfl⟩
      · exact ⟨hunα j h1 hj2 h2, hunβ j h1 hj2 h2⟩)
    (fun _ z hz d hd hzΓ => by
      obtain ⟨-, -, v, hv, hmv⟩ := S.hier.top.gsub d hd z hzΓ
      rcases hz with rfl | rfl
      · exact absurd hmv (hαU v hv)
      · exact absurd hmv (hβU v hv))
  exact ⟨c', β, S', hβα₀, (hm' _ hyi1P β).mpr hβ, hyβ⟩
theorem AState.claim511 (G : GSCtx ends s e k n) {M : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M)
    (hIH : PrefixIH ends s e n α₀ γ δ L w m y f pb Γ q P)
    {j₀ : ℕ} (hpath : ∀ l, j₀ < l → l ≤ P → Joins ends (f l) (y l) (y (l - 1))) :
    ∀ (N : ℕ) (c : ι → Fin k) (α : Fin k) (i : ℕ), P - 1 - i = N →
      AState ends s e n c α₀ γ δ L w m y f pb Γ q P → α ≠ α₀ → pb q < i → j₀ ≤ i → i < P →
      Misses ends s c (y i) α → Misses ends s c (y P) α →
      ∃ (c' : ι → Fin k) (β : Fin k), AState ends s e n c' α₀ γ δ L w m y f pb Γ q P ∧
        β ≠ α₀ ∧ Misses ends s c' (y (P - 1)) β ∧ Misses ends s c' (y P) β := by
  intro N
  induction N with
  | zero =>
    intro c α i hN S hαα₀ hi _ hiP hαi hαP
    obtain rfl : i = P - 1 := by omega
    exact ⟨c, α, S, hαα₀, hαi, hαP⟩
  | succ N ih =>
    intro c α i hN S hαα₀ hi hj₀i hiP hαi hαP
    obtain ⟨c', β, S', hβ, hβi, hβP⟩ :=
      S.claim511_step G hI hmM hIH hpath hαα₀ hi hj₀i (by omega) hαi hαP
    exact ih c' β (i + 1) (by omega) S' hβ (by omega) (by omega) (by omega) hβi hβP
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
theorem AIH.prefixIH {M j d : ℕ} (hIH : AIH ends s e k n M q j d) (hmM : m ≤ M)
    (hBL : ∀ c' : ι → Fin k, Base ends s c' e α₀ γ δ n L w m → Elementary ends s c' (L m))
    (hP : P = pb q + d) (hj : pb q ≤ j) (hjP : j ≤ P) (hpath : PathTop ends y f j P) :
    PrefixIH ends s e n α₀ γ δ L w m y f pb Γ q P := fun c' t ht htP hB H hF =>
  hIH.initialSegment hmM hP hj hjP hpath c' t ht.le htP hB (hBL c' hB) H hF
set_option maxHeartbeats 4000000 in
theorem AState.case1 (G : GSCtx ends s e k n) {M j d : ℕ}
    (hI : ∀ j' ≤ q, StmtI ends s e k n M j') (hmM : m ≤ M) (hIH : AIH ends s e k n M q j d)
    (hBL : ∀ c' : ι → Fin k, Base ends s c' e α₀ γ δ n L w m → Elementary ends s c' (L m))
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) (hP : P = pb q + d) (hj : pb q ≤ j)
    (hj1 : j ≤ pb q + 1) (hjP : j ≤ P) (hpath : PathTop ends y f j P) (h2 : pb q + 2 ≤ P)
    {α : Fin k} (hαα₀ : α ≠ α₀) {v : V} (hv : v ∈ TV (L m) y (P - 1))
    (hvα : Misses ends s c v α) (hyα : Misses ends s c (y P) α) : False := by
  have hPIH := hIH.prefixIH (Γ := Γ) hmM hBL hP hj hjP hpath
  have hpath' : ∀ l, pb q + 1 < l → l ≤ P → Joins ends (f l) (y l) (y (l - 1)) :=
    fun l h1 h2 => hpath l (by omega) h2
  have hJP := hpath' P (by omega) le_rfl
  obtain ⟨c₁, β, i, S₁, hβ0, hi, hiP, hβi, hβP⟩ : ∃ (c₁ : ι → Fin k) (β : Fin k) (i : ℕ),
      AState ends s e n c₁ α₀ γ δ L w m y f pb Γ q P ∧ β ≠ α₀ ∧ pb q < i ∧ i < P ∧
      Misses ends s c₁ (y i) β ∧ Misses ends s c₁ (y P) β := by
    by_cases hvU : v ∈ TV (L m) y (pb q)
    · exact S.claim510 G hI hmM hPIH h2 hJP hαα₀ hvU hvα hyα
    · rcases mem_TV.mp hv with hvL | ⟨t, ht1, htP, hyt⟩
      · exact absurd (base_subset_TV _ hvL) hvU
      · have htq : pb q < t := by
          by_contra hle
          push Not at hle
          exact hvU (hyt ▸ mem_TV_self ht1 hle)
        exact ⟨c, α, t, S, hαα₀, htq, by omega, hyt ▸ hvα, hyα⟩
  obtain ⟨c₂, β', S₂, hβ'0, hβ'1, hβ'P⟩ :=
    AState.claim511 G hI hmM hPIH hpath' (P - 1 - i) c₁ β i rfl S₁ hβ0 hi (by omega) hiP hβi
      hβP
  exact S₂.case1_final G hIH hmM (hBL c₂ S₂.base) hP hj hjP hpath h2 hJP hβ'0 hβ'1 hβ'P
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {P : ℕ}
omit [Fintype V] [Fintype ι] in
theorem EarStep.not_missAB (hc : ProperOn ends s c) {d : Fin k} {T Li : Finset V} {v : V}
    (h : EarStep ends s c α₀ d T Li v) (hTL : T ⊆ Li) : ¬ MissAB ends s c α₀ d v := by
  obtain ⟨x, g, M, hP, h0, hM, hint, l, hlM, hseg, hxv, hvL⟩ := h
  have hl1M : l + 1 < M := by
    rcases Nat.lt_or_ge (l + 1) M with h | h
    · exact h
    · obtain rfl : M = l + 1 := by omega
      exact absurd (hxv ▸ hTL hM) hvL
  rw [← hxv]
  exact hP.not_missAB hc (by omega) (by omega)
set_option maxHeartbeats 2000000 in
theorem AState.claim59_zero (G : GSCtx ends s e k n)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ 0 P) (hP : P = pb 0 + 1) {α : Fin k}
    (hαα₀ : α ≠ α₀) {v : V} (hv : v ∈ TV (L m) y (P - 1)) (hvα : Misses ends s c v α)
    (hyα : Misses ends s c (y P) α) : False := by
  have hc := S.base.proper
  have hLow := S.hier.low
  have hpb0 : pb 0 = 0 := hLow.zero
  have hP1 : P = 1 := by omega
  subst hP1
  have hvL : v ∈ L m := by rwa [Nat.sub_self, TV_zero] at hv
  obtain ⟨hy1, -⟩ := S.first le_rfl
  have hwL := S.base.w_notMem
  have hsub := S.base.stage_sub
  have hclα : ∀ g ∈ s, IsBoundary ends (L m) g → c g ≠ α := fun g hg hb h =>
    S.base.closed g hg hb v hvL (h ▸ hvα)
  obtain ⟨z₀, hz₀, hz₀α⟩ := S.base.exαL
  have hclα₀ : ∀ g ∈ s, IsBoundary ends (L m) g → c g ≠ α₀ := fun g hg hb h =>
    S.base.closed g hg hb z₀ hz₀ (h ▸ hz₀α)
  by_cases hyα₀ : Misses ends s c (y 1) α₀
  · exact S.base.ear.not_missAB hc hsub (Or.inl (hy1 ▸ hyα₀))
  have hedge : ∃ i ∈ s, Incident ends i (y 1) ∧ c i = α₀ := by
    unfold Misses at hyα₀
    push Not at hyα₀
    exact hyα₀
  obtain ⟨i₀, hi₀, hIy, hci₀⟩ := hedge
  obtain ⟨X, Xg, MX, hM1, hX, hX0, hXM⟩ :=
    exists_path_from hc G.hloop hαα₀ (Or.inl hyα) hi₀ hIy (Or.inr hci₀)
  have hX0' : MissAB ends s c α α₀ (X 0) := by rw [hX0]; exact Or.inl hyα
  have hK : KempeClosed ends s c α α₀ (pathSet X MX) := hX.kempeClosed hc hM1 hX0' hXM
  have hyX : y 1 ∈ pathSet X MX := mem_pathSet.mpr ⟨0, Nat.zero_le _, hX0⟩
  have hKL : KempeClosed ends s c α α₀ {u | u ∈ L m} := kempeClosed_of_colClosed hclα hclα₀
  have hout : ∀ l ≤ MX, X l ∉ TV (L m) y (pb 0) := by
    intro l hl h
    rw [hpb0, TV_zero] at h
    have h' := (hX.mem_iff_of_closed hKL l hl).mp h
    rw [hX0, hy1] at h'
    exact hwL h'
  have hBπ := S.base.kempe_path G hLow le_rfl hαα₀ hαα₀
    ⟨v, by rw [hpb0, TV_zero]; exact hvL, hvα⟩ hX hM1 hX0' hXM hout
  have hmiss : Misses ends s (kempeSwap ends c α α₀ (pathSet X MX)) (w m) α₀ := by
    have h2 := misses_kempeSwap_of_mem_iff hK hyX α₀
    rw [Equiv.swap_apply_right] at h2
    rw [← hy1]
    exact h2.mpr hyα
  exact hBπ.ear.not_missAB hBπ.proper hBπ.stage_sub (Or.inl hmiss)
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
omit [Fintype V] [Fintype ι] in
theorem reachable_eq_of_misses_both {a b : Fin k} {v x : V} (hva : Misses ends s c v a)
    (hvb : Misses ends s c v b) (hr : (kempeGraph ends s c a b).Reachable v x) : x = v := by
  obtain ⟨W⟩ := hr
  cases W with
  | nil => rfl
  | cons h _ =>
    exfalso
    obtain ⟨-, i, hi, hcol, hends⟩ := h
    have hI : Incident ends i v := by
      rcases hends with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
    rcases hcol with h | h
    · exact hva i hi hI h
    · exact hvb i hi hI h
theorem no_exit_of_isolated (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {W : Finset V} (hel : Elementary ends s c W) {γ' β : Fin k} (hγβ : γ' ≠ β) {z : V}
    (hzW : z ∈ W) (hzγ : Misses ends s c z γ') (hzβ : Misses ends s c z β)
    (hI : ∀ (x₁ x₂ : ℕ → V) (g₁ g₂ : ℕ → ι) (m₁ m₂ : ℕ), IsExit ends s c γ' β W x₁ g₁ m₁ →
      IsExit ends s c γ' β W x₂ g₂ m₂ → x₁ m₁ = x₂ m₂)
    {x : ℕ → V} {g : ℕ → ι} {M : ℕ} (hE : IsExit ends s c γ' β W x g M) : False := by
  obtain ⟨hi, hI', hcol⟩ := hE.last_edge
  obtain ⟨z₂, hz₂a, hz₂m, hrz₂⟩ := exists_other_end hc hloop hγβ hE.last hi hI' hcol
  by_cases hz₂W : z₂ ∈ W
  · have hz₂z : z₂ = z := by
      by_contra hne
      rcases hz₂m with h | h
      · exact hel z₂ hz₂W z hzW hne γ' h hzγ
      · exact hel z₂ hz₂W z hzW hne β h hzβ
    rw [hz₂z] at hrz₂
    have hxz := reachable_eq_of_misses_both hzγ hzβ hrz₂.symm
    exact hE.out M hE.one_le le_rfl (by rw [hxz]; exact hzW)
  · obtain ⟨x', g', m', hE', hxm'⟩ := exists_exit_of_reachable
      (hrz₂.symm.trans (hE.path.reachable M le_rfl).symm) hE.start hz₂W hz₂m
    exact hz₂a (hxm'.symm.trans (hI _ _ _ _ _ _ hE' hE))
set_option maxHeartbeats 4000000 in
theorem AState.claim59_pos (G : GSCtx ends s e k n) {M : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) (hq : 0 < q) (hP : P = pb q + 1)
    {α : Fin k} (hαα₀ : α ≠ α₀) {v : V} (hv : v ∈ TV (L m) y (P - 1))
    (hvα : Misses ends s c v α) (hyα : Misses ends s c (y P) α) : False := by
  have hc := S.base.proper
  have hLow := S.hier.low
  have hP1 : P - 1 = pb q := by omega
  rw [hP1] at hv
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have hpos : 1 ≤ pb (q' + 1) := by
    have h0 := hLow.zero
    have h1 := hLow.pb_mono (i := 0) (j := q') (Nat.zero_le _) (by omega)
    have h2 := hLow.lt q' (Nat.lt_succ_self q')
    omega
  set U := TV (L m) y (pb (q' + 1)) with hU
  have hxeL : (ends e).1 ∈ L m :=
    S.base.stage_sub (endsSet_subset_stage n (by simp [endsSet]))
  have hxeU : (ends e).1 ∈ U := base_subset_TV _ hxeL
  have hxeγ := S.base.gmiss
  have hγα₀ := S.base.gne
  have hUP : U ⊆ TV (L m) y (P - 1) := by rw [hP1]
  have hyU : y P ∉ U := by
    have := S.hier.new_all (by omega) le_rfl
    rwa [hP1] at this
  have hfmem : f P ∈ s := S.hier.top.mem P (by omega) le_rfl
  obtain ⟨u, huU', hJ⟩ := S.hier.top.joins P (by omega) le_rfl
  have huU : u ∈ U := by rwa [hP1] at huU'
  obtain ⟨vβ, hvβ', hvββ⟩ := S.hier.top.taa P (by omega) le_rfl (by omega)
  have hvβU : vβ ∈ U := by rwa [hP1] at hvβ'
  set β := c (f P) with hβdef
  have hbd : IsBoundary ends U (f P) := hJ.symm.isBoundary huU hyU
  have hG := hLow.closed q' (Nat.lt_succ_self q') (f P) hfmem hbd ⟨vβ, hvβU, hvββ⟩
  obtain ⟨hβα₀, hβγ, -⟩ :=
    (hLow.lvl q' (Nat.lt_succ_self q')).gamOf (hG.mono (TV_mono (hLow.lt q' (by omega)).le))
  have hβα : β ≠ α := fun h => hyα (f P) hfmem hJ.incident_left h
  obtain ⟨c', S', hm', hyγ', hfP'⟩ : ∃ c' : ι → Fin k,
      AState ends s e n c' α₀ γ δ L w m y f pb Γ (q' + 1) P ∧
      (∀ v ∈ TV (L m) y (P - 1), ∀ d, Misses ends s c' v d ↔ Misses ends s c v d) ∧
      Misses ends s c' (y P) γ ∧ c' (f P) = β := by
    by_cases hyγ : Misses ends s c (y P) γ
    · exact ⟨c, S, fun _ _ _ => Iff.rfl, hyγ, rfl⟩
    have hγα : γ ≠ α := fun h => hyγ (h ▸ hyα)
    have hγedge : ∃ i ∈ s, Incident ends i (y P) ∧ c i = γ := by
      unfold Misses at hyγ
      push Not at hyγ
      exact hyγ
    obtain ⟨i₀, hi₀, hIy, hci₀⟩ := hγedge
    obtain ⟨X, Xg, MX, hM1, hX, hX0, hXM⟩ :=
      exists_path_from hc G.hloop hγα (Or.inr hyα) hi₀ hIy (Or.inl hci₀)
    have hX0' : MissAB ends s c γ α (X 0) := by rw [hX0]; exact Or.inr hyα
    have hK : KempeClosed ends s c γ α (pathSet X MX) := hX.kempeClosed hc hM1 hX0' hXM
    have hyX : y P ∈ pathSet X MX := mem_pathSet.mpr ⟨0, Nat.zero_le _, hX0⟩
    have helU : Elementary ends s c U := fun a ha b hb => S.el a (hUP ha) b (hUP hb)
    have hFq : FirstE c (δ n) (w m) y f (pb (q' + 1)) := fun h1 => S.first (by omega)
    have hR := claim56_low G hI hmM S.base hLow hFq helU hγα hxeU hv hxeγ hvα
      (fun j _ _ => base_subset_TV _ hxeL)
    have hm := chain_last_avoids S (hUP hxeU) (hUP hv) hxeγ hvα hR hX hX0 (Or.inr hyα)
    have hclγ := hLow.closed_γ S.base.closed S.base.exγL (le_refl (q' + 1))
    have huniq := hI (q' + 1) le_rfl c α₀ γ δ L w m y f pb Γ hmM S.base hLow hFq γ α hγα₀
      ⟨_, hxeU, hxeγ⟩ hclγ
    have hnr : ¬ (kempeGraph ends s c γ α).Reachable (y P) (ends e).1 := fun hr =>
      (hm _ (hUP hxeU) (KempeClosed.mem_of_reachable hK hyX hr)).1 hxeγ
    have havoid := chain_avoids_of_uniq hc G.hloop helU hγα hxeU hxeγ huniq hyU
      (Or.inr hyα) hnr
    have hdisj : ∀ l ≤ MX, X l ∉ U := fun l hl h =>
      havoid _ h (by have := hX.reachable l hl; rwa [hX0] at this)
    have hfP : kempeSwap ends c γ α (pathSet X MX) (f P) = c (f P) :=
      kempeSwap_eq_of_ne (fun h => hβγ h) (fun h => hβα h)
    obtain ⟨Sπ, hm''⟩ := S.swap_out G hγα hX hM1 hX0' hXM hm (i₀ := P) (by omega)
      (fun h => absurd h (lt_irrefl P)) (fun h => absurd h (lt_irrefl P))
      (fun i h1 h2 => by rw [show i = P by omega]; exact hfP)
      (fun h => absurd h (lt_irrefl P)) le_rfl (Or.inl rfl) hγα₀ ⟨_, hxeU, hxeγ⟩ hdisj
      (fun j h1 h2 => absurd h2 (by omega)) (fun i h1 h2 => absurd h2 (by omega))
    refine ⟨_, Sπ, hm'', ?_, hfP⟩
    have h2 := misses_kempeSwap_of_mem_iff hK hyX γ
    rw [Equiv.swap_apply_left] at h2
    exact h2.mpr hyα
  have hc' := S'.base.proper
  have hLow' := S'.hier.low
  have helU' : Elementary ends s c' U := fun a ha b hb => S'.el a (hUP ha) b (hUP hb)
  have hFq' : FirstE c' (δ n) (w m) y f (pb (q' + 1)) := fun h1 => S'.first (by omega)
  have hxeγ' : Misses ends s c' (ends e).1 γ := (hm' _ (hUP hxeU) γ).mpr hxeγ
  have hvβ' : Misses ends s c' vβ β := (hm' _ (hUP hvβU) β).mpr hvββ
  have hclγ' := hLow'.closed_γ S'.base.closed S'.base.exγL (le_refl (q' + 1))
  have huniq' := hI (q' + 1) le_rfl c' α₀ γ δ L w m y f pb Γ hmM S'.base hLow' hFq' γ β
    hγα₀ ⟨_, hxeU, hxeγ'⟩ hclγ'
  have huy : u ≠ y P := fun h => hyU (h ▸ huU)
  set x : ℕ → V := fun i => if i = 0 then u else y P with hxdef
  have hx0 : x 0 = u := if_pos rfl
  have hx1 : x 1 = y P := if_neg one_ne_zero
  have hE : IsExit ends s c' γ β U x (fun _ => f P) 1 := by
    refine ⟨le_rfl, ⟨?_, fun l _ _ => hfmem, fun l h1 h2 => Or.inr hfP', fun l h1 h2 => ?_⟩,
      by rw [hx0]; exact huU, fun l h1 h2 => ?_, by rw [hx1]; exact Or.inl hyγ'⟩
    · intro a ha b hb hab
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
      · rfl
      · rw [hx0, hx1] at hab; exact absurd hab huy
      · rw [hx0, hx1] at hab; exact absurd hab.symm huy
      · rfl
    · obtain rfl : l = 1 := by omega
      show Joins ends (f P) (x 1) (x (1 - 1))
      rw [Nat.sub_self, hx0, hx1]; exact hJ
    · obtain rfl : l = 1 := by omega
      rw [hx1]; exact hyU
  by_cases hxeβ : Misses ends s c' (ends e).1 β
  · exact no_exit_of_isolated hc' G.hloop helU' (Ne.symm hβγ) hxeU hxeγ' hxeβ huniq' hE
  · exact no_exit_of_both_missing hc' G.hloop helU' (Ne.symm hβγ) hxeU hvβU hxeγ' hvβ' hxeβ
      huniq' hE
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι}
def CaseRest (ends : ι → V × V) (s : Finset ι) (e : ι) (k n M q j d : ℕ) : Prop :=
  ∀ (c : ι → Fin k) (α₀ γ : Fin k) (δ : ℕ → Fin k) (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ)
    (y : ℕ → V) (f : ℕ → ι) (pb : ℕ → ℕ) (Γ : ℕ → Fin k → Finset (Fin k)) (P : ℕ), m ≤ M →
    (∀ c' : ι → Fin k, Base ends s c' e α₀ γ δ n L w m → Elementary ends s c' (L m)) →
    AState ends s e n c α₀ γ δ L w m y f pb Γ q P → P = pb q + d → pb q + 2 ≤ j →
    j ≤ P → PathTop ends y f j P → ¬ Joins ends (f j) (y j) (y (j - 1)) →
    ∀ α : Fin k, α ≠ α₀ → ∀ v ∈ TV (L m) y (P - 1), Misses ends s c v α →
    Misses ends s c (y P) α → False
def BaseElem (ends : ι → V × V) (s : Finset ι) (e : ι) (k n M : ℕ) : Prop :=
  ∀ (c : ι → Fin k) (α₀ γ : Fin k) (δ : ℕ → Fin k) (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ),
    m ≤ M → Base ends s c e α₀ γ δ n L w m → Elementary ends s c (L m)
set_option maxHeartbeats 4000000 in
theorem astep (G : GSCtx ends s e k n) {M q j d : ℕ} (hI : ∀ j' ≤ q, StmtI ends s e k n M j')
    (hAprev : ∀ q' < q, StmtA ends s e k n M q') (hBE : BaseElem ends s e k n M)
    (hIH : AIH ends s e k n M q j d) (hrest : CaseRest ends s e k n M q j d) :
    AStep ends s e k n M q j d := by
  intro c α₀ γ δ L w m y f pb Γ P hmM hB helB H hF hPd hj hjP hpath
  have hBL : ∀ c' : ι → Fin k, Base ends s c' e α₀ γ δ n L w m → Elementary ends s c' (L m) :=
    fun c' hB' => hBE c' α₀ γ δ L w m hmM hB'
  by_cases hd0 : d = 0
  · subst hd0
    rw [Nat.add_zero] at hPd
    subst hPd
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · rw [H.low.zero, TV_zero]; exact helB
    · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      exact hAprev q' (by omega) c α₀ γ δ L w m y f pb Γ (pb (q' + 1)) hmM hB H.low.isHier hF
  by_contra hnot
  obtain ⟨S, α, v, hv, hvα, hyα⟩ := hIH.state hmM hB helB H hF hPd hj hjP hpath (by omega) hnot
  have hxeP : (ends e).1 ∈ TV (L m) y (P - 1) :=
    base_subset_TV _ (hB.stage_sub (endsSet_subset_stage n (by simp [endsSet])))
  obtain ⟨c₁, α₁, v₁, S₁, hα₁, hv₁, hv₁α, hyα₁⟩ : ∃ (c₁ : ι → Fin k) (α₁ : Fin k) (v₁ : V),
      AState ends s e n c₁ α₀ γ δ L w m y f pb Γ q P ∧ α₁ ≠ α₀ ∧
      v₁ ∈ TV (L m) y (P - 1) ∧ Misses ends s c₁ v₁ α₁ ∧ Misses ends s c₁ (y P) α₁ := by
    by_cases hαα₀ : α = α₀
    · subst hαα₀
      obtain ⟨c', S', -, hxe, hyγ⟩ := S.claim58 G hI hmM hyα
      exact ⟨c', γ, _, S', hB.gne, hxeP, hxe, hyγ⟩
    · exact ⟨c, α, v, S, hαα₀, hv, hvα, hyα⟩
  have h2 : pb q + 2 ≤ P := by
    by_contra hlt
    have hP1 : P = pb q + 1 := by have := S₁.lt; omega
    rcases Nat.eq_zero_or_pos q with hq0 | hq
    · subst hq0
      exact S₁.claim59_zero G hP1 hα₁ hv₁ hv₁α hyα₁
    · exact S₁.claim59_pos G hI hmM hq hP1 hα₁ hv₁ hv₁α hyα₁
  by_cases hj1 : j ≤ pb q + 1
  · exact S₁.case1 G hI hmM hIH hBL hPd hj hj1 hjP hpath h2 hα₁ hv₁ hv₁α hyα₁
  by_cases hJ : Joins ends (f j) (y j) (y (j - 1))
  · have hpath' : PathTop ends y f (j - 1) P := by
      intro l h1 h2'
      rcases Nat.eq_or_lt_of_le (show j ≤ l by omega) with rfl | hlt
      · exact hJ
      · exact hpath l hlt h2'
    have hel := hIH.1 (j - 1) (by omega) d c₁ α₀ γ δ L w m y f pb Γ P hmM S₁.base
      (hBL c₁ S₁.base) S₁.hier S₁.first hPd (by omega) (by omega) hpath'
    have hyPP : y P ∈ TV (L m) y P := mem_TV_self (by omega) le_rfl
    have hvne : v₁ ≠ y P := fun h => S₁.hier.new_all (by omega) le_rfl (h ▸ hv₁)
    exact hel v₁ (TV_mono (by omega) hv₁) (y P) hyPP hvne α₁ hv₁α hyα₁
  exact hrest c₁ α₀ γ δ L w m y f pb Γ P hmM hBL S₁ hPd (by omega) hjP hpath hJ α₁ hα₁ v₁ hv₁
    hv₁α hyα₁
theorem stmtA_of_rest (G : GSCtx ends s e k n) {M q : ℕ}
    (hI : ∀ j' ≤ q, StmtI ends s e k n M j') (hAprev : ∀ q' < q, StmtA ends s e k n M q')
    (hBE : BaseElem ends s e k n M)
    (hrest : ∀ j d, AIH ends s e k n M q j d → CaseRest ends s e k n M q j d) :
    StmtA ends s e k n M q := by
  intro c α₀ γ δ L w m y f pb Γ P hmM hB H hF
  exact stmtA_of_steps (fun j d hIH => astep G hI hAprev hBE hIH (hrest j d hIH))
    c α₀ γ δ L w m y f pb Γ P hmM hB (hBE c α₀ γ δ L w m hmM hB) H hF
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
theorem TV_graft_le {B : Finset V} {x : ℕ → V} {t i : ℕ} (h : i ≤ t) :
    TV B (graftV y x t) i = TV B y i :=
  TV_congr fun j _ h2 => graftV_of_le (by omega)
theorem mem_TV_graft {B : Finset V} {x : ℕ → V} {t l : ℕ} {v : V} :
    v ∈ TV B (graftV y x t) (t + l) ↔ v ∈ TV B y t ∨ ∃ i, 1 ≤ i ∧ i ≤ l ∧ x i = v := by
  rw [mem_TV, mem_TV]
  constructor
  · rintro (h | ⟨j, h1, h2, h3⟩)
    · exact Or.inl (Or.inl h)
    · by_cases hjt : j ≤ t
      · rw [graftV_of_le hjt] at h3
        exact Or.inl (Or.inr ⟨j, h1, hjt, h3⟩)
      · rw [graftV_of_gt (by omega)] at h3
        exact Or.inr ⟨j - t, by omega, by omega, h3⟩
  · rintro ((h | ⟨j, h1, h2, h3⟩) | ⟨i, h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, h1, by omega, by rw [graftV_of_le h2]; exact h3⟩
    · exact Or.inr ⟨t + i, by omega, by omega, by
        rw [graftV_of_gt (by omega), Nat.add_sub_cancel_left]; exact h3⟩
omit [Fintype ι] in
theorem IsLvl.graft {Dn : Finset (Fin k)} {B : Finset V} {a t : ℕ}
    {G : Fin k → Finset (Fin k)} (h : IsLvl ends s c α₀ γ Dn B y f a P G) (hat : a ≤ t)
    (htP : t ≤ P) {α β : Fin k} (hα : ∃ v ∈ TV B y t, Misses ends s c v α)
    (hβ : ∃ v ∈ TV B y t, Misses ends s c v β)
    (hαu : ∀ d, Dang ends s c Dn (TV B y a) d → α ∈ G d → ∃ v ∈ TV B y t, Misses ends s c v d)
    (hβu : ∀ d, Dang ends s c Dn (TV B y a) d → β ∈ G d → ∃ v ∈ TV B y t, Misses ends s c v d)
    {x : ℕ → V} {g : ℕ → ι} {M : ℕ} (hP : IsChainPath ends s c α β x g M)
    (hx0 : x 0 ∈ TV B y t) (hout : ∀ l, 1 ≤ l → l ≤ M → x l ∉ TV B y t) :
    IsLvl ends s c α₀ γ Dn B (graftV y x t) (graftE f g t) a (t + M) G := by
  have h0 : IsLvl ends s c α₀ γ Dn B (graftV y x t) (graftE f g t) a t G :=
    (h.take hat htP).congr_seq (fun j _ hj => graftV_of_le hj) (fun j _ hj => graftE_of_le hj)
  have hTVt : ∀ i, t ≤ i → TV B y t ⊆ TV B (graftV y x t) i := fun i hi => by
    rw [← TV_graft_le (x := x) (le_refl t)]; exact TV_mono hi
  have hTVa : TV B (graftV y x t) a = TV B y a := TV_graft_le hat
  have hcol : ∀ i, t < i → i ≤ t + M → (c (graftE f g t i) = α ∨ c (graftE f g t i) = β) :=
    fun i h1 h2 => by rw [graftE_of_gt h1]; exact hP.col (i - t) (by omega) (by omega)
  refine ⟨by omega, h0.gsub, h0.gcard, h0.gdisj, fun i h1 h2 => ?_, fun i h1 h2 => ?_,
    fun i h1 h2 => ?_, fun i h1 h2 h3 => ?_, fun i h1 h2 d hd hG => ?_⟩
  · by_cases hit : i ≤ t
    · exact h0.mem i h1 hit
    · rw [graftE_of_gt (by omega)]; exact hP.mem (i - t) (by omega) (by omega)
  · by_cases hit : i ≤ t
    · exact h0.new i h1 hit
    · rw [graftV_of_gt (by omega)]
      intro hmem
      rw [show i - 1 = t + (i - 1 - t) by omega, mem_TV_graft] at hmem
      rcases hmem with hm | ⟨i', h1', h2', h3'⟩
      · exact hout (i - t) (by omega) (by omega) hm
      · have := hP.inj i' (by omega) (i - t) (by omega) h3'
        omega
  · by_cases hit : i ≤ t
    · exact h0.joins i h1 hit
    · have hJ := hP.joins (i - t) (by omega) (by omega)
      rw [graftE_of_gt (by omega), graftV_of_gt (by omega)]
      by_cases hi1 : i = t + 1
      · subst hi1
        refine ⟨x 0, hTVt _ (by omega) hx0, ?_⟩
        simpa using hJ
      · refine ⟨graftV y x t (i - 1), mem_TV_self (by omega) le_rfl, ?_⟩
        rw [graftV_of_gt (by omega), show i - 1 - t = i - t - 1 by omega]
        exact hJ
  · by_cases hit : i ≤ t
    · exact h0.taa i h1 hit h3
    · rcases hcol i (by omega) h2 with hc | hc <;> rw [hc]
      · obtain ⟨v, hv, hmv⟩ := hα
        exact ⟨v, hTVt _ (by omega) hv, hmv⟩
      · obtain ⟨v, hv, hmv⟩ := hβ
        exact ⟨v, hTVt _ (by omega) hv, hmv⟩
  · by_cases hit : i ≤ t
    · exact h0.use i h1 hit d hd hG
    · rw [hTVa] at hd
      rcases hcol i (by omega) h2 with hc | hc <;> rw [hc] at hG
      · obtain ⟨v, hv, hmv⟩ := hαu d hd hG
        exact ⟨v, hTVt _ (by omega) hv, hmv⟩
      · obtain ⟨v, hv, hmv⟩ := hβu d hd hG
        exact ⟨v, hTVt _ (by omega) hv, hmv⟩
omit [Fintype ι] in
theorem IsHier.graft {Dn : Finset (Fin k)} {B : Finset V}
    (H : IsHier ends s c α₀ γ Dn B y f pb Γ q P) {t : ℕ} (ht : pb q ≤ t) (htP : t ≤ P)
    {α β : Fin k} (hα : ∃ v ∈ TV B y t, Misses ends s c v α)
    (hβ : ∃ v ∈ TV B y t, Misses ends s c v β)
    (hαu : ∀ d, Dang ends s c Dn (TV B y (pb q)) d → α ∈ Γ q d →
      ∃ v ∈ TV B y t, Misses ends s c v d)
    (hβu : ∀ d, Dang ends s c Dn (TV B y (pb q)) d → β ∈ Γ q d →
      ∃ v ∈ TV B y t, Misses ends s c v d)
    {x : ℕ → V} {g : ℕ → ι} {M : ℕ} (hP : IsChainPath ends s c α β x g M)
    (hx0 : x 0 ∈ TV B y t) (hout : ∀ l, 1 ≤ l → l ≤ M → x l ∉ TV B y t) :
    IsHier ends s c α₀ γ Dn B (graftV y x t) (graftE f g t) pb Γ q (t + M) := by
  refine ⟨H.low.congr_seq (fun i _ h2 => graftV_of_le (by omega))
    (fun i _ h2 => graftE_of_le (by omega)),
    H.top.graft ht htP hα hβ hαu hβu hP hx0 hout, fun j hj => ?_⟩
  have h1 : pb j ≤ pb q := H.low.pb_mono (i := j) (j := q) (by omega) le_rfl
  have h2 : pb (j + 1) = pb q := by rw [hj]
  rw [TV_graft_le (by omega), TV_graft_le (by omega)]
  exact H.fresh j hj
omit [DecidableEq V] [Fintype V] [Fintype ι] in
theorem pathTop_graft {α β : Fin k} {x : ℕ → V} {g : ℕ → ι} {M t : ℕ}
    (hP : IsChainPath ends s c α β x g M) :
    PathTop ends (graftV y x t) (graftE f g t) (t + 1) (t + M) ∧
      (x 0 = y t → PathTop ends (graftV y x t) (graftE f g t) t (t + M)) := by
  have hmain : ∀ l, t + 1 < l → l ≤ t + M →
      Joins ends (graftE f g t l) (graftV y x t l) (graftV y x t (l - 1)) := by
    intro l h1 h2
    have hJ := hP.joins (l - t) (by omega) (by omega)
    rw [graftE_of_gt (by omega), graftV_of_gt (by omega), graftV_of_gt (by omega),
      show l - 1 - t = l - t - 1 by omega]
    exact hJ
  refine ⟨hmain, fun hx0 l h1 h2 => ?_⟩
  by_cases hl : l = t + 1
  · subst hl
    have hJ := hP.joins 1 le_rfl (by omega)
    rw [graftE_of_gt (by omega), graftV_of_gt (by omega), Nat.add_sub_cancel,
      graftV_of_le le_rfl, Nat.add_sub_cancel_left, ← hx0]
    simpa using hJ
  · exact hmain l (by omega) h2
theorem AState.graft_contra {M j d : ℕ} (hIH : AIH ends s e k n M q j d) (hmM : m ≤ M)
    (helB : Elementary ends s c (L m)) (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (hj2 : pb q + 2 ≤ j) (hjP : j ≤ P) {a b : Fin k} (hya : Misses ends s c (y P) a)
    (ha : ∃ v ∈ TV (L m) y (j - 2), Misses ends s c v a)
    (hb : ∃ v ∈ TV (L m) y (j - 2), Misses ends s c v b)
    (hau : ∀ d, Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d → a ∈ Γ q d →
      ∃ v ∈ TV (L m) y (j - 2), Misses ends s c v d)
    (hbu : ∀ d, Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d → b ∈ Γ q d →
      ∃ v ∈ TV (L m) y (j - 2), Misses ends s c v d)
    {z : V} (hz : z ∈ TV (L m) y (j - 1)) (hr : (kempeGraph ends s c a b).Reachable (y P) z) :
    False := by
  have hyP : y P ∉ TV (L m) y (j - 1) := fun h =>
    S.hier.top.new P S.lt le_rfl (TV_mono (by omega) h)
  obtain ⟨W⟩ := hr
  obtain ⟨x, g, M', hM1, hPc, hx0, hxm, hout⟩ :=
    exists_chainPath (↑(TV (L m) y (j - 1)) : Set V) W (Finset.mem_coe.mpr hz)
      (fun h => hyP (Finset.mem_coe.mp h))
  have hx0' : x 0 ∈ TV (L m) y (j - 1) := Finset.mem_coe.mp hx0
  have hout' : ∀ l, 1 ≤ l → l ≤ M' → x l ∉ TV (L m) y (j - 1) := fun l h1 h2 h =>
    hout l h1 h2 (Finset.mem_coe.mpr h)
  have core : ∀ t, j - 2 ≤ t → t ≤ j - 1 → 1 ≤ t → x 0 ∈ TV (L m) y t →
      PathTop ends (graftV y x t) (graftE f g t) (j - 1) (t + M') → False := by
    intro t ht1 ht2 ht0 hx0t hpath
    have hsub : TV (L m) y (j - 2) ⊆ TV (L m) y t := TV_mono ht1
    have H' := S.hier.graft (t := t) (by omega) (by omega)
      (by obtain ⟨v, hv, h⟩ := ha; exact ⟨v, hsub hv, h⟩)
      (by obtain ⟨v, hv, h⟩ := hb; exact ⟨v, hsub hv, h⟩)
      (fun d hd hG => by obtain ⟨v, hv, h⟩ := hau d hd hG; exact ⟨v, hsub hv, h⟩)
      (fun d hd hG => by obtain ⟨v, hv, h⟩ := hbu d hd hG; exact ⟨v, hsub hv, h⟩)
      hPc hx0t (fun l h1 h2 h => hout' l h1 h2 (TV_mono ht2 h))
    have hF' : FirstE c (δ n) (w m) (graftV y x t) (graftE f g t) (t + M') := fun _ => by
      rw [graftV_of_le ht0, graftE_of_le ht0]; exact S.first (by have := S.lt; omega)
    have hel := hIH.1 (j - 1) (by omega) (t + M' - pb q) c α₀ γ δ L w m (graftV y x t)
      (graftE f g t) pb Γ (t + M') hmM S.base helB H' hF' (by omega) (by omega) (by omega) hpath
    obtain ⟨v, hv, hva⟩ := ha
    have hv' : v ∈ TV (L m) (graftV y x t) (t + M') := by
      rw [mem_TV_graft]; exact Or.inl (hsub hv)
    have hyP' : y P ∈ TV (L m) (graftV y x t) (t + M') := by
      rw [mem_TV_graft]; exact Or.inr ⟨M', hM1, le_rfl, hxm⟩
    have hne : v ≠ y P := fun h => hyP (TV_mono (by omega) (h ▸ hv))
    exact hel v hv' (y P) hyP' hne a hva hya
  by_cases hu : x 0 = y (j - 1)
  · exact core (j - 1) (by omega) le_rfl (by omega) hx0' ((pathTop_graft hPc).2 hu)
  · have hx0'' : x 0 ∈ TV (L m) y (j - 2) := by
      rcases mem_TV.mp hx0' with h | ⟨i, h1, h2, h3⟩
      · exact mem_TV.mpr (Or.inl h)
      · have hi : i ≠ j - 1 := fun h => hu (h ▸ h3.symm)
        exact mem_TV.mpr (Or.inr ⟨i, h1, by omega, h3⟩)
    by_cases ht0 : 1 ≤ j - 2
    · exact core (j - 2) le_rfl (by omega) ht0 hx0''
        (by have := (pathTop_graft (t := j - 2) (f := f) (y := y) hPc).1
            rwa [show j - 2 + 1 = j - 1 by omega] at this)
    ·
      have hj0 : j - 2 = 0 := by omega
      rw [hj0, TV_zero] at hx0''
      have hJ := hPc.joins 1 le_rfl hM1
      have hx1 : x 1 ∉ L m := fun h => hout' 1 le_rfl hM1 (base_subset_TV _ h)
      have hbd : IsBoundary ends (L m) (g 1) := Joins.isBoundary (by simpa using hJ.symm) hx0'' hx1
      rcases hPc.col 1 le_rfl hM1 with hc | hc
      · obtain ⟨v, hv, hmv⟩ := ha
        rw [hj0, TV_zero] at hv
        exact S.base.closed (g 1) (hPc.mem 1 le_rfl hM1) hbd v hv (hc ▸ hmv)
      · obtain ⟨v, hv, hmv⟩ := hb
        rw [hj0, TV_zero] at hv
        exact S.base.closed (g 1) (hPc.mem 1 le_rfl hM1) hbd v hv (hc ▸ hmv)
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {Dn : Finset (Fin k)} {B : Finset V} {y : ℕ → V} {f : ℕ → ι}
  {α₀ γ : Fin k} {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
def dropY (y : ℕ → V) (P : ℕ) : ℕ → V := fun i => if i = P - 1 then y P else y i
def dropF (f : ℕ → ι) (P : ℕ) : ℕ → ι := fun i => if i = P - 1 then f P else f i
def swapY (y : ℕ → V) (P : ℕ) : ℕ → V :=
  fun i => if i = P - 1 then y P else if i = P then y (P - 1) else y i
def swapF (f : ℕ → ι) (P : ℕ) : ℕ → ι :=
  fun i => if i = P - 1 then f P else if i = P then f (P - 1) else f i
omit [Fintype V] in
theorem dropY_lt {i : ℕ} (h : i < P - 1) : dropY y P i = y i := if_neg (by omega)
omit [Fintype V] in
theorem dropY_last : dropY y P (P - 1) = y P := if_pos rfl
omit [Fintype V] in
theorem dropF_lt {i : ℕ} (h : i < P - 1) : dropF f P i = f i := if_neg (by omega)
omit [Fintype V] in
theorem dropF_last : dropF f P (P - 1) = f P := if_pos rfl
omit [Fintype V] in
theorem swapY_lt {i : ℕ} (h : i < P - 1) : swapY y P i = y i := by
  unfold swapY; rw [if_neg (by omega), if_neg (by omega)]
omit [Fintype V] in
theorem swapY_pm1 (hP : 1 ≤ P) : swapY y P (P - 1) = y P := if_pos rfl
omit [Fintype V] in
theorem swapY_p (hP : 1 ≤ P) : swapY y P P = y (P - 1) := by
  unfold swapY; rw [if_neg (by omega), if_pos rfl]
omit [Fintype V] in
theorem swapF_lt {i : ℕ} (h : i < P - 1) : swapF f P i = f i := by
  unfold swapF; rw [if_neg (by omega), if_neg (by omega)]
omit [Fintype V] in
theorem swapF_pm1 (hP : 1 ≤ P) : swapF f P (P - 1) = f P := if_pos rfl
omit [Fintype V] in
theorem swapF_p (hP : 1 ≤ P) : swapF f P P = f (P - 1) := by
  unfold swapF; rw [if_neg (by omega), if_pos rfl]
theorem TV_dropY_lt {i : ℕ} (h : i < P - 1) : TV B (dropY y P) i = TV B y i :=
  TV_congr fun l _ h2 => dropY_lt (by omega)
theorem TV_dropY_last (hP : 2 ≤ P) :
    TV B (dropY y P) (P - 1) = insert (y P) (TV B y (P - 2)) := by
  obtain ⟨P', hP'⟩ : ∃ P', P - 1 = P' + 1 := ⟨P - 2, by omega⟩
  rw [hP', TV_succ, ← hP', dropY_last, show P - 2 = P' by omega, TV_dropY_lt (by omega)]
theorem TV_swapY_lt {i : ℕ} (h : i < P - 1) : TV B (swapY y P) i = TV B y i :=
  TV_congr fun l _ h2 => swapY_lt (by omega)
theorem TV_swapY_pm1 (hP : 2 ≤ P) :
    TV B (swapY y P) (P - 1) = insert (y P) (TV B y (P - 2)) := by
  obtain ⟨P', hP'⟩ : ∃ P', P - 1 = P' + 1 := ⟨P - 2, by omega⟩
  rw [hP', TV_succ, ← hP', swapY_pm1 (by omega), show P - 2 = P' by omega,
    TV_swapY_lt (by omega)]
structure LastTwo (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (Dn : Finset (Fin k))
    (B : Finset V) (y : ℕ → V) (f : ℕ → ι) (a P : ℕ) (G : Fin k → Finset (Fin k)) : Prop where
  lo : a + 2 ≤ P
  notj : ¬ Joins ends (f P) (y P) (y (P - 1))
  taa : ∃ v ∈ TV B y (P - 2), Misses ends s c v (c (f P))
  use : ∀ d, Dang ends s c Dn (TV B y a) d → c (f P) ∈ G d →
    ∃ v ∈ TV B y (P - 2), Misses ends s c v d
theorem IsLvl.last_joins {a : ℕ} {G : Fin k → Finset (Fin k)}
    (h : IsLvl ends s c α₀ γ Dn B y f a P G) (hl : LastTwo ends s c Dn B y f a P G) :
    ∃ u ∈ TV B y (P - 2), Joins ends (f P) (y P) u := by
  obtain ⟨u, hu, hJ⟩ := h.joins P (by have := hl.lo; omega) le_rfl
  refine ⟨u, ?_, hJ⟩
  have hTV : TV B y (P - 1) = insert (y (P - 1)) (TV B y (P - 2)) := by
    obtain ⟨P', hP'⟩ : ∃ P', P - 1 = P' + 1 := ⟨P - 2, by have := hl.lo; omega⟩
    rw [hP', TV_succ, show P - 2 = P' by omega]
  rw [hTV] at hu
  rcases mem_insert.mp hu with h' | h'
  · exact absurd (h' ▸ hJ) hl.notj
  · exact h'
theorem IsLvl.drop {a : ℕ} {G : Fin k → Finset (Fin k)}
    (h : IsLvl ends s c α₀ γ Dn B y f a P G) (hl : LastTwo ends s c Dn B y f a P G) :
    IsLvl ends s c α₀ γ Dn B (dropY y P) (dropF f P) a (P - 1) G := by
  have hlo := hl.lo
  have hTa : TV B (dropY y P) a = TV B y a := TV_dropY_lt (by omega)
  obtain ⟨u, hu, hJ⟩ := h.last_joins hl
  refine ⟨by omega, by rw [hTa]; exact h.gsub, by rw [hTa]; exact h.gcard,
    by rw [hTa]; exact h.gdisj, fun i h1 h2 => ?_, fun i h1 h2 => ?_, fun i h1 h2 => ?_,
    fun i h1 h2 h3 => ?_, fun i h1 h2 d hd hG => ?_⟩
  · rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
    · rw [dropF_last]; exact h.mem P (by omega) le_rfl
    · rw [dropF_lt hlt]; exact h.mem i h1 (by omega)
  · rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
    · rw [dropY_last, TV_dropY_lt (by omega)]
      exact fun h' => h.new P (by omega) le_rfl (TV_mono (by omega) h')
    · rw [dropY_lt hlt, TV_dropY_lt (by omega)]; exact h.new i h1 (by omega)
  · rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
    · rw [dropY_last, dropF_last, TV_dropY_lt (by omega), show P - 1 - 1 = P - 2 by omega]
      exact ⟨u, hu, hJ⟩
    · rw [dropY_lt hlt, dropF_lt hlt, TV_dropY_lt (by omega)]; exact h.joins i h1 (by omega)
  · rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
    · rw [dropF_last, TV_dropY_lt (by omega), show P - 1 - 1 = P - 2 by omega]; exact hl.taa
    · rw [dropF_lt hlt, TV_dropY_lt (by omega)]; exact h.taa i h1 (by omega) h3
  · rw [hTa] at hd
    rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
    · rw [dropF_last] at hG
      rw [TV_dropY_lt (by omega), show P - 1 - 1 = P - 2 by omega]; exact hl.use d hd hG
    · rw [dropF_lt hlt] at hG
      rw [TV_dropY_lt (by omega)]; exact h.use i h1 (by omega) d hd hG
theorem IsLvl.swap {a : ℕ} {G : Fin k → Finset (Fin k)}
    (h : IsLvl ends s c α₀ γ Dn B y f a P G) (hl : LastTwo ends s c Dn B y f a P G)
    (h3 : 3 ≤ P) : IsLvl ends s c α₀ γ Dn B (swapY y P) (swapF f P) a P G := by
  have hlo := hl.lo
  have hTa : TV B (swapY y P) a = TV B y a := TV_swapY_lt (by omega)
  obtain ⟨u, hu, hJ⟩ := h.last_joins hl
  have hTm1 := TV_swapY_pm1 (B := B) (y := y) (P := P) (by omega)
  have hnP : y P ∉ TV B y (P - 1) := h.new P (by omega) le_rfl
  have hnP1 : y (P - 1) ∉ TV B y (P - 2) := by
    have := h.new (P - 1) (by omega) (by omega)
    rwa [show P - 1 - 1 = P - 2 by omega] at this
  obtain ⟨u', hu', hJ'⟩ := h.joins (P - 1) (by omega) (by omega)
  rw [show P - 1 - 1 = P - 2 by omega] at hu'
  refine ⟨by omega, by rw [hTa]; exact h.gsub, by rw [hTa]; exact h.gcard,
    by rw [hTa]; exact h.gdisj, fun i h1 h2 => ?_, fun i h1 h2 => ?_, fun i h1 h2 => ?_,
    fun i h1 h2 h2' => ?_, fun i h1 h2 d hd hG => ?_⟩
  · rcases Nat.eq_or_lt_of_le h2 with heq | hlt
    · rw [heq, swapF_p (by omega)]; exact h.mem (P - 1) (by omega) (by omega)
    · rcases Nat.eq_or_lt_of_le (show i ≤ P - 1 by omega) with rfl | hlt'
      · rw [swapF_pm1 (by omega)]; exact h.mem P (by omega) le_rfl
      · rw [swapF_lt hlt']; exact h.mem i h1 (by omega)
  · rcases Nat.eq_or_lt_of_le h2 with heq | hlt
    · rw [heq, swapY_p (by omega), hTm1]
      intro h'
      rcases mem_insert.mp h' with h'' | h''
      · exact hnP (h'' ▸ mem_TV_self (by omega) le_rfl)
      · exact hnP1 h''
    · rcases Nat.eq_or_lt_of_le (show i ≤ P - 1 by omega) with rfl | hlt'
      · rw [swapY_pm1 (by omega), TV_swapY_lt (by omega)]
        exact fun h' => hnP (TV_mono (by omega) h')
      · rw [swapY_lt hlt', TV_swapY_lt (by omega)]; exact h.new i h1 (by omega)
  · rcases Nat.eq_or_lt_of_le h2 with heq | hlt
    · rw [heq, swapY_p (by omega), swapF_p (by omega), hTm1]
      exact ⟨u', mem_insert_of_mem hu', hJ'⟩
    · rcases Nat.eq_or_lt_of_le (show i ≤ P - 1 by omega) with rfl | hlt'
      · rw [swapY_pm1 (by omega), swapF_pm1 (by omega), TV_swapY_lt (by omega),
          show P - 1 - 1 = P - 2 by omega]
        exact ⟨u, hu, hJ⟩
      · rw [swapY_lt hlt', swapF_lt hlt', TV_swapY_lt (by omega)]
        exact h.joins i h1 (by omega)
  · rcases Nat.eq_or_lt_of_le h2 with heq | hlt
    · rw [heq, swapF_p (by omega), hTm1]
      obtain ⟨v, hv, hmv⟩ := h.taa (P - 1) (by omega) (by omega) (by omega)
      rw [show P - 1 - 1 = P - 2 by omega] at hv
      exact ⟨v, mem_insert_of_mem hv, hmv⟩
    · rcases Nat.eq_or_lt_of_le (show i ≤ P - 1 by omega) with rfl | hlt'
      · rw [swapF_pm1 (by omega), TV_swapY_lt (by omega), show P - 1 - 1 = P - 2 by omega]
        exact hl.taa
      · rw [swapF_lt hlt', TV_swapY_lt (by omega)]; exact h.taa i h1 (by omega) h2'
  · rw [hTa] at hd
    rcases Nat.eq_or_lt_of_le h2 with heq | hlt
    · rw [heq, swapF_p (by omega)] at hG
      rw [heq, hTm1]
      obtain ⟨v, hv, hmv⟩ := h.use (P - 1) (by omega) (by omega) d hd hG
      rw [show P - 1 - 1 = P - 2 by omega] at hv
      exact ⟨v, mem_insert_of_mem hv, hmv⟩
    · rcases Nat.eq_or_lt_of_le (show i ≤ P - 1 by omega) with rfl | hlt'
      · rw [swapF_pm1 (by omega)] at hG
        rw [TV_swapY_lt (by omega), show P - 1 - 1 = P - 2 by omega]
        exact hl.use d hd hG
      · rw [swapF_lt hlt'] at hG
        rw [TV_swapY_lt (by omega)]; exact h.use i h1 (by omega) d hd hG
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
omit [Fintype ι] in
theorem IsHier.drop {Dn : Finset (Fin k)} {B : Finset V}
    (H : IsHier ends s c α₀ γ Dn B y f pb Γ q P)
    (hl : LastTwo ends s c Dn B y f (pb q) P (Γ q)) :
    IsHier ends s c α₀ γ Dn B (dropY y P) (dropF f P) pb Γ q (P - 1) := by
  have hlo := hl.lo
  refine ⟨H.low.congr_seq (fun i _ h2 => dropY_lt (by omega))
    (fun i _ h2 => dropF_lt (by omega)), H.top.drop hl, fun j hj => ?_⟩
  have h1 : pb j ≤ pb q := H.low.pb_mono (i := j) (j := q) (by omega) le_rfl
  have h2 : pb (j + 1) = pb q := by rw [hj]
  rw [TV_dropY_lt (by omega), TV_dropY_lt (by omega)]
  exact H.fresh j hj
omit [Fintype ι] in
theorem IsHier.swap {Dn : Finset (Fin k)} {B : Finset V}
    (H : IsHier ends s c α₀ γ Dn B y f pb Γ q P)
    (hl : LastTwo ends s c Dn B y f (pb q) P (Γ q)) (h3 : 3 ≤ P) :
    IsHier ends s c α₀ γ Dn B (swapY y P) (swapF f P) pb Γ q P := by
  have hlo := hl.lo
  refine ⟨H.low.congr_seq (fun i _ h2 => swapY_lt (by omega))
    (fun i _ h2 => swapF_lt (by omega)), H.top.swap hl h3, fun j hj => ?_⟩
  have h1 : pb j ≤ pb q := H.low.pb_mono (i := j) (j := q) (by omega) le_rfl
  have h2 : pb (j + 1) = pb q := by rw [hj]
  rw [TV_swapY_lt (by omega), TV_swapY_lt (by omega)]
  exact H.fresh j hj
theorem AState.lastTwo (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (h2 : pb q + 2 ≤ P) (hnotj : ¬ Joins ends (f P) (y P) (y (P - 1)))
    (hθ : ¬ Misses ends s c (y (P - 1)) (c (f P)))
    (hres : ∀ d, Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d →
      c (f P) ∈ Γ q d → ¬ Misses ends s c (y (P - 1)) d) :
    LastTwo ends s c ((range (n + 1)).image δ) (L m) y f (pb q) P (Γ q) := by
  have hTV : TV (L m) y (P - 1) = insert (y (P - 1)) (TV (L m) y (P - 2)) := by
    obtain ⟨P', hP'⟩ : ∃ P', P - 1 = P' + 1 := ⟨P - 2, by omega⟩
    rw [hP', TV_succ, show P - 2 = P' by omega]
  refine ⟨h2, hnotj, ?_, fun d hd hG => ?_⟩
  · obtain ⟨v, hv, hmv⟩ := S.hier.taa_all (by omega : 2 ≤ P) le_rfl
    rw [hTV] at hv
    rcases mem_insert.mp hv with h' | h'
    · exact absurd (h' ▸ hmv) hθ
    · exact ⟨v, h', hmv⟩
  · obtain ⟨v, hv, hmv⟩ := S.hier.top.use P (by omega) le_rfl d hd hG
    rw [hTV] at hv
    rcases mem_insert.mp hv with h' | h'
    · exact absurd (h' ▸ hmv) (hres d hd hG)
    · exact ⟨v, h', hmv⟩
theorem AIH.short {M q j d : ℕ} (hIH : AIH ends s e k n M q j d)
    (hBE : BaseElem ends s e k n M) (c' : ι → Fin k) (α₀' γ' : Fin k) (δ' : ℕ → Fin k)
    (L' : ℕ → Finset V) (w' : ℕ → V) (m' : ℕ) (y' : ℕ → V) (f' : ℕ → ι) (pb' : ℕ → ℕ)
    (Γ' : ℕ → Fin k → Finset (Fin k)) (t : ℕ) (hmM : m' ≤ M) (htj : t < j) (ht : pb' q ≤ t)
    (hB : Base ends s c' e α₀' γ' δ' n L' w' m')
    (H : IsHier ends s c' α₀' γ' ((range (n + 1)).image δ') (L' m') y' f' pb' Γ' q t)
    (hF : FirstE c' (δ' n) (w' m') y' f' t) : Elementary ends s c' (TV (L' m') y' t) :=
  hIH.1 t htj (t - pb' q) c' α₀' γ' δ' L' w' m' y' f' pb' Γ' t hmM hB
    (hBE c' α₀' γ' δ' L' w' m' hmM hB) H hF (by omega) ht le_rfl (PathTop.self ends y' f' t)
theorem AState.star (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (hl : LastTwo ends s c ((range (n + 1)).image δ) (L m) y f (pb q) P (Γ q)) (h3 : 3 ≤ P)
    (hel : Elementary ends s c (TV (L m) (dropY y P) (P - 1))) :
    AState ends s e n c α₀ γ δ L w m (swapY y P) (swapF f P) pb Γ q P := by
  refine ⟨S.base, S.hier.swap hl h3, fun h1 => ?_, S.lt, ?_⟩
  · obtain ⟨hy1, hf1⟩ := S.first h1
    rw [swapY_lt (by omega), swapF_lt (by omega)]
    exact ⟨hy1, hf1⟩
  · rw [TV_swapY_pm1 (by omega), ← TV_dropY_last (by omega)]
    exact hel
set_option maxHeartbeats 4000000 in
theorem AState.star_contra (G : GSCtx ends s e k n) {M : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (hIH : PrefixIH ends s e n α₀ γ δ L w m y f pb Γ q P)
    (S' : AState ends s e n c α₀ γ δ L w m (swapY y P) (swapF f P) pb Γ q P)
    (hIH' : PrefixIH ends s e n α₀ γ δ L w m (swapY y P) (swapF f P) pb Γ q P)
    (h2 : pb q + 2 ≤ P) {a x : Fin k} (hxa : x ≠ a) (hx0 : x ≠ α₀) {u : V}
    (hu : u ∈ TV (L m) y (P - 2)) (hux : Misses ends s c u x)
    (ha1 : Misses ends s c (y (P - 1)) a) (ha2 : Misses ends s c (y P) a)
    (hun : ∀ j, pb q < j → 2 ≤ j → j ≤ P - 1 → c (f j) ≠ x) (hunP : c (f P) ≠ x)
    (hnd : u ∉ TV (L m) y (pb q) →
      ¬ Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) x ∧
      ¬ Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) a) : False := by
  have hR1 := claim56_top G hI hmM S hIH hxa (t := P - 1) (by omega) (by omega)
    (by rw [show P - 1 - 1 = P - 2 by omega]; exact hu) hux ha1 hx0 hun hnd
  have hTq : TV (L m) (swapY y P) (pb q) = TV (L m) y (pb q) := TV_swapY_lt (by omega)
  have hR2 := claim56_top G hI hmM S' hIH' hxa (t := P - 1) (by omega) (by omega)
    (by rw [show P - 1 - 1 = P - 2 by omega, TV_swapY_lt (by omega)]; exact hu) hux
    (by rw [swapY_pm1 (by omega)]; exact ha2) hx0
    (fun j h1 h2' h3 => by
      rcases Nat.eq_or_lt_of_le h3 with h' | hlt
      · rw [h', swapF_pm1 (by omega)]; exact hunP
      · rw [swapF_lt hlt]; exact hun j h1 h2' h3)
    (by rw [hTq]; exact hnd)
  rw [swapY_pm1 (by omega)] at hR2
  have hnP : y P ∉ TV (L m) y (P - 1) := S.hier.new_all (by omega) le_rfl
  have hnP1 : y (P - 1) ∉ TV (L m) y (P - 2) := by
    have := S.hier.new_all (show 1 ≤ P - 1 by omega) (by omega)
    rwa [show P - 1 - 1 = P - 2 by omega] at this
  have hu1 : u ≠ y (P - 1) := fun h => hnP1 (h ▸ hu)
  have hu2 : u ≠ y P := fun h => hnP (h ▸ TV_mono (by omega) hu)
  have h12 : y (P - 1) ≠ y P := fun h => hnP (h ▸ mem_TV_self (by omega) le_rfl)
  exact not_three_missing_in_chain S.base.proper hu1 hu2 h12 (Or.inl hux) (Or.inr ha1)
    (Or.inr ha2) hR1 hR2
theorem AState.three_le (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (hl : LastTwo ends s c ((range (n + 1)).image δ) (L m) y f (pb q) P (Γ q)) : 3 ≤ P := by
  have hlo := hl.lo
  by_contra hlt
  have hP2 : P - 2 = 0 := by omega
  obtain ⟨u, hu, hJ⟩ := S.hier.top.last_joins hl
  obtain ⟨v, hv, hvθ⟩ := hl.taa
  rw [hP2, TV_zero] at hu hv
  have hyP : y P ∉ L m := fun h =>
    S.hier.new_all (by omega) le_rfl (base_subset_TV _ h)
  exact S.base.closed (f P) (S.hier.joins_all (by omega) le_rfl).1
    (hJ.symm.isBoundary hu hyP) v hv hvθ
theorem AState.minus_elem {M d : ℕ} (hIH : AIH ends s e k n M q P d)
    (hBE : BaseElem ends s e k n M) (hmM : m ≤ M)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (hl : LastTwo ends s c ((range (n + 1)).image δ) (L m) y f (pb q) P (Γ q)) :
    Elementary ends s c (TV (L m) (dropY y P) (P - 1)) := by
  have h3 := S.three_le hl
  refine hIH.short hBE c α₀ γ δ L w m (dropY y P) (dropF f P) pb Γ (P - 1) hmM (by omega)
    (by have := hl.lo; omega) S.base (S.hier.drop hl) (fun h1 => ?_)
  obtain ⟨hy1, hf1⟩ := S.first (by omega)
  rw [dropY_lt (by omega), dropF_lt (by omega)]
  exact ⟨hy1, hf1⟩
theorem AIH.prefixIH_short {M d : ℕ} (hIH : AIH ends s e k n M q P d)
    (hBE : BaseElem ends s e k n M) (hmM : m ≤ M) (y' : ℕ → V) (f' : ℕ → ι) :
    PrefixIH ends s e n α₀ γ δ L w m y' f' pb Γ q P := fun c' t ht htP hB H hF =>
  hIH.short hBE c' α₀ γ δ L w m y' f' pb Γ t hmM htP ht.le hB H hF
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
set_option maxHeartbeats 4000000 in
theorem AState.case211a (G : GSCtx ends s e k n) {M d : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M) (hIH : AIH ends s e k n M q P d)
    (hBE : BaseElem ends s e k n M) (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (h2 : pb q + 2 ≤ P) (hnotj : ¬ Joins ends (f P) (y P) (y (P - 1)))
    (hθ1 : ¬ Misses ends s c (y (P - 1)) (c (f P)))
    (hres : ∀ d', Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d' →
      c (f P) ∈ Γ q d' → ¬ Misses ends s c (y (P - 1)) d')
    {a : Fin k} (hda : Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) a)
    (ha1 : Misses ends s c (y (P - 1)) a) (ha2 : Misses ends s c (y P) a) : False := by
  have hl := S.lastTwo h2 hnotj hθ1 hres
  have h3 := S.three_le hl
  have S' := S.star hl h3 (S.minus_elem hIH hBE hmM hl)
  obtain ⟨x, hx, hxne⟩ := Finset.exists_mem_ne
    (show 1 < (Γ q a).card by rw [S.hier.top.gcard a hda]; omega) (c (f P))
  obtain ⟨hx0, -, u, huU, hux⟩ := S.hier.top.gsub a hda x hx
  have hxa : x ≠ a := fun h => hda.2 u huU (h ▸ hux)
  have honly := S.only_at (t := P - 1) (by omega) (by omega) ha1
  rw [show P - 1 - 1 = P - 2 by omega] at honly
  have hun : ∀ j, pb q < j → 2 ≤ j → j ≤ P - 1 → c (f j) ≠ x := by
    intro j h1 _ h3' hcx
    obtain ⟨v, hv, hmv⟩ := S.hier.top.use j h1 (by omega) a hda (by rw [hcx]; exact hx)
    exact honly v (TV_mono (by omega) hv) hmv
  exact S.star_contra G hI hmM (hIH.prefixIH_short hBE hmM y f) S'
    (hIH.prefixIH_short hBE hmM (swapY y P) (swapF f P)) h2 hxa hx0
    (TV_mono (by omega) huU) hux ha1 ha2 hun (fun h => hxne h.symm) (fun h => absurd huU h)
set_option maxHeartbeats 4000000 in
theorem AState.case221a (G : GSCtx ends s e k n) {M d : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M) (hIH : AIH ends s e k n M q P d)
    (hBE : BaseElem ends s e k n M) (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (h2 : pb q + 2 ≤ P) (hnotj : ¬ Joins ends (f P) (y P) (y (P - 1)))
    (hθ1 : ¬ Misses ends s c (y (P - 1)) (c (f P)))
    (hres : ∀ d', Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d' →
      c (f P) ∈ Γ q d' → ¬ Misses ends s c (y (P - 1)) d')
    {a : Fin k} (ha0 : a ≠ α₀)
    (hnda : ¬ Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) a)
    (ha1 : Misses ends s c (y (P - 1)) a) (ha2 : Misses ends s c (y P) a) : False := by
  have hl := S.lastTwo h2 hnotj hθ1 hres
  have h3 := S.three_le hl
  have S' := S.star hl h3 (S.minus_elem hIH hBE hmM hl)
  have hel : Elementary ends s c (TV (L m) y (P - 2)) := fun x hx z hz =>
    S.el x (TV_mono (by omega) hx) z (TV_mono (by omega) hz)
  obtain ⟨β, ⟨u, hu, huβ⟩, hβ0, hβF, hβun, hβnd, -⟩ :=
    exists_free_colour_hier G S.base S.hier (t := P - 2) (by omega) (by omega) hel
      {c (f (P - 1)), c (f P), a} (le_trans (Finset.card_le_three) (by omega))
  have hβ1 : β ≠ c (f (P - 1)) := fun h => hβF (by simp [h])
  have hβP : β ≠ c (f P) := fun h => hβF (by simp [h])
  have hβa : β ≠ a := fun h => hβF (by simp [h])
  have hun : ∀ j, pb q < j → 2 ≤ j → j ≤ P - 1 → c (f j) ≠ β := by
    intro j h1 _ h3'
    rcases Nat.eq_or_lt_of_le h3' with h' | hlt
    · rw [h']; exact fun h => hβ1 h.symm
    · exact hβun j h1 (by omega)
  exact S.star_contra G hI hmM (hIH.prefixIH_short hBE hmM y f) S'
    (hIH.prefixIH_short hBE hmM (swapY y P) (swapF f P)) h2 hβa hβ0 hu huβ ha1 ha2 hun
    (fun h => hβP h.symm) (fun _ => ⟨hβnd, hnda⟩)
theorem AState.case_star (G : GSCtx ends s e k n) {M d : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M) (hIH : AIH ends s e k n M q P d)
    (hBE : BaseElem ends s e k n M) (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (h2 : pb q + 2 ≤ P) (hnotj : ¬ Joins ends (f P) (y P) (y (P - 1)))
    (hθ1 : ¬ Misses ends s c (y (P - 1)) (c (f P)))
    (hres : ∀ d', Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d' →
      c (f P) ∈ Γ q d' → ¬ Misses ends s c (y (P - 1)) d')
    {a : Fin k} (ha0 : a ≠ α₀) (ha1 : Misses ends s c (y (P - 1)) a)
    (ha2 : Misses ends s c (y P) a) : False := by
  by_cases hda : Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) a
  · exact S.case211a G hI hmM hIH hBE h2 hnotj hθ1 hres hda ha1 ha2
  · exact S.case221a G hI hmM hIH hBE h2 hnotj hθ1 hres ha0 hda ha1 ha2
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
theorem claim56_low' (G : GSCtx ends s e k n) {M : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M)
    (hB : Base ends s c e α₀ γ δ n L w m)
    (hLow : IsLow ends s c α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ q)
    (hF : FirstE c (δ n) (w m) y f (pb q))
    (helU : Elementary ends s c (TV (L m) y (pb q))) {a b : Fin k} (hab : a ≠ b) {u w' : V}
    (hu : u ∈ TV (L m) y (pb q)) (hw : w' ∈ TV (L m) y (pb q)) (hua : Misses ends s c u a)
    (hwb : Misses ends s c w' b) : (kempeGraph ends s c a b).Reachable u w' := by
  have hexu : ∃ j, u ∈ TV (L m) y (pb j) := ⟨q, hu⟩
  have hexw : ∃ j, w' ∈ TV (L m) y (pb j) := ⟨q, hw⟩
  have heu : Nat.find hexu ≤ q := Nat.find_min' hexu hu
  have hew : Nat.find hexw ≤ q := Nat.find_min' hexw hw
  rcases le_total (Nat.find hexu) (Nat.find hexw) with hle | hle
  · refine claim56_low G hI hmM hB hLow hF helU hab hu hw hua hwb (fun j hj hwj => ?_)
    have := Nat.find_min' hexw hwj
    exact TV_mono (hLow.pb_mono (i := Nat.find hexu) (j := j) (by omega) hj) (Nat.find_spec hexu)
  · have h := claim56_low G hI hmM hB hLow hF helU hab.symm hw hu hwb hua (fun j hj huj => by
      have := Nat.find_min' hexu huj
      exact TV_mono (hLow.pb_mono (i := Nat.find hexw) (j := j) (by omega) hj)
        (Nat.find_spec hexw))
    rw [kempeGraph_comm] at h
    exact h.symm
set_option maxHeartbeats 8000000 in
theorem AState.swap_last_low (G : GSCtx ends s e k n) {M : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) {a b : Fin k} (hab : a ≠ b)
    (hya : Misses ends s c (y P) a) {u w' : V} (hu : u ∈ TV (L m) y (pb q))
    (hw : w' ∈ TV (L m) y (pb q)) (hua : Misses ends s c u a) (hwb : Misses ends s c w' b)
    (ha0 : a ≠ α₀) (hb0 : b ≠ α₀) {i₀ : ℕ} (hi₀ : pb q ≤ i₀) (hi₀P : i₀ ≤ P)
    (hun : ∀ i, pb q < i → i ≤ i₀ →
      (c (f i) ≠ a ∧ c (f i) ≠ b) ∨ ∃ v ∈ L m, Incident ends (f i) v)
    (hΓ : i₀ < P → ∀ x, (x = a ∨ x = b) → ∀ d,
      Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d → x ∈ Γ q d →
      ∃ v ∈ TV (L m) y i₀, Misses ends s c v d) :
    ∃ c' : ι → Fin k, AState ends s e n c' α₀ γ δ L w m y f pb Γ q P ∧
      (∀ v ∈ TV (L m) y (P - 1), ∀ d, Misses ends s c' v d ↔ Misses ends s c v d) ∧
      Misses ends s c' (y P) b ∧ (∀ i, c i ≠ a → c i ≠ b → c' i = c i) ∧
      (∀ i ∈ s, ∀ v ∈ L m, Incident ends i v → c' i = c i) ∧
      (∀ i, c' i = c i ∨ ((c i = a ∨ c i = b) ∧ (c' i = a ∨ c' i = b))) := by
  have hLow := S.hier.low
  have hUP : TV (L m) y (pb q) ⊆ TV (L m) y (P - 1) := TV_mono (by have := S.lt; omega)
  have helU : Elementary ends s c (TV (L m) y (pb q)) := fun x hx z hz =>
    S.el x (hUP hx) z (hUP hz)
  have hFq : FirstE c (δ n) (w m) y f (pb q) := fun h1 => S.first (by have := S.lt; omega)
  have hR := claim56_low' G hI hmM S.base hLow hFq helU hab hu hw hua hwb
  obtain ⟨ra, hraq, huA, hclA, hresA, hunA⟩ := hLow.last_closed S.base.closed helU hu hua
  obtain ⟨rb, hrbq, hwB, hclB, hresB, hunB⟩ := hLow.last_closed S.base.closed helU hw hwb
  have hun' : ∀ r, ∀ i, pb q < i → i ≤ i₀ →
      (c (f i) ≠ a ∧ c (f i) ≠ b) ∨ ∃ v ∈ TV (L m) y (pb r), Incident ends (f i) v :=
    fun r i h1 h2 => (hun i h1 h2).imp id fun ⟨v, hv, hI'⟩ => ⟨v, base_subset_TV _ hv, hI'⟩
  have hu₀ : i₀ < P → ∃ u ∈ TV (L m) y i₀, Misses ends s c u a := fun _ =>
    ⟨u, TV_mono hi₀ hu, hua⟩
  have hw₀ : i₀ < P → ∃ u ∈ TV (L m) y i₀, Misses ends s c u b := fun _ =>
    ⟨w', TV_mono hi₀ hw, hwb⟩
  rcases le_total rb ra with hle | hle
  · obtain ⟨c', S', hm', hyb, hk, hkU, hst⟩ := S.swap_last_out G hI hmM hab hya (hUP hu)
      (hUP hw) hua hwb hR hraq ha0 huA hclA
      (fun j hrj hjq z hz hmz => by
        rcases hz with rfl | rfl
        · exact hresA j hrj hjq hmz
        · exact hresB j (by omega) hjq hmz)
      (fun i h1 h2 => Or.inl ⟨hunA i h1 h2, hunB i (by
        have := hLow.pb_mono (i := rb) (j := ra) hle hraq; omega) h2⟩)
      hi₀ hi₀P hu₀ hw₀ (hun' ra) hΓ
    exact ⟨c', S', hm', hyb, hk, fun i hi v hv hIv => hkU i hi v (base_subset_TV _ hv) hIv,
      hst⟩
  · obtain ⟨c', S', hm', hyb, hk, hkU, hst⟩ := S.swap_last_outb G hI hmM hab hya (hUP hu)
      (hUP hw) hua hwb hR hrbq hb0 hwB hclB
      (fun j hrj hjq z hz hmz => by
        rcases hz with rfl | rfl
        · exact hresA j (by omega) hjq hmz
        · exact hresB j hrj hjq hmz)
      (fun i h1 h2 => Or.inl ⟨hunA i (by
        have := hLow.pb_mono (i := ra) (j := rb) hle hrbq; omega) h2, hunB i h1 h2⟩)
      hi₀ hi₀P hu₀ hw₀ (hun' rb) hΓ
    exact ⟨c', S', hm', hyb, hk, fun i hi v hv hIv => hkU i hi v (base_subset_TV _ hv) hIv,
      hst⟩
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
omit [Fintype ι] in
theorem top_index_at {Dn : Finset (Fin k)} {B : Finset V}
    (hLow : IsLow ends s c α₀ γ Dn B y f pb Γ q) {i : ℕ} {v : V} (hv : v ∈ TV B y i)
    (hvU : v ∉ TV B y (pb q)) : ∃ t, pb q < t ∧ t ≤ i ∧ y t = v := by
  rcases mem_TV.mp hv with h' | ⟨t, ht1, htP, hyt⟩
  · exact absurd (base_subset_TV _ h') hvU
  · refine ⟨t, ?_, htP, hyt⟩
    by_contra hle
    push Not at hle
    exact hvU (hyt ▸ mem_TV_self ht1 hle)
theorem AState.top_le (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) {v : V}
    (hv : v ∈ TV (L m) y (P - 1)) {t : ℕ} (ht1 : 1 ≤ t) (htP : t ≤ P) (hyt : y t = v) :
    t ≤ P - 1 := by
  by_contra h
  obtain rfl : t = P := by omega
  exact S.hier.new_all ht1 le_rfl (hyt ▸ hv)
set_option maxHeartbeats 16000000 in
theorem AState.swap_gen_at (G : GSCtx ends s e k n) {M : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (hIH : PrefixIH ends s e n α₀ γ δ L w m y f pb Γ q P) {a b : Fin k} (hab : a ≠ b)
    (hya : Misses ends s c (y P) a) (ha0 : a ≠ α₀) (hb0 : b ≠ α₀) {i₀ : ℕ}
    (hi₀ : pb q ≤ i₀) (hi₀P : i₀ ≤ P) {u w' : V}
    (hu : u ∈ TV (L m) y i₀) (hw : w' ∈ TV (L m) y i₀) (hu' : u ∈ TV (L m) y (P - 1))
    (hw' : w' ∈ TV (L m) y (P - 1)) (hua : Misses ends s c u a)
    (hwb : Misses ends s c w' b)
    (hun : ∀ j, pb q < j → 2 ≤ j → j ≤ i₀ → c (f j) ≠ a ∧ c (f j) ≠ b)
    (hΓ : i₀ < P → ∀ x, (x = a ∨ x = b) → ∀ d,
      Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d → x ∈ Γ q d →
      ∃ v ∈ TV (L m) y i₀, Misses ends s c v d)
    (hnd : u ∉ TV (L m) y (pb q) → w' ∉ TV (L m) y (pb q) →
      ¬ Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) a ∧
      ¬ Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) b) :
    ∃ c' : ι → Fin k, AState ends s e n c' α₀ γ δ L w m y f pb Γ q P ∧
      (∀ v ∈ TV (L m) y (P - 1), ∀ d, Misses ends s c' v d ↔ Misses ends s c v d) ∧
      Misses ends s c' (y P) b ∧ (∀ i, c i ≠ a → c i ≠ b → c' i = c i) ∧
      (∀ i, c' i = c i ∨ ((c i = a ∨ c i = b) ∧ (c' i = a ∨ c' i = b))) := by
  have hLow := S.hier.low
  have hlt := S.lt
  have hUP : TV (L m) y (pb q) ⊆ TV (L m) y (P - 1) := TV_mono (by omega)
  have helU : Elementary ends s c (TV (L m) y (pb q)) := fun x hx z hz =>
    S.el x (hUP hx) z (hUP hz)
  obtain ⟨vb, hvb, hvbI⟩ := S.first_end
  have htopU : ∀ {t : ℕ} {x : Fin k}, pb q < t → t ≤ P - 1 → Misses ends s c (y t) x →
      ∀ v ∈ TV (L m) y (pb q), ¬ Misses ends s c v x := fun ht htP hx v hv =>
    S.only_at (by omega) (by omega) hx v (TV_mono (by omega) hv)
  have hunO : ∀ (r : ℕ), ∀ i, pb q < i → i ≤ i₀ →
      (c (f i) ≠ a ∧ c (f i) ≠ b) ∨ ∃ v ∈ TV (L m) y (pb r), Incident ends (f i) v := by
    intro r i h1 h3
    rcases Nat.lt_or_ge i 2 with hi | hi
    · obtain rfl : i = 1 := by omega
      exact Or.inr ⟨vb, base_subset_TV _ hvb, hvbI⟩
    · exact Or.inl (hun i h1 hi h3)
  have hΓ' : i₀ < P → ∀ x, (x = a ∨ x = b) → ∀ d,
      Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d → x ∈ Γ q d →
      ∃ v ∈ TV (L m) y i₀, Misses ends s c v d := hΓ
  by_cases huU : u ∈ TV (L m) y (pb q) <;> by_cases hwU : w' ∈ TV (L m) y (pb q)
  ·
    obtain ⟨c', S', hm', hyb, hk, -, hst⟩ := S.swap_last_low G hI hmM hab hya huU hwU hua hwb
      ha0 hb0 (i₀ := i₀) hi₀ (by omega)
      (fun i h1 h3 => by
        rcases Nat.lt_or_ge i 2 with hi | hi
        · obtain rfl : i = 1 := by omega
          exact Or.inr ⟨vb, hvb, hvbI⟩
        · exact Or.inl (hun i h1 hi h3)) hΓ'
    exact ⟨c', S', hm', hyb, hk, hst⟩
  ·
    obtain ⟨t, ht, htP₀, hyt⟩ := top_index_at hLow hw hwU
    have htP : t ≤ P - 1 := S.top_le hw' (by omega) (by omega) hyt
    have hbU := htopU ht htP (hyt ▸ hwb)
    have hR := claim56_top G hI hmM S hIH hab ht (by omega) (TV_mono (by omega) huU) hua
      (hyt ▸ hwb) ha0 (fun j h1 h2 h3 => (hun j h1 h2 (by omega)).1) (fun h => absurd huU h)
    rw [hyt] at hR
    obtain ⟨r, hrq, huUr, hclr, hresa, hunla⟩ := hLow.last_closed S.base.closed helU huU hua
    obtain ⟨c', S', hm', hyb, hk, -, hst⟩ := S.swap_last_out G hI hmM hab hya hu' hw' hua hwb
      hR hrq ha0 huUr hclr
      (fun j hrj hjq z hz hmz => by
        rcases hz with rfl | rfl
        · exact hresa j hrj hjq hmz
        · obtain ⟨v, hv, hmv⟩ := hmz
          exact absurd hmv (hbU v (TV_mono (hLow.pb_mono (i := j + 1) (j := q) (by omega)
            le_rfl) hv)))
      (fun i h1 h3 => by
        rcases Nat.lt_or_ge i 2 with hi | hi
        · obtain rfl : i = 1 := by omega
          exact Or.inr ⟨vb, base_subset_TV _ hvb, hvbI⟩
        · exact Or.inl ⟨hunla i h1 h3, S.not_col_of_only (by omega) (by omega)
            (hyt ▸ hwb) hi (by have := hLow.pb_mono hrq le_rfl; omega)⟩)
      (i₀ := i₀) hi₀ (by omega) (fun _ => ⟨u, hu, hua⟩) (fun _ => ⟨w', hw, hwb⟩)
      (hunO r) hΓ'
    exact ⟨c', S', hm', hyb, hk, hst⟩
  ·
    obtain ⟨t, ht, htP₀, hyt⟩ := top_index_at hLow hu huU
    have htP : t ≤ P - 1 := S.top_le hu' (by omega) (by omega) hyt
    have haU := htopU ht htP (hyt ▸ hua)
    have hR : (kempeGraph ends s c a b).Reachable u w' := by
      have h := claim56_top G hI hmM S hIH hab.symm ht (by omega) (TV_mono (by omega) hwU) hwb
        (hyt ▸ hua) hb0 (fun j h1 h2 h3 => (hun j h1 h2 (by omega)).2) (fun h => absurd hwU h)
      rw [kempeGraph_comm, hyt] at h
      exact h.symm
    obtain ⟨r, hrq, hwUr, hclr, hresb, hunlb⟩ := hLow.last_closed S.base.closed helU hwU hwb
    obtain ⟨c', S', hm', hyb, hk, -, hst⟩ := S.swap_last_outb G hI hmM hab hya hu' hw' hua hwb
      hR hrq hb0 hwUr hclr
      (fun j hrj hjq z hz hmz => by
        rcases hz with rfl | rfl
        · obtain ⟨v, hv, hmv⟩ := hmz
          exact absurd hmv (haU v (TV_mono (hLow.pb_mono (i := j + 1) (j := q) (by omega)
            le_rfl) hv))
        · exact hresb j hrj hjq hmz)
      (fun i h1 h3 => by
        rcases Nat.lt_or_ge i 2 with hi | hi
        · obtain rfl : i = 1 := by omega
          exact Or.inr ⟨vb, base_subset_TV _ hvb, hvbI⟩
        · exact Or.inl ⟨S.not_col_of_only (by omega) (by omega) (hyt ▸ hua) hi
            (by have := hLow.pb_mono hrq le_rfl; omega), hunlb i h1 h3⟩)
      (i₀ := i₀) hi₀ (by omega) (fun _ => ⟨u, hu, hua⟩) (fun _ => ⟨w', hw, hwb⟩)
      (hunO r) hΓ'
    exact ⟨c', S', hm', hyb, hk, hst⟩
  ·
    obtain ⟨t₁, ht₁, ht₁P₀, hyt₁⟩ := top_index_at hLow hu huU
    obtain ⟨t₂, ht₂, ht₂P₀, hyt₂⟩ := top_index_at hLow hw hwU
    have ht₁P : t₁ ≤ P - 1 := S.top_le hu' (by omega) (by omega) hyt₁
    have ht₂P : t₂ ≤ P - 1 := S.top_le hw' (by omega) (by omega) hyt₂
    obtain ⟨hnda, hndb⟩ := hnd huU hwU
    have haU := htopU ht₁ ht₁P (hyt₁ ▸ hua)
    have hbU := htopU ht₂ ht₂P (hyt₂ ▸ hwb)
    have hR : (kempeGraph ends s c a b).Reachable u w' := by
      rcases lt_trichotomy t₁ t₂ with h12 | h12 | h12
      · have h := claim56_top G hI hmM S hIH hab ht₂ (by omega)
          (by rw [← hyt₁]; exact mem_TV_self (by omega) (by omega)) hua (hyt₂ ▸ hwb) ha0
          (fun j h1 h2 h3 => (hun j h1 h2 (by omega)).1)
          (fun _ => ⟨hnda, hndb⟩)
        rwa [hyt₂] at h
      · subst h12
        rw [← hyt₁, ← hyt₂]
      · have h := claim56_top G hI hmM S hIH hab.symm ht₁ (by omega)
          (by rw [← hyt₂]; exact mem_TV_self (by omega) (by omega)) hwb (hyt₁ ▸ hua) hb0
          (fun j h1 h2 h3 => (hun j h1 h2 (by omega)).2)
          (fun _ => ⟨hndb, hnda⟩)
        rw [kempeGraph_comm, hyt₁] at h
        exact h.symm
    have haD : ∀ i ≤ n, δ i ≠ a := fun i hi h =>
      hnda ⟨by rw [← h]; exact mem_image_of_mem δ (mem_range.mpr (by omega)), haU⟩
    have hbD : ∀ i ≤ n, δ i ≠ b := fun i hi h =>
      hndb ⟨by rw [← h]; exact mem_image_of_mem δ (mem_range.mpr (by omega)), hbU⟩
    obtain ⟨c', S', hm', hyb, hk, hst⟩ := S.swap_last_through G hab hya hu' hw' hua hwb hR haU
      hbU haD hbD (i₀ := i₀) hi₀ (fun _ => ⟨u, hu, hua⟩) (fun _ => ⟨w', hw, hwb⟩)
      (fun i h1 h3 => by
        rcases Nat.lt_or_ge i 2 with hi | hi
        · obtain rfl : i = 1 := by omega
          rw [(S.first (by omega)).2]
          exact ⟨haD n le_rfl, hbD n le_rfl⟩
        · exact hun i h1 hi h3) hΓ'
    exact ⟨c', S', hm', hyb, hk, hst⟩
theorem AState.swap_gen (G : GSCtx ends s e k n) {M : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (hIH : PrefixIH ends s e n α₀ γ δ L w m y f pb Γ q P) {a b : Fin k} (hab : a ≠ b)
    (hya : Misses ends s c (y P) a) (ha0 : a ≠ α₀) (hb0 : b ≠ α₀) {u w' : V}
    (hu : u ∈ TV (L m) y (P - 1)) (hw : w' ∈ TV (L m) y (P - 1)) (hua : Misses ends s c u a)
    (hwb : Misses ends s c w' b)
    (hun : ∀ j, pb q < j → 2 ≤ j → j ≤ P - 1 → c (f j) ≠ a ∧ c (f j) ≠ b)
    (hΓ : ∀ x, (x = a ∨ x = b) → ∀ d,
      Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d → x ∈ Γ q d →
      ∃ v ∈ TV (L m) y (P - 1), Misses ends s c v d)
    (hnd : u ∉ TV (L m) y (pb q) → w' ∉ TV (L m) y (pb q) →
      ¬ Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) a ∧
      ¬ Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) b) :
    ∃ c' : ι → Fin k, AState ends s e n c' α₀ γ δ L w m y f pb Γ q P ∧
      (∀ v ∈ TV (L m) y (P - 1), ∀ d, Misses ends s c' v d ↔ Misses ends s c v d) ∧
      Misses ends s c' (y P) b ∧ (∀ i, c i ≠ a → c i ≠ b → c' i = c i) ∧
      (∀ i, c' i = c i ∨ ((c i = a ∨ c i = b) ∧ (c' i = a ∨ c' i = b))) :=
  S.swap_gen_at G hI hmM hIH hab hya ha0 hb0 (i₀ := P - 1) (by have := S.lt; omega)
    (by omega) hu hw hu hw hua hwb hun (fun _ => hΓ) hnd
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
set_option maxHeartbeats 4000000 in
theorem AState.swap_far (G : GSCtx ends s e k n)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) {j : ℕ} (hj : pb q + 2 ≤ j)
    (hjP : j ≤ P) {a b : Fin k} (hab : a ≠ b) (hya : Misses ends s c (y P) a)
    (hyb : ¬ Misses ends s c (y P) b) (ha0 : a ≠ α₀) (hb0 : b ≠ α₀)
    (ha : ∃ v ∈ TV (L m) y (j - 2), Misses ends s c v a)
    (hb : ∃ v ∈ TV (L m) y (j - 2), Misses ends s c v b)
    (hnda : ¬ Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) a)
    (hndb : ¬ Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) b)
    (hau : ∀ d, Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d → a ∈ Γ q d →
      ∃ v ∈ TV (L m) y (j - 2), Misses ends s c v d)
    (hbu : ∀ d, Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d → b ∈ Γ q d →
      ∃ v ∈ TV (L m) y (j - 2), Misses ends s c v d)
    (hfar : ∀ z ∈ TV (L m) y (j - 1), ¬ (kempeGraph ends s c a b).Reachable (y P) z) :
    ∃ c' : ι → Fin k, AState ends s e n c' α₀ γ δ L w m y f pb Γ q P ∧
      (∀ v ∈ TV (L m) y (P - 1), ∀ d, Misses ends s c' v d ↔ Misses ends s c v d) ∧
      Misses ends s c' (y P) b ∧
      (∀ i ∈ s, ∀ v ∈ TV (L m) y (j - 1), Incident ends i v → c' i = c i) := by
  have hc := S.base.proper
  have hLow := S.hier.low
  have hlt := S.lt
  obtain ⟨X, Xg, MX, hM1, hX, hX0, hX0', hXM⟩ := S.last_chain G hab hya hyb
  have hK : KempeClosed ends s c a b (pathSet X MX) := hX.kempeClosed hc hM1 hX0' hXM
  have hyX : y P ∈ pathSet X MX := mem_pathSet.mpr ⟨0, Nat.zero_le _, hX0⟩
  have hXout : ∀ l ≤ MX, X l ∉ TV (L m) y (j - 1) := fun l hl h =>
    hfar _ h (by have := hX.reachable l hl; rwa [hX0] at this)
  have hout : ∀ v ∈ TV (L m) y (j - 1), v ∉ pathSet X MX := by
    rintro v hv ⟨l, hl, rfl⟩
    exact hXout l hl hv
  have hUj : TV (L m) y (pb q) ⊆ TV (L m) y (j - 1) := TV_mono (by omega)
  have hj2 : TV (L m) y (j - 2) ⊆ TV (L m) y (j - 1) := TV_mono (by omega)
  have hm : ∀ v ∈ TV (L m) y (P - 1), v ∈ pathSet X MX →
      ¬ Misses ends s c v a ∧ ¬ Misses ends s c v b := by
    intro v hv hvX
    have hvj : v ∉ TV (L m) y (j - 2) := fun h => hout v (hj2 h) hvX
    obtain ⟨va, hva, hma⟩ := ha
    obtain ⟨vb, hvb, hmb⟩ := hb
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact S.el va (TV_mono (by omega) hva) v hv (fun he => hvj (he ▸ hva)) a hma h
    · exact S.el vb (TV_mono (by omega) hvb) v hv (fun he => hvj (he ▸ hvb)) b hmb h
  have hBπ : Base ends s (kempeSwap ends c a b (pathSet X MX)) e α₀ γ δ n L w m := by
    have hdisjU : ∀ l ≤ MX, X l ∉ TV (L m) y (pb q) := fun l hl h => hXout l hl (hUj h)
    by_cases haU : ∃ v ∈ TV (L m) y (pb q), Misses ends s c v a
    · exact S.base.kempe_path G hLow le_rfl ha0 hab haU hX hM1 hX0' hXM hdisjU
    by_cases hbU : ∃ v ∈ TV (L m) y (pb q), Misses ends s c v b
    · have h1 := S.base.kempe_path G hLow le_rfl hb0 hab.symm hbU hX.symm hM1 hX0'.symm
        hXM.symm hdisjU
      rwa [kempeSwap_comm] at h1
    push Not at haU hbU
    have haD : ∀ i ≤ n, δ i ≠ a := fun i hi h =>
      hnda ⟨by rw [← h]; exact mem_image_of_mem δ (mem_range.mpr (by omega)), haU⟩
    have hbD : ∀ i ≤ n, δ i ≠ b := fun i hi h =>
      hndb ⟨by rw [← h]; exact mem_image_of_mem δ (mem_range.mpr (by omega)), hbU⟩
    exact S.base.kempe_same G hK (fun v hv => haU v (base_subset_TV _ hv))
      (fun v hv => hbU v (base_subset_TV _ hv)) haD hbD
  have hun : ∀ i, 1 ≤ i → i ≤ j - 1 → kempeSwap ends c a b (pathSet X MX) (f i) = c (f i) := by
    intro i h1 hi
    obtain ⟨hmem, u, -, hJ⟩ := S.hier.joins_all h1 (by omega)
    exact kempeSwap_keep hK hmem (Or.inr ⟨y i, hout _ (mem_TV_self h1 hi), hJ.incident_left⟩)
  have hLowπ : IsLow ends s (kempeSwap ends c a b (pathSet X MX)) α₀ γ
      ((range (n + 1)).image δ) (L m) y f pb Γ q :=
    hLow.kempe hK (fun v hv hC => hm v (TV_mono (by omega) hv) hC)
      (fun i h1 hi => hun i h1 (by omega))
      (fun l hl => Or.inl fun v hv => hout v (TV_mono (le_trans
        (hLow.pb_mono (i := l + 1) (j := q) (by omega) le_rfl) (by omega)) hv))
  have hHπ := S.hier.kempe_top hK hlt hLowπ hm (i₀ := j - 2) (by omega)
    (fun _ => ha) (fun _ => hb) (fun i h1 hi => hun i (by omega) (by omega))
    (fun _ x hx d hd hxΓ => by
      rcases hx with rfl | rfl
      · exact hau d hd hxΓ
      · exact hbu d hd hxΓ)
  have hm' : ∀ v ∈ TV (L m) y (P - 1), ∀ d,
      Misses ends s (kempeSwap ends c a b (pathSet X MX)) v d ↔ Misses ends s c v d :=
    fun v hv d => misses_kempeSwap_of_clean hK (hm v hv) d
  refine ⟨_, ⟨hBπ, hHπ, fun h1 => ?_, hlt, fun u hu' v hv huv d h1 h2 =>
    S.el u hu' v hv huv d ((hm' u hu' d).mp h1) ((hm' v hv d).mp h2)⟩, hm', ?_,
    fun i hi v hv hI => kempeSwap_keep hK hi (Or.inr ⟨v, hout v hv, hI⟩)⟩
  · obtain ⟨hy1, hf1⟩ := S.first h1
    exact ⟨hy1, by rw [hun 1 le_rfl (by omega)]; exact hf1⟩
  · have h2 := misses_kempeSwap_of_mem_iff hK hyX b
    rw [Equiv.swap_apply_right] at h2
    exact h2.mpr hya
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
theorem AState.ne_α₀_of_top (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) {t : ℕ}
    (ht : 1 ≤ t) (htP : t < P) {β : Fin k} (hβ : Misses ends s c (y t) β) : β ≠ α₀ := by
  obtain ⟨z₀, hz₀, hz₀α⟩ := S.base.exαL
  intro h
  exact S.only_at ht htP hβ z₀ (base_subset_TV _ hz₀) (h ▸ hz₀α)
theorem AState.reserved_eq (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) {x d d' : Fin k}
    (hd : Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d)
    (hd' : Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d')
    (hx : x ∈ Γ q d) (hx' : x ∈ Γ q d') : d = d' := by
  by_contra hne
  exact Finset.disjoint_left.mp (S.hier.top.gdisj d d' hd hd' hne) hx hx'
theorem AState.not_reserved (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) {x : Fin k}
    (hxU : ∀ v ∈ TV (L m) y (pb q), ¬ Misses ends s c v x) {d : Fin k}
    (hd : Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d) : x ∉ Γ q d := by
  intro hx
  obtain ⟨-, -, v, hv, hmv⟩ := S.hier.top.gsub d hd x hx
  exact hxU v hv hmv
theorem AState.unused_of_reserved (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    {x d : Fin k} (hd : Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d)
    (hx : x ∈ Γ q d) {t : ℕ} (hdt : ∀ v ∈ TV (L m) y t, ¬ Misses ends s c v d) :
    ∀ i, pb q < i → i ≤ t + 1 → i ≤ P → c (f i) ≠ x := by
  intro i h1 h2 h3 hcx
  obtain ⟨v, hv, hmv⟩ := S.hier.top.use i h1 h3 d hd (by rw [hcx]; exact hx)
  exact hdt v (TV_mono (by omega) hv) hmv
theorem dang_of_swap {c' : ι → Fin k} {X Y : Finset V} (hXY : X ⊆ Y)
    (hm : ∀ v ∈ Y, ∀ d, Misses ends s c' v d ↔ Misses ends s c v d) {Dn : Finset (Fin k)}
    {d : Fin k} : Dang ends s c' Dn X d ↔ Dang ends s c Dn X d :=
  dang_congr fun v hv => hm v (hXY hv)
def ResOK (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (Dn : Finset (Fin k))
    (B : Finset V) (y : ℕ → V) (pb : ℕ → ℕ) (Γ : ℕ → Fin k → Finset (Fin k)) (q t : ℕ)
    (x : Fin k) : Prop :=
  ∀ d, Dang ends s c Dn (TV B y (pb q)) d → x ∈ Γ q d → ∃ v ∈ TV B y t, Misses ends s c v d
theorem ResOK.mono {Dn : Finset (Fin k)} {B : Finset V} {t t' : ℕ} {x : Fin k}
    (h : ResOK ends s c Dn B y pb Γ q t x) (htt' : t ≤ t') : ResOK ends s c Dn B y pb Γ q t' x :=
  fun d hd hx => by
    obtain ⟨v, hv, hmv⟩ := h d hd hx
    exact ⟨v, TV_mono htt' hv, hmv⟩
theorem ResOK.of_swap {c' : ι → Fin k} {Dn : Finset (Fin k)} {B : Finset V} {t T : ℕ}
    {x : Fin k} (h : ResOK ends s c Dn B y pb Γ q t x) (hqT : pb q ≤ T) (htT : t ≤ T)
    (hm : ∀ v ∈ TV B y T, ∀ d, Misses ends s c' v d ↔ Misses ends s c v d) :
    ResOK ends s c' Dn B y pb Γ q t x := fun d hd hx => by
  obtain ⟨v, hv, hmv⟩ := h d ((dang_of_swap (TV_mono hqT) hm).mp hd) hx
  exact ⟨v, hv, (hm v (TV_mono htT hv) d).mpr hmv⟩
theorem AState.case3_high (G : GSCtx ends s e k n) {M j d : ℕ}
    (hI : ∀ j' ≤ q, StmtI ends s e k n M j') (hmM : m ≤ M) (hIH : AIH ends s e k n M q j d)
    (hBL : ∀ c' : ι → Fin k, Base ends s c' e α₀ γ δ n L w m → Elementary ends s c' (L m))
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) (hP : P = pb q + d)
    (hj : pb q + 2 ≤ j) (hjP : j < P) (hpath : PathTop ends y f j P) {i : ℕ} (hji : j ≤ i)
    (hiP : i < P) {β : Fin k} (hβi : Misses ends s c (y i) β) (hβP : Misses ends s c (y P) β) :
    False := by
  have hPIH := hIH.prefixIH (Γ := Γ) hmM hBL hP (by omega) hjP.le hpath
  have hβ0 := S.ne_α₀_of_top (by omega) hiP hβi
  obtain ⟨c₂, β', S₂, hβ'0, hβ'1, hβ'P⟩ :=
    AState.claim511 G hI hmM hPIH (j₀ := j) hpath (P - 1 - i) c β i rfl S hβ0 (by omega) hji
      hiP hβi hβP
  exact S₂.case1_final G hIH hmM (hBL c₂ S₂.base) hP (by omega) hjP.le hpath (by omega)
    (hpath P hjP le_rfl) hβ'0 hβ'1 hβ'P
def C3High (ends : ι → V × V) (s : Finset ι) (e : ι) (n : ℕ) (α₀ γ : Fin k) (δ : ℕ → Fin k)
    (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ) (y : ℕ → V) (f : ℕ → ι) (pb : ℕ → ℕ)
    (Γ : ℕ → Fin k → Finset (Fin k)) (q P j : ℕ) : Prop :=
  ∀ c' : ι → Fin k, AState ends s e n c' α₀ γ δ L w m y f pb Γ q P → ∀ i, j ≤ i → i < P →
    ∀ β, Misses ends s c' (y i) β → Misses ends s c' (y P) β → False
set_option maxHeartbeats 8000000 in
theorem AState.case3_final (G : GSCtx ends s e k n) {M j : ℕ}
    (hI : ∀ j' ≤ q, StmtI ends s e k n M j') (hmM : m ≤ M)
    (hPIH : PrefixIH ends s e n α₀ γ δ L w m y f pb Γ q P)
    (hHigh : C3High ends s e n α₀ γ δ L w m y f pb Γ q P j)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) (hj : pb q + 1 ≤ j) (hjP : j < P)
    {α : Fin k} (hyα : Misses ends s c (y P) α) {vα : V} (hvα : vα ∈ TV (L m) y (j - 1))
    (hmα : Misses ends s c vα α) (hα0 : α ≠ α₀)
    (hndα : ¬ Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) α)
    (hαu : ResOK ends s c ((range (n + 1)).image δ) (L m) y pb Γ q (j - 1) α)
    (hunα : ∀ i, pb q < i → 2 ≤ i → i ≤ j → c (f i) ≠ α) : False := by
  set Dn := (range (n + 1)).image δ with hDn
  have hlt := S.lt
  have hyj : y j ∈ TV (L m) y (P - 1) := mem_TV_self (by omega) (by omega)
  have hyjj : y j ∈ TV (L m) y j := mem_TV_self (by omega) le_rfl
  have hvαP : vα ∈ TV (L m) y (P - 1) := TV_mono (by omega) hvα
  have hvαj : vα ∈ TV (L m) y j := TV_mono (by omega) hvα
  obtain ⟨θ, hθ⟩ := exists_misses G.hdeg s c (y j)
  have honlyθ := S.only_at (by omega) hjP hθ
  have hθ0 : θ ≠ α₀ := S.ne_α₀_of_top (by omega) hjP hθ
  have hθα : α ≠ θ := fun h => honlyθ vα (TV_mono (by omega) hvα) (h ▸ hmα)
  have hθU : ∀ v ∈ TV (L m) y (pb q), ¬ Misses ends s c v θ := fun v hv =>
    honlyθ v (TV_mono (by omega) hv)
  have hunθ : ∀ i, pb q < i → 2 ≤ i → i ≤ j → c (f i) ≠ θ := fun i _ h2 h3 =>
    S.not_col_of_only (by omega) hjP hθ h2 h3
  by_cases hdθ : Dang ends s c Dn (TV (L m) y (pb q)) θ
  ·
    obtain ⟨x, hx⟩ : (Γ q θ).Nonempty := by
      rw [← Finset.card_pos, S.hier.top.gcard θ hdθ]; omega
    obtain ⟨hx0, -, vx, hvx, hmx⟩ := S.hier.top.gsub θ hdθ x hx
    have hvxP : vx ∈ TV (L m) y (P - 1) := TV_mono (by omega) hvx
    have hαx : α ≠ x := by
      rintro rfl
      obtain ⟨v, hv, hmv⟩ := hαu θ hdθ hx
      exact honlyθ v (TV_mono (by omega) hv) hmv
    have hunx : ∀ i, pb q < i → i ≤ j → c (f i) ≠ x := fun i h1 h2 =>
      S.unused_of_reserved hdθ hx (t := j - 1) honlyθ i h1 (by omega) (by omega)
    have hxres : ∀ d, Dang ends s c Dn (TV (L m) y (pb q)) d → x ∈ Γ q d →
        ∃ v ∈ TV (L m) y j, Misses ends s c v d := fun d hd hxd => by
      rw [S.reserved_eq hd hdθ hxd hx]; exact ⟨y j, hyjj, hθ⟩
    obtain ⟨c₁, S₁, hm₁, hyx, hk₁, -⟩ := S.swap_gen_at G hI hmM hPIH hαx hyα hα0 hx0
      (i₀ := j) (by omega) hjP.le hvαj (TV_mono (by omega) hvx) hvαP hvxP hmα hmx
      (fun i h1 h2 h3 => ⟨hunα i h1 h2 h3, hunx i h1 h3⟩)
      (fun _ z hz d hd hzd => by
        rcases hz with rfl | rfl
        · exact (hαu d hd hzd).imp fun v ⟨hv, hmv⟩ => ⟨TV_mono (by omega) hv, hmv⟩
        · exact hxres d hd hzd)
      (fun _ h => absurd hvx h)
    have hU1 : ∀ v ∈ TV (L m) y (pb q), ∀ d, Misses ends s c₁ v d ↔ Misses ends s c v d :=
      fun v hv => hm₁ v (TV_mono (by omega) hv)
    have hdθ₁ := (dang_congr hU1).mpr hdθ
    have hkf : ∀ i, pb q < i → 2 ≤ i → i ≤ j → c₁ (f i) = c (f i) := fun i h1 h2 h3 =>
      hk₁ _ (hunα i h1 h2 h3) (hunx i h1 h3)
    have hxθ : x ≠ θ := fun h => hθU vx hvx (h ▸ hmx)
    obtain ⟨c₂, S₂, hm₂, hyθ, -, -⟩ := S₁.swap_gen_at G hI hmM hPIH hxθ hyx hx0 hθ0
      (i₀ := j) (by omega) hjP.le (TV_mono (by omega) hvx) hyjj hvxP hyj
      ((hm₁ vx hvxP x).mpr hmx) ((hm₁ (y j) hyj θ).mpr hθ)
      (fun i h1 h2 h3 => by
        rw [hkf i h1 h2 h3]; exact ⟨hunx i h1 h3, hunθ i h1 h2 h3⟩)
      (fun _ z hz d hd hzd => by
        rcases hz with rfl | rfl
        · rw [S₁.reserved_eq hd hdθ₁ hzd hx]; exact ⟨y j, hyjj, (hm₁ (y j) hyj _).mpr hθ⟩
        · exact absurd hzd (S₁.not_reserved (fun v hv h => hθU v hv ((hU1 v hv z).mp h)) hd))
      (fun h _ => absurd hvx h)
    exact hHigh c₂ S₂ j le_rfl hjP θ ((hm₂ (y j) hyj θ).mpr ((hm₁ (y j) hyj θ).mpr hθ)) hyθ
  ·
    obtain ⟨c₁, S₁, hm₁, hyθ, -, -⟩ := S.swap_gen_at G hI hmM hPIH hθα hyα hα0 hθ0
      (i₀ := j) (by omega) hjP.le hvαj hyjj hvαP hyj hmα hθ
      (fun i h1 h2 h3 => ⟨hunα i h1 h2 h3, hunθ i h1 h2 h3⟩)
      (fun _ z hz d hd hzd => by
        rcases hz with rfl | rfl
        · exact (hαu d hd hzd).imp fun v ⟨hv, hmv⟩ => ⟨TV_mono (by omega) hv, hmv⟩
        · exact absurd hzd (S.not_reserved hθU hd))
      (fun _ _ => ⟨hndα, hdθ⟩)
    exact hHigh c₁ S₁ j le_rfl hjP θ ((hm₁ (y j) hyj θ).mpr hθ) hyθ
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
set_option maxHeartbeats 8000000 in
theorem AState.claim514 (G : GSCtx ends s e k n) {M j d : ℕ}
    (hI : ∀ j' ≤ q, StmtI ends s e k n M j') (hmM : m ≤ M) (hIH : AIH ends s e k n M q j d)
    (hBL : ∀ c' : ι → Fin k, Base ends s c' e α₀ γ δ n L w m → Elementary ends s c' (L m))
    (hPIH : PrefixIH ends s e n α₀ γ δ L w m y f pb Γ q P)
    (hHigh : C3High ends s e n α₀ γ δ L w m y f pb Γ q P j)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) (hj : pb q + 2 ≤ j) (hjP : j < P)
    {α : Fin k} (hyα : Misses ends s c (y P) α) {vα : V} (hvα : vα ∈ TV (L m) y (j - 2))
    (hmα : Misses ends s c vα α) (hα0 : α ≠ α₀)
    (hndα : ¬ Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) α)
    (hαu : ResOK ends s c ((range (n + 1)).image δ) (L m) y pb Γ q (j - 2) α) : False := by
  have hlt := S.lt
  have helj : Elementary ends s c (TV (L m) y (j - 2)) := fun x hx z hz =>
    S.el x (TV_mono (by omega) hx) z (TV_mono (by omega) hz)
  obtain ⟨β, ⟨vβ, hvβ, hmβ⟩, hβ0, hβF, hunβ, hndβ, hβu⟩ := exists_free_colour_hier G S.base
    S.hier (t := j - 2) (by omega) (by omega) helj {α, c (f (j - 1)), c (f j)}
    (Finset.card_le_three.trans (by norm_num))
  simp only [mem_insert, mem_singleton, not_or] at hβF
  obtain ⟨hβα, hβ1, hβ2⟩ := hβF
  have hunβ' : ∀ i, pb q < i → 2 ≤ i → i ≤ j → c (f i) ≠ β := by
    intro i h1 _ h3
    rcases Nat.lt_or_ge i (j - 1) with h | h
    · exact hunβ i h1 (by omega)
    · rcases Nat.eq_or_lt_of_le h with h' | h'
      · rw [← h']; exact fun h'' => hβ1 h''.symm
      · obtain rfl : i = j := by omega
        exact fun h'' => hβ2 h''.symm
  by_cases hyβ : Misses ends s c (y P) β
  · exact S.case3_final G hI hmM hPIH hHigh (by omega) hjP hyβ (TV_mono (by omega) hvβ) hmβ hβ0
      hndβ (ResOK.mono hβu (by omega)) hunβ'
  have hαβ : α ≠ β := fun h => hβα h.symm
  by_cases hreach : ∃ z ∈ TV (L m) y (j - 1), (kempeGraph ends s c α β).Reachable (y P) z
  · obtain ⟨z, hz, hr⟩ := hreach
    exact S.graft_contra hIH hmM (hBL c S.base) hj hjP.le hyα ⟨vα, hvα, hmα⟩ ⟨vβ, hvβ, hmβ⟩
      hαu hβu hz hr
  push Not at hreach
  obtain ⟨c', S', hm', hyβ', hkeep⟩ := S.swap_far G hj hjP.le hαβ hyα hyβ hα0 hβ0
    ⟨vα, hvα, hmα⟩ ⟨vβ, hvβ, hmβ⟩ hndα hndβ hαu hβu hreach
  have hTP : TV (L m) y (j - 2) ⊆ TV (L m) y (P - 1) := TV_mono (by omega)
  refine S'.case3_final G hI hmM hPIH hHigh (by omega) hjP hyβ' (TV_mono (by omega) hvβ)
    ((hm' vβ (hTP hvβ) β).mpr hmβ) hβ0
    (fun h => hndβ ((dang_of_swap (TV_mono (by omega)) hm').mp h))
    ((ResOK.of_swap hβu (T := P - 1) (by omega) (by omega) hm').mono (by omega))
    (fun i h1 h2 h3 => ?_)
  have hci : c' (f i) = c (f i) := by
    obtain ⟨hmem, u, hu, hJ⟩ := S.hier.joins_all (by omega : 1 ≤ i) (by omega)
    exact hkeep _ hmem u (TV_mono (by omega) hu) hJ.incident_right
  rw [hci]; exact hunβ' i h1 h2 h3
set_option maxHeartbeats 8000000 in
theorem AState.claim513_one (G : GSCtx ends s e k n) {M j d : ℕ}
    (hI : ∀ j' ≤ q, StmtI ends s e k n M j') (hmM : m ≤ M) (hIH : AIH ends s e k n M q j d)
    (hBL : ∀ c' : ι → Fin k, Base ends s c' e α₀ γ δ n L w m → Elementary ends s c' (L m))
    (hPIH : PrefixIH ends s e n α₀ γ δ L w m y f pb Γ q P)
    (hHigh : C3High ends s e n α₀ γ δ L w m y f pb Γ q P j)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) (hj : pb q + 2 ≤ j) (hjP : j < P)
    {α : Fin k} (hα0 : α ≠ α₀) (hyα : Misses ends s c (y P) α)
    (hαj : Misses ends s c (y (j - 1)) α) : False := by
  set Dn := (range (n + 1)).image δ with hDn
  have hlt := S.lt
  have hyj1 : y (j - 1) ∈ TV (L m) y (P - 1) := mem_TV_self (by omega) (by omega)
  have hyj1j : y (j - 1) ∈ TV (L m) y (j - 1) := mem_TV_self (by omega) le_rfl
  have honlyα := S.only_at (t := j - 1) (by omega) (by omega) hαj
  rw [show j - 1 - 1 = j - 2 by omega] at honlyα
  have hαU : ∀ v ∈ TV (L m) y (pb q), ¬ Misses ends s c v α := fun v hv =>
    honlyα v (TV_mono (by omega) hv)
  have hunα : ∀ i, pb q < i → 2 ≤ i → i ≤ j - 1 → c (f i) ≠ α := fun i _ h2 h3 =>
    S.not_col_of_only (by omega) (by omega) hαj h2 h3
  have helj : Elementary ends s c (TV (L m) y (j - 2)) := fun x hx z hz =>
    S.el x (TV_mono (by omega) hx) z (TV_mono (by omega) hz)
  obtain ⟨β, ⟨vβ, hvβ, hmβ⟩, hβ0, hβF, hunβ, hndβ, hβu⟩ := exists_free_colour_hier G S.base
    S.hier (t := j - 2) (by omega) (by omega) helj {α, c (f (j - 1))}
    (Finset.card_le_two.trans (by norm_num))
  simp only [mem_insert, mem_singleton, not_or] at hβF
  obtain ⟨-, hβ1⟩ := hβF
  have hunβ' : ∀ i, pb q < i → 2 ≤ i → i ≤ j - 1 → c (f i) ≠ β := by
    intro i h1 _ h3
    rcases Nat.lt_or_ge i (j - 1) with h | h
    · exact hunβ i h1 (by omega)
    · obtain rfl : i = j - 1 := by omega
      exact fun h'' => hβ1 h''.symm
  have hαβ : α ≠ β := fun h => honlyα vβ hvβ (h ▸ hmβ)
  have hvβP : vβ ∈ TV (L m) y (P - 1) := TV_mono (by omega) hvβ
  have hvβj : vβ ∈ TV (L m) y (j - 1) := TV_mono (by omega) hvβ
  by_cases hαD : α ∈ Dn
  ·
    have hdα : Dang ends s c Dn (TV (L m) y (pb q)) α := ⟨hαD, hαU⟩
    obtain ⟨x, hx⟩ : (Γ q α).Nonempty := by
      rw [← Finset.card_pos, S.hier.top.gcard α hdα]; omega
    obtain ⟨hx0, -, vx, hvx, hmx⟩ := S.hier.top.gsub α hdα x hx
    have hvxP : vx ∈ TV (L m) y (P - 1) := TV_mono (by omega) hvx
    have hαx : α ≠ x := fun h => hαU vx hvx (h ▸ hmx)
    have hunx : ∀ i, pb q < i → i ≤ j - 1 → c (f i) ≠ x := fun i h1 h2 =>
      S.unused_of_reserved hdα hx (t := j - 2) honlyα i h1 (by omega) (by omega)
    obtain ⟨c₁, S₁, hm₁, hyx, hk₁, -⟩ := S.swap_gen_at G hI hmM hPIH hαx hyα hα0 hx0
      (i₀ := j - 1) (by omega) (by omega) hyj1j (TV_mono (by omega) hvx) hyj1 hvxP hαj hmx
      (fun i h1 h2 h3 => ⟨hunα i h1 h2 h3, hunx i h1 h3⟩)
      (fun _ z hz d hd hzd => by
        rcases hz with rfl | rfl
        · exact absurd hzd (S.not_reserved hαU hd)
        · rw [S.reserved_eq hd hdα hzd hx]; exact ⟨_, hyj1j, hαj⟩)
      (fun _ h => absurd hvx h)
    have hU1 : ∀ v ∈ TV (L m) y (pb q), ∀ d, Misses ends s c₁ v d ↔ Misses ends s c v d :=
      fun v hv => hm₁ v (TV_mono (by omega) hv)
    have hdα₁ := (dang_congr hU1).mpr hdα
    have hkf : ∀ i, pb q < i → 2 ≤ i → i ≤ j - 1 → c₁ (f i) = c (f i) := fun i h1 h2 h3 =>
      hk₁ _ (hunα i h1 h2 h3) (hunx i h1 h3)
    have hxβ : x ≠ β := by
      rintro rfl
      obtain ⟨v, hv, hmv⟩ := hβu α hdα hx
      exact honlyα v hv hmv
    have hβu₁ := ResOK.of_swap hβu (T := P - 1) (by omega) (by omega) hm₁
    obtain ⟨c₂, S₂, hm₂, hyβ, -, -⟩ := S₁.swap_gen_at G hI hmM hPIH hxβ hyx hx0 hβ0
      (i₀ := j - 1) (by omega) (by omega) (TV_mono (by omega) hvx) hvβj hvxP hvβP
      ((hm₁ vx hvxP x).mpr hmx) ((hm₁ vβ hvβP β).mpr hmβ)
      (fun i h1 h2 h3 => by rw [hkf i h1 h2 h3]; exact ⟨hunx i h1 h3, hunβ' i h1 h2 h3⟩)
      (fun _ z hz d hd hzd => by
        rcases hz with rfl | rfl
        · rw [S₁.reserved_eq hd hdα₁ hzd hx]; exact ⟨_, hyj1j, (hm₁ _ hyj1 _).mpr hαj⟩
        · exact (hβu₁ d hd hzd).imp fun v ⟨hv, hmv⟩ => ⟨TV_mono (by omega) hv, hmv⟩)
      (fun h _ => absurd hvx h)
    have hm₂₀ : ∀ v ∈ TV (L m) y (P - 1), ∀ d, Misses ends s c₂ v d ↔ Misses ends s c v d :=
      fun v hv d => (hm₂ v hv d).trans (hm₁ v hv d)
    exact S₂.claim514 G hI hmM hIH hBL hPIH hHigh hj hjP hyβ hvβ ((hm₂₀ vβ hvβP β).mpr hmβ)
      hβ0 (fun h => hndβ ((dang_of_swap (TV_mono (by omega)) hm₂₀).mp h))
      (ResOK.of_swap hβu (T := P - 1) (by omega) (by omega) hm₂₀)
  ·
    obtain ⟨c₁, S₁, hm₁, hyβ, -, -⟩ := S.swap_gen_at G hI hmM hPIH hαβ hyα hα0 hβ0
      (i₀ := j - 1) (by omega) (by omega) hyj1j hvβj hyj1 hvβP hαj hmβ
      (fun i h1 h2 h3 => ⟨hunα i h1 h2 h3, hunβ' i h1 h2 h3⟩)
      (fun _ z hz d hd hzd => by
        rcases hz with rfl | rfl
        · exact absurd hzd (S.not_reserved hαU hd)
        · exact (hβu d hd hzd).imp fun v ⟨hv, hmv⟩ => ⟨TV_mono (by omega) hv, hmv⟩)
      (fun _ _ => ⟨fun h => hαD h.1, hndβ⟩)
    exact S₁.claim514 G hI hmM hIH hBL hPIH hHigh hj hjP hyβ hvβ ((hm₁ vβ hvβP β).mpr hmβ)
      hβ0 (fun h => hndβ ((dang_of_swap (TV_mono (by omega)) hm₁).mp h))
      (ResOK.of_swap hβu (T := P - 1) (by omega) (by omega) hm₁)
set_option maxHeartbeats 8000000 in
theorem AState.claim513_two (G : GSCtx ends s e k n) {M j d : ℕ}
    (hI : ∀ j' ≤ q, StmtI ends s e k n M j') (hmM : m ≤ M) (hIH : AIH ends s e k n M q j d)
    (hBL : ∀ c' : ι → Fin k, Base ends s c' e α₀ γ δ n L w m → Elementary ends s c' (L m))
    (hPIH : PrefixIH ends s e n α₀ γ δ L w m y f pb Γ q P)
    (hHigh : C3High ends s e n α₀ γ δ L w m y f pb Γ q P j)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) (hj : pb q + 2 ≤ j) (hjP : j < P)
    (hpath : PathTop ends y f j P)
    {α : Fin k} (hα0 : α ≠ α₀) (hyα : Misses ends s c (y P) α) {v : V}
    (hv : v ∈ TV (L m) y (j - 2)) (hmv : Misses ends s c v α) : False := by
  set Dn := (range (n + 1)).image δ with hDn
  have hlt := S.lt
  have hvP : v ∈ TV (L m) y (P - 1) := TV_mono (by omega) hv
  by_cases hdα : Dang ends s c Dn (TV (L m) y (pb q)) α
  ·
    have hvU : v ∉ TV (L m) y (pb q) := fun h => hdα.2 v h hmv
    obtain ⟨t, ht, htj, rfl⟩ := top_index_at S.hier.low hv hvU
    have honlyα := S.only_at (t := t) (by omega) (by omega) hmv
    have hαU : ∀ v ∈ TV (L m) y (pb q), ¬ Misses ends s c v α := hdα.2
    obtain ⟨x, hx⟩ : (Γ q α).Nonempty := by
      rw [← Finset.card_pos, S.hier.top.gcard α hdα]; omega
    obtain ⟨hx0, -, vx, hvx, hmx⟩ := S.hier.top.gsub α hdα x hx
    have hvxP : vx ∈ TV (L m) y (P - 1) := TV_mono (by omega) hvx
    have hαx : α ≠ x := fun h => hαU vx hvx (h ▸ hmx)
    have hytt : y t ∈ TV (L m) y t := mem_TV_self (by omega) le_rfl
    obtain ⟨c₁, S₁, hm₁, hyx, -, -⟩ := S.swap_gen_at G hI hmM hPIH hαx hyα hα0 hx0
      (i₀ := t) (by omega) (by omega) hytt (TV_mono (by omega) hvx) hvP hvxP hmv hmx
      (fun i h1 h2 h3 => ⟨S.not_col_of_only (by omega) (by omega) hmv h2 h3,
        S.unused_of_reserved hdα hx (t := t - 1) honlyα i h1 (by omega) (by omega)⟩)
      (fun _ z hz d hd hzd => by
        rcases hz with rfl | rfl
        · exact absurd hzd (S.not_reserved hαU hd)
        · rw [S.reserved_eq hd hdα hzd hx]; exact ⟨_, hytt, hmv⟩)
      (fun _ h => absurd hvx h)
    have hU1 : ∀ v ∈ TV (L m) y (pb q), ∀ d, Misses ends s c₁ v d ↔ Misses ends s c v d :=
      fun v hv => hm₁ v (TV_mono (by omega) hv)
    have hdα₁ := (dang_congr hU1).mpr hdα
    have hmx₁ : Misses ends s c₁ vx x := (hm₁ vx hvxP x).mpr hmx
    exact S₁.claim514 G hI hmM hIH hBL hPIH hHigh hj hjP hyx (TV_mono (by omega) hvx) hmx₁ hx0
      (fun h => h.2 vx hvx hmx₁)
      (fun d hd hzd => by
        rw [S₁.reserved_eq hd hdα₁ hzd hx]
        exact ⟨y t, mem_TV_self (by omega) htj, (hm₁ _ hvP _).mpr hmv⟩)
  by_cases hαu : ResOK ends s c Dn (L m) y pb Γ q (j - 2) α
  · exact S.claim514 G hI hmM hIH hBL hPIH hHigh hj hjP hyα hv hmv hα0 hdα hαu
  obtain ⟨d, hd, hαd, hdj⟩ : ∃ d, Dang ends s c Dn (TV (L m) y (pb q)) d ∧ α ∈ Γ q d ∧
      ∀ v ∈ TV (L m) y (j - 2), ¬ Misses ends s c v d := by
    unfold ResOK at hαu
    push Not at hαu
    exact hαu
  obtain ⟨-, -, vU, hvU, hmvU⟩ := S.hier.top.gsub d hd α hαd
  have hvUP : vU ∈ TV (L m) y (P - 1) := TV_mono (by omega) hvU
  have hαd' : α ≠ d := fun h => hd.2 vU hvU (h ▸ hmvU)
  by_cases hdP : ∃ v ∈ TV (L m) y (P - 1), Misses ends s c v d
  ·
    obtain ⟨vd, hvd, hmd⟩ := hdP
    have hvdU : vd ∉ TV (L m) y (pb q) := fun h => hd.2 vd h hmd
    obtain ⟨k', hk', hk'P, rfl⟩ := top_index_at S.hier.low hvd hvdU
    have hk'P' : k' ≤ P - 1 := S.top_le hvd (by omega) (by omega) rfl
    have hk'j : j - 1 ≤ k' := by
      by_contra h
      exact hdj _ (mem_TV_self (by omega) (by omega)) hmd
    have honlyd := S.only_at (t := k') (by omega) (by omega) hmd
    have hd0 : d ≠ α₀ := S.ne_α₀_of_top (by omega) (by omega) hmd
    have hykk : y k' ∈ TV (L m) y k' := mem_TV_self (by omega) le_rfl
    obtain ⟨c₁, S₁, hm₁, hyd, -, -⟩ := S.swap_gen_at G hI hmM hPIH hαd' hyα hα0 hd0
      (i₀ := k') (by omega) (by omega) (TV_mono (by omega) hvU) hykk hvUP hvd hmvU hmd
      (fun i h1 h2 h3 => ⟨S.unused_of_reserved hd hαd (t := k' - 1) honlyd i h1 (by omega)
        (by omega), S.not_col_of_only (by omega) (by omega) hmd h2 h3⟩)
      (fun _ z hz d' hd' hzd => by
        rcases hz with rfl | rfl
        · rw [S.reserved_eq hd' hd hzd hαd]; exact ⟨_, hykk, hmd⟩
        · exact absurd hzd (S.not_reserved hd.2 hd'))
      (fun h _ => absurd hvU h)
    have hd₁ : Misses ends s c₁ (y k') d := (hm₁ _ hvd d).mpr hmd
    rcases Nat.eq_or_lt_of_le hk'j with h | h
    · rw [← h] at hd₁
      exact S₁.claim513_one G hI hmM hIH hBL hPIH hHigh hj hjP hd0 hyd hd₁
    · exact hHigh c₁ S₁ k' (by omega) (by omega) d hd₁ hyd
  ·
    push Not at hdP
    have hJP : Joins ends (f P) (y P) (y (P - 1)) := hpath P hjP le_rfl
    have hfP : f P ∈ s := (S.hier.joins_all (by omega) le_rfl).1
    obtain ⟨θ, hθ⟩ := exists_misses G.hdeg s c (y (P - 1))
    have hθ0 := S.ne_α₀_of_top (by omega) (by omega) hθ
    have honlyθ := S.only_at (t := P - 1) (by omega) (by omega) hθ
    have hαθ : α ≠ θ := fun h => honlyθ vU (TV_mono (by omega) hvU) (h ▸ hmvU)
    have hyP1 : y (P - 1) ∈ TV (L m) y (P - 1) := mem_TV_self (by omega) le_rfl
    obtain ⟨c₁, S₁, hm₁, hyθ, -, -⟩ := S.swap_gen_at G hI hmM hPIH hαθ hyα hα0 hθ0
      (i₀ := P) (by omega) le_rfl (TV_mono (by omega) hvU) (TV_mono (by omega) hyP1) hvUP hyP1
      hmvU hθ
      (fun i h1 h2 h3 => by
        refine ⟨S.unused_of_reserved hd hαd (t := P - 1) hdP i h1 (by omega) h3, ?_⟩
        rcases Nat.lt_or_ge i P with h | h
        · exact S.not_col_of_only (by omega) (by omega) hθ h2 (by omega)
        · obtain rfl : i = P := by omega
          exact fun h' => hθ (f i) hfP hJP.incident_right h')
      (fun h => absurd h (lt_irrefl P))
      (fun h _ => absurd hvU h)
    exact hHigh c₁ S₁ (P - 1) (by omega) (by omega) θ ((hm₁ _ hyP1 θ).mpr hθ) hyθ
theorem AState.case3 (G : GSCtx ends s e k n) {M j d : ℕ}
    (hI : ∀ j' ≤ q, StmtI ends s e k n M j') (hmM : m ≤ M) (hIH : AIH ends s e k n M q j d)
    (hBL : ∀ c' : ι → Fin k, Base ends s c' e α₀ γ δ n L w m → Elementary ends s c' (L m))
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) (hP : P = pb q + d)
    (hj : pb q + 2 ≤ j) (hjP : j < P) (hpath : PathTop ends y f j P) {α : Fin k}
    (hα0 : α ≠ α₀) {v : V} (hv : v ∈ TV (L m) y (P - 1)) (hmv : Misses ends s c v α)
    (hyα : Misses ends s c (y P) α) : False := by
  have hPIH := hIH.prefixIH (Γ := Γ) hmM hBL hP (by omega) hjP.le hpath
  have hHigh : C3High ends s e n α₀ γ δ L w m y f pb Γ q P j :=
    fun c' S' i hji hiP β hβi hβP =>
      S'.case3_high G hI hmM hIH hBL hP hj hjP hpath hji hiP hβi hβP
  by_cases hv2 : v ∈ TV (L m) y (j - 2)
  · exact S.claim513_two G hI hmM hIH hBL hPIH hHigh hj hjP hpath hα0 hyα hv2 hmv
  by_cases hv1 : v = y (j - 1)
  · subst hv1
    exact S.claim513_one G hI hmM hIH hBL hPIH hHigh hj hjP hα0 hyα hmv
  rcases mem_TV.mp hv with hL | ⟨i, hi1, hiP, rfl⟩
  · exact hv2 (base_subset_TV _ hL)
  · have hij : j ≤ i := by
      by_contra h
      rcases Nat.lt_or_ge i (j - 1) with h' | h'
      · exact hv2 (mem_TV_self hi1 (by omega))
      · exact hv1 (by rw [show i = j - 1 by omega])
    exact hHigh c S i hij (by omega) α hmv hyα
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
set_option maxHeartbeats 32000000 in
theorem AState.caseA2 (G : GSCtx ends s e k n) {M d : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M) (hIH : AIH ends s e k n M q P d)
    (hBE : BaseElem ends s e k n M) (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (h2 : pb q + 2 ≤ P) (hnotj : ¬ Joins ends (f P) (y P) (y (P - 1)))
    (hθ1 : ¬ Misses ends s c (y (P - 1)) (c (f P))) {d₀ : Fin k}
    (hd₀ : Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d₀)
    (hθd : c (f P) ∈ Γ q d₀) (hd₀y : Misses ends s c (y (P - 1)) d₀)
    {a : Fin k} (ha0 : a ≠ α₀) (ha1 : Misses ends s c (y (P - 1)) a)
    (ha2 : Misses ends s c (y P) a) : False := by
  set Dn := (range (n + 1)).image δ with hDn
  set U := TV (L m) y (pb q) with hU
  set θ := c (f P) with hθdef
  have hIH' := hIH.prefixIH_short (α₀ := α₀) (γ := γ) (δ := δ) (L := L) (w := w) (pb := pb) (Γ := Γ) hBE
    hmM y f
  have hyP1 : y (P - 1) ∈ TV (L m) y (P - 1) := mem_TV_self (by omega) le_rfl
  have hUP : U ⊆ TV (L m) y (P - 1) := TV_mono (by omega)
  have hU2 : U ⊆ TV (L m) y (P - 2) := TV_mono (by omega)
  have h21 : TV (L m) y (P - 2) ⊆ TV (L m) y (P - 1) := TV_mono (by omega)
  have honly : ∀ {b : Fin k}, Misses ends s c (y (P - 1)) b →
      ∀ v ∈ TV (L m) y (P - 2), ¬ Misses ends s c v b := by
    intro b hb v hv
    have h' := S.only_at (t := P - 1) (by omega) (by omega) hb
    rw [show P - 1 - 1 = P - 2 by omega] at h'
    exact h' v hv
  have hfPmem : f P ∈ s := (S.hier.joins_all (by omega) le_rfl).1
  obtain ⟨uP, -, hJP⟩ := (S.hier.joins_all (by omega) le_rfl).2
  obtain ⟨hθ0, -, w1, hw1U, hw1θ⟩ := S.hier.top.gsub d₀ hd₀ θ hθd
  obtain ⟨x2, hx2, hx2θ⟩ := Finset.exists_mem_ne
    (show 1 < (Γ q d₀).card by rw [S.hier.top.gcard d₀ hd₀]; omega) θ
  obtain ⟨hx20, -, w2, hw2U, hw2x⟩ := S.hier.top.gsub d₀ hd₀ x2 hx2
  have hunΓ : ∀ z ∈ Γ q d₀, ∀ j, pb q < j → j ≤ P - 1 → c (f j) ≠ z := by
    intro z hz j h1 h3 hcz
    obtain ⟨v, hv, hmv⟩ := S.hier.top.use j h1 (by omega) d₀ hd₀ (by rw [hcz]; exact hz)
    exact honly hd₀y v (TV_mono (by omega) hv) hmv
  have hunA : ∀ j, pb q < j → 2 ≤ j → j ≤ P - 1 → c (f j) ≠ a := fun j h1 h2' h3 =>
    S.not_col_of_only (t := P - 1) (by omega) (by omega) ha1 h2' h3
  have haU : ∀ v ∈ U, ¬ Misses ends s c v a := fun v hv => honly ha1 v (hU2 hv)
  have hθa : θ ≠ a := fun h => haU w1 hw1U (h ▸ hw1θ)
  obtain ⟨vb, hvb, hvbI⟩ := S.first_end
  have hf1mem : f 1 ∈ s := (S.hier.joins_all le_rfl (by omega)).1
  obtain ⟨c₁, S₁, hm₁, hyx₁, hk₁, hkL₁, -⟩ := S.swap_to_reserved G hI hmM hIH' ha0
    (t := P - 1) (T := P - 1) (by omega) le_rfl (by omega) ha1 ha2 hunA hd₀ hx2
    ⟨y (P - 1), hyP1, hd₀y⟩ (hunΓ x2 hx2)
  have hfP1 : c₁ (f P) = θ := hk₁ (f P) hθa (fun h => hx2θ h.symm)
  have htop₁ : ∀ j, pb q < j → j ≤ P - 1 → c₁ (f j) = c (f j) := by
    intro j h1 h3
    rcases Nat.lt_or_ge j 2 with hj | hj
    · obtain rfl : j = 1 := by omega
      exact hkL₁ (f 1) hf1mem vb hvb hvbI
    · exact hk₁ (f j) (hunA j h1 hj h3) (hunΓ x2 hx2 j h1 h3)
  have hd₀₁ : Dang ends s c₁ Dn U d₀ :=
    (dang_congr (fun v hv => hm₁ v (hUP hv))).mpr hd₀
  have hel₁ : Elementary ends s c₁ (TV (L m) y (P - 2)) := fun x hx z hz =>
    S₁.el x (h21 hx) z (h21 hz)
  obtain ⟨β, ⟨uβ, huβ, huββ₁⟩, hβ0, hβF, hβun, -, hβres⟩ :=
    exists_free_colour_hier G S₁.base S₁.hier (t := P - 2) (by omega) (by omega) hel₁
      {c (f (P - 1)), θ, x2, a} (Finset.card_le_four.trans (by omega))
  have hβ1 : β ≠ c (f (P - 1)) := fun h => hβF (by simp [h])
  have hβθ : β ≠ θ := fun h => hβF (by simp [h])
  have hβx2 : β ≠ x2 := fun h => hβF (by simp [h])
  have hunβ : ∀ j, pb q < j → j ≤ P - 1 → c (f j) ≠ β := by
    intro j h1 h3
    rcases Nat.eq_or_lt_of_le h3 with h' | hlt
    · rw [h']; exact fun h => hβ1 h.symm
    · rw [← htop₁ j h1 h3]; exact hβun j h1 (by omega)
  have huββ : Misses ends s c uβ β := (hm₁ uβ (h21 huβ) β).mp huββ₁
  have hβy1 : ¬ Misses ends s c (y (P - 1)) β := fun h => honly h uβ huβ huββ
  have hβres' : ∀ (c' : ι → Fin k),
      (∀ v ∈ TV (L m) y (P - 1), ∀ d, Misses ends s c' v d ↔ Misses ends s c v d) →
      ∀ d', Dang ends s c' Dn U d' → β ∈ Γ q d' →
        ∃ v ∈ TV (L m) y (P - 2), Misses ends s c' v d' := by
    intro c' hc' d' hd' hβd
    have hd'₁ : Dang ends s c₁ Dn U d' := (dang_congr (fun v hv d =>
      (hm₁ v (hUP hv) d).trans (hc' v (hUP hv) d).symm)).mpr hd'
    obtain ⟨v, hv, hmv⟩ := hβres d' hd'₁ hβd
    exact ⟨v, hv, (hc' v (h21 hv) d').mpr ((hm₁ v (h21 hv) d').mp hmv)⟩
  obtain ⟨c₂, S₂, hm₂, hyβ₂, hk₂⟩ : ∃ c₂ : ι → Fin k,
      AState ends s e n c₂ α₀ γ δ L w m y f pb Γ q P ∧
      (∀ v ∈ TV (L m) y (P - 1), ∀ d, Misses ends s c₂ v d ↔ Misses ends s c₁ v d) ∧
      Misses ends s c₂ (y P) β ∧ (∀ i, c₁ i ≠ x2 → c₁ i ≠ β → c₂ i = c₁ i) := by
    have hun₂ : ∀ j, pb q < j → j ≤ P - 1 → c₁ (f j) ≠ x2 ∧ c₁ (f j) ≠ β := fun j h1 h3 =>
      ⟨by rw [htop₁ j h1 h3]; exact hunΓ x2 hx2 j h1 h3,
        by rw [htop₁ j h1 h3]; exact hunβ j h1 h3⟩
    by_cases huβU : uβ ∈ U
    · obtain ⟨c₂, S₂, hm₂, hyβ₂, hk₂, -, -⟩ := S₁.swap_last_low G hI hmM (Ne.symm hβx2) hyx₁
        hw2U huβU ((hm₁ w2 (hUP hw2U) x2).mpr hw2x) huββ₁ hx20 hβ0 (i₀ := P - 1) (by omega)
        (by omega) (fun i h1 h3 => Or.inl (hun₂ i h1 h3))
        (fun _ x hx d' hd' hxΓ => by
          rcases hx with rfl | rfl
          · by_cases hdd : d' = d₀
            · rw [hdd]; exact ⟨y (P - 1), hyP1, (hm₁ _ hyP1 d₀).mpr hd₀y⟩
            · exact absurd hx2 (Finset.disjoint_left.mp
                (S₁.hier.top.gdisj d' d₀ hd' hd₀₁ hdd) hxΓ)
          · obtain ⟨v, hv, hmv⟩ := hβres d' hd' hxΓ
            exact ⟨v, h21 hv, hmv⟩)
      exact ⟨c₂, S₂, hm₂, hyβ₂, hk₂⟩
    · obtain ⟨t', ht'1, ht'P, hyt'⟩ : ∃ t', 1 ≤ t' ∧ t' ≤ P - 2 ∧ y t' = uβ := by
        rcases mem_TV.mp huβ with h' | h'
        · exact absurd (base_subset_TV _ h') huβU
        · exact h'
      have ht'q : pb q < t' := by
        by_contra hle
        push Not at hle
        exact huβU (hyt' ▸ mem_TV_self ht'1 hle)
      obtain ⟨c₂, S₂, hm₂, hyβ₂, hk₂, -, -⟩ := S₁.swap_from_reserved G hI hmM hIH' hd₀₁ hx2
        hyx₁ (t := t') (T := P - 1) ht'q (by omega) (by omega) (hyt' ▸ huββ₁)
        ⟨y (P - 1), hyP1, (hm₁ _ hyP1 d₀).mpr hd₀y⟩ (fun j h1 h3 => (hun₂ j h1 h3).1)
        (fun j h1 _ h3 => (hun₂ j h1 h3).2)
      exact ⟨c₂, S₂, hm₂, hyβ₂, hk₂⟩
  have hfP2 : c₂ (f P) = θ := (hk₂ (f P) (by rw [hfP1]; exact fun h => hx2θ h.symm)
    (by rw [hfP1]; exact fun h => hβθ h.symm)).trans hfP1
  have hm₂c : ∀ v ∈ TV (L m) y (P - 1), ∀ d, Misses ends s c₂ v d ↔ Misses ends s c v d :=
    fun v hv d => (hm₂ v hv d).trans (hm₁ v hv d)
  have htop₂ : ∀ j, pb q < j → j ≤ P - 1 → c₂ (f j) = c (f j) := by
    intro j h1 h3
    rw [hk₂ (f j) (by rw [htop₁ j h1 h3]; exact hunΓ x2 hx2 j h1 h3)
      (by rw [htop₁ j h1 h3]; exact hunβ j h1 h3), htop₁ j h1 h3]
  have hd₀₂ : Dang ends s c₂ Dn U d₀ := (dang_congr (fun v hv => hm₂c v (hUP hv))).mpr hd₀
  obtain ⟨c₃, S₃, hm₃, hyθ₃, hst₃⟩ : ∃ c₃ : ι → Fin k,
      AState ends s e n c₃ α₀ γ δ L w m y f pb Γ q P ∧
      (∀ v ∈ TV (L m) y (P - 1), ∀ d, Misses ends s c₃ v d ↔ Misses ends s c₂ v d) ∧
      Misses ends s c₃ (y P) θ ∧
      (∀ i, c₃ i = c₂ i ∨ ((c₂ i = β ∨ c₂ i = θ) ∧ (c₃ i = β ∨ c₃ i = θ))) := by
    have hun₃ : ∀ j, pb q < j → j ≤ P - 1 → c₂ (f j) ≠ β ∧ c₂ (f j) ≠ θ := fun j h1 h3 =>
      ⟨by rw [htop₂ j h1 h3]; exact hunβ j h1 h3,
        by rw [htop₂ j h1 h3]; exact hunΓ θ hθd j h1 h3⟩
    have huββ₂ : Misses ends s c₂ uβ β := (hm₂c uβ (h21 huβ) β).mpr huββ
    have hw1θ₂ : Misses ends s c₂ w1 θ := (hm₂c w1 (hUP hw1U) θ).mpr hw1θ
    by_cases huβU : uβ ∈ U
    · obtain ⟨c₃, S₃, hm₃, hyθ₃, -, -, hst₃⟩ := S₂.swap_last_low G hI hmM hβθ hyβ₂ huβU hw1U
        huββ₂ hw1θ₂ hβ0 hθ0 (i₀ := P - 1) (by omega) (by omega)
        (fun i h1 h3 => Or.inl (hun₃ i h1 h3))
        (fun _ x hx d' hd' hxΓ => by
          rcases hx with rfl | rfl
          · obtain ⟨v, hv, hmv⟩ := hβres' c₂ hm₂c d' hd' hxΓ
            exact ⟨v, h21 hv, hmv⟩
          · by_cases hdd : d' = d₀
            · rw [hdd]; exact ⟨y (P - 1), hyP1, (hm₂c _ hyP1 d₀).mpr hd₀y⟩
            · exact absurd hθd (Finset.disjoint_left.mp
                (S₂.hier.top.gdisj d' d₀ hd' hd₀₂ hdd) hxΓ))
      exact ⟨c₃, S₃, hm₃, hyθ₃, hst₃⟩
    · obtain ⟨t', ht'1, ht'P, hyt'⟩ : ∃ t', 1 ≤ t' ∧ t' ≤ P - 2 ∧ y t' = uβ := by
        rcases mem_TV.mp huβ with h' | h'
        · exact absurd (base_subset_TV _ h') huβU
        · exact h'
      have ht'q : pb q < t' := by
        by_contra hle
        push Not at hle
        exact huβU (hyt' ▸ mem_TV_self ht'1 hle)
      obtain ⟨c₃, S₃, hm₃, hyθ₃, -, -, hst₃⟩ := S₂.swap_to_reserved G hI hmM hIH' hβ0
        (t := t') (T := P - 1) ht'q (by omega) (by omega) (hyt' ▸ huββ₂) hyβ₂
        (fun j h1 _ h3 => (hun₃ j h1 h3).1) hd₀₂ hθd
        ⟨y (P - 1), hyP1, (hm₂c _ hyP1 d₀).mpr hd₀y⟩ (fun j h1 h3 => (hun₃ j h1 h3).2)
      exact ⟨c₃, S₃, hm₃, hyθ₃, hst₃⟩
  have hfP3 : c₃ (f P) = β := by
    have hne : c₃ (f P) ≠ θ := hyθ₃ (f P) hfPmem hJP.incident_left
    rcases hst₃ (f P) with h' | ⟨-, h' | h'⟩
    · exact absurd (h'.trans hfP2) hne
    · exact h'
    · exact absurd h' hne
  have hm₃c : ∀ v ∈ TV (L m) y (P - 1), ∀ d, Misses ends s c₃ v d ↔ Misses ends s c v d :=
    fun v hv d => (hm₃ v hv d).trans (hm₂c v hv d)
  have hl := S₃.lastTwo h2 hnotj (by rw [hfP3, hm₃c _ hyP1]; exact hβy1)
    (fun d' hd' hβd => by
      rw [hfP3] at hβd
      obtain ⟨v, hv, hmv⟩ := hβres' c₃ hm₃c d' hd' hβd
      intro hmy
      have hvy : v ≠ y (P - 1) := fun h => S.hier.new_all (show 1 ≤ P - 1 by omega)
        (by omega) (by rw [show P - 1 - 1 = P - 2 by omega]; exact h ▸ hv)
      exact S.el v (h21 hv) (y (P - 1)) hyP1 hvy d' ((hm₃c v (h21 hv) d').mp hmv)
        ((hm₃c _ hyP1 d').mp hmy))
  have hel := S₃.minus_elem hIH hBE hmM hl
  rw [TV_dropY_last (by omega)] at hel
  have hyPw : y P ≠ w1 := fun h =>
    S.hier.new_all (by omega) le_rfl (h ▸ hUP hw1U)
  exact hel (y P) (mem_insert_self _ _) w1 (mem_insert_of_mem (hU2 hw1U)) hyPw θ hyθ₃
    ((hm₃c w1 (hUP hw1U) θ).mpr hw1θ)
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
theorem AState.caseA (G : GSCtx ends s e k n) {M d : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M) (hIH : AIH ends s e k n M q P d)
    (hBE : BaseElem ends s e k n M) (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (h2 : pb q + 2 ≤ P) (hnotj : ¬ Joins ends (f P) (y P) (y (P - 1)))
    (hθ1 : ¬ Misses ends s c (y (P - 1)) (c (f P))) {a : Fin k} (ha0 : a ≠ α₀)
    (ha1 : Misses ends s c (y (P - 1)) a) (ha2 : Misses ends s c (y P) a) : False := by
  by_cases hres : ∀ d', Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) d' →
      c (f P) ∈ Γ q d' → ¬ Misses ends s c (y (P - 1)) d'
  · exact S.case_star G hI hmM hIH hBE h2 hnotj hθ1 hres ha0 ha1 ha2
  · push Not at hres
    obtain ⟨d₀, hd₀, hθd, hd₀y⟩ := hres
    exact S.caseA2 G hI hmM hIH hBE h2 hnotj hθ1 hd₀ hθd hd₀y ha0 ha1 ha2
set_option maxHeartbeats 16000000 in
theorem AState.caseB (G : GSCtx ends s e k n) {M d : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M) (hIH : AIH ends s e k n M q P d)
    (hBE : BaseElem ends s e k n M) (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (h2 : pb q + 2 ≤ P) (hnotj : ¬ Joins ends (f P) (y P) (y (P - 1)))
    (hθ1 : Misses ends s c (y (P - 1)) (c (f P))) {a : Fin k} (ha0 : a ≠ α₀)
    (ha1 : Misses ends s c (y (P - 1)) a) (ha2 : Misses ends s c (y P) a) : False := by
  set Dn := (range (n + 1)).image δ with hDn
  set U := TV (L m) y (pb q) with hU
  set θ := c (f P) with hθdef
  have hIH' := hIH.prefixIH_short (α₀ := α₀) (γ := γ) (δ := δ) (L := L) (w := w) (pb := pb)
    (Γ := Γ) hBE hmM y f
  have hyP1 : y (P - 1) ∈ TV (L m) y (P - 1) := mem_TV_self (by omega) le_rfl
  have hUP : U ⊆ TV (L m) y (P - 1) := TV_mono (by omega)
  have h21 : TV (L m) y (P - 2) ⊆ TV (L m) y (P - 1) := TV_mono (by omega)
  have hy1U : y (P - 1) ∉ U := fun h => S.hier.new_all (show 1 ≤ P - 1 by omega) (by omega)
    (TV_mono (by omega) h)
  have honly : ∀ {b : Fin k}, Misses ends s c (y (P - 1)) b →
      ∀ v ∈ TV (L m) y (P - 2), ¬ Misses ends s c v b := by
    intro b hb v hv
    have h' := S.only_at (t := P - 1) (by omega) (by omega) hb
    rw [show P - 1 - 1 = P - 2 by omega] at h'
    exact h' v hv
  have hU2 : U ⊆ TV (L m) y (P - 2) := TV_mono (by omega)
  have hfPmem : f P ∈ s := (S.hier.joins_all (by omega) le_rfl).1
  obtain ⟨uP, -, hJP⟩ := (S.hier.joins_all (by omega) le_rfl).2
  obtain ⟨z₀, hz₀, hz₀α⟩ := S.base.exαL
  have hθ0 : θ ≠ α₀ := fun h => honly hθ1 z₀ (hU2 (base_subset_TV _ hz₀)) (h ▸ hz₀α)
  have hθa : θ ≠ a := fun h => ha2 (f P) hfPmem hJP.incident_left h
  have hunA : ∀ j, pb q < j → 2 ≤ j → j ≤ P - 1 → c (f j) ≠ a := fun j h1 h2' h3 =>
    S.not_col_of_only (t := P - 1) (by omega) (by omega) ha1 h2' h3
  have hunθ : ∀ j, pb q < j → 2 ≤ j → j ≤ P - 1 → c (f j) ≠ θ := fun j h1 h2' h3 =>
    S.not_col_of_only (t := P - 1) (by omega) (by omega) hθ1 h2' h3
  have haU : ∀ v ∈ U, ¬ Misses ends s c v a := fun v hv => honly ha1 v (hU2 hv)
  have hθU : ∀ v ∈ U, ¬ Misses ends s c v θ := fun v hv => honly hθ1 v (hU2 hv)
  obtain ⟨z, wz, hwz, hwzz, hz0, hza, hzθ, hzy1, hunz, hΓz, hndz⟩ : ∃ (z : Fin k) (wz : V),
      wz ∈ TV (L m) y (P - 2) ∧ Misses ends s c wz z ∧ z ≠ α₀ ∧ z ≠ a ∧ z ≠ θ ∧
      ¬ Misses ends s c (y (P - 1)) z ∧
      (∀ j, pb q < j → 2 ≤ j → j ≤ P - 1 → c (f j) ≠ z) ∧
      (∀ d', Dang ends s c Dn U d' → z ∈ Γ q d' →
        ∃ v ∈ TV (L m) y (P - 1), Misses ends s c v d') ∧
      (wz ∉ U → ¬ Dang ends s c Dn U a ∧ ¬ Dang ends s c Dn U z ∧ ¬ Dang ends s c Dn U θ) := by
    have hres : ∀ d₁, Dang ends s c Dn U d₁ → Misses ends s c (y (P - 1)) d₁ →
        ∃ (z : Fin k) (wz : V),
        wz ∈ TV (L m) y (P - 2) ∧ Misses ends s c wz z ∧ z ≠ α₀ ∧ z ≠ a ∧ z ≠ θ ∧
        ¬ Misses ends s c (y (P - 1)) z ∧
        (∀ j, pb q < j → 2 ≤ j → j ≤ P - 1 → c (f j) ≠ z) ∧
        (∀ d', Dang ends s c Dn U d' → z ∈ Γ q d' →
          ∃ v ∈ TV (L m) y (P - 1), Misses ends s c v d') ∧
        (wz ∉ U → ¬ Dang ends s c Dn U a ∧ ¬ Dang ends s c Dn U z ∧
          ¬ Dang ends s c Dn U θ) := by
      intro d₁ hd₁ hd₁y
      obtain ⟨z, hz⟩ : (Γ q d₁).Nonempty := by
        rw [← Finset.card_pos, S.hier.top.gcard d₁ hd₁]; omega
      obtain ⟨hz0, -, wz, hwzU, hwzz⟩ := S.hier.top.gsub d₁ hd₁ z hz
      refine ⟨z, wz, hU2 hwzU, hwzz, hz0, fun h => haU wz hwzU (h ▸ hwzz),
        fun h => hθU wz hwzU (h ▸ hwzz), fun h => honly h wz (hU2 hwzU) hwzz,
        fun j h1 _ h3 hcz => ?_, fun d' hd' hzd' => ?_, fun h => absurd hwzU h⟩
      · obtain ⟨v, hv, hmv⟩ := S.hier.top.use j h1 (by omega) d₁ hd₁ (by rw [hcz]; exact hz)
        exact honly hd₁y v (TV_mono (by omega) hv) hmv
      · by_cases hdd : d' = d₁
        · rw [hdd]; exact ⟨y (P - 1), hyP1, hd₁y⟩
        · exact absurd hz (Finset.disjoint_left.mp (S.hier.top.gdisj d' d₁ hd' hd₁ hdd) hzd')
    by_cases hda : Dang ends s c Dn U a
    · exact hres a hda ha1
    by_cases hdθ : Dang ends s c Dn U θ
    · exact hres θ hdθ hθ1
    have hel : Elementary ends s c (TV (L m) y (P - 2)) := fun x hx z' hz' =>
      S.el x (h21 hx) z' (h21 hz')
    obtain ⟨β, ⟨uβ, huβ, huββ⟩, hβ0, hβF, hβun, hβnd, hβres⟩ :=
      exists_free_colour_hier G S.base S.hier (t := P - 2) (by omega) (by omega) hel
        {c (f (P - 1)), θ, a} (Finset.card_le_three.trans (by omega))
    have hβ1 : β ≠ c (f (P - 1)) := fun h => hβF (by simp [h])
    refine ⟨β, uβ, huβ, huββ, hβ0, fun h => hβF (by simp [h]), fun h => hβF (by simp [h]),
      fun h => honly h uβ huβ huββ, fun j h1 _ h3 => ?_, fun d' hd' hβd => ?_,
      fun _ => ⟨hda, hβnd, hdθ⟩⟩
    · rcases Nat.eq_or_lt_of_le h3 with h' | hlt
      · rw [h']; exact fun h => hβ1 h.symm
      · exact hβun j h1 (by omega)
    · obtain ⟨v, hv, hmv⟩ := hβres d' hd' hβd
      exact ⟨v, h21 hv, hmv⟩
  obtain ⟨c₁, S₁, hm₁, hyz₁, hk₁, -⟩ := S.swap_gen G hI hmM hIH' (Ne.symm hza) ha2 ha0 hz0
    hyP1 (h21 hwz) ha1 hwzz (fun j h1 h2' h3 => ⟨hunA j h1 h2' h3, hunz j h1 h2' h3⟩)
    (fun x hx d' hd' hxd => by
      rcases hx with rfl | rfl
      · obtain ⟨-, -, v, hv, hmv⟩ := S.hier.top.gsub d' hd' x hxd
        exact absurd hmv (haU v hv)
      · exact hΓz d' hd' hxd)
    (fun _ hwU => ⟨(hndz hwU).1, (hndz hwU).2.1⟩)
  have hfP1 : c₁ (f P) = θ := hk₁ (f P) hθa (fun h => hzθ h.symm)
  have htop₁ : ∀ j, pb q < j → 2 ≤ j → j ≤ P - 1 → c₁ (f j) = c (f j) := fun j h1 h2' h3 =>
    hk₁ (f j) (hunA j h1 h2' h3) (hunz j h1 h2' h3)
  have hdang₁ : ∀ d', Dang ends s c₁ Dn U d' ↔ Dang ends s c Dn U d' := fun d' =>
    dang_congr (fun v hv => hm₁ v (hUP hv))
  obtain ⟨c₂, S₂, hm₂, hyθ₂, -, hst₂⟩ := S₁.swap_gen G hI hmM hIH' hzθ hyz₁ hz0 hθ0
    (h21 hwz) hyP1 ((hm₁ wz (h21 hwz) z).mpr hwzz) ((hm₁ _ hyP1 θ).mpr hθ1)
    (fun j h1 h2' h3 => by
      rw [htop₁ j h1 h2' h3]; exact ⟨hunz j h1 h2' h3, hunθ j h1 h2' h3⟩)
    (fun x hx d' hd' hxd => by
      have hd'c := (hdang₁ d').mp hd'
      rcases hx with rfl | rfl
      · obtain ⟨v, hv, hmv⟩ := hΓz d' hd'c hxd
        exact ⟨v, hv, (hm₁ v hv d').mpr hmv⟩
      · obtain ⟨-, -, v, hv, hmv⟩ := S.hier.top.gsub d' hd'c _ hxd
        exact absurd hmv (hθU v hv))
    (fun hwU _ => ⟨fun h => (hndz hwU).2.1 ((hdang₁ z).mp h),
      fun h => (hndz hwU).2.2 ((hdang₁ θ).mp h)⟩)
  have hfP2 : c₂ (f P) = z := by
    have hne : c₂ (f P) ≠ θ := hyθ₂ (f P) hfPmem hJP.incident_left
    rcases hst₂ (f P) with h' | ⟨-, h' | h'⟩
    · exact absurd (h'.trans hfP1) hne
    · exact h'
    · exact absurd h' hne
  have hm₂c : ∀ v ∈ TV (L m) y (P - 1), ∀ d', Misses ends s c₂ v d' ↔ Misses ends s c v d' :=
    fun v hv d' => (hm₂ v hv d').trans (hm₁ v hv d')
  exact S₂.caseA G hI hmM hIH hBE h2 hnotj
    (by rw [hfP2, hm₂c _ hyP1]; exact hzy1) hθ0 ((hm₂c _ hyP1 θ).mpr hθ1) hyθ₂
theorem AState.case2_last (G : GSCtx ends s e k n) {M d : ℕ}
    (hI : ∀ j ≤ q, StmtI ends s e k n M j) (hmM : m ≤ M) (hIH : AIH ends s e k n M q P d)
    (hBE : BaseElem ends s e k n M) (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P)
    (h2 : pb q + 2 ≤ P) (hnotj : ¬ Joins ends (f P) (y P) (y (P - 1))) {a : Fin k}
    (ha0 : a ≠ α₀) (ha1 : Misses ends s c (y (P - 1)) a) (ha2 : Misses ends s c (y P) a) :
    False := by
  by_cases hθ1 : Misses ends s c (y (P - 1)) (c (f P))
  · exact S.caseB G hI hmM hIH hBE h2 hnotj hθ1 ha0 ha1 ha2
  · exact S.caseA G hI hmM hIH hBE h2 hnotj hθ1 ha0 ha1 ha2
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)} {q P : ℕ}
set_option maxHeartbeats 8000000 in
theorem AState.claim512 (G : GSCtx ends s e k n) {M d : ℕ}
    (hI : ∀ j' ≤ q, StmtI ends s e k n M j') (hmM : m ≤ M) (hIH : AIH ends s e k n M q P d)
    (hBE : BaseElem ends s e k n M) (hPIH : PrefixIH ends s e n α₀ γ δ L w m y f pb Γ q P)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) (h2 : pb q + 2 ≤ P)
    (hnotj : ¬ Joins ends (f P) (y P) (y (P - 1))) {α : Fin k} (hα0 : α ≠ α₀)
    (hyα : Misses ends s c (y P) α) {v : V} (hv : v ∈ TV (L m) y (P - 2))
    (hmv : Misses ends s c v α)
    (hndα : ¬ Dang ends s c ((range (n + 1)).image δ) (TV (L m) y (pb q)) α) : False := by
  have hlt := S.lt
  have hHigh : C3High ends s e n α₀ γ δ L w m y f pb Γ q P (P - 1) := by
    intro c' S' i hi hiP β hβi hβP
    obtain rfl : i = P - 1 := by omega
    exact S'.case2_last G hI hmM hIH hBE h2 hnotj (S'.ne_α₀_of_top (by omega) hiP hβi) hβi hβP
  have fin : ∀ (c' : ι → Fin k), AState ends s e n c' α₀ γ δ L w m y f pb Γ q P →
      ∀ β, Misses ends s c' (y P) β → ∀ vβ ∈ TV (L m) y (P - 2), Misses ends s c' vβ β →
      β ≠ α₀ → ¬ Dang ends s c' ((range (n + 1)).image δ) (TV (L m) y (pb q)) β →
      ResOK ends s c' ((range (n + 1)).image δ) (L m) y pb Γ q (P - 2) β →
      (∀ i, pb q < i → 2 ≤ i → i ≤ P - 1 → c' (f i) ≠ β) → False :=
    fun c' S' β hyβ vβ hvβ hmβ hβ0 hndβ hβu hunβ =>
      S'.case3_final G hI hmM hPIH hHigh (by omega) (by omega) hyβ (TV_mono (by omega) hvβ) hmβ
        hβ0 hndβ (hβu.mono (by omega)) hunβ
  have helP : Elementary ends s c (TV (L m) y (P - 2)) := fun x hx z hz =>
    S.el x (TV_mono (by omega) hx) z (TV_mono (by omega) hz)
  obtain ⟨β, ⟨vβ, hvβ, hmβ⟩, hβ0, hβF, hunβ, hndβ, hβu⟩ := exists_free_colour_hier G S.base
    S.hier (t := P - 2) (by omega) (by omega) helP {α, c (f (P - 1)), c (f P)}
    (Finset.card_le_three.trans (by norm_num))
  simp only [mem_insert, mem_singleton, not_or] at hβF
  obtain ⟨hβα, hβ1, hβ2⟩ := hβF
  have hunβ' : ∀ i, pb q < i → 2 ≤ i → i ≤ P → c (f i) ≠ β := by
    intro i h1 _ h3
    rcases Nat.lt_or_ge i (P - 1) with h | h
    · exact hunβ i h1 (by omega)
    · rcases Nat.eq_or_lt_of_le h with h' | h'
      · rw [← h']; exact fun h'' => hβ1 h''.symm
      · obtain rfl : i = P := by omega
        exact fun h'' => hβ2 h''.symm
  by_cases hyβ : Misses ends s c (y P) β
  · exact fin c S β hyβ vβ hvβ hmβ hβ0 hndβ hβu fun i h1 h2 h3 => hunβ' i h1 h2 (by omega)
  have hαβ : α ≠ β := fun h => hβα h.symm
  have hvP : v ∈ TV (L m) y (P - 1) := TV_mono (by omega) hv
  have hvβP : vβ ∈ TV (L m) y (P - 1) := TV_mono (by omega) hvβ
  obtain ⟨hfP, uP, -, hJP⟩ := S.hier.joins_all (by omega : 1 ≤ P) le_rfl
  by_cases hunα : ∀ i, pb q < i → 2 ≤ i → i ≤ P → c (f i) ≠ α
  ·
    obtain ⟨c₁, S₁, hm₁, hyβ₁, hk₁, -⟩ := S.swap_gen_at G hI hmM hPIH hαβ hyα hα0 hβ0
      (i₀ := P) (by omega) le_rfl (TV_mono (by omega) hv) (TV_mono (by omega) hvβ) hvP hvβP
      hmv hmβ (fun i h1 h2 h3 => ⟨hunα i h1 h2 h3, hunβ' i h1 h2 h3⟩)
      (fun h => absurd h (lt_irrefl P)) (fun _ _ => ⟨hndα, hndβ⟩)
    refine fin c₁ S₁ β hyβ₁ vβ hvβ ((hm₁ vβ hvβP β).mpr hmβ) hβ0
      (fun h => hndβ ((dang_of_swap (TV_mono (by omega)) hm₁).mp h))
      (ResOK.of_swap hβu (T := P - 1) (by omega) (by omega) hm₁) (fun i h1 h2 h3 => ?_)
    rw [hk₁ _ (hunα i h1 h2 (by omega)) (hunβ' i h1 h2 (by omega))]
    exact hunβ' i h1 h2 (by omega)
  push Not at hunα
  obtain ⟨i, hi1, hi2, hiP, hci⟩ := hunα
  have hiP' : i ≠ P := by
    rintro rfl
    exact hyα _ hfP hJP.incident_left hci
  have hαu : ResOK ends s c ((range (n + 1)).image δ) (L m) y pb Γ q (P - 2) α := by
    intro d hd hαd
    obtain ⟨u, hu, hmu⟩ := S.hier.top.use i hi1 hiP d hd (by rw [hci]; exact hαd)
    exact ⟨u, TV_mono (by omega) hu, hmu⟩
  by_cases hreach : ∃ z ∈ TV (L m) y (P - 1), (kempeGraph ends s c α β).Reachable (y P) z
  · obtain ⟨z, hz, hr⟩ := hreach
    exact S.graft_contra hIH hmM (hBE c α₀ γ δ L w m hmM S.base) h2 le_rfl hyα ⟨v, hv, hmv⟩
      ⟨vβ, hvβ, hmβ⟩ hαu hβu hz hr
  push Not at hreach
  obtain ⟨c', S', hm', hyβ', hkeep⟩ := S.swap_far G h2 le_rfl hαβ hyα hyβ hα0 hβ0
    ⟨v, hv, hmv⟩ ⟨vβ, hvβ, hmβ⟩ hndα hndβ hαu hβu hreach
  refine fin c' S' β hyβ' vβ hvβ ((hm' vβ hvβP β).mpr hmβ) hβ0
    (fun h => hndβ ((dang_of_swap (TV_mono (by omega)) hm').mp h))
    (ResOK.of_swap hβu (T := P - 1) (by omega) (by omega) hm') (fun i h1 h2 h3 => ?_)
  have hci' : c' (f i) = c (f i) := by
    obtain ⟨hmem, -, -, -⟩ := S.hier.joins_all (by omega : 1 ≤ i) (by omega)
    obtain ⟨-, u, hu, hJ⟩ := S.hier.joins_all (by omega : 1 ≤ i) (by omega)
    exact hkeep _ hmem _ (mem_TV_self (by omega) h3) hJ.incident_left
  rw [hci']; exact hunβ' i h1 h2 (by omega)
set_option maxHeartbeats 8000000 in
theorem AState.case23 (G : GSCtx ends s e k n) {M d : ℕ}
    (hI : ∀ j' ≤ q, StmtI ends s e k n M j') (hmM : m ≤ M) (hIH : AIH ends s e k n M q P d)
    (hBE : BaseElem ends s e k n M) (hPIH : PrefixIH ends s e n α₀ γ δ L w m y f pb Γ q P)
    (S : AState ends s e n c α₀ γ δ L w m y f pb Γ q P) (h2 : pb q + 2 ≤ P)
    (hnotj : ¬ Joins ends (f P) (y P) (y (P - 1))) {α : Fin k} (hα0 : α ≠ α₀)
    (hyα : Misses ends s c (y P) α) {v : V} (hv : v ∈ TV (L m) y (P - 2))
    (hmv : Misses ends s c v α) : False := by
  set Dn := (range (n + 1)).image δ with hDn
  have hlt := S.lt
  have hvP : v ∈ TV (L m) y (P - 1) := TV_mono (by omega) hv
  by_cases hdα : Dang ends s c Dn (TV (L m) y (pb q)) α
  ·
    have hvU : v ∉ TV (L m) y (pb q) := fun h => hdα.2 v h hmv
    obtain ⟨t, ht, htP, rfl⟩ := top_index_at S.hier.low hv hvU
    have honlyα := S.only_at (t := t) (by omega) (by omega) hmv
    have hαU : ∀ v ∈ TV (L m) y (pb q), ¬ Misses ends s c v α := hdα.2
    obtain ⟨x, hx⟩ : (Γ q α).Nonempty := by
      rw [← Finset.card_pos, S.hier.top.gcard α hdα]; omega
    obtain ⟨hx0, -, vx, hvx, hmx⟩ := S.hier.top.gsub α hdα x hx
    have hvxP : vx ∈ TV (L m) y (P - 1) := TV_mono (by omega) hvx
    have hαx : α ≠ x := fun h => hαU vx hvx (h ▸ hmx)
    have hytt : y t ∈ TV (L m) y t := mem_TV_self (by omega) le_rfl
    obtain ⟨c₁, S₁, hm₁, hyx, -, -⟩ := S.swap_gen_at G hI hmM hPIH hαx hyα hα0 hx0
      (i₀ := t) (by omega) (by omega) hytt (TV_mono (by omega) hvx) hvP hvxP hmv hmx
      (fun i h1 h2 h3 => ⟨S.not_col_of_only (by omega) (by omega) hmv h2 h3,
        S.unused_of_reserved hdα hx (t := t - 1) honlyα i h1 (by omega) (by omega)⟩)
      (fun _ z hz d hd hzd => by
        rcases hz with rfl | rfl
        · exact absurd hzd (S.not_reserved hαU hd)
        · rw [S.reserved_eq hd hdα hzd hx]; exact ⟨_, hytt, hmv⟩)
      (fun _ h => absurd hvx h)
    have hmx₁ : Misses ends s c₁ vx x := (hm₁ vx hvxP x).mpr hmx
    exact S₁.claim512 G hI hmM hIH hBE hPIH h2 hnotj hx0 hyx (TV_mono (by omega) hvx) hmx₁
      (fun h => h.2 vx hvx hmx₁)
  · exact S.claim512 G hI hmM hIH hBE hPIH h2 hnotj hα0 hyα hv hmv hdα
theorem caseRest (G : GSCtx ends s e k n) {M q : ℕ} (hI : ∀ j' ≤ q, StmtI ends s e k n M j')
    (hBE : BaseElem ends s e k n M) :
    ∀ j d, AIH ends s e k n M q j d → CaseRest ends s e k n M q j d := by
  intro j d hIH c α₀ γ δ L w m y f pb Γ P hmM hBL S hPd hj hjP hpath hnotj α hα0 v hv hmv hyα
  rcases Nat.lt_or_ge j P with hjP' | hjP'
  · exact S.case3 G hI hmM hIH hBL hPd hj hjP' hpath hα0 hv hmv hyα
  obtain rfl : j = P := by omega
  have hPIH := hIH.prefixIH (Γ := Γ) hmM hBL hPd (by omega) le_rfl hpath
  by_cases hv1 : v = y (j - 1)
  · subst hv1
    exact S.case2_last G hI hmM hIH hBE (by omega) hnotj hα0 hmv hyα
  have hv2 : v ∈ TV (L m) y (j - 2) := by
    rcases mem_TV.mp hv with hL | ⟨i, hi1, hiP, rfl⟩
    · exact base_subset_TV _ hL
    · have hi : i ≠ j - 1 := fun h => hv1 (by rw [h])
      exact mem_TV_self hi1 (by omega)
  exact S.case23 G hI hmM hIH hBE hPIH (by omega) hnotj hα0 hyα hv2 hmv
theorem stmtA_of_prev (G : GSCtx ends s e k n) {M q : ℕ}
    (hI : ∀ j' ≤ q, StmtI ends s e k n M j') (hAprev : ∀ q' < q, StmtA ends s e k n M q')
    (hBE : BaseElem ends s e k n M) : StmtA ends s e k n M q :=
  stmtA_of_rest G hI hAprev hBE (caseRest G hI hBE)
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ γ : Fin k} {δ : ℕ → Fin k} {n : ℕ}
  {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ} {y : ℕ → V} {f : ℕ → ι}
  {pb : ℕ → ℕ} {Γ : ℕ → Fin k → Finset (Fin k)}
omit [DecidableEq V] [Fintype V] [Fintype ι] in
theorem exists_disjoint_pairs (D : Finset (Fin k)) :
    ∀ pool : Finset (Fin k), 2 * D.card ≤ pool.card →
      ∃ G : Fin k → Finset (Fin k), (∀ d ∈ D, G d ⊆ pool ∧ (G d).card = 2) ∧
        ∀ d ∈ D, ∀ d' ∈ D, d ≠ d' → Disjoint (G d) (G d') := by
  refine Finset.induction_on D ?_ ?_
  · intro pool _
    exact ⟨fun _ => ∅, fun d hd => absurd hd (notMem_empty d),
      fun d hd => absurd hd (notMem_empty d)⟩
  · intro a D ha ih pool h
    rw [card_insert_of_notMem ha] at h
    obtain ⟨pr, hprsub, hprcard⟩ := exists_subset_card_eq (show 2 ≤ pool.card by omega)
    have hcard := card_sdiff_add_card_eq_card hprsub
    obtain ⟨G', hG1, hG2⟩ := ih (pool \ pr) (by omega)
    have hdis : ∀ d ∈ D, Disjoint pr (G' d) := fun d hd =>
      Finset.disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp ((hG1 d hd).1 hx')).2 hx
    refine ⟨fun d => if d = a then pr else G' d, ?_, ?_⟩
    · intro d hd
      dsimp only
      by_cases hda : d = a
      · rw [if_pos hda]; exact ⟨hprsub, hprcard⟩
      · have hdD : d ∈ D := (mem_insert.mp hd).resolve_left hda
        rw [if_neg hda]
        exact ⟨(hG1 d hdD).1.trans sdiff_subset, (hG1 d hdD).2⟩
    · intro d hd d' hd' hne
      dsimp only
      by_cases hda : d = a <;> by_cases hd'a : d' = a
      · exact absurd (hda.trans hd'a.symm) hne
      · rw [if_pos hda, if_neg hd'a]
        exact hdis d' ((mem_insert.mp hd').resolve_left hd'a)
      · rw [if_neg hda, if_pos hd'a]
        exact (hdis d ((mem_insert.mp hd).resolve_left hda)).symm
      · rw [if_neg hda, if_neg hd'a]
        exact hG2 d ((mem_insert.mp hd).resolve_left hda) d'
          ((mem_insert.mp hd').resolve_left hd'a) hne
omit [Fintype ι] in
theorem odd_card_of_colClosed (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hc : ProperOn ends s c)
    {X : Finset V} (hel : Elementary ends s c X) {x0 : V} (hx0 : x0 ∈ X) {a : Fin k}
    (ha : Misses ends s c x0 a) (hcl : ∀ g ∈ s, IsBoundary ends X g → c g ≠ a) :
    Odd X.card := by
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
    exact hcl i hi hb hca
  rw [hM, hB, card_singleton, card_empty] at h
  exact ⟨((edgesIn ends s X).filter fun i => c i = a).card, by omega⟩
omit [Fintype ι] in
theorem IsLow.congr_Γ {Dn : Finset (Fin k)} {B : Finset V} {q : ℕ}
    (h : IsLow ends s c α₀ γ Dn B y f pb Γ q) {Γ' : ℕ → Fin k → Finset (Fin k)}
    (hΓ : ∀ i < q, Γ' i = Γ i) : IsLow ends s c α₀ γ Dn B y f pb Γ' q :=
  ⟨h.zero, h.lt, fun j hj => by rw [hΓ j hj]; exact h.lvl j hj,
    fun j hj => by rw [hΓ j hj]; exact h.closed j hj,
    fun j hj => by rw [hΓ j (by omega), hΓ (j + 1) hj]; exact h.fresh j hj⟩
set_option maxHeartbeats 4000000 in
theorem stmtB_aux (G : GSCtx ends s e k n) {M : ℕ} (hA : ∀ q, StmtA ends s e k n M q)
    (hmM : m ≤ M) (hB : Base ends s c e α₀ γ δ n L w m)
    (helB : Elementary ends s c (L m)) :
    ∀ (N : ℕ) (y : ℕ → V) (f : ℕ → ι) (pb : ℕ → ℕ) (Γ : ℕ → Fin k → Finset (Fin k)) (j : ℕ),
      IsLow ends s c α₀ γ ((range (n + 1)).image δ) (L m) y f pb Γ (j + 1) →
      FirstE c (δ n) (w m) y f (pb (j + 1)) →
      Fintype.card V - (TV (L m) y (pb (j + 1))).card ≤ N →
      Elementary ends s c (clo ends s c (insert (w m) (L m))) := by
  intro N
  induction N with
  | zero =>
    intro y f pb Γ j hLow hF hN
    have hall : TV (L m) y (pb (j + 1)) = univ := by
      apply eq_univ_of_card
      have := card_le_univ (TV (L m) y (pb (j + 1)))
      omega
    have hel := hA j c α₀ γ δ L w m y f pb Γ (pb (j + 1)) hmM hB hLow.isHier hF
    rw [hall] at hel
    exact fun x _ z _ => hel x (mem_univ _) z (mem_univ _)
  | succ N ih =>
    intro y f pb Γ j hLow hF hN
    set Dn := (range (n + 1)).image δ with hDn
    set U := TV (L m) y (pb (j + 1)) with hU
    set W := TV (L m) y (pb j) with hW
    have hlt := hLow.lt j (Nat.lt_succ_self j)
    have hWU : W ⊆ U := TV_mono hlt.le
    have hpb1 : 1 ≤ pb (j + 1) := by omega
    have helU : Elementary ends s c U :=
      hA j c α₀ γ δ L w m y f pb Γ (pb (j + 1)) hmM hB hLow.isHier hF
    have hwU : w m ∈ U := by
      rw [← (hF hpb1).1]; exact mem_TV_self le_rfl hpb1
    by_cases hcl : Closed ends s c U
    ·
      have h1 : clo ends s c (insert (w m) (L m)) ⊆ U :=
        clo_subset_of_closed hcl (insert_subset hwU (base_subset_TV _))
      exact fun x hx z hz => helU x (h1 hx) z (h1 hz)
    unfold Closed at hcl
    push Not at hcl
    obtain ⟨g, hg, hbd, v, hv, hmv⟩ := hcl
    obtain ⟨dk, hdk, hcg⟩ := hLow.closed j (Nat.lt_succ_self j) g hg hbd ⟨v, hv, hmv⟩
    have hlvl := hLow.lvl j (Nat.lt_succ_self j)
    have helW : Elementary ends s c W := by
      rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · have : W = L m := by rw [hW, hj0, hLow.zero, TV_zero]
        rw [this]; exact helB
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        have hLowj := hLow.mono (Nat.le_succ (j' + 1))
        exact hA j' c α₀ γ δ L w m y f pb Γ (pb (j' + 1)) hmM hB hLowj.isHier
          (fun h1 => hF hpb1)
    obtain ⟨z₀, hz₀, hz₀α⟩ := hB.exαL
    have hz₀W : z₀ ∈ W := base_subset_TV _ hz₀
    have hoddU : Odd U.card := odd_card_of_colClosed G.hloop hB.proper helU (hWU hz₀W) hz₀α
      (hLow.closed_α₀ hB.closed hB.exαL (le_refl (j + 1)))
    have hoddW : Odd W.card := odd_card_of_colClosed G.hloop hB.proper helW hz₀W hz₀α
      (hLow.closed_α₀ hB.closed hB.exαL (Nat.le_succ j))
    have hnewU : y (pb (j + 1)) ∈ U := mem_TV_self hpb1 le_rfl
    have hnewW : y (pb (j + 1)) ∉ W := fun h =>
      hlvl.new (pb (j + 1)) hlt le_rfl (TV_mono (by omega) h)
    have hss : W ⊂ U := ⟨hWU, fun h => hnewW (h hnewU)⟩
    have hcardlt := card_lt_card hss
    have hsd : 1 < (U \ W).card := by
      have h1 := card_sdiff_add_card_eq_card hWU
      obtain ⟨a', ha'⟩ := hoddU
      obtain ⟨b', hb'⟩ := hoddW
      omega
    obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hsd
    obtain ⟨haU, haW⟩ := mem_sdiff.mp ha
    obtain ⟨hbU, hbW⟩ := mem_sdiff.mp hb
    obtain ⟨xa, hxa⟩ := exists_misses G.hdeg s c a
    obtain ⟨xb, hxb⟩ := exists_misses G.hdeg s c b
    have hxab : xa ≠ xb := fun h => helU a haU b hbU hab xa hxa (h ▸ hxb)
    have hnewcol : ∀ x, x = xa ∨ x = xb → (∃ u ∈ U, u ∉ W ∧ Misses ends s c u x) ∧
        ∀ u ∈ W, ¬ Misses ends s c u x := by
      rintro x (rfl | rfl)
      · exact ⟨⟨a, haU, haW, hxa⟩, fun u hu hm =>
          helU u (hWU hu) a haU (fun h => haW (h ▸ hu)) _ hm hxa⟩
      · exact ⟨⟨b, hbU, hbW, hxb⟩, fun u hu hm =>
          helU u (hWU hu) b hbU (fun h => hbW (h ▸ hu)) _ hm hxb⟩
    set N₂ : Finset (Fin k) := {xa, xb} with hN₂
    have hN₂mem : ∀ x ∈ N₂, x = xa ∨ x = xb := fun x hx => by
      rw [hN₂, mem_insert, mem_singleton] at hx; exact hx
    set Γ' : ℕ → Fin k → Finset (Fin k) :=
      fun i d => if i = j + 1 then (if d = dk then N₂ else Γ j d) else Γ i d with hΓ'
    have hΓ'lt : ∀ i < j + 1, Γ' i = Γ i := fun i hi => by
      funext d; exact if_neg (by omega)
    have hΓ'dk : Γ' (j + 1) dk = N₂ := (if_pos rfl).trans (if_pos rfl)
    have hΓ'ne : ∀ d, d ≠ dk → Γ' (j + 1) d = Γ j d := fun d hd =>
      (if_pos rfl).trans (if_neg hd)
    have hgsubW : ∀ d, Dang ends s c Dn U d → ∀ x ∈ Γ j d,
        x ≠ α₀ ∧ x ≠ γ ∧ ∃ u ∈ W, Misses ends s c u x :=
      fun d hd x hx => hlvl.gsub d (hd.mono hWU) x hx
    obtain ⟨zγ, hzγ, hzγm⟩ := hB.exγL
    have hzγW : zγ ∈ W := base_subset_TV _ hzγ
    have hempty : IsLvl ends s c α₀ γ Dn (L m) y f (pb (j + 1)) (pb (j + 1)) (Γ' (j + 1)) := by
      refine ⟨le_rfl, ?_, ?_, ?_, fun i h1 h2 => absurd h2 (by omega),
        fun i h1 h2 => absurd h2 (by omega), fun i h1 h2 => absurd h2 (by omega),
        fun i h1 h2 => absurd h2 (by omega), fun i h1 h2 => absurd h2 (by omega)⟩
      · intro d hd x hx
        by_cases hddk : d = dk
        · rw [hddk, hΓ'dk] at hx
          obtain ⟨⟨u, huU, huW, hum⟩, hnoW⟩ := hnewcol x (hN₂mem x hx)
          exact ⟨fun h => hnoW z₀ hz₀W (h ▸ hz₀α), fun h => hnoW zγ hzγW (h ▸ hzγm),
            u, huU, hum⟩
        · rw [hΓ'ne d hddk] at hx
          obtain ⟨h1, h2, u, hu, hum⟩ := hgsubW d hd x hx
          exact ⟨h1, h2, u, hWU hu, hum⟩
      · intro d hd
        by_cases hddk : d = dk
        · rw [hddk, hΓ'dk, hN₂]; exact card_pair hxab
        · rw [hΓ'ne d hddk]; exact hlvl.gcard d (hd.mono hWU)
      · intro d d' hd hd' hne
        have hmix : ∀ d'', Dang ends s c Dn U d'' → Disjoint N₂ (Γ j d'') := by
          intro d'' hd''
          refine Finset.disjoint_left.mpr fun x hx hx' => ?_
          obtain ⟨-, -, u, hu, hum⟩ := hgsubW d'' hd'' x hx'
          exact (hnewcol x (hN₂mem x hx)).2 u hu hum
        by_cases hddk : d = dk <;> by_cases hd'dk : d' = dk
        · exact absurd (hddk.trans hd'dk.symm) hne
        · rw [hddk, hΓ'dk, hΓ'ne d' hd'dk]; exact hmix d' hd'
        · rw [hd'dk, hΓ'dk, hΓ'ne d hddk]; exact (hmix d hd).symm
        · rw [hΓ'ne d hddk, hΓ'ne d' hd'dk]
          exact hlvl.gdisj d d' (hd.mono hWU) (hd'.mono hWU) hne
    have hcgnot : ∀ d, Dang ends s c Dn U d → c g ∉ Γ' (j + 1) d := by
      intro d hd hx
      by_cases hddk : d = dk
      · rw [hddk, hΓ'dk] at hx
        obtain ⟨-, -, u, hu, hum⟩ := hgsubW dk hdk (c g) hcg
        exact (hnewcol _ (hN₂mem _ hx)).2 u hu hum
      · rw [hΓ'ne d hddk] at hx
        exact Finset.disjoint_left.mp
          (hlvl.gdisj d dk (hd.mono hWU) (hdk.mono hWU) hddk) hx hcg
    obtain ⟨v', u, hv', hu, hJ⟩ : ∃ v' u, v' ∉ U ∧ u ∈ U ∧ Joins ends g v' u := by
      unfold IsBoundary at hbd
      rcases hbd with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨_, _, h2, h1, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨_, _, h1, h2, Or.inl ⟨rfl, rfl⟩⟩
    have hext := hempty.extend hg hv' hu hJ (fun _ => ⟨v, hv, hmv⟩)
      (fun d hd hG => absurd hG (hcgnot d hd))
    obtain ⟨y', f', P', hP', hagree, hlvl', hcl'⟩ :=
      IsLvl.exists_gclosed (Fintype.card V) _ _ (pb (j + 1) + 1) (by omega) (Nat.sub_le _ _)
        hext
    have hy'y : ∀ i ≤ pb (j + 1), y' i = y i := fun i hi =>
      (hagree i (by omega)).1.trans (if_neg (by omega))
    have hf'f : ∀ i ≤ pb (j + 1), f' i = f i := fun i hi =>
      (hagree i (by omega)).2.trans (if_neg (by omega))
    have hy'new : y' (pb (j + 1) + 1) = v' := (hagree (pb (j + 1) + 1) le_rfl).1.trans (if_pos rfl)
    have hTV' : ∀ i ≤ pb (j + 1), TV (L m) y' i = TV (L m) y i := fun i hi =>
      TV_congr fun l _ h2 => hy'y l (by omega)
    have hLow' : IsLow ends s c α₀ γ Dn (L m) y' f' pb Γ' (j + 1) :=
      (hLow.congr_Γ hΓ'lt).congr_seq (fun i _ h2 => hy'y i h2) (fun i _ h2 => hf'f i h2)
    have hfresh : ∀ j', j' + 1 = j + 1 → Fresh ends s c Dn (Γ' j') (Γ' (j' + 1))
        (TV (L m) y' (pb j')) (TV (L m) y' (pb (j' + 1))) := by
      intro j' hj'
      obtain rfl : j = j' := by omega
      rw [hTV' (pb j) hlt.le, hTV' (pb (j + 1)) le_rfl, hΓ'lt j (Nat.lt_succ_self j)]
      rintro x ⟨d, hd, hx⟩
      by_cases hddk : d = dk
      · rw [hddk, hΓ'dk] at hx
        exact Or.inr (hnewcol x (hN₂mem x hx)).1
      · rw [hΓ'ne d hddk] at hx
        exact Or.inl ⟨d, hd.mono hWU, hx⟩
    have hHier' : IsHier ends s c α₀ γ Dn (L m) y' f' pb Γ' (j + 1) P' :=
      ⟨hLow', hlvl', hfresh⟩
    have hLow'' := hHier'.isLow_update (by omega) hcl'
    have hF' : FirstE c (δ n) (w m) y' f'
        ((fun i => if i = j + 1 + 1 then P' else pb i) (j + 1 + 1)) := fun _ => by
      obtain ⟨h1, h2⟩ := hF hpb1
      exact ⟨(hy'y 1 hpb1).trans h1, by rw [hf'f 1 hpb1]; exact h2⟩
    refine ih y' f' _ Γ' (j + 1) hLow'' hF' ?_
    have hP'eq : (if j + 1 + 1 = j + 1 + 1 then P' else pb (j + 1 + 1)) = P' := if_pos rfl
    rw [hP'eq]
    have h1 : TV (L m) y' (pb (j + 1) + 1) ⊆ TV (L m) y' P' := TV_mono hP'
    have h2 : (TV (L m) y' (pb (j + 1) + 1)).card = U.card + 1 := by
      rw [TV_succ, hTV' (pb (j + 1)) le_rfl, hy'new, card_insert_of_notMem hv']
    have h3 := card_le_card h1
    have h4 := card_le_univ (TV (L m) y' P')
    omega
set_option maxHeartbeats 2000000 in
theorem stmtB (G : GSCtx ends s e k n) {M : ℕ} (hA : ∀ q, StmtA ends s e k n M q)
    (hmM : m ≤ M) (hB : Base ends s c e α₀ γ δ n L w m)
    (helB : Elementary ends s c (L m)) :
    Elementary ends s c (clo ends s c (insert (w m) (L m))) := by
  set Dn := (range (n + 1)).image δ with hDn
  have hDcard : Dn.card ≤ n + 1 := by
    have := card_image_le (s := range (n + 1)) (f := δ)
    rwa [card_range] at this
  have hpool : 2 * Dn.card ≤ (((missSet ends s c (L m)).erase α₀).erase γ).card := by
    have h1 := hB.card_missSet G
    have h2 := pred_card_le_card_erase (s := missSet ends s c (L m)) (a := α₀)
    have h3 := pred_card_le_card_erase (s := (missSet ends s c (L m)).erase α₀) (a := γ)
    omega
  obtain ⟨G₀, hG1, hG2⟩ := exists_disjoint_pairs Dn _ hpool
  have hG₀ : ∀ d ∈ Dn, ∀ x ∈ G₀ d, x ≠ α₀ ∧ x ≠ γ ∧ ∃ v ∈ L m, Misses ends s c v x := by
    intro d hd x hx
    have h1 := (hG1 d hd).1 hx
    obtain ⟨h2, h3⟩ := mem_erase.mp h1
    obtain ⟨h4, h5⟩ := mem_erase.mp h3
    exact ⟨h4, h2, mem_missSet.mp h5⟩
  obtain ⟨g, hg, u, hu, hJ, hcg⟩ := hB.first_edge
  have hempty : IsLvl ends s c α₀ γ Dn (L m) (fun _ => w m) (fun _ => g) 0 0 G₀ := by
    refine ⟨le_rfl, ?_, ?_, ?_, fun i h1 h2 => absurd h2 (by omega),
      fun i h1 h2 => absurd h2 (by omega), fun i h1 h2 => absurd h2 (by omega),
      fun i h1 h2 => absurd h2 (by omega), fun i h1 h2 => absurd h2 (by omega)⟩
    · intro d hd x hx
      obtain ⟨h1, h2, v, hv, hm⟩ := hG₀ d hd.1 x hx
      exact ⟨h1, h2, v, base_subset_TV _ hv, hm⟩
    · exact fun d hd => (hG1 d hd.1).2
    · exact fun d d' hd hd' hne => hG2 d hd.1 d' hd'.1 hne
  have hext := hempty.extend hg (v := w m) (u := u)
    (by rw [TV_zero]; exact hB.w_notMem) (by rw [TV_zero]; exact hu) hJ
    (fun h => absurd h (by omega))
    (fun d hd hG => by
      exfalso
      rw [hcg] at hG
      obtain ⟨-, -, v, hv, hm⟩ := hG₀ d hd.1 _ hG
      exact hB.delta_not_missing v hv hm)
  obtain ⟨y, f, P, hP, hagree, hlvl, hcl⟩ :=
    IsLvl.exists_gclosed (Fintype.card V) _ _ (0 + 1) (by omega) (Nat.sub_le _ _) hext
  have hy1 : y 1 = w m := (hagree 1 (by omega)).1.trans (if_pos rfl)
  have hf1 : f 1 = g := (hagree 1 (by omega)).2.trans (if_pos rfl)
  have hLow0 : IsLow ends s c α₀ γ Dn (L m) y f (fun _ => 0) (fun _ => G₀) 0 :=
    ⟨rfl, fun j hj => absurd hj (by omega), fun j hj => absurd hj (by omega),
      fun j hj => absurd hj (by omega), fun j hj => absurd hj (by omega)⟩
  have hHier : IsHier ends s c α₀ γ Dn (L m) y f (fun _ => 0) (fun _ => G₀) 0 P :=
    ⟨hLow0, hlvl, fun j hj => absurd hj (by omega)⟩
  have hLow1 := hHier.isLow_update (by omega) hcl
  exact stmtB_aux G hA hmM hB helB (Fintype.card V) y f _ (fun _ => G₀) 0 hLow1
    (fun _ => ⟨hy1, by rw [hf1]; exact hcg⟩) (Nat.sub_le _ _)
end GoldbergSeymour
end
section
namespace GoldbergSeymour
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι}
theorem levelsElem (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ} (hNB : NoBad ends s e k n) :
    LevelsElem ends s e k n := by
  have G : GSCtx ends s e k n := ⟨hloop, hdeg, hno, he, hNB⟩
  have key : ∀ M, ∀ (c : ι → Fin k) (α₀ : Fin k) (δ : ℕ → Fin k), ProperOn ends s c →
      Adm ends s e c α₀ (n + 1) → ∀ L w m, m ≤ M → IsLevels ends s c e α₀ δ n L w m →
      Elementary ends s c (L m) := by
    intro M
    induction M with
    | zero =>
      intro c α₀ δ hc hadm L w m hm hL
      obtain rfl : m = 0 := by omega
      rw [hL.1]
      exact elementary_stage hloop hdeg hno he hNB hc hadm.lower le_rfl
    | succ M ih =>
      intro c α₀ δ hc hadm L w m hm hL
      rcases Nat.lt_or_ge m (M + 1) with hm' | hm'
      · exact ih c α₀ δ hc hadm L w m (by omega) hL
      obtain rfl : m = M + 1 := by omega
      obtain ⟨hα, h7⟩ := hadm.resolve_left (by omega)
      have hLM : IsLevels ends s c e α₀ δ n L w M := ⟨hL.1, fun i hi => hL.2 i (by omega)⟩
      obtain ⟨hear, hLeq⟩ := hL.2 M (by omega)
      by_cases hnd : Nondeg ends s c e α₀ δ n
      · obtain ⟨γ, hγ, hγne⟩ := exists_misses_ne hdeg he c (x := (ends e).1) (Or.inl rfl) α₀
        have hB : Base ends s c e α₀ γ δ n L w M := ⟨hc, hα, h7, hLM, hear, hγ, hγne, hnd⟩
        have hBE : BaseElem ends s e k n M := fun c' α₀' γ' δ' L' w' m' hm'' hB' =>
          ih c' α₀' δ' hB'.proper (Adm.of_pos hB'.miss hB'.seven) L' w' m' hm'' hB'.lev
        have hI0 : StmtI ends s e k n M 0 := stmtI_zero G ih
        have hall : ∀ q, (∀ j ≤ q, StmtI ends s e k n M j) ∧
            (∀ q' < q, StmtA ends s e k n M q') := by
          intro q
          induction q with
          | zero =>
            exact ⟨fun j hj => by obtain rfl : j = 0 := by omega
                                  exact hI0,
              fun q' hq' => absurd hq' (Nat.not_lt_zero _)⟩
          | succ q ihq =>
            obtain ⟨hIq, hAq⟩ := ihq
            have hA := stmtA_of_prev G hIq hAq hBE
            refine ⟨fun j hj => ?_, fun q' hq' => ?_⟩
            · rcases Nat.lt_or_ge j (q + 1) with h | h
              · exact hIq j (by omega)
              · obtain rfl : j = q + 1 := by omega
                exact stmtI_succ G (hIq q le_rfl) hA
            · rcases Nat.lt_or_ge q' q with h | h
              · exact hAq q' h
              · obtain rfl : q' = q := by omega
                exact hA
        have hA : ∀ q, StmtA ends s e k n M q := fun q => (hall (q + 1)).2 q (by omega)
        rw [hLeq]
        exact stmtB G hA le_rfl hB (ih c α₀ δ hc hadm L w M le_rfl hLM)
      · unfold Nondeg at hnd
        push Not at hnd
        obtain ⟨i, hi, heq⟩ := hnd
        obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
        exact levels_elem_of_degenerate hNB hc hα h7 (by omega : i ≤ N) heq hL
  intro c α₀ δ hc hα h7 L w m hL
  exact key m c α₀ δ hc (Adm.of_pos hα h7) L w m le_rfl hL
theorem noBad_all (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (hno : NoExt ends s e k) (he : e ∉ s) : ∀ n, NoBad ends s e k n := by
  intro n
  induction n with
  | zero => exact fun c α₀ δ hc j h1 hj => absurd hj (by omega)
  | succ n ih => exact noBad_succ_of_levels ih (levelsElem hloop hdeg hno he ih)
end GoldbergSeymour
end
open scoped Sym2
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_opg_seymours_r_graph_conjecture_R2.H1 := by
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
  intro s e he hno c a d n hc hn hm h7
  have h7' : 7 ≤ (GoldbergSeymour.clo p s c (GoldbergSeymour.endsSet p e)).card := by
    have := close_eq s c {(p e).1, (p e).2}
    exact this ▸ h7
  rw [stage_eq]
  exact GoldbergSeymour.noBad_all hl hd hno he n c a d hc n hn le_rfl hm h7'
