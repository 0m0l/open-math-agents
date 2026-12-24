import OMAStatements.S_mo_456910
open Finset
-- Credit: @RGerhardt-Pressmind
open OMA.S_mo_456910
theorem OMA.solution : type_of% @OMA.S_mo_456910.main := by
  constructor
  · intro I H inst v on d hd unique
    constructor
    · rintro ⟨h,hh⟩
      obtain ⟨w,hw,hc⟩ := exists_subset_card_eq (show d+1≤(v∩on h).card from hh)
      have ne : w.Nonempty := card_pos.mp (by omega)
      obtain ⟨a,ha⟩ := ne
      have nw : (w.erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem ha];omega)
      obtain ⟨b,hb⟩ := nw
      have bg := mem_erase.mp hb
      have subV : w ⊆ v := fun j hj => (mem_inter.mp (hw hj)).1
      have subH : w ⊆ on h := fun j hj => (mem_inter.mp (hw hj)).2
      refine ⟨w.erase a,w.erase b,(erase_subset _ _).trans subV,
          (erase_subset _ _).trans subV,?_,?_,?_,h,
          (erase_subset _ _).trans subH,(erase_subset _ _).trans subH⟩
      · rw [card_erase_of_mem ha];omega
      · rw [card_erase_of_mem bg.2];omega
      · intro e;rw [e] at hb; simpa using hb
    · rintro ⟨s,t,sv,tv,sc,tc,st,h,sh,th⟩
      have sub (j) (hj : j∈s∪t) : j∈v∩on h := by
        rcases mem_union.mp hj with k|k
        · exact mem_inter.mpr ⟨sv k,sh k⟩
        · exact mem_inter.mpr ⟨tv k,th k⟩
      refine ⟨h,?_⟩
      by_contra! hle
      have leu : (s∪t).card≤d := (card_le_card sub).trans hle
      have e1 := eq_of_subset_of_card_le (subset_union_left (s₂:=t)) (by omega : (s∪t).card ≤ s.card)
      have e2 := eq_of_subset_of_card_le (subset_union_right (s₁:=s)) (by omega : (s∪t).card ≤ t.card)
      exact st (e1.trans e2.symm)
  · intro I f g i hi
    by_cases h : f i=0
    · refine ⟨1,0,?_,by simp [h],?_⟩
      · by_contra! hh
        obtain ⟨q,_⟩ := hi 1 0 hh
        norm_num at q
      · intro j a b;simp [a,b]
    · refine ⟨g i,-f i,?_,by ring,?_⟩
      · by_contra! hh
        obtain ⟨_,q⟩ := hi (g i) (-f i) hh
        exact h (neg_eq_zero.mp q)
      · intro j a b;simp [a,b]
