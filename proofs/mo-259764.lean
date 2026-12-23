import OMAStatements.S_mo_259764
import Mathlib
open OMA.S_mo_259764 Set PrimeSpectrum
variable {R : Type*} [CommRing R]
def V (I : Ideal R) : Set (MinSpec R) := {p | I ≤ p.1.1}
theorem closedV (I : Ideal R) : IsClosed (V I) := (isClosed_zeroLocus (I : Set R)).preimage continuous_subtype_val
lemma rep {s : Set (MinSpec R)} (h : IsClosed s) : ∃ I : Ideal R, V I = s := by
  obtain ⟨t, ht, rfl⟩ := isClosed_induced_iff.mp h
  obtain ⟨I, rfl⟩ := (isClosed_iff_zeroLocus_ideal t).mp ht
  exact ⟨I, rfl⟩
lemma sep (I J : Ideal R) : avoids (I ⊔ J) ↔ Disjoint (V I) (V J) := by
  simp only [avoids, V, Set.mem_setOf_eq, Set.disjoint_left, sup_le_iff, not_and]
  exact ⟨fun h a => h a.1.1 a.2, fun h p hp => h (a := ⟨⟨p, hp.1.1⟩, hp⟩)⟩
lemma prod [IsReduced R] (I J : Ideal R) : I * J = ⊥ ↔ Disjoint (V I)ᶜ (V J)ᶜ := by
  rw [Set.disjoint_left]; constructor
  · intro h p hi hj; exact (p.1.isPrime.mul_le.mp (h ▸ bot_le)).elim hi hj
  · intro h; apply le_antisymm _ bot_le
    rw [← nilradical_eq_bot_iff.mpr inferInstance]
    change I * J ≤ (⊥ : Ideal R).radical
    rw [← Ideal.sInf_minimalPrimes]; apply le_sInf; intro p hp
    by_cases hi : I ≤ p
    · exact Ideal.mul_le_left.trans hi
    · exact Ideal.mul_le_right.trans (by by_contra hj; exact h (a := ⟨⟨p, hp.1.1⟩, hp⟩) hi hj)
theorem OMA.solution : type_of% @OMA.S_mo_259764.main := by
  intro R _ _; constructor
  · intro h; constructor; intro s t hs ht hd
    obtain ⟨I,rfl⟩ := rep hs; obtain ⟨J,rfl⟩ := rep ht
    obtain ⟨A,B,hab,ha,hb⟩ := h I J ((sep I J).mpr hd)
    exact ⟨_,_,(closedV A).isOpen_compl,(closedV B).isOpen_compl, (sep I A).mp ha |>.subset_compl_right, (sep J B).mp hb |>.subset_compl_right,(prod A B).mp hab⟩
  · intro hn I J h; obtain ⟨u,v,hu,hv,hi,hj,hd⟩ := hn.normal _ _ (closedV I) (closedV J) ((sep I J).mp h)
    obtain ⟨A,ha⟩ := rep hu.isClosed_compl; obtain ⟨B,hb⟩ := rep hv.isClosed_compl
    refine ⟨A,B,(prod A B).mpr (by simpa [ha,hb] using hd),(sep I A).mpr ?_,(sep J B).mpr ?_⟩
    · grind
    · grind
