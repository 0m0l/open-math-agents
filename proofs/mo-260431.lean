import OMAStatements.S_mo_260431
import Mathlib

lemma OMA.mo260431_key (Q s : Set ℝ) (hQ : Q ⊆ (({0, 1/2, 1} : Finset ℝ) : Set ℝ))
    (h0 : (0:ℝ) ∈ s ↔ (0:ℝ) ∈ Q) (hh : (1/2:ℝ) ∈ s ↔ (1/2:ℝ) ∈ Q) (h1 : (1:ℝ) ∈ s ↔ (1:ℝ) ∈ Q) :
    s ∩ (({0, 1/2, 1} : Finset ℝ) : Set ℝ) = Q := by
  ext x
  constructor
  · rintro ⟨hs, hp⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact h0.mp hs
    · exact hh.mp hs
    · exact h1.mp hs
  · intro hx
    have hp := hQ hx
    refine ⟨?_, hp⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact h0.mpr hx
    · exact hh.mpr hx
    · exact h1.mpr hx

lemma OMA.mo260431_compl (t : Set ℝ) (ht : t ⊆ Set.Icc 0 1) (ho : t.OrdConnected) :
    (Set.Icc 0 1 \ t) ∈ OMA.S_mo_260431.D := by
  refine ⟨Set.sdiff_subset, Or.inr ?_⟩
  rw [Set.sdiff_sdiff_cancel_left ht]
  exact ho

lemma OMA.mo260431_int (t : Set ℝ) (ht : t ⊆ Set.Icc 0 1) (ho : t.OrdConnected) :
    t ∈ OMA.S_mo_260431.D := ⟨ht, Or.inl ho⟩

theorem OMA.solution : type_of% @OMA.S_mo_260431.main := by
  classical
  refine ⟨⟨{0, 1/2, 1}, ?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_insert_of_notMem (by norm_num)]
    rfl
  · intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> constructor <;> norm_num
  · intro Q hQ
    by_cases a : (0:ℝ) ∈ Q <;> by_cases b : (1/2:ℝ) ∈ Q <;> by_cases c : (1:ℝ) ∈ Q
    · exact ⟨Set.Icc 0 1, OMA.mo260431_int _ subset_rfl inferInstance,
        OMA.mo260431_key Q _ hQ (by simp [a]) (by norm_num [b]) (by simp [c])⟩
    · exact ⟨Set.Icc 0 (1/2), OMA.mo260431_int _ (Set.Icc_subset_Icc le_rfl (by norm_num)) inferInstance,
        OMA.mo260431_key Q _ hQ (by norm_num [a]) (by norm_num [b]) (by norm_num [c])⟩
    · exact ⟨Set.Icc 0 1 \ {1/2}, OMA.mo260431_compl _ (by norm_num) inferInstance,
        OMA.mo260431_key Q _ hQ (by norm_num [a]) (by norm_num [b]) (by norm_num [c])⟩
    · exact ⟨{0}, OMA.mo260431_int _ (by norm_num) inferInstance,
        OMA.mo260431_key Q _ hQ (by norm_num [a]) (by norm_num [b]) (by norm_num [c])⟩
    · exact ⟨Set.Icc (1/2) 1, OMA.mo260431_int _ (Set.Icc_subset_Icc (by norm_num) le_rfl) inferInstance,
        OMA.mo260431_key Q _ hQ (by norm_num [a]) (by norm_num [b]) (by norm_num [c])⟩
    · exact ⟨{1/2}, OMA.mo260431_int _ (by norm_num) inferInstance,
        OMA.mo260431_key Q _ hQ (by norm_num [a]) (by norm_num [b]) (by norm_num [c])⟩
    · exact ⟨{1}, OMA.mo260431_int _ (by norm_num) inferInstance,
        OMA.mo260431_key Q _ hQ (by norm_num [a]) (by norm_num [b]) (by norm_num [c])⟩
    · exact ⟨∅, OMA.mo260431_int _ (by norm_num) inferInstance,
        OMA.mo260431_key Q _ hQ (by norm_num [a]) (by norm_num [b]) (by norm_num [c])⟩
  · intro P hP hsub hsh
    let e := P.orderEmbOfFin rfl
    have h0 : 0 < P.card := by omega
    have h1 : 1 < P.card := by omega
    have h2 : 2 < P.card := by omega
    have h3 : 3 < P.card := by omega
    set a := e ⟨0, h0⟩
    set b := e ⟨1, h1⟩
    set c := e ⟨2, h2⟩
    set d := e ⟨3, h3⟩
    have hab : a < b := e.strictMono (by simp [Fin.lt_def])
    have hbc : b < c := e.strictMono (by simp [Fin.lt_def])
    have hcd : c < d := e.strictMono (by simp [Fin.lt_def])
    have ha : a ∈ P := Finset.orderEmbOfFin_mem P rfl _
    have hb : b ∈ P := Finset.orderEmbOfFin_mem P rfl _
    have hc : c ∈ P := Finset.orderEmbOfFin_mem P rfl _
    have hd : d ∈ P := Finset.orderEmbOfFin_mem P rfl _
    have hQ : ({a, c} : Set ℝ) ⊆ (P : Set ℝ) := by
      intro x hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hc
    obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ := hsh _ hQ
    have mem : ∀ x ∈ P, x ∈ s ↔ x = a ∨ x = c := by
      intro x hx
      have : x ∈ s ∩ (P : Set ℝ) ↔ x ∈ ({a, c} : Set ℝ) := by rw [hs]
      simpa [hx] using this
    have sa : a ∈ s := (mem a ha).mpr (Or.inl rfl)
    have sc : c ∈ s := (mem c hc).mpr (Or.inr rfl)
    have sb : b ∉ s := by
      rw [mem b hb]; rintro (h | h) <;> linarith
    have sd : d ∉ s := by
      rw [mem d hd]; rintro (h | h) <;> linarith
    rcases hs2 with ho | ho
    · exact sb (ho.out sa sc ⟨hab.le, hbc.le⟩)
    · have hbT : b ∈ Set.Icc 0 1 \ s := ⟨hsub hb, sb⟩
      have hdT : d ∈ Set.Icc 0 1 \ s := ⟨hsub hd, sd⟩
      exact (ho.out hbT hdT ⟨hbc.le, hcd.le⟩).2 sc
