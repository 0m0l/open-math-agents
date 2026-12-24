import OMAStatements.S_mo_222221

namespace OMA.S_mo_222221.Helpers

private theorem eTop_eq_eBot (S : ConstExtStep) (P'_1 : S.PlaceTopUp) :
    S.eTop P'_1 = S.eBot (S.rRight P'_1) := by
  simpa [S.unramLeft, S.unramRight] using S.mult P'_1

private theorem ramifiesBot_iff_exists_ramifiesTop (S : ConstExtStep) (P : S.PlaceBot) :
    RamifiesBot S P ↔ ∃ P', S.rLeft P' = P ∧ RamifiesTop S P' := by
  constructor
  · rintro ⟨P_1, hbot, hlt⟩
    obtain ⟨P'_1, hright⟩ := S.surjRight P_1
    refine ⟨S.rTop P'_1, ?_, P'_1, rfl, ?_⟩
    · rw [← S.comm, hright, hbot]
    · rw [eTop_eq_eBot, hright]
      exact hlt
  · rintro ⟨P', hleft, P'_1, htop, hlt⟩
    refine ⟨S.rRight P'_1, ?_, ?_⟩
    · rw [S.comm, htop, hleft]
    · rw [← eTop_eq_eBot]
      exact hlt

private theorem galois_spectrum_uniform (S : ConstExtStep) (G : GaloisStepAction S)
    (P' Q' : S.PlaceTop) (hPQ : S.rLeft P' = S.rLeft Q') (e : Nat) :
    (∃ P'_1, S.rTop P'_1 = P' ∧ S.eTop P'_1 = e) ↔
      (∃ Q'_1, S.rTop Q'_1 = Q' ∧ S.eTop Q'_1 = e) := by
  constructor
  · rintro ⟨P'_1, htop, he⟩
    obtain ⟨σ, hσ⟩ := G.trans_fiber P' Q' hPQ
    refine ⟨G.actTopUp σ P'_1, ?_, ?_⟩
    · rw [G.equiv_rTop, htop, hσ]
    · rw [G.pres_eTop, he]
  · rintro ⟨Q'_1, htop, he⟩
    obtain ⟨σ, hσ⟩ := G.trans_fiber Q' P' hPQ.symm
    refine ⟨G.actTopUp σ Q'_1, ?_, ?_⟩
    · rw [G.equiv_rTop, htop, hσ]
    · rw [G.pres_eTop, he]

private theorem projBot_rLevel (T : ConstExtTower) :
    ∀ i (P' : T.PlaceTop i), projBot T i (T.rLevel i P') = T.rLevel 0 (projTop T i P')
  | 0, _ => rfl
  | i + 1, P' => by
    simp only [projBot, projTop]
    rw [T.commStep, projBot_rLevel T i (T.stepTop i P')]

private theorem projTop_actTop (T : ConstExtTower) (σ : T.Gamma) :
    ∀ i (P' : T.PlaceTop i), projTop T i (T.actTop i σ P') = T.actTop 0 σ (projTop T i P')
  | 0, _ => rfl
  | i + 1, P' => by
    simp only [projTop]
    rw [T.equiv_stepTop, projTop_actTop T σ i (T.stepTop i P')]

private theorem tower_eTop_eq_eBot (T : ConstExtTower) (i : Nat) (P' : T.PlaceTop (i + 1)) :
    T.eTop i P' = T.eBot i (T.rLevel (i + 1) P') := by
  simpa [T.unramLevel] using T.mult i P'

end OMA.S_mo_222221.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_222221.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro S
    exact ⟨OMA.S_mo_222221.Helpers.eTop_eq_eBot S,
      OMA.S_mo_222221.Helpers.ramifiesBot_iff_exists_ramifiesTop S⟩
  · intro S G P' Q' hPQ e
    exact OMA.S_mo_222221.Helpers.galois_spectrum_uniform S G P' Q' hPQ e
  · intro S G P
    constructor
    · constructor
      · intro hbot P' hleft
        rw [OMA.S_mo_222221.Helpers.ramifiesBot_iff_exists_ramifiesTop] at hbot
        obtain ⟨P'_0, hleft0, P'_1, htop, hlt⟩ := hbot
        have hspec := (OMA.S_mo_222221.Helpers.galois_spectrum_uniform S G P'_0 P'
          (hleft0.trans hleft.symm) (S.eTop P'_1)).mp ⟨P'_1, htop, rfl⟩
        obtain ⟨Q'_1, hqtop, hqe⟩ := hspec
        exact ⟨Q'_1, hqtop, hqe ▸ hlt⟩
      · intro hforall
        obtain ⟨P', hleft⟩ := S.surjLeft P
        exact (OMA.S_mo_222221.Helpers.ramifiesBot_iff_exists_ramifiesTop S P).mpr
          ⟨P', hleft, hforall P' hleft⟩
    · intro P_1 P_2 hbot1 hlt1 _ _ Q hQ
      obtain ⟨P'_1, hright1⟩ := S.surjRight P_1
      have hleft : S.rLeft (S.rTop P'_1) = S.rLeft Q := by
        rw [← S.comm, hright1, hbot1, hQ]
      obtain ⟨σ, hσ⟩ := G.trans_fiber (S.rTop P'_1) Q hleft
      refine ⟨G.actTopUp σ P'_1, ?_, ?_, ?_⟩
      · rw [G.equiv_rTop, hσ]
      · rw [G.equiv_rRight, hright1]
      · rw [G.pres_eTop, OMA.S_mo_222221.Helpers.eTop_eq_eBot, hright1]
        exact hlt1
  · refine ⟨⟨true, rfl, by decide⟩, ⟨true, rfl, by decide⟩, rfl, ?_⟩
    rintro ⟨b, hb, hlt⟩
    cases b <;> simp_all [OMA.S_mo_222221.nonGaloisStep]
  · intro T P
    constructor
    · rintro ⟨i, P_next, hproj, hlt⟩ P' hP'
      obtain ⟨P'_next, hlevel⟩ := T.surjLevel (i + 1) P_next
      have hbase : T.rLevel 0 (OMA.S_mo_222221.projTop T (i + 1) P'_next) = T.rLevel 0 P' := by
        rw [← OMA.S_mo_222221.Helpers.projBot_rLevel, hlevel, hproj, hP']
      obtain ⟨σ, hσ⟩ := T.trans_base (OMA.S_mo_222221.projTop T (i + 1) P'_next) P' hbase
      refine ⟨i, T.actTop (i + 1) σ P'_next, ?_, ?_⟩
      · rw [OMA.S_mo_222221.Helpers.projTop_actTop, hσ]
      · rw [T.pres_eTop, OMA.S_mo_222221.Helpers.tower_eTop_eq_eBot, hlevel]
        exact hlt
    · intro hforall
      obtain ⟨P', hP'⟩ := T.surjLevel 0 P
      obtain ⟨i, P'_next, hproj, hlt⟩ := hforall P' hP'
      refine ⟨i, T.rLevel (i + 1) P'_next, ?_, ?_⟩
      · rw [OMA.S_mo_222221.Helpers.projBot_rLevel, hproj, hP']
      · rw [← OMA.S_mo_222221.Helpers.tower_eTop_eq_eBot]
        exact hlt
