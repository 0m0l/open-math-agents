import OMAStatements.S_mo_233870
/-- First P_t B_t P_{-t} is constant (=Y) by flatness; then Q_s P_t R_{-s} f is constant (=P_t f). -/
theorem OMA.solution : type_of% @OMA.S_mo_233870.main := by
  intro T F C X Y P Q B hB0 hBjet hBminus hPminus hPfix t R s f
  have hnegP : ∀ g, P.atT (C.neg C.o) g = g := by
    intro g; have := P.inv C.o g; rwa [P.start] at this
  have hnegR : ∀ g, R.atT (C.neg C.o) g = g := by
    intro g; have := R.inv C.o g; rwa [R.start] at this
  have hconj : ∀ g, P.atT t (B t (P.atT (C.neg t) g)) = Y g := by
    intro g
    have j1 := hBjet _ _ (P.backward g)
    have j2 := P.forward _ _ j1
    have hc := C.flat _ _ j2 (by
      intro τ
      simp only [hBminus, C.assoc, C.cancel, C.right, P.zero]) t
    rw [hc, P.start, hB0, hnegP]
  have hAd : ∀ h, P.atT t (B t h) = Y (P.atT t h) := by
    intro h
    have := hconj (P.atT t h)
    rwa [P.inv] at this
  have hflow : ∀ g, Q.atT s (P.atT t (R.atT (C.neg s) g)) = P.atT t g := by
    intro g
    have j3 := hPfix t _ _ (R.backward g)
    have j4 := Q.forward _ _ j3
    have hc := C.flat _ _ j4 (by
      intro σ
      simp only [hPminus, hAd, C.cancel, Q.zero]) s
    rw [hc, Q.start, hnegR]
  have := hflow (R.atT s f)
  rw [R.inv] at this
  rw [this, P.inv]
