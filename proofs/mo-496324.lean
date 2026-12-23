import OMAStatements.S_mo_496324

open OMA.S_mo_496324

theorem OMA.solution : type_of% @OMA.S_mo_496324.main := by
  intro T A B U V Y X p q hq hzero hadd hsub hL hD hbracket hparam hsmall
  have hH (x : B) : X.H (q x) = q (Y.H x) := by
    apply X.project
    · rw [← hL, Y.harm, hzero]
    · exact ⟨q (Y.G x), by rw [← hL, Y.split, hsub]⟩
  have hG (x : B) : q (Y.G x) = X.G (q x) := by
    apply X.uniqueG
    · rw [← hL, Y.split, hsub, X.split, hH]
    · rw [hH, Y.normG, hzero]
    · exact X.normG (q x)
  have hsol (t : T) : X.sol t = p (Y.sol t) := by
    apply X.unique t _ (hsmall _ (Y.inBall t))
    calc
      p (Y.sol t) = p (Y.add (Y.param t) (Y.D (Y.G (Y.bracket (Y.sol t) (Y.sol t))))) :=
        congrArg p (Y.fix t)
      _ = _ := by rw [hadd, hparam, hD, hG, hbracket]
  have hquad (s t : T) : quad X s t = q (quad Y s t) := by
    unfold quad
    rw [← hparam s, ← hparam t, ← hbracket, hH]
  have hkur (t : T) : kur X t = q (kur Y t) := by
    unfold kur
    rw [hsol, ← hbracket, hH]
  refine ⟨hquad, hkur, ?_, ?_⟩
  · intro t
    rw [hkur, ← hzero]
    exact ⟨hq _ _, congrArg q⟩
  · intro t
    rw [hquad, ← hzero]
    exact ⟨hq _ _, congrArg q⟩
