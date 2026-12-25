import OMAStatements.S_mo_228310
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_228310.main := by
  intro F V I _ _ _ _ _ P hcard hne hid horth
  classical
  have hex : ∀ i, ∃ v, P i v ≠ 0 := by
    intro i
    by_contra h
    push_neg at h
    exact hne i (LinearMap.ext h)
  choose v hv using hex
  set w : I → V := fun i => P i (v i) with hw
  have hPw : ∀ i j, P j (w i) = if i = j then w i else 0 := by
    intro i j
    by_cases h : i = j
    · subst h; simp [hw, hid]
    · simp [hw, h, horth j i (Ne.symm h)]
  have hsum : ∀ (c : I → F) j, P j (∑ i, c i • w i) = c j • w j := by
    intro c j
    simp [map_sum, map_smul, hPw]
  have hli : LinearIndependent F w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have := hsum c i
    rw [hc, map_zero] at this
    exact (smul_eq_zero.mp this.symm).resolve_right (hv i)
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' w hli hcard, ?_⟩
  intro T hT i
  set b := basisOfLinearIndependentOfCardEqFinrank' w hli hcard
  have hb : ∀ j, b j = w j := by simp [b]
  refine ⟨b.repr (T (b i)) i, ?_⟩
  have hexp := b.sum_repr (T (b i))
  simp only [hb] at hexp ⊢
  have key : ∀ k, k ≠ i → b.repr (T (w i)) k = 0 := by
    intro k hk
    have h1 := hsum (fun j => b.repr (T (w i)) j) k
    rw [hexp, hT, hPw, if_neg (Ne.symm hk), map_zero] at h1
    exact (smul_eq_zero.mp h1.symm).resolve_right (hv k)
  conv_lhs => rw [← hexp]
  rw [Finset.sum_eq_single i (fun k _ hk => by rw [key k hk, zero_smul]) (by simp)]
