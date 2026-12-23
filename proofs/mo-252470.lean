import OMAStatements.S_mo_252470

open OMA.S_mo_252470

theorem OMA.solution : type_of% @OMA.S_mo_252470.main := by
  intro X T _ _ J g F hJ hg hiso pos halt htype a
  constructor
  · intro h x u hu
    have hp := pos x u hu
    rw [h x u (J x u), hiso]
    field_simp
  · intro h x u v
    have P : ∀ w, F x w (J x w) = a * g x w w := by
      intro w
      by_cases hw : w = 0
      · subst hw
        simp
      · have h1 := h x w hw
        have hp := pos x w hw
        rw [div_eq_iff hp.ne'] at h1
        exact h1
    have key : ∀ w, F x u (J x w) = a * g x u w := by
      intro w
      have e1 := P (u + w)
      have e2 := P u
      have e3 := P w
      simp only [map_add, LinearMap.add_apply] at e1
      have a1 : F x w (J x u) = - F x (J x u) w := halt x w (J x u)
      have t1 : F x (J x (J x u)) (J x w) = F x (J x u) w := htype x (J x u) w
      rw [hJ] at t1
      simp only [map_neg, LinearMap.neg_apply] at t1
      have s1 : a * g x w u = a * g x u w := by rw [hg x w u]
      linarith
    have k := key (-(J x v))
    simp only [map_neg, hJ, neg_neg] at k
    have g1 : g x (J x (J x u)) (J x v) = g x (J x u) v := hiso x (J x u) v
    rw [hJ] at g1
    simp only [map_neg, LinearMap.neg_apply] at g1
    rw [k, ← g1]
