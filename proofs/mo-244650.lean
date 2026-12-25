import OMAStatements.S_mo_244650

open OMA.S_mo_244650

private def decomposition {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (K : B) : A × ℤ →+ B where
  toFun p := f p.1 + p.2 • K
  map_zero' := by simp
  map_add' p q := by
    change f (p.1 + q.1) + (p.2 + q.2) • K =
      (f p.1 + p.2 • K) + (f q.1 + q.2 • K)
    rw [map_add, add_zsmul]
    abel

private theorem decomposition_bijective {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (K : B) (h : isStandard f K) :
    Function.Bijective (decomposition f K) := by
  constructor
  · intro p q hpq
    obtain ⟨w, _, hw⟩ := h (decomposition f K q)
    exact (hw p hpq).trans (hw q rfl).symm
  · intro b
    obtain ⟨p, hp, _⟩ := h b
    exact ⟨p, hp⟩

theorem OMA.solution : type_of% @OMA.S_mo_244650.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A B _ _ f K h
    have hb := decomposition_bijective f K h
    refine ⟨?_, ⟨(AddEquiv.ofBijective (decomposition f K) hb).symm⟩⟩
    intro a b hab
    have he : (a, (0 : ℤ)) = (b, (0 : ℤ)) := hb.injective (by
      change f a + (0 : ℤ) • K = f b + (0 : ℤ) • K
      simpa using hab)
    exact congrArg Prod.fst he
  · intro A B _ _ f K c h _
    let d : ℤ := ((c - 1 : ℕ) : ℤ)
    change isStandard (liftMap f) (K, d) ∧ _
    have hs : isStandard (liftMap f) (K, d) := by
      rintro ⟨b, j⟩
      obtain ⟨⟨a, k⟩, he, hu⟩ := h b
      refine ⟨((a, j - k * d), k), ?_, ?_⟩
      · apply Prod.ext
        · exact he
        · change j - k * d + k • d = j
          rw [zsmul_eq_mul]
          exact sub_add_cancel j (k * d)
      · rintro ⟨⟨a', j'⟩, k'⟩ hp
        have hpair : (a', k') = (a, k) := hu (a', k') (congrArg Prod.fst hp)
        have ha := congrArg Prod.fst hpair
        have hk : k' = k := congrArg Prod.snd hpair
        have hj : j' + k' • d = j := congrArg Prod.snd hp
        rw [zsmul_eq_mul, hk] at hj
        exact Prod.ext (Prod.ext ha (eq_sub_of_add_eq hj)) hk
    exact ⟨hs, ⟨(AddEquiv.ofBijective _ (decomposition_bijective _ _ hs)).symm⟩⟩
  · intro r f K h
    let e := AddEquiv.ofBijective _ (decomposition_bijective f K h)
    have hr := (e.toIntLinearEquiv).finrank_eq
    simp at hr
  · intro A _ D m
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · simp [strictDisc]
    · change ((m % 2 : ℕ) : ℤ) = (m : ℤ) - 2 * ((m / 2 : ℕ) : ℤ)
      omega
    · change ((m % 2 : ℕ) : ℤ) = 0 ∨ ((m % 2 : ℕ) : ℤ) = 1
      omega
  · intro s m hs
    simp [hs]
