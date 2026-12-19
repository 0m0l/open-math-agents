import OMAStatements.S_mo_512936

/-!
Jason Starr proposed a coordinate-ring construction for the source question:
https://mathoverflow.net/questions/512936#comment1338723_512936.
Here the witness is the binary quadratic X² + XY + Y² in the explicit
three-dimensional determinant-twisted representation.
-/

open OMA.S_mo_512936

theorem OMA.solution : type_of% @OMA.S_mo_512936.main := by
  intro K _ _ _
  have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hone : (1 : K) + 1 = 0 := by rw [one_add_one_eq_two, htwo]
  have hneg : -(1 : K) = 1 := by linear_combination -hone
  have hscale (s a b c d : K) (v : V K) (hs : s ≠ 0) :
      act (s*a) (s*b) (s*c) (s*d) v = act a b c d v := by
    have hdet : (s*a)*(s*d) - (s*b)*(s*c) = s^2 * (a*d-b*c) := by ring
    rcases v with ⟨x, y, z⟩
    by_cases h : a*d-b*c = 0
    · simp [act, hdet, h]
    · apply Prod.ext
      all_goals try apply Prod.ext
      all_goals
        simp only [act, hdet]
        field_simp [hs, h]
  refine ⟨?_, hscale, ?_, ?_⟩
  · intro a b c d e f g h v h₁ h₂
    have hdet : (a*e+b*g)*(c*f+d*h) - (a*f+b*h)*(c*e+d*g) =
        (a*d-b*c)*(e*h-f*g) := by ring
    rcases v with ⟨x, y, z⟩
    apply Prod.ext
    all_goals try apply Prod.ext
    all_goals
      simp only [act, hdet]
      field_simp [h₁, h₂]
      ring
  · refine ⟨(1, 1, 1), by simp, ?_⟩
    intro a b c d hdet
    rintro ⟨s, hs, ha, hb, hc, hd⟩
    have entry (x : K) (hx : x^2 = s*x) :
        ∃ u : K, (u = 0 ∨ u = 1) ∧ x = s*u := by
      have h : x * (x - s) = 0 := by linear_combination hx
      rcases mul_eq_zero.mp h with h | h
      · exact ⟨0, Or.inl rfl, by simp [h]⟩
      · exact ⟨1, Or.inr rfl, by simpa using sub_eq_zero.mp h⟩
    obtain ⟨a', ha', rfl⟩ := entry a ha
    obtain ⟨b', hb', rfl⟩ := entry b hb
    obtain ⟨c', hc', rfl⟩ := entry c hc
    obtain ⟨d', hd', rfl⟩ := entry d hd
    have hdet' : a'*d'-b'*c' ≠ 0 := by
      intro h
      apply hdet
      calc
        (s*a')*(s*d')-(s*b')*(s*c') = s^2*(a'*d'-b'*c') := by ring
        _ = 0 := by simp [h]
    rw [hscale s a' b' c' d' (1, 1, 1) hs]
    have hthree : (3 : K) = 1 := by linear_combination htwo
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
      rcases hc' with rfl | rfl <;> rcases hd' with rfl | rfl <;> norm_num at hdet'
    all_goals norm_num [act, htwo, hone] <;> simp [hneg, hthree]
  · rintro ⟨⟨x, y, z⟩, hv, heig⟩
    have cancel {s v : K} (hn : v ≠ 0) (h : v = s*v) : s = 1 :=
      mul_right_cancel₀ hn (by simpa only [one_mul] using h.symm)
    have hu : y + z = 0 := by
      by_cases h : y = 0 ∧ z = 0
      · simp [h.1, h.2]
      obtain ⟨s, hs⟩ := heig 1 1 0 1 (by simp)
      have hs1 : s = 1 := by
        obtain hy | hz : y ≠ 0 ∨ z ≠ 0 := by tauto
        · exact cancel hy (by simpa [act, scale, htwo] using congrArg (fun v => v.2.1) hs)
        · exact cancel hz (by simpa [act, scale] using congrArg (fun v => v.2.2) hs)
      have hx := congrArg Prod.fst hs
      simp [act, scale, hs1] at hx
      linear_combination hx
    have hl : x + y = 0 := by
      by_cases h : x = 0 ∧ y = 0
      · simp [h.1, h.2]
      obtain ⟨s, hs⟩ := heig 1 0 1 1 (by simp)
      have hs1 : s = 1 := by
        obtain hx | hy : x ≠ 0 ∨ y ≠ 0 := by tauto
        · exact cancel hx (by simpa [act, scale] using congrArg Prod.fst hs)
        · exact cancel hy (by simpa [act, scale, htwo] using congrArg (fun v => v.2.1) hs)
      have hz := congrArg (fun v => v.2.2) hs
      simp [act, scale, hs1] at hz
      linear_combination hz
    have hyy : y+y = 0 := by rw [← two_mul, htwo, zero_mul]
    have hxy : x = y := by linear_combination hl - hyy
    have hzy : z = y := by linear_combination hu - hyy
    subst x z
    have hy : y ≠ 0 := fun h => hv (by simp [h])
    classical
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    obtain ⟨s, hs⟩ := heig t 0 0 1 (by simpa using ht.1)
    have hs1 : s = 1 := cancel hy (by
      simpa [act, scale, ht.1] using congrArg (fun v => v.2.1) hs)
    have hfirst : y * t^2 / t = y := by
      simpa [act, scale, hs1] using congrArg Prod.fst hs
    have ht' : t*y = y := by
      calc
        t*y = y*t^2/t := by field_simp
        _ = y := hfirst
    exact ht.2 (cancel hy ht'.symm)
