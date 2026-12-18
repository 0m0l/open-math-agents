import OMAReductions.R_mo_446398_R1

-- Credit: @vavo

open OMA.S_mo_446398 Filter Topology

private theorem spanChange (p q : V) (r s : ℂ) (hr : r ≠ 0) :
    plane (lin r s p q) q = plane p q := by
  ext z
  constructor
  · rintro ⟨u,v,rfl⟩
    refine ⟨u*r,u*s+v,?_⟩
    simp only [lin, V.mk.injEq]
    repeat' apply And.intro
    all_goals ring
  · rintro ⟨u,v,rfl⟩
    refine ⟨u/r,v-u/r*s,?_⟩
    simp only [lin, V.mk.injEq]
    repeat' apply And.intro
    all_goals field_simp; ring

private theorem spanSwap (p q : V) : plane p q = plane q p := by
  ext z
  constructor <;> rintro ⟨u,v,rfl⟩ <;> exact ⟨v,u,by simp [lin,add_comm]⟩

private theorem transverse {m n s : ℂ} (h : nz m n) (hm : s*m = 0) (hn : s*n = 0) :
    s = 0 := by
  rcases h with h|h
  · exact (mul_eq_zero.mp hm).resolve_right h
  · exact (mul_eq_zero.mp hn).resolve_right h

private theorem lowerChart {m n a r b l : ℂ} (h : atlas m n a r b l) (ha : a ≠ 0) :
    springer (vec m n a r 0) (vec m n 0 1 0) ∧
    (line (vec m n a r 0), plane (vec m n a r 0) (vec m n 0 1 0)) = flag m n a r b l := by
  obtain ⟨hn,-,hb,hla⟩ := h
  obtain rfl := hla.resolve_right ha
  have hb' := hb.resolve_right (not_not.mpr rfl)
  constructor
  · refine ⟨⟨?_,?_⟩,?_,?_,?_,?_,0,?_⟩
    · intro e
      exact ha (congrArg V.a e)
    · intro k e
      have hk : 0 = k*a := congrArg V.a e
      obtain rfl := (mul_eq_zero.mp hk.symm).resolve_right ha
      simp [vec, sm] at e
      exact hn.elim (fun hm => hm e.1) (fun hn' => hn' e.2)
    all_goals simp [vec, sqZero, annihilate, D, sm, zeroV] <;> ring
  · unfold flag
    refine Prod.ext rfl ?_
    change plane _ _ = plane _ _
    have eq : vec m n a r 0 = lin (a/b) r (vec m n b 0 0) (vec m n 0 1 0) := by
      simp [vec,lin,hb']
    rw [eq, spanChange _ _ _ _ (div_ne_zero ha hb'), spanSwap]

private theorem upperChart {m n a r b l : ℂ} (h : atlas m n a r b l) (hr : r ≠ 0) :
    springer (vec m n a r 0) (vec m n b 0 l) ∧
    (line (vec m n a r 0), plane (vec m n a r 0) (vec m n b 0 l)) = flag m n a r b l := by
  obtain ⟨hn,-,hb,hla⟩ := h
  constructor
  · refine ⟨⟨?_,?_⟩,?_,?_,?_,?_,l/r,?_⟩
    · intro e
      exact hr (transverse hn (congrArg V.e e) (congrArg V.f e))
    · intro k e
      have em : 0*m = k*(r*m) := congrArg V.e e
      have en : 0*n = k*(r*n) := congrArg V.f e
      have hk : k*r = 0 := transverse hn (by rw [mul_assoc, ← em, zero_mul])
        (by rw [mul_assoc, ← en, zero_mul])
      obtain rfl := (mul_eq_zero.mp hk).resolve_right hr
      have eb : b = 0*a := congrArg V.a e
      have ec : l*m = 0*(0*m) := congrArg V.c e
      have ed : -l*n = 0*(-0*n) := congrArg V.b e
      apply hb.resolve_left (not_not.mpr (by simpa using eb))
      exact transverse hn (by simpa using ec) (by simpa using ed)
    · simp [sqZero,vec]
    · simp [sqZero,vec]
    · simp only [annihilate,vec]
      repeat' apply And.intro
      all_goals rcases hla with rfl|rfl <;> ring
    · simp [D,vec,zeroV]
    · simp only [D,vec,sm,V.mk.injEq]
      repeat' apply And.intro
      all_goals rcases hla with rfl|rfl <;> field_simp <;> ring
  · unfold flag
    refine Prod.ext rfl ?_
    change plane _ _ = plane _ _
    obtain ⟨s,eq⟩ : ∃ s, vec m n a r 0 = lin r s (vec m n 0 1 0) (vec m n b 0 l) := by
      rcases hla with rfl|rfl
      · have hb' := hb.resolve_right (not_not.mpr rfl)
        exact ⟨a/b,by simp [vec,lin,hb']⟩
      · exact ⟨0,by simp [vec,lin]⟩
    rw [eq, spanChange _ _ _ _ hr]

private theorem vecLimit {m n a r l : ℂ} {M N A R K : ℕ → ℂ}
    (hm : Tendsto M atTop (𝓝 m)) (hn : Tendsto N atTop (𝓝 n))
    (ha : Tendsto A atTop (𝓝 a)) (hr : Tendsto R atTop (𝓝 r))
    (hl : Tendsto K atTop (𝓝 l)) :
    tends (fun i => vec (M i) (N i) (A i) (R i) (K i)) (vec m n a r l) :=
  ⟨tendsto_const_nhds,ha,hl.neg.mul hn,hl.mul hm,tendsto_const_nhds,hr.mul hm,hr.mul hn⟩

theorem OMA.solution : OMA.R_mo_446398_R1.H3 := by
  intro m n a r b l h M N A R B K hm hn ha hr hb hl he
  have h0 : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0) := tendsto_const_nhds
  have hx := vecLimit hm hn ha hr h0
  rcases h.2.1 with hA|hR
  · obtain ⟨hs,hf⟩ := lowerChart h hA
    refine ⟨_,_,hs,hf,_,_,hx,vecLimit hm hn h0 (tendsto_const_nhds (x := 1)) h0,?_⟩
    filter_upwards [he,ha.eventually_ne hA] with i hi hai using lowerChart hi hai
  · obtain ⟨hs,hf⟩ := upperChart h hR
    refine ⟨_,_,hs,hf,_,_,hx,vecLimit hm hn hb h0 hl,?_⟩
    filter_upwards [he,hr.eventually_ne hR] with i hi hri using upperChart hi hri
