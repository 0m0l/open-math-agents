import OMAStatements.S_mo_407900

open Set OMA.S_mo_407900

private lemma E {P a b : ℝ} : ((a : AddCircle P) = b) ↔ ∃ k : ℤ, k * P = b - a := by
  change (QuotientAddGroup.mk a : AddCircle P) = QuotientAddGroup.mk b ↔ _
  simp [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff, sub_eq_neg_add]

private lemma D {P a : ℝ} (ha : a < 0) (hP : -P < a) : CircleDomain P (Ioo a (a + P)) := by
  refine ⟨isOpen_Ioo, ⟨ha, by linarith⟩, _, isOpen_Ioo, ⟨ha, by linarith⟩, fun x hx y hy h => ?_, id, fun _ => rfl⟩
  obtain ⟨k, hk⟩ := E.1 h
  have : 0 < P := by linarith
  have : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith [hx.1, hy.2])
  have : -1 < k := by exact_mod_cast (show (-1 : ℝ) < k by nlinarith [hx.2, hy.1])
  obtain rfl : k = 0 := by omega
  simp at hk
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_407900.main := by
  refine ⟨fun e e' f V _ => ⟨⟨fun u => ⟨_, u.2.choose_spec.1⟩, fun u => u.2.choose_spec.2⟩,
    fun U ⟨L, hL⟩ u hu => ⟨_, (L ⟨u, hu⟩).2, hL ⟨u, hu⟩⟩⟩, ?_⟩
  intro P hP ⟨U, ⟨_, _, V, hV, h0, hI, L, hL⟩, hU⟩
  have hs (x : ℝ) : ∃ v ∈ V, (v : AddCircle P) = x := by
    have h := toIcoMod_mem_Ico hP 0 x
    have hy : toIcoMod hP 0 x ∈ U := hU (D (a := toIcoMod hP 0 x / 2 - P / 2) (by linarith [h.2])
      (by linarith [h.1])) ⟨by linarith [h.1], by linarith [h.2]⟩
    exact ⟨_, (L ⟨_, hy⟩).2, (hL ⟨_, hy⟩).trans
      (E.2 ⟨toIcoDiv hP 0 x, by have := self_sub_toIcoDiv_zsmul hP 0 x; rw [zsmul_eq_mul] at this; dsimp only; linarith⟩)⟩
  obtain ⟨x, -, hx, hxB⟩ := isPreconnected_univ V (⋃ (k : ℤ) (_ : k ≠ 0), (· + k * P) ⁻¹' V) hV
    (isOpen_biUnion fun k _ => hV.preimage (by fun_prop)) (fun x _ => by
      obtain ⟨v, hv, hvx⟩ := hs x
      obtain ⟨k, hk⟩ := E.1 hvx.symm
      rcases eq_or_ne k 0 with rfl | k0
      · exact .inl (by rwa [show x = v by simp at hk; linarith])
      · exact .inr (mem_iUnion₂.2 ⟨k, k0, show x + k * P ∈ V by rwa [show x + k * P = v by linarith]⟩))
    ⟨0, trivial, h0⟩ ⟨P, trivial, mem_iUnion₂.2 ⟨-1, by norm_num, by simpa using h0⟩⟩
  obtain ⟨k, k0, hk⟩ := mem_iUnion₂.1 hxB
  exact k0 (by simpa [hP.ne'] using hI hk hx (E.2 ⟨-k, by push_cast; ring⟩))
