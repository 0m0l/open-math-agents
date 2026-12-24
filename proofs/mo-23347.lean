import OMAStatements.S_mo_23347

open OMA.S_mo_23347 FreeAbelianGroup

lemma W46_family_nsmul {X : Type*} {x : FreeAbelianGroup X} (hx : Family x) :
    ∀ n : ℕ, Family (n • x)
  | 0 => by simpa using Family.empty
  | n+1 => by rw [succ_nsmul]; exact Family.sum (W46_family_nsmul hx n) hx

lemma W46_step_rel {X : Type*} (T : X → X → X → Prop) {a b : FreeAbelianGroup X}
    (h : Step T a b) : a - b ∈ relations T := by
  induction h with
  | keep _ => simp
  | split hT =>
    apply AddSubgroup.subset_closure
    exact ⟨_, _, _, hT, rfl⟩
  | sum _ _ ih1 ih2 =>
    have := AddSubgroup.add_mem _ ih1 ih2
    convert this using 1
    abel

lemma W46_decomp {X : Type*} (T : X → X → X → Prop) {w : FreeAbelianGroup X}
    (hw : w ∈ relations T) :
    ∃ U ZU V ZV : FreeAbelianGroup X, Family U ∧ Family V ∧ Step T U ZU ∧ Step T V ZV ∧
      w = (U - ZU) - (V - ZV) := by
  induction hw using AddSubgroup.closure_induction with
  | mem w hw =>
    obtain ⟨a, b, c, hT, rfl⟩ := hw
    exact ⟨of b, of a + of c, 0, 0, Family.single b, Family.empty, Step.split hT,
      Step.keep Family.empty, by abel⟩
  | zero => exact ⟨0, 0, 0, 0, Family.empty, Family.empty, Step.keep Family.empty,
      Step.keep Family.empty, by abel⟩
  | add w1 w2 _ _ ih1 ih2 =>
    obtain ⟨U1, Z1, V1, W1, hU1, hV1, s1, t1, rfl⟩ := ih1
    obtain ⟨U2, Z2, V2, W2, hU2, hV2, s2, t2, rfl⟩ := ih2
    exact ⟨U1 + U2, Z1 + Z2, V1 + V2, W1 + W2, hU1.sum hU2, hV1.sum hV2, s1.sum s2,
      t1.sum t2, by abel⟩
  | neg w _ ih =>
    obtain ⟨U, Z, V, W, hU, hV, s, t, rfl⟩ := ih
    exact ⟨V, W, U, Z, hV, hU, t, s, by abel⟩

theorem OMA.solution : type_of% @OMA.S_mo_23347.main := by
  intro X T x y hx hy
  constructor
  · rintro ⟨n, hn, h⟩
    rw [← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at h
    obtain ⟨U, ZU, V, ZV, hU, hV, sU, sV, he⟩ := W46_decomp T h
    refine ⟨n, hn, U + V, n • x + ZU + V, hU.sum hV, ?_, ?_⟩
    · have := ((Step.keep (W46_family_nsmul hx n)).sum sU).sum (Step.keep hV)
      convert this using 1
      abel
    · have := ((Step.keep (W46_family_nsmul hy n)).sum (Step.keep hU)).sum sV
      convert this using 1
      · abel
      · have e : n • x + ZU + V - (n • y + U + ZV) = n • (x - y) - (U - ZU - (V - ZV)) := by
          rw [smul_sub]; abel
        rw [← sub_eq_zero, e, he, sub_self]
  · rintro ⟨n, hn, u, z, hu, h1, h2⟩
    refine ⟨n, hn, ?_⟩
    rw [← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    have r1 := W46_step_rel T h1
    have r2 := W46_step_rel T h2
    have := AddSubgroup.sub_mem _ r1 r2
    convert this using 1
    rw [smul_sub]; abel
