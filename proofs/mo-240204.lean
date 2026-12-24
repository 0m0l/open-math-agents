import OMAStatements.S_mo_240204

open OMA.S_mo_240204

theorem OMA.solution : type_of% @OMA.S_mo_240204.main := by
  intro I K V _ _ _ _ q k X P M hq
  have kill {a : K} {v : V} (h : a • v = 0) (ha : a ≠ 0) : v = 0 := by
    simpa [inv_smul_smul₀ ha] using congrArg (fun w : V => a⁻¹ • w) h
  have classify : Relations q k X P M ↔
      (∀ i, k i = 1 ∨ k i = -1) ∧ (∀ b i n v, X b i n v = 0) ∧
      ∀ i n v, P i n v = (if n = 0 then k i • v else 0) ∧
        M i n v = (if n = 0 then k i • v else 0) := by
    constructor
    · rintro ⟨hk,h0,hs,hw,hm⟩
      have hx (b : Bool) (i n v) : X b i n v = 0 := by
        have h : (q i ^ 2 - 1) • (k i • X b i n v) = 0 := by
          rw [sub_smul, one_smul, sub_eq_zero]
          cases b
          · exact (hw i n v).2
          · exact (hw i n v).1.symm
        exact kill (kill h (sub_ne_zero.mpr (hq i))) (hk i)
      have eq (i n v) : P i n v = M i n v := by
        apply sub_eq_zero.mp
        rw [← add_zero n, ← hm, hx, hx false i 0 (X true i n v), sub_self, smul_zero]
      refine ⟨?_, hx, ?_⟩
      · intro i
        obtain ⟨v,hv⟩ := exists_ne (0 : V)
        have h : (k i - (k i)⁻¹) • v = 0 := by
          rw [sub_smul, ← (h0 i v).1, ← (h0 i v).2, eq, sub_self]
        have he : k i = (k i)⁻¹ := sub_eq_zero.mp (by
          by_contra hn
          exact hv (kill h hn))
        apply sq_eq_one_iff.mp
        rw [sq]
        exact (congrArg (fun a => a * k i) he).trans (inv_mul_cancel₀ (hk i))
      · intro i n v
        rw [← eq]
        rcases lt_trichotomy n 0 with h|h|h
        · simp [h.ne, (hs i n v).1 h]
        · subst n; simp [(h0 i v).1]
        · simp [h.ne', eq i n v, (hs i n v).2 h]
    · rintro ⟨hk,hx,ht⟩
      refine ⟨fun i => ?_, fun i v => ?_, fun i n v => ?_, ?_, ?_⟩
      · rcases hk i with h|h <;> simp [h]
      · rcases hk i with h|h <;> simp [(ht i 0 v).1, (ht i 0 v).2, h]
      · exact ⟨fun h => by simp [(ht i n v).1,h.ne], fun h => by simp [(ht i n v).2,h.ne']⟩
      · simp [hx]
      · intro i r s v
        simp [hx,(ht i (r+s) v).1,(ht i (r+s) v).2]
  refine ⟨classify, fun hr => ?_⟩
  obtain ⟨_,hx,ht⟩ := classify.mp hr
  constructor
  · intro h
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    let W : Submodule K V :=
      { carrier := {w | ∃ a : K, a • v = w}
        zero_mem' := ⟨0, zero_smul _ _⟩
        add_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨a+b, add_smul _ _ _⟩
        smul_mem' := by rintro a _ ⟨b,rfl⟩; exact ⟨a*b,mul_smul _ _ _⟩ }
    refine ⟨v, h W ?_ ⟨v,⟨1,one_smul _ _⟩,hv⟩⟩
    intro w hw i n
    rw [(ht i n w).1, (ht i n w).2]
    split
    · exact ⟨W.smul_mem _ hw,W.smul_mem _ hw,fun b => by rw [hx]; exact W.zero_mem⟩
    · exact ⟨W.zero_mem,W.zero_mem,fun b => by rw [hx]; exact W.zero_mem⟩
  · rintro ⟨v,hv⟩ W _ ⟨w,hw,hn⟩ u
    obtain ⟨a,rfl⟩ := hv w
    have ha : a ≠ 0 := by intro h; simp [h] at hn
    obtain ⟨b,rfl⟩ := hv u
    exact W.smul_mem b (by simpa [inv_smul_smul₀ ha] using W.smul_mem a⁻¹ hw)
