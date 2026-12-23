import OMAStatements.S_mo_278816
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

theorem OMA.solution : type_of% @OMA.S_mo_278816.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ hdom
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      constructor
      · intro h; rcases hdom x y h with h | h <;> simp [h]
      · rintro (h | h) <;> simp [h]
    · intro x y; simp [Prod.ext_iff, and_comm]
    · intro t ti ht
      refine ⟨fun p => (p.1, p.2 * ti), fun q => (q.1, q.2 * t), ?_, ?_, ?_, ?_⟩
      · rintro ⟨a, b⟩ h; simp only at h ⊢; rw [← mul_assoc, h, ht]
      · rintro ⟨a, b⟩ h; simp only at h ⊢; rw [← mul_assoc, h, one_mul]
      · rintro ⟨a, b⟩ h; simp only; rw [mul_assoc, mul_comm ti, ht, mul_one]
      · rintro ⟨a, b⟩ h; simp only; rw [mul_assoc, ht, mul_one]
  · intro K _
    simp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp
    all_goals exact fun a => eq_comm
  · intro R V _ _ _ N Wm1 W0 hNN hW hW0 hinj hsurj
    refine ⟨fun w => ⟨hsurj w, fun ⟨v, hv⟩ => hv ▸ hW v⟩, fun v => ⟨hW0 v, fun h => ?_⟩⟩
    have := hinj v 0 (by rw [h, map_zero]); simpa using this
  · intro K _ h2 h3 Gr H F E addGr subGr smulGr
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro v; simp only [H, E, subGr, smulGr]
      refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> simp <;> ring
    · intro v; simp only [H, F, subGr, smulGr]
      refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> simp <;> ring
    · intro v; simp only [H, F, E, subGr]
      refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> simp
    · intro v; simp [addGr, H, F, E]
    · intro E' hadd hsmul hHE hEF v
      have h0 : E' (0, (0,0), 0) = (0, (0,0), 0) := by
        have := hsmul 0 (0,(0,0),0)
        simp only [smulGr, zero_mul] at this
        exact this
      have h4 : ∀ x : K, 4 * x = 0 → x = 0 := fun x hx => h2 x (h2 (2*x) (by rw [← hx]; ring))
      have e1 : E' (1, (0,0), 0) = (0,(0,0),0) := by
        have := hHE (1, (0,0), 0)
        simp only [H, subGr, smulGr, neg_zero] at this
        generalize E' (1, (0,0), 0) = w at this ⊢
        obtain ⟨w1, ⟨w2, w3⟩, w4⟩ := w
        have a1 := congrArg (fun z : Gr => z.1) this
        have a2 := congrArg (fun z : Gr => z.2.1.1) this
        have a3 := congrArg (fun z : Gr => z.2.1.2) this
        have a4 := congrArg (fun z : Gr => z.2.2) this
        simp only at a1 a2 a3 a4
        show ((w1, (w2, w3), w4) : K × (K × K) × K) = (0, (0, 0), 0)
        simp only [Prod.mk.injEq]
        refine ⟨h2 _ ?_, ⟨h3 _ ?_, h3 _ ?_⟩, h4 _ ?_⟩
        · linear_combination -a1
        · linear_combination -a2
        · linear_combination -a3
        · linear_combination -a4
      have e2 : E' (0, (1,0), 0) = (0,(0,0),0) := by
        have := hHE (0, (1,0), 0)
        simp only [H, subGr, smulGr, neg_zero, h0] at this
        generalize E' (0, (1,0), 0) = w at this ⊢
        obtain ⟨w1, ⟨w2, w3⟩, w4⟩ := w
        have a1 := congrArg (fun z : Gr => z.1) this
        have a2 := congrArg (fun z : Gr => z.2.1.1) this
        have a3 := congrArg (fun z : Gr => z.2.1.2) this
        have a4 := congrArg (fun z : Gr => z.2.2) this
        simp only at a1 a2 a3 a4
        show ((w1, (w2, w3), w4) : K × (K × K) × K) = (0, (0, 0), 0)
        simp only [Prod.mk.injEq]
        refine ⟨?_, ⟨h2 _ ?_, h2 _ ?_⟩, h3 _ ?_⟩
        · linear_combination -a1
        · linear_combination -a2
        · linear_combination -a3
        · linear_combination -a4
      have e3 : E' (0, (0,1), 0) = (0,(0,0),0) := by
        have := hHE (0, (0,1), 0)
        simp only [H, subGr, smulGr, neg_zero, h0] at this
        generalize E' (0, (0,1), 0) = w at this ⊢
        obtain ⟨w1, ⟨w2, w3⟩, w4⟩ := w
        have a1 := congrArg (fun z : Gr => z.1) this
        have a2 := congrArg (fun z : Gr => z.2.1.1) this
        have a3 := congrArg (fun z : Gr => z.2.1.2) this
        have a4 := congrArg (fun z : Gr => z.2.2) this
        simp only at a1 a2 a3 a4
        show ((w1, (w2, w3), w4) : K × (K × K) × K) = (0, (0, 0), 0)
        simp only [Prod.mk.injEq]
        refine ⟨?_, ⟨h2 _ ?_, h2 _ ?_⟩, h3 _ ?_⟩
        · linear_combination -a1
        · linear_combination -a2
        · linear_combination -a3
        · linear_combination -a4
      have e4 : E' (0, (0,0), 1) = (1,(0,0),0) := by
        have := hEF (1, (0,0), 0)
        simp only [H, F, subGr, neg_zero, e1] at this
        generalize E' (0, (0,0), 1) = w at this ⊢
        obtain ⟨w1, ⟨w2, w3⟩, w4⟩ := w
        have a1 := congrArg (fun z : Gr => z.1) this
        have a2 := congrArg (fun z : Gr => z.2.1.1) this
        have a3 := congrArg (fun z : Gr => z.2.1.2) this
        have a4 := congrArg (fun z : Gr => z.2.2) this
        simp only [sub_zero] at a1 a2 a3 a4
        show ((w1, (w2, w3), w4) : K × (K × K) × K) = (1, (0, 0), 0)
        simp only [Prod.mk.injEq]
        exact ⟨a1, ⟨a2, a3⟩, a4⟩
      obtain ⟨a, ⟨b, c⟩, d⟩ := v
      have hv : ((a, (b, c), d) : Gr) = addGr (smulGr a (1,(0,0),0)) (addGr (smulGr b (0,(1,0),0))
          (addGr (smulGr c (0,(0,1),0)) (smulGr d (0,(0,0),1)))) := by
        simp [addGr, smulGr]
      rw [hv, hadd, hadd, hadd, hsmul, hsmul, hsmul, hsmul, e1, e2, e3, e4]
      simp [addGr, smulGr, E]
