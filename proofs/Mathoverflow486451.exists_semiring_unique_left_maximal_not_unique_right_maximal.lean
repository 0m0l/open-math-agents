import FormalConjectures.Mathoverflow.«486451»

/-! Simplified construction of a semiring with a unique maximal left ideal and two maximal right ideals. -/

namespace OMA.MO486451

private abbrev MR := Option (ℕ × ℕ × ℕ)

private def mrAdd : MR → MR → MR
  | none, x => x
  | x, none => x
  | some (j, k, n), some (j', k', n') =>
      some (max j j', min (max j j' - j + k) (max j j' - j' + k'), n + n')

private def mrMul : MR → MR → MR
  | none, _ => none
  | _, none => none
  | some (j, k, n), some (j', k', n') => some (j' + (j - k'), k + (k' - j), n * n')

private instance : Zero MR := ⟨none⟩
private instance : One MR := ⟨some (0, 0, 1)⟩
private instance : Add MR := ⟨mrAdd⟩
private instance : Mul MR := ⟨mrMul⟩

set_option maxHeartbeats 1200000 in
private instance : Semiring MR where
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  add_assoc a b c := by
    show mrAdd (mrAdd a b) c = mrAdd a (mrAdd b c)
    rcases a with _ | ⟨a1, a2, a3⟩ <;> rcases b with _ | ⟨b1, b2, b3⟩ <;>
      rcases c with _ | ⟨c1, c2, c3⟩ <;> simp [mrAdd] <;> omega
  zero_add a := by rcases a with _ | ⟨a1, a2, a3⟩ <;> rfl
  add_zero a := by rcases a with _ | ⟨a1, a2, a3⟩ <;> rfl
  add_comm a b := by
    show mrAdd a b = mrAdd b a
    rcases a with _ | ⟨a1, a2, a3⟩ <;> rcases b with _ | ⟨b1, b2, b3⟩ <;>
      simp [mrAdd] <;> omega
  zero_mul a := by rcases a with _ | ⟨a1, a2, a3⟩ <;> rfl
  mul_zero a := by rcases a with _ | ⟨a1, a2, a3⟩ <;> rfl
  one_mul a := by
    show mrMul (some (0, 0, 1)) a = a
    rcases a with _ | ⟨a1, a2, a3⟩ <;> simp [mrMul] <;> omega
  mul_one a := by
    show mrMul a (some (0, 0, 1)) = a
    rcases a with _ | ⟨a1, a2, a3⟩ <;> simp [mrMul] <;> omega
  mul_assoc a b c := by
    show mrMul (mrMul a b) c = mrMul a (mrMul b c)
    rcases a with _ | ⟨a1, a2, a3⟩ <;> rcases b with _ | ⟨b1, b2, b3⟩ <;>
      rcases c with _ | ⟨c1, c2, c3⟩ <;> simp [mrMul, mul_assoc] <;> omega
  left_distrib a b c := by
    show mrMul a (mrAdd b c) = mrAdd (mrMul a b) (mrMul a c)
    rcases a with _ | ⟨a1, a2, a3⟩ <;> rcases b with _ | ⟨b1, b2, b3⟩ <;>
      rcases c with _ | ⟨c1, c2, c3⟩ <;> simp [mrMul, mrAdd, mul_add] <;> omega
  right_distrib a b c := by
    show mrMul (mrAdd a b) c = mrAdd (mrMul a c) (mrMul b c)
    rcases a with _ | ⟨a1, a2, a3⟩ <;> rcases b with _ | ⟨b1, b2, b3⟩ <;>
      rcases c with _ | ⟨c1, c2, c3⟩ <;> simp [mrMul, mrAdd, add_mul] <;> omega

private lemma left_inv {j k n : ℕ} (h : ∃ w : MR, w * some (j, k, n) = 1) : j = 0 ∧ n = 1 := by
  rcases h with ⟨_ | ⟨a, b, c⟩, hw⟩
  · cases hw
  · change some (j + (a - k), b + (k - a), c * n) = some (0, 0, 1) at hw
    simp only [Option.some.injEq, Prod.mk.injEq] at hw
    exact ⟨by omega, Nat.eq_one_of_mul_eq_one_left hw.2.2⟩

private lemma left_inv_ex (k : ℕ) : ∃ w : MR, w * some (0, k, 1) = 1 :=
  ⟨some (k, 0, 1), by change mrMul (some (k, 0, 1)) (some (0, k, 1)) = some (0, 0, 1); simp [mrMul]⟩

end OMA.MO486451

open OMA.MO486451 in
theorem OMA.solution : type_of% @Mathoverflow486451.exists_semiring_unique_left_maximal_not_unique_right_maximal := by
  have h10 : (1 : MR) ≠ 0 := by intro h; cases h
  have hL (a b : MR) (h : ∃ w, w * (a + b) = 1) : (∃ w, w * a = 1) ∨ (∃ w, w * b = 1) := by
    rcases a with _ | ⟨j, k, n⟩
    · exact Or.inr (by rwa [show (none : MR) + b = b from rfl] at h)
    rcases b with _ | ⟨j', k', n'⟩
    · exact Or.inl (by rwa [show some (j, k, n) + (none : MR) = some (j, k, n) from rfl] at h)
    obtain ⟨w, hw⟩ := h
    change w * some (max j j', min (max j j' - j + k) (max j j' - j' + k'), n + n') = 1 at hw
    obtain ⟨h1, h2⟩ := left_inv ⟨w, hw⟩
    have hj : j = 0 := by omega
    have hj' : j' = 0 := by omega
    subst hj hj'
    rcases Nat.add_eq_one_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (left_inv_ex k')
    · exact Or.inl (left_inv_ex k)
  let N : Ideal MR :=
    { carrier := {x | ∀ w, w * x ≠ 1}
      add_mem' := fun ha hb w hw => (hL _ _ ⟨w, hw⟩).elim (fun ⟨u, hu⟩ => ha u hu) (fun ⟨u, hu⟩ => hb u hu)
      zero_mem' := fun w hw => h10 (by simpa using hw.symm)
      smul_mem' := fun c _ hx w hw => hx (w * c) (by simpa [smul_eq_mul, mul_assoc] using hw) }
  have hNtop : N ≠ ⊤ := fun h => (h ▸ Submodule.mem_top : (1 : MR) ∈ N) 1 (one_mul 1)
  have hle : ∀ I : Ideal MR, I ≠ ⊤ → I ≤ N := fun I hI _ hx w hw =>
    hI ((Ideal.eq_top_iff_one I).2 (hw ▸ I.mul_mem_left w hx))
  have hNmax : N.IsMaximal := ⟨⟨hNtop, fun J hJ => by_contra fun hJt => (not_le_of_gt hJ) (hle J hJt)⟩⟩
  refine ⟨MR, inferInstance, ⟨N, hNmax, fun I hI => hI.eq_of_le hNtop (hle I hI.ne_top)⟩, ?_⟩
  have hspan (z : MR) (hz : ∀ r, z * r ≠ 1) : Ideal.span ({MulOpposite.op z} : Set MRᵐᵒᵖ) ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton']
    exact fun ⟨s, hs⟩ => hz s.unop (by simpa using congrArg MulOpposite.unop hs)
  have hx : ∀ r : MR, (some (0, 1, 1) : MR) * r ≠ 1 := by
    rintro (_ | ⟨a, b, c⟩) h; cases h
    change some (a + (0 - b), 1 + (b - 0), 1 * c) = some (0, 0, 1) at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
  have hy : ∀ r : MR, (some (0, 0, 0) : MR) * r ≠ 1 := by
    rintro (_ | ⟨a, b, c⟩) h; cases h
    change some (a + (0 - b), 0 + (b - 0), 0 * c) = some (0, 0, 1) at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
  obtain ⟨I, hI, hxI⟩ := Ideal.exists_le_maximal _ (hspan _ hx)
  obtain ⟨J, hJ, hyJ⟩ := Ideal.exists_le_maximal _ (hspan _ hy)
  refine ⟨I, J, hI, hJ, ?_⟩
  rintro rfl
  have hmem : MulOpposite.op ((some (0, 1, 1) : MR) + some (0, 0, 0)) ∈ I := by
    simpa using I.add_mem (hxI (Ideal.subset_span rfl)) (hyJ (Ideal.subset_span rfl))
  rw [show (some (0, 1, 1) : MR) + some (0, 0, 0) = 1 from rfl, MulOpposite.op_one] at hmem
  exact hI.ne_top ((Ideal.eq_top_iff_one I).2 hmem)
