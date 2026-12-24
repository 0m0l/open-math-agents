import OMAReductions.R_Erdos162_erdos_162_R1

/-! A two-colour Ramsey bound gives the logarithmic lower bound for balanced colourings. -/
namespace BalancedRamsey
open Finset Erdos162

private def mono {n : ℕ} (c : Sym2 (Fin n) → Bool) (b : Bool) (H : Finset (Fin n)) :=
  ∀ x ∈ H, ∀ y ∈ H, x ≠ y → c s(x,y) = b

private theorem extend_mono {n : ℕ} {c : Sym2 (Fin n) → Bool} {b : Bool}
    {v : Fin n} {H : Finset (Fin n)} (hm : mono c b H)
    (h : ∀ y ∈ H, c s(v,y) = b) : mono c b (insert v H) := by
  intro x hx y hy hne
  rcases mem_insert.mp hx with hx' | hx'
  · subst x
    rcases mem_insert.mp hy with he | hy'
    · exact (hne he.symm).elim
    · exact h _ hy'
  · rcases mem_insert.mp hy with he | hy'
    · subst y; rw [Sym2.eq_swap]; exact h _ hx'
    · exact hm _ hx' _ hy' hne

private theorem ramsey {n : ℕ} (c : Sym2 (Fin n) → Bool) (a b : ℕ)
    (V : Finset (Fin n)) (hsize : 2^(a+b) ≤ V.card) :
    (∃ H ⊆ V, H.card=a ∧ mono c false H) ∨ (∃ H ⊆ V, H.card=b ∧ mono c true H) := by
  classical
  cases a with
  | zero => exact Or.inl ⟨∅, empty_subset _, rfl, by simp [mono]⟩
  | succ a =>
    cases b with
    | zero => exact Or.inr ⟨∅, empty_subset _, rfl, by simp [mono]⟩
    | succ b =>
      obtain ⟨v,hv⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) hsize)
      let W := V.erase v
      let P := W.filter (fun y => c s(v,y)=false)
      let Q := W.filter (fun y => ¬ c s(v,y)=false)
      have hsum : P.card + Q.card = V.card-1 := by
        rw [← card_erase_of_mem hv]
        exact card_filter_add_card_filter_not _
      have hpow : 2^((a+1)+(b+1)) = 2*2^(a+b+1) := by
        rw [show (a+1)+(b+1) = (a+b+1)+1 by omega, pow_succ, mul_comm]
      have hP : P ⊆ V := (filter_subset _ _).trans (erase_subset _ _)
      have hQ : Q ⊆ V := (filter_subset _ _).trans (erase_subset _ _)
      by_cases hh : 2^(a+b+1) ≤ P.card
      · rcases ramsey c a (b+1) P (by simpa [Nat.add_assoc] using hh) with
          ⟨H,hH,hc,hm⟩ | ⟨H,hH,hc,hm⟩
        · apply Or.inl
          have hvH : v ∉ H := fun h => notMem_erase _ _ ((mem_filter.mp (hH h)).1)
          exact ⟨insert v H, insert_subset hv (hH.trans hP), by simp [hvH,hc],
            extend_mono hm (fun y hy => (mem_filter.mp (hH hy)).2)⟩
        · exact Or.inr ⟨H,hH.trans hP,hc,hm⟩
      · have hh' : 2^(a+b+1) ≤ Q.card := by rw [hpow] at hsize; omega
        rcases ramsey c (a+1) b Q (by simpa [Nat.add_right_comm] using hh') with
          ⟨H,hH,hc,hm⟩ | ⟨H,hH,hc,hm⟩
        · exact Or.inl ⟨H,hH.trans hQ,hc,hm⟩
        · apply Or.inr
          have hvH : v ∉ H := fun h => notMem_erase _ _ ((mem_filter.mp (hH h)).1)
          exact ⟨insert v H, insert_subset hv (hH.trans hQ), by simp [hvH,hc],
            extend_mono hm (fun y hy => Bool.eq_true_of_not_eq_false (mem_filter.mp (hH hy)).2)⟩
termination_by a+b

private theorem lower (n : ℕ) (α : ℝ) (hα : 0 ≤ α) (hn : 0 < n) :
    Real.log n / Real.log 4 < F n α := by
  classical
  let k := F n α
  have hne : {j : ℕ | ∃ c, IsBalancedAbove n α c j}.Nonempty :=
    ⟨n+1, fun _ => true, isBalancedAbove_succ n α _⟩
  obtain ⟨c,hc⟩ := Nat.sInf_mem hne
  change IsBalancedAbove n α c k at hc
  have hlt : n < 4^k := by
    by_contra! hp
    have h2 : 2^(k+k) = 4^k := by rw [← two_mul, pow_mul]; norm_num
    have hR := ramsey c k k univ (by simpa [h2] using hp)
    have absurdMono (H : Finset (Fin n)) (b : Bool) (hH : H.card=k)
        (hmono : mono c b H) : False := by
      have hzero : colourEdgeCount c H (!b) = 0 := by
        rw [colourEdgeCount, card_eq_zero, filter_eq_empty_iff]
        intro e
        induction e using Sym2.inductionOn with | _ x y =>
          intro he hd
          obtain ⟨hx,hy⟩ := mk_mem_sym2_iff.mp he
          have hxy := hmono x hx y hy (by simpa using hd.1)
          cases b <;> simp_all
      have hpos := hc H (by omega) (!b)
      rw [hzero, Nat.cast_zero] at hpos
      exact (not_lt_of_ge (mul_nonneg hα (Nat.cast_nonneg _))) hpos
    rcases hR with ⟨H,_,hs,h⟩ | ⟨H,_,hs,h⟩
    · exact absurdMono H false hs h
    · exact absurdMono H true hs h
  have hx : (n : ℝ) < (4:ℝ)^k := by exact_mod_cast hlt
  have hl := Real.log_lt_log (by exact_mod_cast hn) hx
  rw [Real.log_pow] at hl
  exact (div_lt_iff₀ (Real.log_pos (by norm_num))).mpr hl

end BalancedRamsey

theorem OMA.solution : OMA.R_Erdos162_erdos_162_R1.H1 := fun α h0 _ =>
  ⟨(Real.log 4)⁻¹, inv_pos.mpr (Real.log_pos (by norm_num)), by
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    simpa [div_eq_inv_mul] using (BalancedRamsey.lower n α h0 hn).le⟩
