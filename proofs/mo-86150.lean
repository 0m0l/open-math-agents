import OMAStatements.S_mo_86150

open OMA.S_mo_86150

private theorem chain_step (n : ℕ) (c : Fin (n + 2) → ℝ) :
    chainForm (n + 2) c =
      chainForm (n + 1) (fun i => c i.succ) - 2 * c 0 ^ 2 + 2 * c 0 * c 1 := by
  unfold chainForm
  rw [Fin.sum_univ_succ (n := n + 1), Fin.sum_univ_succ (n := n + 1), Fin.sum_univ_succ (n := n + 1)]
  have h₁ : (∑ i : Fin (n + 1), if i.succ.val + 1 < n + 2 then c i.succ ^ 2 else 0) =
      ∑ i : Fin (n + 1), if i.val + 1 < n + 1 then c i.succ ^ 2 else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    have h : i.succ.val + 1 < n + 2 ↔ i.val + 1 < n + 1 := by
      simp only [Fin.val_succ]
      omega
    simp only [h]
  have h₂ : (∑ i : Fin (n + 1), if i.succ.val + 1 = n + 2 then c i.succ ^ 2 else 0) =
      ∑ i : Fin (n + 1), if i.val + 1 = n + 1 then c i.succ ^ 2 else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.val_succ, Nat.add_right_cancel_iff]
  have h₃ : (∑ i : Fin (n + 1), if h : i.succ.val + 1 < n + 2 then
        c i.succ * c ⟨i.succ.val + 1, h⟩ else 0) =
      ∑ i : Fin (n + 1), if h : i.val + 1 < n + 1 then
        c i.succ * c (Fin.succ ⟨i.val + 1, h⟩) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i.val + 1 < n + 1
    · have h' : i.succ.val + 1 < n + 2 := by simp only [Fin.val_succ]; omega
      rw [dif_pos h, dif_pos h']
      rfl
    · have h' : ¬i.succ.val + 1 < n + 2 := by simp only [Fin.val_succ]; omega
      rw [dif_neg h, dif_neg h']
  rw [h₁, h₂, h₃]
  have ht : (0 : Fin (n + 2)).val + 1 < n + 2 := by simp
  have he : ¬(0 : Fin (n + 2)).val + 1 = n + 2 := by simp
  rw [if_pos ht, if_neg he, dif_pos ht]
  have hi : (⟨(0 : Fin (n + 2)).val + 1, ht⟩ : Fin (n + 2)) = 1 := by
    apply Fin.ext
    simp
  rw [hi]
  ring

private theorem chain_bound (n : ℕ) (c : Fin (n + 1) → ℝ) :
    chainForm (n + 1) c ≤ -(c 0)^2 ∧ (chainForm (n + 1) c = 0 → c = 0) := by
  induction n with
  | zero =>
    have h : chainForm 1 c = -(c 0)^2 := by simp [chainForm, Fin.sum_univ_one]
    refine ⟨h.le, fun hz => ?_⟩
    rw [h] at hz
    funext i
    have hi : i = 0 := Fin.eq_zero i
    rw [hi]
    change c 0 = 0
    nlinarith
  | succ n ih =>
    rw [chain_step]
    obtain ⟨hb, hz⟩ := ih (fun i => c i.succ)
    have hzero : (0 : Fin (n + 1)).succ = (1 : Fin (n + 2)) := by
      apply Fin.ext
      simp
    simp only [hzero] at hb
    have hs := sq_nonneg (c 0 - c 1)
    refine ⟨by linarith only [hb, hs], fun he => ?_⟩
    have h0 : c 0 = 0 := by
      by_contra hn
      have hp := sq_pos_of_ne_zero hn
      linarith only [hb, hs, he, hp]
    have ht : (fun i : Fin (n + 1) => c i.succ) = 0 := hz (by simpa [h0] using he)
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h0
    · exact congrFun ht j

theorem OMA.solution : type_of% @OMA.S_mo_86150.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro NY NX _ _ _ _ s p h
    have hl (y : NY) : p (s y) = y := DFunLike.congr_fun h y
    refine ⟨Function.LeftInverse.injective hl, Function.LeftInverse.surjective hl, ?_, ?_⟩
    · apply isCompl_iff.mpr
      constructor
      · rw [disjoint_iff_inf_le]
        rintro x ⟨⟨y, rfl⟩, hy⟩
        change p (s y) = 0 at hy
        rw [hl] at hy
        simp [hy]
      · rw [codisjoint_iff_le_sup]
        intro x _
        exact Submodule.mem_sup.mpr ⟨s (p x), ⟨_, rfl⟩, x - s (p x),
          by simp [hl], by abel⟩
    · intro x
      refine ⟨⟨p x, ⟨x - s (p x), by simp [hl]⟩⟩, by dsimp; abel, ?_⟩
      rintro ⟨y, e⟩ he
      have hy : y = p x := by simpa [hl, LinearMap.mem_ker.mp e.property] using congrArg p he
      subst y
      refine Prod.ext rfl (Subtype.ext ?_)
      dsimp at he ⊢
      rw [eq_sub_iff_add_eq]
      simpa only [add_comm] using he
  · intro NY NX _ _ _ _ _ _ s p h
    have hp : Function.Surjective p := fun y => ⟨s y, DFunLike.congr_fun h y⟩
    have hr : Module.finrank ℝ p.range = Module.finrank ℝ NY := by
      rw [LinearMap.range_eq_top.mpr hp, finrank_top]
    have hd := LinearMap.finrank_range_add_finrank_ker p
    omega
  · intro NX _ _ r E B hn hz
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    by_contra hi
    have hne : c ≠ 0 := fun h => hi (congrFun h i)
    exact (ne_of_lt (hn c hne)) (hz c hc)
  · intro r c hc
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra! h
      exact hc (funext h)
    have hl : c i ^ 2 ≤ ∑ j : Fin r, c j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (c j)) (Finset.mem_univ i)
    linarith only [hl, sq_pos_of_ne_zero hi]
  · intro a b h
    have hn : a ≠ 0 ∨ a - b ≠ 0 := by
      rcases h with h | h
      · exact Or.inl h
      · by_cases ha : a = 0
        · exact Or.inr (by simpa [ha] using h)
        · exact Or.inl ha
    rcases hn with h | h
    · nlinarith only [sq_pos_of_ne_zero h, sq_nonneg (a - b)]
    · nlinarith only [sq_nonneg a, sq_pos_of_ne_zero h]
  · intro r hr c hc
    cases r with
    | zero => omega
    | succ n =>
      obtain ⟨hb, hz⟩ := chain_bound n c
      exact lt_of_le_of_ne (hb.trans (neg_nonpos.mpr (sq_nonneg _))) (fun h => hc (hz h))
  · intro GY GX _ _ s p r e h
    have hl (y : GY) : p (s y) = y := DFunLike.congr_fun h y
    refine ⟨{ toFun := fun x => (p x, e.symm ⟨x - s (p x), by simp [hl]⟩)
              invFun := fun q => s q.1 + (e q.2).val
              left_inv := ?_
              right_inv := ?_
              map_add' := ?_ }⟩
    · intro x
      simp only [AddEquiv.apply_symm_apply]
      abel
    · rintro ⟨y, z⟩
      have hz : p (e z).val = 0 := (e z).property
      refine Prod.ext (by simp [hl, hz]) ?_
      apply e.injective
      simp only [AddEquiv.apply_symm_apply]
      apply Subtype.ext
      dsimp
      rw [map_add, hl, hz, add_zero]
      abel
    · intro x y
      refine Prod.ext (map_add p x y) ?_
      apply e.injective
      simp only [Prod.snd_add, AddEquiv.apply_symm_apply, map_add]
      apply Subtype.ext
      dsimp
      abel
  · intro NY NX _ _ _ _ _ _ s p h
    have hl (y : NY) : p (s y) = y := DFunLike.congr_fun h y
    have hk : p.ker = ⊥ ↔ Function.Bijective s := by
      constructor
      · intro hk
        refine ⟨Function.LeftInverse.injective hl, fun x => ⟨p x, ?_⟩⟩
        have hx : x - s (p x) ∈ p.ker := by simp [hl]
        rw [hk, Submodule.mem_bot] at hx
        exact (sub_eq_zero.mp hx).symm
      · intro hs
        apply le_antisymm _ bot_le
        intro x hx
        obtain ⟨y, rfl⟩ := hs.surjective x
        rw [LinearMap.mem_ker, hl] at hx
        simp [hx]
    refine ⟨hk, fun hr he => ?_⟩
    have hd := LinearEquiv.finrank_eq (LinearEquiv.ofBijective s (hk.mp he))
    omega
