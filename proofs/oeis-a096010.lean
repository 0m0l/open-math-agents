import OMAStatements.S_oeis_a096010

open OMA.S_oeis_a096010 in
theorem OMA.solution : type_of% @OMA.S_oeis_a096010.main := by
  intro n hn
  have h2 : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
  have hBodd : ¬ 2 ∣ 2 ^ n + 1 := by omega
  have hstep : ∀ x, step n x = if 2 ∣ x then x / 2 else x + (2 ^ n + 1) := fun x => rfl
  generalize hBdef : 2 ^ n + 1 = B at hBodd hstep ⊢
  have hB1 : 1 ≤ B := by omega
  have hJ1 : ∀ M, B ≤ M → ∀ x, (x ≤ 2 * M ∧ (¬ 2 ∣ x → x ≤ M)) →
      (step n x ≤ 2 * M ∧ (¬ 2 ∣ step n x → step n x ≤ M)) := by
    intro M hM x hx
    rw [hstep x]
    split_ifs with h
    · omega
    · omega
  have hJ : ∀ M, B ≤ M → ∀ k x, (x ≤ 2 * M ∧ (¬ 2 ∣ x → x ≤ M)) →
      ((step n)^[k] x ≤ 2 * M ∧ (¬ 2 ∣ (step n)^[k] x → (step n)^[k] x ≤ M)) := by
    intro M hM k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply']
      exact hJ1 M hM _ (ih x hx)
  have hEnter : ∀ x, ∃ k, ((step n)^[k] x ≤ 2 * B ∧ (¬ 2 ∣ (step n)^[k] x → (step n)^[k] x ≤ B)) := by
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      by_cases hx : x ≤ 2 * B ∧ (¬ 2 ∣ x → x ≤ B)
      · exact ⟨0, by simpa using hx⟩
      · by_cases he : 2 ∣ x
        · have hfx : step n x = x / 2 := by rw [hstep x, if_pos he]
          obtain ⟨k, hk⟩ := ih (x / 2) (by omega)
          refine ⟨k + 1, ?_⟩
          rw [Function.iterate_succ_apply, hfx]
          exact hk
        · have hfx : step n x = x + B := by rw [hstep x, if_neg he]
          have hfx2 : step n (x + B) = (x + B) / 2 := by
            rw [hstep (x + B), if_pos (by omega)]
          obtain ⟨k, hk⟩ := ih ((x + B) / 2) (by omega)
          refine ⟨k + 2, ?_⟩
          rw [show k + 2 = (k + 1).succ from rfl, Function.iterate_succ_apply, hfx,
            Function.iterate_succ_apply, hfx2]
          exact hk
  have hPer : ∀ x p, (step n)^[p] x = x → ∀ j, (step n)^[p * j] x = x := by
    intro x p hp j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, hp, ih]
  have hPerJ : ∀ x p, 0 < p → (step n)^[p] x = x → (x ≤ 2 * B ∧ (¬ 2 ∣ x → x ≤ B)) := by
    intro x p hp hx
    obtain ⟨k, hk⟩ := hEnter x
    have h1 := hJ B le_rfl (p * k - k) _ hk
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hp),
      hPer x p hx k] at h1
    exact h1
  have hPos1 : ∀ x, 0 < x → 0 < step n x := by
    intro x hx; rw [hstep x]; split_ifs with h <;> omega
  have hPos : ∀ k x, 0 < x → 0 < (step n)^[k] x := by
    intro k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih => intro x hx; rw [Function.iterate_succ_apply']; exact hPos1 _ (ih x hx)
  have hOdd : ∀ x, 0 < x → ∃ j, ¬ 2 ∣ (step n)^[j] x := by
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      intro hx
      by_cases he : 2 ∣ x
      · have hfx : step n x = x / 2 := by rw [hstep x, if_pos he]
        obtain ⟨j, hj⟩ := ih (x / 2) (by omega) (by omega)
        exact ⟨j + 1, by rw [Function.iterate_succ_apply, hfx]; exact hj⟩
      · exact ⟨0, by simpa using he⟩
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    have hbd : ∀ k, (step n)^[k] s < 2 * max s B + 1 := by
      intro k
      have := hJ (max s B) (le_max_right _ _) k s ⟨by have := le_max_left s B; omega, fun _ => le_max_left _ _⟩
      omega
    obtain ⟨i, j, hij, hEq⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun k : ℕ => (⟨(step n)^[k] s, hbd k⟩ : Fin (2 * max s B + 1)))
    simp only [Fin.mk.injEq] at hEq
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · refine ⟨i, j - i, by omega, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le, hEq]
    · refine ⟨j, i - j, by omega, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le, hEq]
  · apply (Set.finite_Iic (2 * B)).subset
    rintro x ⟨_, p, hp, hx⟩
    exact (hPerJ x p hp hx).1
  · constructor
    · show NewCycle n B
      unfold NewCycle
      refine ⟨by omega, B, 0, 2, by norm_num, ?_, rfl, ?_⟩
      · show step n (step n B) = B
        rw [hstep B, if_neg hBodd, hstep (B + B), if_pos (by omega)]
        omega
      · intro r hr0 hrB j hj
        have hdvd1 : ∀ x, B ∣ step n x → B ∣ x := by
          intro x hx
          rw [hstep x] at hx
          split_ifs at hx with h
          · rw [← Nat.mul_div_cancel' h]
            exact Dvd.dvd.mul_left hx 2
          · exact (Nat.dvd_add_left (dvd_refl B)).mp hx
        have hdvd : ∀ j x, B ∣ (step n)^[j] x → B ∣ x := by
          intro j
          induction j with
          | zero => intro x hx; simpa using hx
          | succ j ih =>
            intro x hx
            rw [Function.iterate_succ_apply'] at hx
            exact ih x (hdvd1 _ hx)
        have := Nat.le_of_dvd hr0 (hdvd j r (by rw [hj]))
        omega
    · intro s hs
      obtain ⟨hs0, x, k, p, hp, hper, hk, hr⟩ := hs
      by_contra hsB
      have hx0 : 0 < x := hk ▸ hPos k s hs0
      obtain ⟨j, hj⟩ := hOdd x hx0
      have hyper : (step n)^[p] ((step n)^[j] x) = (step n)^[j] x := by
        rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hper]
      have hyJ := hPerJ _ p hp hyper
      have hyB : (step n)^[j] x ≤ B := hyJ.2 hj
      have hy0 : 0 < (step n)^[j] x := hPos j x hx0
      apply hr ((step n)^[j] x) hy0 (by omega) (p * j - j)
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left j hp),
        hPer x p hper j]
