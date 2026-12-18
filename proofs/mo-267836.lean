import OMAStatements.S_mo_267836

open OMA.S_mo_267836

namespace OMA.P_mo_267836

noncomputable def F (w : Weights) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | _ + 1, 0, _ => 0
  | _ + 1, _ + 1, 0 => 0
  | i + 1, j + 1, 1 => max (w (i + 1) (j + 1)) 0 + max (F w i (j + 1) 1) (F w (i + 1) j 1)
  | i + 1, j + 1, s + 2 => max (F w i (j + 1) (s + 2)) (F w (i + 1) j (s + 2)) +
      min (F w i (j + 1) (s + 1)) (F w (i + 1) j (s + 1)) - F w i j (s + 1)

theorem F_zl (w : Weights) (j r : ℕ) : F w 0 j r = 0 := by simp [F]

theorem F_zr (w : Weights) (i r : ℕ) : F w i 0 r = 0 := by cases i <;> simp [F]

theorem F_r0 (w : Weights) (i j : ℕ) : F w i j 0 = 0 := by
  cases i <;> cases j <;> simp [F]

theorem F_one (w : Weights) (i j : ℕ) : F w (i + 1) (j + 1) 1 =
    max (w (i + 1) (j + 1)) 0 + max (F w i (j + 1) 1) (F w (i + 1) j 1) := by
  simp [F]

theorem F_succ (w : Weights) (i j r : ℕ) (hr : 0 < r) : F w (i + 1) (j + 1) (r + 1) =
    max (F w i (j + 1) (r + 1)) (F w (i + 1) j (r + 1)) +
      min (F w i (j + 1) r) (F w (i + 1) j r) - F w i j r := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  simp [F]

theorem inv (w : Weights) : ∀ i j r : ℕ,
    0 ≤ F w i j r ∧ (min i j < r → F w i j r = 0) ∧
    (0 < r → F w i j (r + 1) ≤ F w (i - 1) j r ∧ F w (i - 1) j r ≤ F w i j r ∧
      F w i j (r + 1) ≤ F w i (j - 1) r ∧ F w i (j - 1) r ≤ F w i j r) := by
  intro i
  induction i with
  | zero => intro j r; simp [F_zl]
  | succ i ihi =>
    intro j
    induction j with
    | zero => intro r; simp [F_zr]
    | succ j ihj =>
      have Bm : ∀ r, 0 < r → F w i (j + 1) (r + 1) ≤ F w i j r ∧ F w i j r ≤ F w i (j + 1) r := by
        intro r hr
        have := (ihi (j + 1) r).2.2 hr
        simp only [Nat.add_sub_cancel] at this
        exact ⟨this.2.2.1, this.2.2.2⟩
      have Bn : ∀ r, 0 < r → F w (i + 1) j (r + 1) ≤ F w i j r ∧ F w i j r ≤ F w (i + 1) j r := by
        intro r hr
        have := (ihj r).2.2 hr
        simp only [Nat.add_sub_cancel] at this
        exact ⟨this.1, this.2.1⟩
      have Nm : ∀ r, 0 ≤ F w i (j + 1) r := fun r => (ihi (j + 1) r).1
      have Nn : ∀ r, 0 ≤ F w (i + 1) j r := fun r => (ihj r).1
      have Zm : ∀ r, min i (j + 1) < r → F w i (j + 1) r = 0 := fun r => (ihi (j + 1) r).2.1
      have Zn : ∀ r, min (i + 1) j < r → F w (i + 1) j r = 0 := fun r => (ihj r).2.1
      have Zl : ∀ r, min i j < r → F w i j r = 0 := fun r => (ihi j r).2.1
      have hle : ∀ r, 0 < r → F w (i + 1) (j + 1) (r + 1) ≤
          min (F w i (j + 1) r) (F w (i + 1) j r) := by
        intro r hr
        rw [F_succ w i j r hr]
        have := max_le (Bm r hr).1 (Bn r hr).1
        linarith
      have hge : ∀ r, 0 < r → F w i (j + 1) r ≤ F w (i + 1) (j + 1) r ∧
          F w (i + 1) j r ≤ F w (i + 1) (j + 1) r := by
        intro r hr
        rcases r with _ | r
        · omega
        rcases Nat.eq_zero_or_pos r with rfl | hr'
        · rw [F_one]
          have h1 := le_max_right (w (i + 1) (j + 1)) 0
          have h2 := le_max_left (F w i (j + 1) 1) (F w (i + 1) j 1)
          have h3 := le_max_right (F w i (j + 1) 1) (F w (i + 1) j 1)
          constructor <;> linarith
        · rw [F_succ w i j r hr']
          have h2 := le_max_left (F w i (j + 1) (r + 1)) (F w (i + 1) j (r + 1))
          have h3 := le_max_right (F w i (j + 1) (r + 1)) (F w (i + 1) j (r + 1))
          have h4 := le_min (Bm r hr').2 (Bn r hr').2
          constructor <;> linarith
      intro r
      refine ⟨?_, ?_, ?_⟩
      · rcases r with _ | r
        · simp [F_r0]
        rcases Nat.eq_zero_or_pos r with rfl | hr
        · exact le_trans (Nm 1) (hge 1 one_pos).1
        · exact le_trans (Nm (r + 1)) (hge (r + 1) (by omega)).1
      · intro hr
        obtain ⟨r, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
        have hr1 : 0 < r := by
          rcases Nat.eq_zero_or_pos r with h | h
          · subst h; simp at hr
          · exact h
        rw [F_succ w i j r hr1]
        rw [Zm (r + 1) (by omega), Zn (r + 1) (by omega), Zl r (by omega)]
        rcases le_total i j with h | h
        · rw [Zm r (by omega)]
          simp [Nn r]
        · rw [Zn r (by omega)]
          simp [Nm r]
      · intro hr
        simp only [Nat.add_sub_cancel]
        have a := hle r hr
        have b := hge r hr
        have c := min_le_left (F w i (j + 1) r) (F w (i + 1) j r)
        have d := min_le_right (F w i (j + 1) r) (F w (i + 1) j r)
        refine ⟨?_, b.1, ?_, b.2⟩ <;> linarith

theorem upper (w : Weights) : ∀ (k : ℕ) (p : Fin (k + 1) → ℕ × ℕ), p 0 = (1, 1) →
    (∀ a : Fin k, p a.succ = ((p a.castSucc).1 + 1, (p a.castSucc).2) ∨
      p a.succ = ((p a.castSucc).1, (p a.castSucc).2 + 1)) →
    1 ≤ (p (Fin.last k)).1 ∧ 1 ≤ (p (Fin.last k)).2 ∧
    ∑ a, max (w (p a).1 (p a).2) 0 ≤ F w (p (Fin.last k)).1 (p (Fin.last k)).2 1
  | 0, p, h0, _ => by
      rw [Fin.sum_univ_succ]
      simp [h0, F_one, F_zl, F_zr]
  | k + 1, p, h0, hs => by
      have ih := upper w k (fun a => p a.castSucc) (by simpa using h0) (by
        intro a
        have := hs a.castSucc
        rwa [Fin.succ_castSucc] at this)
      obtain ⟨hx, hy, hsum⟩ := ih
      rw [Fin.sum_univ_castSucc]
      have hl := hs (Fin.last k)
      rw [Fin.succ_last] at hl
      set q := p (Fin.last k).castSucc with hq
      have NN := fun i j => (inv w i j 1).1
      rcases hl with h | h
      · rw [h]
        obtain ⟨y, hy'⟩ : ∃ y, q.2 = y + 1 := ⟨q.2 - 1, by omega⟩
        refine ⟨by simp, by simp; omega, ?_⟩
        simp only
        rw [hy', F_one]
        rw [hy'] at hsum
        have := le_max_left (F w q.1 (y + 1) 1) (F w (q.1 + 1) y 1)
        linarith
      · rw [h]
        obtain ⟨x, hx'⟩ : ∃ x, q.1 = x + 1 := ⟨q.1 - 1, by omega⟩
        refine ⟨by simp; omega, by simp, ?_⟩
        simp only
        rw [hx', F_one]
        rw [hx'] at hsum
        have := le_max_right (F w x (q.2 + 1) 1) (F w (x + 1) q.2 1)
        linarith

theorem exists_path (w : Weights) : ∀ (k i j : ℕ), i + j = k + 2 → 1 ≤ i → 1 ≤ j →
    ∃ p : Fin (k + 1) → ℕ × ℕ, p 0 = (1, 1) ∧ p (Fin.last k) = (i, j) ∧
      (∀ a : Fin k, p a.succ = ((p a.castSucc).1 + 1, (p a.castSucc).2) ∨
        p a.succ = ((p a.castSucc).1, (p a.castSucc).2 + 1)) ∧
      (∀ a, 1 ≤ (p a).1 ∧ (p a).1 ≤ i ∧ 1 ≤ (p a).2 ∧ (p a).2 ≤ j) ∧
      ∑ a, max (w (p a).1 (p a).2) 0 = F w i j 1
  | 0, i, j, h, hi, hj => by
      obtain rfl : i = 1 := by omega
      obtain rfl : j = 1 := by omega
      refine ⟨fun _ => (1, 1), rfl, rfl, fun a => a.elim0, fun _ => by simp, ?_⟩
      simp [F_one, F_zl, F_zr]
  | k + 1, i, j, h, hi, hj => by
      obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have NN := fun i j => (inv w i j 1).1
      obtain ⟨a, b, hab, ha, hb, hsum, hmax⟩ : ∃ a b : ℕ,
          ((a + 1 = i + 1 ∧ b = j + 1) ∨ (a = i + 1 ∧ b + 1 = j + 1)) ∧ 1 ≤ a ∧ 1 ≤ b ∧
          a + b = k + 2 ∧ max (F w i (j + 1) 1) (F w (i + 1) j 1) = F w a b 1 := by
        rcases Nat.eq_zero_or_pos i with rfl | hi'
        · refine ⟨1, j, Or.inr ⟨rfl, rfl⟩, le_refl _, by omega, by omega, ?_⟩
          rw [F_zl]
          exact max_eq_right (NN 1 j)
        rcases Nat.eq_zero_or_pos j with rfl | hj'
        · refine ⟨i, 1, Or.inl ⟨rfl, rfl⟩, by omega, le_refl _, by omega, ?_⟩
          rw [F_zr]
          exact max_eq_left (NN i 1)
        rcases le_total (F w (i + 1) j 1) (F w i (j + 1) 1) with hc | hc
        · exact ⟨i, j + 1, Or.inl ⟨rfl, rfl⟩, hi', by omega, by omega, max_eq_left hc⟩
        · exact ⟨i + 1, j, Or.inr ⟨rfl, rfl⟩, by omega, hj', by omega, max_eq_right hc⟩
      obtain ⟨q, hq0, hql, hqs, hqb, hqsum⟩ := exists_path w k a b hsum ha hb
      refine ⟨Fin.snoc (α := fun _ => ℕ × ℕ) q (i + 1, j + 1), ?_, ?_, ?_, ?_, ?_⟩
      · rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
        exact hq0
      · simp
      · intro c
        induction c using Fin.lastCases with
        | last =>
          rw [Fin.succ_last]
          simp only [Fin.snoc_last, Fin.snoc_castSucc, hql]
          rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; subst h2; rw [h1]
          · right; subst h1; rw [h2]
        | cast c =>
          rw [Fin.succ_castSucc]
          simp only [Fin.snoc_castSucc]
          exact hqs c
      · intro c
        induction c using Fin.lastCases with
        | last => simp
        | cast c =>
          simp only [Fin.snoc_castSucc]
          have := hqb c
          omega
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rw [hqsum, F_one, ← hmax]
        ring

end OMA.P_mo_267836

theorem OMA.solution : type_of% @OMA.S_mo_267836.main := by
  intro m n w hw
  refine ⟨OMA.P_mo_267836.F w, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j r _ _
    exact (OMA.P_mo_267836.inv w i j r).1
  · intro i j r _ _ hr
    rcases hr with rfl | hr
    · exact OMA.P_mo_267836.F_r0 w i j
    · exact (OMA.P_mo_267836.inv w i j r).2.1 hr
  · rintro i j ⟨hi, him, hj, hjn⟩
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hw0 := hw (i + 1) (j + 1) ⟨hi, him, hj, hjn⟩
    refine ⟨?_, ?_⟩
    · rw [OMA.P_mo_267836.F_one, max_eq_left hw0]
      simp only [Nat.add_sub_cancel]
    · intro r hr
      simp only [Nat.add_sub_cancel]
      have := (OMA.P_mo_267836.inv w (i + 1) (j + 1) r).2.2 hr
      simp only [Nat.add_sub_cancel] at this
      exact ⟨OMA.P_mo_267836.F_succ w i j r hr, this⟩
  · rintro i j ⟨hi, him, hj, hjn⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨p, h0, hl, hs, hb, hsum⟩ :=
        OMA.P_mo_267836.exists_path w (i + j - 2) i j (by omega) hi hj
      refine ⟨p, ⟨h0, hl, hs⟩, ?_⟩
      unfold weight
      rw [← hsum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have := hb a
      exact (max_eq_left (hw _ _ ⟨by omega, by omega, by omega, by omega⟩)).symm
    · rintro p ⟨h0, hl, hs⟩
      obtain ⟨-, -, h⟩ := OMA.P_mo_267836.upper w (i + j - 2) p h0 hs
      rw [hl] at h
      unfold weight
      refine le_trans (Finset.sum_le_sum (fun a _ => le_max_left _ _)) h
