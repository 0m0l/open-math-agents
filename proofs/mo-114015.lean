import OMAStatements.S_mo_114015
import Mathlib

-- Credit: @pankajarm

noncomputable def OMA.mo114015D (f : ℚ → ℚ) (s : Finset ℕ) (y : ℕ → ℚ) : ℚ :=
  ∑ k ∈ s, f (y k) / ∏ j ∈ s.erase k, (y k - y j)

theorem OMA.mo114015_rec (f : ℚ → ℚ) (s : Finset ℕ) (y : ℕ → ℚ) (a b : ℕ)
    (ha : a ∉ s) (hb : b ∉ s) (hab : a ≠ b)
    (hy : Set.InjOn y ↑(insert a (insert b s))) :
    OMA.mo114015D f (insert a (insert b s)) y =
      (OMA.mo114015D f (insert a s) y - OMA.mo114015D f (insert b s) y) / (y a - y b) := by
  have ha' : a ∉ insert b s := by simp [ha, hab]
  have hne : ∀ u ∈ insert a (insert b s), ∀ v ∈ insert a (insert b s), u ≠ v → y u - y v ≠ 0 := by
    intro u hu v hv huv h
    exact huv (hy (by simpa using hu) (by simpa using hv) (sub_eq_zero.mp h))
  have hyab : y a - y b ≠ 0 := hne a (by simp) b (by simp) hab
  have hPa : ∏ j ∈ s, (y a - y j) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro j hj
    exact hne a (by simp) j (by simp [hj]) (by rintro rfl; exact ha hj)
  have hPb : ∏ j ∈ s, (y b - y j) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro j hj
    exact hne b (by simp) j (by simp [hj]) (by rintro rfl; exact hb hj)
  have hPk : ∀ k ∈ s, ∏ j ∈ s.erase k, (y k - y j) ≠ 0 := by
    intro k hk; rw [Finset.prod_ne_zero_iff]; intro j hj
    exact hne k (by simp [hk]) j (by simp [Finset.mem_of_mem_erase hj])
      (Finset.ne_of_mem_erase hj).symm
  have hka : ∀ k ∈ s, y k - y a ≠ 0 := fun k hk =>
    hne k (by simp [hk]) a (by simp) (by rintro rfl; exact ha hk)
  have hkb : ∀ k ∈ s, y k - y b ≠ 0 := fun k hk =>
    hne k (by simp [hk]) b (by simp) (by rintro rfl; exact hb hk)
  unfold OMA.mo114015D
  rw [Finset.sum_insert ha', Finset.sum_insert hb, Finset.sum_insert ha, Finset.sum_insert hb,
    Finset.erase_insert ha', Finset.erase_insert_of_ne hab, Finset.erase_insert hb,
    Finset.erase_insert ha, Finset.prod_insert hb, Finset.prod_insert ha]
  have hs1 : ∑ k ∈ s, f (y k) / ∏ j ∈ (insert a (insert b s)).erase k, (y k - y j) =
      ∑ k ∈ s, f (y k) / ((y k - y a) * ((y k - y b) * ∏ j ∈ s.erase k, (y k - y j))) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : k ≠ a := by rintro rfl; exact ha hk
    have hk2 : k ≠ b := by rintro rfl; exact hb hk
    rw [Finset.erase_insert_of_ne (Ne.symm hk1), Finset.erase_insert_of_ne (Ne.symm hk2),
      Finset.prod_insert (by simp [Finset.mem_erase, ha, hab]),
      Finset.prod_insert (by simp [Finset.mem_erase, hb])]
  have hs2 : ∑ k ∈ s, f (y k) / ∏ j ∈ (insert a s).erase k, (y k - y j) =
      ∑ k ∈ s, f (y k) / ((y k - y a) * ∏ j ∈ s.erase k, (y k - y j)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : k ≠ a := by rintro rfl; exact ha hk
    rw [Finset.erase_insert_of_ne (Ne.symm hk1), Finset.prod_insert (by simp [Finset.mem_erase, ha])]
  have hs3 : ∑ k ∈ s, f (y k) / ∏ j ∈ (insert b s).erase k, (y k - y j) =
      ∑ k ∈ s, f (y k) / ((y k - y b) * ∏ j ∈ s.erase k, (y k - y j)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk2 : k ≠ b := by rintro rfl; exact hb hk
    rw [Finset.erase_insert_of_ne (Ne.symm hk2), Finset.prod_insert (by simp [Finset.mem_erase, hb])]
  have hsum : ∑ k ∈ s, f (y k) / ((y k - y a) * ((y k - y b) * ∏ j ∈ s.erase k, (y k - y j))) =
      (∑ k ∈ s, f (y k) / ((y k - y a) * ∏ j ∈ s.erase k, (y k - y j)) -
        ∑ k ∈ s, f (y k) / ((y k - y b) * ∏ j ∈ s.erase k, (y k - y j))) / (y a - y b) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have h1 := hPk k hk
    have h2 := hka k hk
    have h3 := hkb k hk
    field_simp
    ring
  rw [hs1, hs2, hs3, hsum]
  have hba : y b - y a ≠ 0 := fun h => hyab (by linarith)
  field_simp
  ring

theorem OMA.mo114015_perm (f : ℚ → ℚ) (s : Finset ℕ) (y : ℕ → ℚ) (σ : Equiv.Perm ℕ) :
    OMA.mo114015D f s (y ∘ σ) = OMA.mo114015D f (s.map σ.toEmbedding) y := by
  unfold OMA.mo114015D
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.map_erase, Finset.prod_map]
  rfl

noncomputable def OMA.mo114015op (a m : ℕ) (F : (ℕ → ℚ) → ℚ) : (ℕ → ℚ) → ℚ :=
  (List.range' a m).foldr (fun i G => OMA.S_mo_114015.divDiff i G) F

theorem OMA.mo114015_gen (f : ℚ → ℚ) : ∀ (m a : ℕ) (x : ℕ → ℚ),
    Set.InjOn x ↑(Finset.Icc a (a + m)) →
    OMA.mo114015op a m (fun y => f (y (a + m))) x =
      (-1) ^ m * OMA.mo114015D f (Finset.Icc a (a + m)) x := by
  intro m
  induction m with
  | zero =>
    intro a x _
    simp [OMA.mo114015op, OMA.mo114015D]
  | succ m ih =>
    intro a x hx
    have hop : OMA.mo114015op a (m + 1) (fun y => f (y (a + (m + 1)))) =
        OMA.S_mo_114015.divDiff a (OMA.mo114015op (a + 1) m (fun y => f (y (a + 1 + m)))) := by
      simp only [OMA.mo114015op, List.range'_succ, List.foldr_cons]
      congr 3
      funext y; congr 2; omega
    rw [hop]
    set σ : Equiv.Perm ℕ := Equiv.swap a (a + 1)
    have hsub : (↑(Finset.Icc (a + 1) (a + 1 + m)) : Set ℕ) ⊆ ↑(Finset.Icc a (a + (m + 1))) := by
      intro z hz; simp only [Finset.coe_Icc, Set.mem_Icc] at hz ⊢; omega
    have hmap : (Finset.Icc (a + 1) (a + 1 + m)).map σ.toEmbedding =
        insert a (Finset.Icc (a + 2) (a + 1 + m)) := by
      ext z
      simp only [Finset.mem_map_equiv, Finset.mem_Icc, Finset.mem_insert, σ]
      rw [Equiv.symm_swap, Equiv.swap_apply_def]
      split_ifs <;> omega
    have hx2 : Set.InjOn (x ∘ σ) ↑(Finset.Icc (a + 1) (a + 1 + m)) := by
      refine Set.InjOn.comp hx (σ.injective.injOn) ?_
      intro z hz
      simp only [Finset.coe_Icc, Set.mem_Icc, σ] at hz ⊢
      rw [Equiv.swap_apply_def]
      split_ifs <;> omega
    have e1 := ih (a + 1) x (hx.mono hsub)
    have e2 := ih (a + 1) (x ∘ σ) hx2
    simp only [OMA.S_mo_114015.divDiff]
    rw [e1, e2, OMA.mo114015_perm, hmap]
    have hI1 : Finset.Icc a (a + (m + 1)) =
        insert a (insert (a + 1) (Finset.Icc (a + 2) (a + 1 + m))) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hI2 : Finset.Icc (a + 1) (a + 1 + m) = insert (a + 1) (Finset.Icc (a + 2) (a + 1 + m)) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI1, hI2]
    rw [hI1] at hx
    rw [OMA.mo114015_rec f _ x a (a + 1) (by simp) (by simp) (by omega) hx]
    have hσ : σ = Equiv.swap a (a + 1) := rfl
    ring

theorem OMA.solution : type_of% @OMA.S_mo_114015.main := by
  intro m f x hx
  have hr : Finset.range (m + 1) = Finset.Icc 0 (0 + m) := by
    ext z; simp only [Finset.mem_range, Finset.mem_Icc]; omega
  have hop : OMA.S_mo_114015.coxeterOp m (fun y => f (y m)) =
      OMA.mo114015op 0 m (fun y => f (y (0 + m))) := by
    simp only [OMA.S_mo_114015.coxeterOp, OMA.mo114015op, List.range_eq_range', zero_add]
  rw [hop, hr]
  rw [hr] at hx
  rw [OMA.mo114015_gen f m 0 x hx]
  rfl
