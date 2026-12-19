import OMAStatements.S_mo_176852

open Function Set OMA.S_mo_176852

private theorem alternative {ι κ : Type} [Fintype ι] (r : ℕ) (color : ι → κ)
    (a : ι → Fin r) (hsmall : smallColors color r) (ha : rainbow color a) :
    ∃ b : ι → Fin r, (∀ i, b i ≠ a i) ∧
      ∀ f : ι → Fin r, inJoin a b f → rainbow color f := by
  classical
  let Fiber (c : κ) := {i : ι // color i = c}
  let Original (c : κ) : Finset (Fin r) := Finset.univ.image fun i : Fiber c => a i
  let Free (c : κ) : Finset (Fin r) := Finset.univ \ Original c
  have original_card (c : κ) : (Original c).card = Fintype.card (Fiber c) := by
    unfold Original
    rw [Finset.card_image_of_injective, Finset.card_univ]
    intro x y h
    exact Subtype.ext (ha _ _ (x.property.trans y.property.symm) h)
  have fit (c : κ) : Nonempty (Fiber c ↪ Free c) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, original_card]
    have hc := hsmall c
    change 2 * Nat.card (Fiber c) ≤ r at hc
    rw [Nat.card_eq_fintype_card] at hc
    omega
  let pick (c : κ) := Classical.choice (fit c)
  let b (i : ι) : Fin r := (pick (color i) ⟨i, rfl⟩).val
  have orig {i : ι} {c : κ} (hi : color i = c) : a i ∈ Original c :=
    Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
  have fresh {i : ι} : b i ∉ Original (color i) :=
    (Finset.mem_sdiff.mp (pick (color i) ⟨i, rfl⟩).property).2
  have hb {i j : ι} (hc : color i = color j) (h : b i = b j) : i = j := by
    have hbval (c d : κ) (hcd : c = d) (u : Fiber c) (v : Fiber d)
        (he : (pick c u).val = (pick d v).val) : u.val = v.val := by
      subst d
      exact congrArg Subtype.val ((pick c).injective (Subtype.ext he))
    exact hbval _ _ hc ⟨i, rfl⟩ ⟨j, rfl⟩ h
  refine ⟨b, fun i h => fresh (h.symm ▸ orig (i := i) rfl), ?_⟩
  intro f hf i j hc he
  rcases hf i with hi | hi <;> rcases hf j with hj | hj <;> rw [hi, hj] at he
  · exact ha i j hc he
  · exact (fresh (i := j) (he ▸ orig hc)).elim
  · exact (fresh (i := i) (he.symm ▸ orig hc.symm)).elim
  · exact hb hc he

theorem OMA.solution : type_of% @OMA.S_mo_176852.main := by
  refine ⟨fun r color a hs ha => alternative r color a hs ha, ?_⟩
  let x (i : Fin 3) : ℝ := (i.val : ℝ) - 1
  let a : Fin 3 → Fin 2 := ![0, 1, 0]
  refine ⟨x, a, ?_, ?_, fun _ _ h _ => h, ⟨0, ?_⟩, ?_⟩
  · intro i j h
    apply Fin.eq_of_val_eq
    have hreal : (i.val : ℝ) = (j.val : ℝ) := sub_left_inj.mp h
    exact_mod_cast hreal
  · intro c
    let e : {i : Fin 3 // id i = c} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨c, rfl⟩
        left_inv := fun i => Subtype.ext i.property.symm
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    decide
  · intro j
    have h₀ : x 0 ∈ convexHull ℝ (x '' {i | a i = 0}) :=
      subset_convexHull ℝ _ ⟨0, rfl, rfl⟩
    have h₂ : x 2 ∈ convexHull ℝ (x '' {i | a i = 0}) :=
      subset_convexHull ℝ _ ⟨2, rfl, rfl⟩
    fin_cases j
    · have h := (convex_convexHull ℝ (x '' {i | a i = 0})) h₀ h₂
        (show (0 : ℝ) ≤ 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num)
        (show (1/2 : ℝ) + 1/2 = 1 by norm_num)
      norm_num [x] at h
      exact h
    · exact subset_convexHull ℝ _ ⟨1, rfl, by norm_num [x]⟩
  · intro b hb
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    refine ⟨σ, ?_, fun i => Or.inr ?_⟩
    · intro h
      have h₀ := congrFun h 0
      have hσ : ∀ j : Fin 2, σ j ≠ j := by decide
      exact hσ (a 0) h₀
    · have h : σ (a i) ≠ a i := by
        have hσ : ∀ j : Fin 2, σ j ≠ j := by decide
        exact hσ _
      have two (u v w : Fin 2) : u ≠ w → v ≠ w → u = v := by
        revert u v w
        decide
      exact two _ _ _ h (hb i)
