import OMAStatements.S_arxiv_2010_14754

open OMA.S_arxiv_2010_14754
open scoped BigOperators

private abbrev P := MvPolynomial (ℕ × ℕ) (ZMod 2)

private theorem diag_nonzero {n : ℕ} {s t : Fin n → ℕ}
    (hs : StrictMono s) (ht : StrictMono t) (h : ∀ i, s i < t i) :
    RST s t ≠ 0 := by
  classical
  let f : ℕ × ℕ → ZMod 2 := fun p => if ∃ i : Fin n, p = (s i, t i) then 1 else 0
  let M : Matrix (Fin n) (Fin n) P := Matrix.of fun i j => R (s i) (t j)
  have hm : (MvPolynomial.eval f).mapMatrix M = 1 := by
    ext i j
    change MvPolynomial.eval f (R (s i) (t j)) = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) i j
    by_cases hij : i = j
    · subst j
      have hp : ∃ k : Fin n, (s i, t i) = (s k, t k) := ⟨i, rfl⟩
      simp only [R, if_pos (h i), MvPolynomial.eval_X, f, if_pos hp, Matrix.one_apply, if_pos rfl, if_true]
    · have hn : ¬ ∃ k : Fin n, (s i, t j) = (s k, t k) := by
        rintro ⟨k, hk⟩
        exact hij ((hs.injective (congrArg Prod.fst hk)).trans
          (ht.injective (congrArg Prod.snd hk)).symm)
      by_cases hlt : s i < t j
      · simp only [R, if_pos hlt, MvPolynomial.eval_X, f, if_neg hn, Matrix.one_apply, if_neg hij]
      · simp [R, hlt, Matrix.one_apply, hij]
  intro hz
  change M.det = 0 at hz
  have hh := (MvPolynomial.eval f).map_det M
  rw [hz, map_zero, hm, Matrix.det_one] at hh
  exact zero_ne_one hh

private theorem diag_zero {n : ℕ} {s t : Fin n → ℕ}
    (hs : StrictMono s) (ht : StrictMono t) (i : Fin n) (hi : t i ≤ s i) :
    RST s t = 0 := by
  classical
  unfold RST
  rw [Matrix.det_apply']
  apply Finset.sum_eq_zero
  intro σ _
  have hz : ∃ j : Fin n, t j ≤ s (σ j) := by
    by_contra! hn
    let inc : Fin (i.val + 1) → Fin n := fun j => ⟨j.val, by omega⟩
    have hh (j : Fin (i.val + 1)) : (σ (inc j)).val < i.val := by
      by_contra! hbad
      have h₁ : inc j ≤ i := by change j.val ≤ i.val; omega
      have h₂ : i ≤ σ (inc j) := hbad
      exact (not_lt_of_ge ((ht.monotone h₁).trans (hi.trans (hs.monotone h₂)))) (hn (inc j))
    let g : Fin (i.val + 1) → Fin i.val := fun j => ⟨(σ (inc j)).val, hh j⟩
    have hg : Function.Injective g := by
      intro a b hab
      apply Fin.ext
      have heq : σ (inc a) = σ (inc b) := Fin.ext (congrArg (fun x : Fin i.val => x.val) hab)
      exact congrArg (fun x : Fin n => x.val) (σ.injective heq)
    have hc := Fintype.card_le_of_injective g hg
    simp at hc
  obtain ⟨j, hj⟩ := hz
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [R, not_lt_of_ge hj]), mul_zero]

private noncomputable def rangeEquiv {m n : ℕ} (a : Fin m → ℕ)
    (b : Fin n → ℕ) (c : Fin (m+n) → ℕ) (hc : Function.Injective c)
    (hr : Set.range c = Set.range a ∪ Set.range b) :
    {e : (Fin m ⊕ Fin n) ≃ Fin (m+n) // ∀ x, c (e x) = Sum.elim a b x} := by
  classical
  have he (x : Fin m ⊕ Fin n) : ∃ y, c y = Sum.elim a b x := by
    change Sum.elim a b x ∈ Set.range c
    rw [hr]
    cases x with
    | inl k => exact Or.inl ⟨k, rfl⟩
    | inr k => exact Or.inr ⟨k, rfl⟩
  let f x := Classical.choose (he x)
  have hf (x) : c (f x) = Sum.elim a b x := Classical.choose_spec (he x)
  have hsur : Function.Surjective f := by
    intro y
    have hy : c y ∈ Set.range a ∪ Set.range b := hr ▸ ⟨y, rfl⟩
    rcases hy with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨Sum.inl k, hc ((hf _).trans hk)⟩
    · exact ⟨Sum.inr k, hc ((hf _).trans hk)⟩
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).2
    ⟨hsur, by simp⟩), hf⟩

private theorem det_equivs {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e f : α ≃ β) (M : Matrix β β P) :
    (M.submatrix e f).det = M.det := by
  have he : M.submatrix e f = (M.submatrix e e).submatrix id (f.trans e.symm) := by
    ext i j
    simp
  rw [he, Matrix.det_permute', Matrix.det_submatrix_equiv_self]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (f.trans e.symm)) with h | h
  · simp [h]
  · simp [h, CharTwo.neg_eq]

private theorem factor_aux {m n : ℕ}
    (a b : Fin m → ℕ) (c d : Fin n → ℕ) (s t : Fin (m+n) → ℕ)
    (hs : StrictMono s) (ht : StrictMono t)
    (hrs : Set.range s = Set.range a ∪ Set.range c)
    (hrt : Set.range t = Set.range b ∪ Set.range d)
    (h : (∀ i j, b i ≤ c j) ∨ (∀ i j, d i ≤ a j)) :
    RST s t = RST a b * RST c d := by
  classical
  obtain ⟨e, he⟩ := rangeEquiv a c s hs.injective hrs
  obtain ⟨f, hf⟩ := rangeEquiv b d t ht.injective hrt
  let M : Matrix (Fin (m+n)) (Fin (m+n)) P := Matrix.of fun i j => R (s i) (t j)
  change M.det = _
  rw [← det_equivs e f M]
  let A : Matrix (Fin m) (Fin m) P := Matrix.of fun i j => R (a i) (b j)
  let B : Matrix (Fin m) (Fin n) P := Matrix.of fun i j => R (a i) (d j)
  let C : Matrix (Fin n) (Fin m) P := Matrix.of fun i j => R (c i) (b j)
  let D : Matrix (Fin n) (Fin n) P := Matrix.of fun i j => R (c i) (d j)
  have hb : M.submatrix e f = Matrix.fromBlocks A B C D := by
    apply Matrix.ext
    intro i j
    change R (s (e i)) (t (f j)) = _
    rw [he, hf]
    cases i <;> cases j <;> rfl
  rw [hb]
  change _ = A.det * D.det
  rcases h with h | h
  · have hc : C = 0 := by
      ext i j
      simp [C, R, not_lt_of_ge (h j i)]
    rw [hc, Matrix.det_fromBlocks_zero₂₁]
  · have hb : B = 0 := by
      ext i j
      simp [B, R, not_lt_of_ge (h j i)]
    rw [hb, Matrix.det_fromBlocks_zero₁₂]

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_14754.main := by
  refine ⟨?_, ?_⟩
  · intro n s t hs ht
    constructor
    · intro hn i
      by_contra! h
      exact hn (diag_zero hs ht i h)
    · exact diag_nonzero hs ht
  · intro m n a b c d s t _ _ _ _ hs ht hrs hrt h
    exact factor_aux a b c d s t hs ht hrs hrt h
