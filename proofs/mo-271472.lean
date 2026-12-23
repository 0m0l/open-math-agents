import OMAStatements.S_mo_271472

open OMA.S_mo_271472

private def twoTetra : Finset (Fin 7 × Fin 7 × Fin 7) :=
  {(0, 1, 2), (0, 2, 3), (0, 3, 1), (1, 3, 2),
   (0, 4, 5), (0, 5, 6), (0, 6, 4), (4, 6, 5)}

private abbrev inFirstTetra (t : Fin 7 × Fin 7 × Fin 7) : Prop :=
  t.1.val ≤ 3 ∧ t.2.1.val ≤ 3 ∧ t.2.2.val ≤ 3

private lemma twoTetra_distinct : ∀ t ∈ twoTetra, triDistinct t := by
  intro t ht
  simp only [twoTetra, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [triDistinct] <;> decide

private lemma twoTetra_cycle : ∀ u v : Fin 7, edgeCount twoTetra u v = edgeCount twoTetra v u := by
  decide

private lemma twoTetra_step (t₁ t₂ : Fin 7 × Fin 7 × Fin 7)
    (ht₁ : t₁ ∈ twoTetra) (ht₂ : t₂ ∈ twoTetra)
    (h1 : inFirstTetra t₁)
    (h2 : 2 ≤ (triVerts t₁ ∩ triVerts t₂).card) :
    inFirstTetra t₂ := by
  simp only [twoTetra, Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
  rcases ht₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ht₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert h1 h2 <;> decide

private lemma mapTri_sharesEdge {N : Type} [DecidableEq N]
    {F : Finset (N × N × N)} {φ : N → Fin 7}
    (himg : F.image (mapTri φ) = twoTetra)
    {f₁ f₂ : N × N × N} (h : sharesEdge F f₁ f₂) :
    2 ≤ (triVerts (mapTri φ f₁) ∩ triVerts (mapTri φ f₂)).card := by
  rcases h with ⟨hf₁, hf₂, hcard⟩
  have ht₁ : mapTri φ f₁ ∈ twoTetra := himg ▸ Finset.mem_image_of_mem _ hf₁
  have hdist₁ : triDistinct (mapTri φ f₁) := twoTetra_distinct _ ht₁
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (triVerts f₁ ∩ triVerts f₂).card)
  rw [Finset.mem_inter] at ha hb
  have hφne : φ a ≠ φ b := by
    have ha1 : a = f₁.1 ∨ a = f₁.2.1 ∨ a = f₁.2.2 := by
      simpa [triVerts] using ha.1
    have hb1 : b = f₁.1 ∨ b = f₁.2.1 ∨ b = f₁.2.2 := by
      simpa [triVerts] using hb.1
    rcases ha1 with rfl | rfl | rfl <;> rcases hb1 with rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact hdist₁.1
    · exact hdist₁.2.2.symm
    · exact hdist₁.1.symm
    · exact (hab rfl).elim
    · exact hdist₁.2.1
    · exact hdist₁.2.2
    · exact hdist₁.2.1.symm
    · exact (hab rfl).elim
  have hmem_map : ∀ {x : N} {f : N × N × N}, x ∈ triVerts f → φ x ∈ triVerts (mapTri φ f) := by
    intro x f hx
    simp only [triVerts, mapTri, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hsub : ({φ a, φ b} : Finset (Fin 7)) ⊆ triVerts (mapTri φ f₁) ∩ triVerts (mapTri φ f₂) := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [Finset.mem_inter]
    rcases hy with rfl | rfl
    · exact ⟨hmem_map ha.1, hmem_map ha.2⟩
    · exact ⟨hmem_map hb.1, hmem_map hb.2⟩
  calc
    2 = ({φ a, φ b} : Finset (Fin 7)).card := by rw [Finset.card_pair hφne]
    _ ≤ (triVerts (mapTri φ f₁) ∩ triVerts (mapTri φ f₂)).card := Finset.card_le_card hsub

theorem OMA.solution : type_of% @OMA.S_mo_271472.main := by
  refine ⟨twoTetra, ?_, twoTetra_distinct, twoTetra_cycle, ?_⟩
  · exact ⟨(0, 1, 2), by decide⟩
  · intro N _ F φ hconn himg
    have hmem1 : (0, 1, 2) ∈ F.image (mapTri φ) := himg.symm ▸ (by decide : (0, 1, 2) ∈ twoTetra)
    have hmem2 : (0, 4, 5) ∈ F.image (mapTri φ) := himg.symm ▸ (by decide : (0, 4, 5) ∈ twoTetra)
    obtain ⟨f₁, hf₁, hφ₁⟩ := Finset.mem_image.mp hmem1
    obtain ⟨f₂, hf₂, hφ₂⟩ := Finset.mem_image.mp hmem2
    have hpath := hconn f₁ hf₁ f₂ hf₂
    have hpres : ∀ {g : N × N × N}, Relation.ReflTransGen (sharesEdge F) f₁ g →
        inFirstTetra (mapTri φ g) := by
      intro g hg
      induction hg with
      | refl =>
        rw [hφ₁]
        decide
      | @tail b c _ hbc ih =>
        exact twoTetra_step (mapTri φ b) (mapTri φ c)
          (himg ▸ Finset.mem_image_of_mem _ hbc.1)
          (himg ▸ Finset.mem_image_of_mem _ hbc.2.1)
          ih (mapTri_sharesEdge himg hbc)
    have hbad : inFirstTetra (0, 4, 5) := hφ₂ ▸ hpres hpath
    revert hbad
    decide
