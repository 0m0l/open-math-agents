import OMAStatements.S_mo_186098
import Mathlib

-- Credit: @pankajarm

namespace OMA.X186098

open CategoryTheory HomotopicalAlgebra OMA.S_mo_186098

variable {k : Type} [Field k]

def gr2 {R : Type} [Ring R] [Algebra k R] (a b : ℕ) (U V : Submodule k R) : ℕ → Submodule k R :=
  fun n => if n = a then U else if n = b then V else ⊥

lemma gr2_internal {R : Type} [Ring R] [Algebra k R] {a b : ℕ} (hab : a ≠ b)
    {U V : Submodule k R} (hd : Disjoint U V) (ht : U ⊔ V = ⊤) :
    DirectSum.IsInternal (gr2 a b U V) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, ?_⟩
  · rw [iSupIndep_def]
    intro i
    by_cases hia : i = a
    · subst hia
      have : (⨆ j, ⨆ (_ : j ≠ i), gr2 i b U V j) ≤ V := by
        refine iSup₂_le fun j hj => ?_
        simp only [gr2, if_neg hj]
        split_ifs <;> simp
      simp only [gr2]
      exact hd.mono_right this
    · by_cases hib : i = b
      · subst hib
        have : (⨆ j, ⨆ (_ : j ≠ i), gr2 a i U V j) ≤ U := by
          refine iSup₂_le fun j hj => ?_
          simp only [gr2, if_neg hj]
          split_ifs <;> simp
        simp only [gr2, if_neg hia]
        exact hd.symm.mono_right this
      · simp [gr2, if_neg hia, if_neg hib]
  · rw [eq_top_iff, ← ht]
    refine sup_le ?_ ?_
    · exact le_iSup_of_le a (by simp [gr2])
    · exact le_iSup_of_le b (by simp [gr2, hab.symm])

lemma mem_gr2 {R : Type} [Ring R] [Algebra k R] {a b : ℕ} {U V : Submodule k R} {n : ℕ} {x : R}
    (h : x ∈ gr2 a b U V n) : (n = a ∧ x ∈ U) ∨ (n = b ∧ x ∈ V) ∨ x = 0 := by
  unfold gr2 at h
  split_ifs at h with h1 h2
  · exact Or.inl ⟨h1, h⟩
  · exact Or.inr (Or.inl ⟨h2, h⟩)
  · exact Or.inr (Or.inr (by simpa using h))

lemma mem_gr2_a {R : Type} [Ring R] [Algebra k R] {a b : ℕ} {U V : Submodule k R} {x : R}
    (h : x ∈ U) : x ∈ gr2 a b U V a := by simp [gr2, h]

lemma mem_gr2_b {R : Type} [Ring R] [Algebra k R] {a b : ℕ} (hab : a ≠ b)
    {U V : Submodule k R} {x : R} (h : x ∈ V) : x ∈ gr2 a b U V b := by
  simp [gr2, hab.symm, h]

/-- An algebra concentrated in degree zero with zero differential. -/
abbrev conc0 (R : Type) [Ring R] [Algebra k R] : DGA k where
  carrier := R
  grade := gr2 0 1 ⊤ ⊥
  internal := gr2_internal (by decide) (by simp) (by simp)
  one_mem := mem_gr2_a Submodule.mem_top
  mul_mem := by
    intro p q x y hx hy
    rcases mem_gr2 hx with ⟨rfl, -⟩ | ⟨-, hx⟩ | rfl
    · rcases mem_gr2 hy with ⟨rfl, -⟩ | ⟨-, hy⟩ | rfl
      · exact mem_gr2_a Submodule.mem_top
      · rw [(Submodule.mem_bot k).1 hy, mul_zero]; exact zero_mem _
      · rw [mul_zero]; exact zero_mem _
    · rw [(Submodule.mem_bot k).1 hx, zero_mul]; exact zero_mem _
    · rw [zero_mul]; exact zero_mem _
  d := 0
  d_mem := by intro n x _; exact zero_mem _
  d_sq := by intro x; rfl
  leibniz := by intro p q x y _ _; simp

/-- The dual numbers with the nilpotent generator in degree two and zero differential. -/
abbrev dual2 (k : Type) [Field k] : DGA k where
  carrier := DualNumber k
  grade := gr2 0 2 (LinearMap.ker (TrivSqZeroExt.sndHom (R := k) (M := k)))
    (LinearMap.ker (TrivSqZeroExt.fstHom k k k).toLinearMap)
  internal := by
    refine gr2_internal (by decide) ?_ ?_
    · rw [Submodule.disjoint_def]
      intro x h1 h2
      simp only [LinearMap.mem_ker] at h1 h2
      exact TrivSqZeroExt.ext h2 h1
    · rw [eq_top_iff]
      intro x _
      have : x = TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr x.snd := by
        ext <;> simp
      rw [this]
      refine Submodule.add_mem_sup ?_ ?_ <;> simp [LinearMap.mem_ker]
  one_mem := mem_gr2_a (by simp [LinearMap.mem_ker])
  mul_mem := by
    intro p q x y hx hy
    rcases mem_gr2 hx with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | rfl
    · change TrivSqZeroExt.snd x = 0 at hx
      rcases mem_gr2 hy with ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | rfl
      · change TrivSqZeroExt.snd y = 0 at hy
        exact mem_gr2_a (show TrivSqZeroExt.snd (x * y) = 0 by simp [hx, hy])
      · change TrivSqZeroExt.fst y = 0 at hy
        exact mem_gr2_b (by decide) (show TrivSqZeroExt.fst (x * y) = 0 by simp [hy])
      · rw [mul_zero]; exact zero_mem _
    · change TrivSqZeroExt.fst x = 0 at hx
      rcases mem_gr2 hy with ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | rfl
      · change TrivSqZeroExt.snd y = 0 at hy
        exact mem_gr2_b (by decide) (show TrivSqZeroExt.fst (x * y) = 0 by simp [hx])
      · change TrivSqZeroExt.fst y = 0 at hy
        have : x * y = 0 := by ext <;> simp [hx, hy]
        rw [this]; exact zero_mem _
      · rw [mul_zero]; exact zero_mem _
    · rw [zero_mul]; exact zero_mem _
  d := 0
  d_mem := by intro n x _; exact zero_mem _
  d_sq := by intro x; rfl
  leibniz := by intro p q x y _ _; simp

lemma eps_ne : (TrivSqZeroExt.inr (1 : k) : DualNumber k) ≠ 0 := by
  intro h
  have := congrArg TrivSqZeroExt.snd h
  simp at this

lemma not_caseOne : ¬ CaseOne k := by
  rintro ⟨M, hW, hC⟩
  let _ := M
  let f : (conc0 (k := k) k) ⟶ conc0 (DualNumber k) :=
    ⟨Algebra.ofId k (DualNumber k), by
      intro n x hx
      rcases mem_gr2 hx with ⟨rfl, -⟩ | ⟨-, hx⟩ | rfl
      · exact mem_gr2_a Submodule.mem_top
      · rw [(Submodule.mem_bot k).1 hx, map_zero]; exact zero_mem _
      · rw [map_zero]; exact zero_mem _, fun x => by
        change Algebra.ofId k (DualNumber k) 0 = 0
        exact map_zero _⟩
  let h := MorphismProperty.factorizationData (cofibrations _) (trivialFibrations _) f
  have hi := (hC h.i).1 h.hi
  have hp := (hW h.p).1 h.hp.2
  have hfac := congrArg Hom.hom h.fac
  obtain ⟨x, hx0, -, hx⟩ := (hp 0).1 (TrivSqZeroExt.inr (1 : k))
    (mem_gr2_a Submodule.mem_top) rfl
  obtain ⟨z, -, rfl⟩ := hi 0 x hx0
  have hz : h.p.hom (h.i.hom z) = algebraMap k (DualNumber k) z := DFunLike.congr_fun hfac z
  rw [hz] at hx
  change _ ∈ (⊥ : Submodule k (DualNumber k)) at hx
  rw [Submodule.mem_bot] at hx
  have := congrArg TrivSqZeroExt.snd hx
  simp [TrivSqZeroExt.algebraMap_eq_inl] at this

lemma not_caseTwo : ¬ CaseTwo k := by
  rintro ⟨M, hW, hF⟩
  let _ := M
  have hid := (hF (𝟙 (dual2 k))).1 (mem_fibrations _)
  have hle := (hid 1 1).1
  have hmem : (TrivSqZeroExt.inr (1 : k) : DualNumber k) ∈ nextProducts (𝟙 (dual2 k)) 1 1 := by
    change _ ∈ products (𝟙 (dual2 k)) 2 0
    have h2 : (TrivSqZeroExt.inr (1 : k) : DualNumber k) ∈ image (𝟙 (dual2 k)) 2 :=
      ⟨TrivSqZeroExt.inr 1, mem_gr2_b (by decide) (by simp [LinearMap.mem_ker]), rfl⟩
    have h0 : (1 : DualNumber k) ∈ (dual2 k).grade 0 := (dual2 k).one_mem
    refine Submodule.subset_span ⟨⟨_, h2⟩, ⟨_, h0⟩, ?_⟩
    simp
  have hbot : products (𝟙 (dual2 k)) 1 1 ≤ ⊥ := by
    refine Submodule.span_le.2 ?_
    rintro z ⟨⟨b, hb⟩, ⟨x, hx⟩, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hb
    rcases mem_gr2 hw with ⟨h1, -⟩ | ⟨h1, -⟩ | rfl
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · simp
  have := hbot (hle hmem)
  exact eps_ne ((Submodule.mem_bot k).1 this)

theorem solution' : ∀ (k : Type) [Field k], ¬ CaseOne k ∧ ¬ CaseTwo k :=
  fun _ _ => ⟨not_caseOne, not_caseTwo⟩

end OMA.X186098

theorem OMA.solution : type_of% @OMA.S_mo_186098.main := OMA.X186098.solution'
