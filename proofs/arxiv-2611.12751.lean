import OMAStatements.S_arxiv_2611_12751

open OMA.S_arxiv_2611_12751
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_12751.main := by
  intro V _ _ m c d I J I' J' hIm hJI hI'I hJ'J _ hz hd
  have mono : ∀ {A D L K : Finset V}, A ⊆ D → L ⊆ K → B d D K ≤ B d A L := by
    intro A D L K hAD hLK x hx
    exact ⟨fun i hi => hx.1 i (hAD hi), fun j hj => hx.2 j (hLK hj)⟩
  have split : ∀ L : Finset V, L ⊆ J →
      C c (J \ L) ≤ B d I L ∧
      C c (J \ L) ⊔ B d I J = B d I L ∧
      Disjoint (C c (J \ L)) (B d I J) := by
    intro L hL
    let K := J \ L
    change C c K ≤ B d I L ∧ C c K ⊔ B d I J = B d I L ∧
      Disjoint (C c K) (B d I J)
    have hK : K ⊆ J := fun _ hj => (Finset.mem_sdiff.mp hj).1
    have delta : ∀ i ∈ J, ∀ j ∈ K, d i (c j) = if i = j then 1 else 0 :=
      fun i hi j hj => hd i (hIm (hJI hi)) j (hIm (hJI (hK hj)))
    have gen : ∀ j ∈ K, c j ∈ C c K :=
      fun j hj => Submodule.subset_span ⟨j, hj, rfl⟩
    have leB : C c K ≤ B d I L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      refine ⟨fun i hi => hz i hi j (hJI (hK hj)), fun i hi => ?_⟩
      have hne : i ≠ j := fun e => (Finset.mem_sdiff.mp hj).2 (e ▸ hi)
      simp [delta i (hL hi) j hj, hne]
    let P : (V → ℤ) →ₗ[ℤ] (V → ℤ) := ∑ j ∈ K, (d j).smulRight (c j)
    have proj (x : V → ℤ) : P x = ∑ j ∈ K, d j x • c j := by
      simp [P, LinearMap.sum_apply, LinearMap.smulRight_apply]
    have eval (x : V → ℤ) (i : V) (hi : i ∈ K) : d i (P x) = d i x := by
      rw [proj, map_sum]
      rw [Finset.sum_eq_single i]
      · rw [map_smul, delta i (hK hi) i hi]
        simp
      · intro j hj hji
        rw [map_smul, delta i (hK hi) j hj, if_neg (Ne.symm hji), smul_zero]
      · exact fun hn => (hn hi).elim
    refine ⟨leB, le_antisymm (sup_le leB (mono (fun _ h => h) hL)) ?_, ?_⟩
    · intro x hx
      have hPx : P x ∈ C c K := by
        rw [proj]
        exact Submodule.sum_mem _ (fun j hj => Submodule.smul_mem _ _ (gen j hj))
      have hr := sub_mem hx (leB hPx)
      have hrest : x - P x ∈ B d I J := by
        refine ⟨hr.1, fun i hi => ?_⟩
        by_cases hiL : i ∈ L
        · exact hr.2 i hiL
        · rw [map_sub, eval x i (Finset.mem_sdiff.mpr ⟨hi, hiL⟩), sub_self]
      exact Submodule.mem_sup.mpr ⟨P x, hPx, x - P x, hrest, by abel⟩
    · apply Submodule.disjoint_def.mpr
      intro x hx hxB
      have fixed : ∀ x ∈ C c K, P x = x := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨j, hj, rfl⟩ := hy
          rw [proj, Finset.sum_eq_single j]
          · simp [delta j (hK hj) j hj]
          · intro i hi hij
            simp [delta i (hK hi) j hj, hij]
          · exact fun hn => (hn hj).elim
        | zero => exact map_zero P
        | add x y _ _ hx hy => rw [map_add, hx, hy]
        | smul a x _ hx => rw [map_smul, hx]
      have vanish : P x = 0 := by
        rw [proj]
        exact Finset.sum_eq_zero (fun j hj => by rw [hxB.2 j (hK hj), zero_smul])
      exact (fixed x hx).symm.trans vanish
  obtain ⟨h₁, h₂, h₃⟩ := split ∅ (Finset.empty_subset J)
  rw [Finset.sdiff_empty] at h₁ h₂ h₃
  obtain ⟨_, h₄, h₅⟩ := split J' hJ'J
  refine ⟨h₁, h₂, h₃, mono hI'I hJ'J, h₄, h₅, ?_⟩
  apply le_antisymm
  · intro x hx
    exact ⟨hx.2.1, hx.1.2⟩
  · exact le_inf (mono hI'I (fun _ h => h)) (mono (fun _ h => h) (Finset.empty_subset J'))
