import OMAStatements.S_arxiv_2401_01315
import Mathlib

theorem OMA.aut_1315 (K : Type) [Group K] [Finite K] :
    Finite (MulAut K) ∧ Nat.card (MulAut K) ≤ (Nat.card K - 1).factorial := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  have hp : ∀ σ : MulAut K, ∀ k : K, σ k ≠ 1 ↔ k ≠ 1 := fun σ k => by simp
  let e : MulAut K → Equiv.Perm {k : K // k ≠ 1} := fun σ =>
    Equiv.Perm.subtypePerm σ.toEquiv (fun k => hp σ k)
  have he : Function.Injective e := by
    intro σ τ h
    ext k
    by_cases hk : k = 1
    · subst hk; simp
    · have := congrArg (fun p : Equiv.Perm {k : K // k ≠ 1} => (p ⟨k, hk⟩ : K)) h
      simpa [e] using this
  haveI : Finite (MulAut K) := Finite.of_injective e he
  refine ⟨inferInstance, ?_⟩
  calc Nat.card (MulAut K) ≤ Nat.card (Equiv.Perm {k : K // k ≠ 1}) :=
        Nat.card_le_card_of_injective e he
    _ = (Nat.card {k : K // k ≠ 1}).factorial := Nat.card_perm
    _ = (Nat.card K - 1).factorial := by
        congr 1
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
          Fintype.card_subtype_eq]

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_01315.main := by
  intro F G H _ _ _ _ ι φ hφ hker n i hS
  obtain ⟨S, hSi, hSn⟩ := hS
  let C := Subgroup.centralizer (φ.ker : Set G)
  refine ⟨S.comap φ ⊓ C, ?_, ?_⟩
  · have h1 := Subgroup.index_inf_le (H := S.comap φ) (K := C)
    rw [Subgroup.index_comap_of_surjective (H := S) hφ, hSi] at h1
    refine h1.trans (Nat.mul_le_mul_left _ ?_)
    have hCker : C = (MulAut.conjNormal (H := φ.ker)).ker := by
      ext g
      simp only [MonoidHom.mem_ker, C, Subgroup.mem_centralizer_iff]
      constructor
      · intro hg
        ext k
        simp only [MulAut.conjNormal_apply, MulAut.one_apply]
        rw [← hg k k.2]; group
      · intro hg h hh
        have := congrArg (fun σ : MulAut φ.ker => ((σ ⟨h, hh⟩ : φ.ker) : G)) hg
        simp only [MulAut.conjNormal_apply, MulAut.one_apply] at this
        rw [mul_inv_eq_iff_eq_mul] at this
        exact this.symm
    rw [hCker, Subgroup.index_ker]
    haveI : Finite φ.ker := by
      rw [← hker]
      exact Finite.of_surjective _ ι.rangeRestrict_surjective
    have hcard : Nat.card φ.ker ≤ Nat.card F := by
      rw [← hker]
      exact Nat.card_le_card_of_surjective _ ι.rangeRestrict_surjective
    obtain ⟨hfin, hle⟩ := OMA.aut_1315 φ.ker
    calc Nat.card (MulAut.conjNormal (H := φ.ker)).range ≤ Nat.card (MulAut φ.ker) :=
          Nat.card_le_card_of_injective _ Subtype.val_injective
      _ ≤ (Nat.card φ.ker - 1).factorial := hle
      _ ≤ (Nat.card F - 1).factorial := Nat.factorial_le (Nat.sub_le_sub_right hcard 1)
  · set T := S.comap φ ⊓ C with hT
    let f : T →* S := (φ.comp T.subtype).codRestrict S (fun t => t.2.1)
    have hmap := map_derivedSeries_le_derivedSeries f n
    rw [hSn] at hmap
    have hK : ∀ d ∈ derivedSeries T n, φ (d : G) = 1 := by
      intro d hd
      have : f d ∈ (⊥ : Subgroup S) := hmap ⟨d, hd, rfl⟩
      rw [Subgroup.mem_bot] at this
      have h3 : φ (d : G) = ((f d : S) : H) := rfl
      rw [h3, this]
      rfl
    rw [derivedSeries_succ, eq_bot_iff, Subgroup.commutator_le]
    intro d hd e he
    rw [Subgroup.mem_bot]
    have hdK : (d : G) ∈ φ.ker := hK d hd
    have hcomm : (d : G) * e = e * d := (e.2.2 : (e : G) ∈ C) d hdK
    apply Subtype.ext
    simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv, OneMemClass.coe_one]
    rw [hcomm]; group
