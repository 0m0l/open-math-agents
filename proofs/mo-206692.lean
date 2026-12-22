import OMAStatements.S_mo_206692
import Mathlib

open nonZeroDivisors

theorem OMA.solution : type_of% @OMA.S_mo_206692.main := by
  intro A F _ _ _ _ _ s hs hmax
  classical
  let S : Submonoid A :=
    { carrier := {b | ∀ m ∈ s, b ∉ m}
      one_mem' := fun m hm => (Ideal.ne_top_iff_one m).mp (hmax m hm).ne_top
      mul_mem' := fun ha hb m hm hab =>
        ((hmax m hm).isPrime.mem_or_mem hab).elim (ha m hm) (hb m hm) }
  obtain ⟨m₀, hm₀⟩ := hs
  have hS : S ≤ A⁰ := by
    intro b hb
    refine mem_nonZeroDivisors_iff_ne_zero.mpr ?_
    rintro rfl
    exact hb m₀ hm₀ (m₀.zero_mem)
  let R := Localization.subalgebra.ofField F S hS
  let e (i : s) : Ideal R := i.val.map (algebraMap A R)
  have disjoint_mem (i : s) : Disjoint (S : Set A) (i.val : Set A) :=
    Set.disjoint_left.mpr fun _ hb hbi => hb i.val i.property hbi
  have contract (i : s) : (e i).under A = i.val :=
    IsLocalization.under_map_of_isPrime_disjoint S R
      (hmax i.val i.property).isPrime (disjoint_mem i)
  have proper (i : s) : e i ≠ ⊤ :=
    (IsLocalization.map_algebraMap_ne_top_iff_disjoint S R i.val).mpr (disjoint_mem i)
  have maximal (i : s) : (e i).IsMaximal := by
    refine Ideal.isMaximal_def.mpr ⟨proper i, fun J hlt => ?_⟩
    by_contra hJ
    have hproper : J.under A ≠ ⊤ := Ideal.comap_ne_top _ hJ
    have hle : i.val ≤ J.under A := by
      rw [← contract i]
      exact Ideal.comap_mono hlt.le
    have heq : i.val = J.under A := (hmax i.val i.property).eq_of_le hproper hle
    exact hlt.ne ((IsLocalization.orderEmbedding S R).injective ((contract i).trans heq))
  refine ⟨R, e, ?_, ?_, ?_, contract⟩
  · intro x
    change (∃ (a b : A) (_ : ∀ m ∈ s, b ∉ m),
      x = algebraMap A F a * (algebraMap A F b)⁻¹) ↔ _
    simp only [div_eq_mul_inv, exists_prop]
  · intro i j hij
    exact Subtype.ext ((contract i).symm.trans ((congrArg (Ideal.under A) hij).trans (contract j)))
  · intro M
    constructor
    · intro hM
      have hd := (IsLocalization.disjoint_under_iff S R M).mpr hM.ne_top
      have hcover : ((M.under A : Ideal A) : Set A) ⊆ ⋃ m ∈ (s : Set (Ideal A)), (m : Set A) := by
        intro b hb
        simp only [Set.mem_iUnion, SetLike.mem_coe]
        by_contra hn
        have hbS : b ∈ S := fun m hm hbm => hn ⟨m, hm, hbm⟩
        exact Set.disjoint_left.mp hd hbS hb
      obtain ⟨m, hm, hle⟩ :=
        (Ideal.subset_union_prime (s := s) (f := id) m₀ m₀
          (fun m hm _ _ => (hmax m hm).isPrime)).mp hcover
      refine ⟨⟨m, hm⟩, (hM.eq_of_le (proper ⟨m, hm⟩) ?_).symm⟩
      apply (IsLocalization.under_le_under_iff S R).mp
      rwa [contract]
    · rintro ⟨i, rfl⟩
      exact maximal i
