import OMAStatements.S_arxiv_2507_13154
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_13154.main := by
  intro A _ _ _ _
  have key : Function.Bijective (fun x : A => x + x) ↔ Odd (Fintype.card A) := by
    constructor
    · intro hb
      by_contra hodd
      rw [Nat.not_odd_iff_even, even_iff_two_dvd] at hodd
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card 2 hodd
      have h1 : x + x = 0 := by
        rw [← two_nsmul, ← hx, addOrderOf_nsmul_eq_zero]
      have h2 : x = 0 := hb.1 (by simp only [h1, add_zero])
      rw [h2, addOrderOf_zero] at hx
      exact absurd hx (by norm_num)
    · intro hodd
      rw [← Finite.injective_iff_bijective]
      intro x y hxy
      simp only at hxy
      have h1 : 2 • (x - y) = 0 := by
        rw [two_nsmul, sub_add_sub_comm, hxy, sub_self]
      have h2 : addOrderOf (x - y) ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h1
      have h3 : addOrderOf (x - y) ∣ Fintype.card A := addOrderOf_dvd_card
      have h4 : addOrderOf (x - y) ∣ Nat.gcd 2 (Fintype.card A) := Nat.dvd_gcd h2 h3
      have h5 : Nat.gcd 2 (Fintype.card A) = 1 := by
        exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2
          (by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd])
      rw [h5, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at h4
      exact sub_eq_zero.1 h4
  refine ⟨key, fun hodd => ?_⟩
  have hb := key.2 hodd
  have hm : Measurable (fun x : A => x + x) := Measurable.of_discrete
  refine ⟨hm, ?_⟩
  ext s hs
  rw [MeasureTheory.Measure.map_apply hm hs, MeasureTheory.Measure.count_apply (hs.preimage hm), MeasureTheory.Measure.count_apply hs]
  conv_rhs => rw [← Set.image_preimage_eq s hb.2]
  rw [hb.1.encard_image]
