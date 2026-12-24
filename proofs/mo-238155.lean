import OMAStatements.S_mo_238155
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_238155.Sol7
open OMA.S_mo_238155

theorem idem_nil_zero {R : Type*} [Ring R] (e : R) (h : e * e = e) (hn : IsNilpotent e) :
    e = 0 := by
  obtain ⟨n, hn⟩ := hn
  have hid : IsIdempotentElem e := h
  rcases n with _ | n
  · simp at hn
    exact (subsingleton_of_zero_eq_one hn.symm).elim _ _
  · rwa [hid.pow_succ_eq] at hn

theorem partA {R S : Type*} [Ring R] [Ring S] (q : R →+* S)
    {ι : Type*} (s : Finset ι) (p : ι → R) (h : CompleteAt s p 1) :
      CompleteAt s (fun i => q (p i)) 1 ∧
      (∃ t : Finset ι, (∀ i, i ∈ t ↔ i ∈ s ∧ q (p i) ≠ 0) ∧
        CompleteAt t (fun i => q (p i)) 1 ∧ t.card ≤ s.card) := by
  classical
  obtain ⟨h1, h2, h3⟩ := h
  have hA : CompleteAt s (fun i => q (p i)) 1 := by
    refine ⟨fun i hi => by rw [← map_mul, h1 i hi], fun i hi j hj hij => by
      rw [← map_mul, h2 i hi j hj hij, map_zero], ?_⟩
    rw [← map_sum, h3, map_one]
  refine ⟨hA, s.filter (fun i => q (p i) ≠ 0), fun i => by simp, ?_, Finset.card_filter_le _ _⟩
  obtain ⟨k1, k2, k3⟩ := hA
  refine ⟨fun i hi => k1 i (Finset.mem_filter.1 hi).1,
    fun i hi j hj hij => k2 i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1 hij, ?_⟩
  rw [Finset.sum_filter_ne_zero]; exact k3

theorem liftB {R S : Type*} [Ring R] [Ring S] (q : R →+* S) (hs : Function.Surjective q)
    (hn : NilKernel q) {ι : Type*} (s : Finset ι) (p : ι → S) (h : CompleteAt s p 1) :
    ∃ a : ι → R, CompleteAt s a 1 ∧ ∀ i ∈ s, q (a i) = p i := by
  classical
  obtain ⟨h1, h2, h3⟩ := h
  have hc : CompleteOrthogonalIdempotents (fun i : s => p i) := by
    refine ⟨⟨fun i => h1 i i.2, fun i j hij => h2 i i.2 j j.2 (fun e => hij (Subtype.ext e))⟩, ?_⟩
    rw [Finset.sum_coe_sort s p]; exact h3
  obtain ⟨e', he', hq⟩ := CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker q
    (fun x hx => hn x hx) hc (fun i => hs _)
  refine ⟨fun i => if hi : i ∈ s then e' ⟨i, hi⟩ else 0, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i hi; simp only [hi, dite_true]; exact he'.idem _
  · intro i hi j hj hij; simp only [hi, hj, dite_true]
    exact he'.ortho (fun e => hij (congrArg Subtype.val e))
  · rw [← Finset.sum_coe_sort s]
    simp only [Finset.coe_mem, dite_true]
    exact he'.complete
  · intro i hi; simp only [hi, dite_true]; exact congrFun hq ⟨i, hi⟩

theorem partB {R S : Type*} [Ring R] [Ring S] (q : R →+* S)
      (hs : Function.Surjective q) (hn : NilKernel q) :
      (∀ e : R, e * e = e →
        (q e = 0 ↔ e = 0) ∧ (NoFurtherSplit (q e) ↔ NoFurtherSplit e)) ∧
      (∀ (ι : Type*) (s : Finset ι),
        (∃ p : ι → R, CompleteAt s p 1 ∧ ∀ i ∈ s, p i ≠ 0) ↔
        (∃ p : ι → S, CompleteAt s p 1 ∧ ∀ i ∈ s, p i ≠ 0)) ∧
      (∀ (ι : Type*) (s : Finset ι) (p : ι → S), CompleteAt s p 1 →
        ∃ a : ι → R, CompleteAt s a 1 ∧ ∀ i ∈ s, q (a i) = p i) := by
  have z : ∀ e : R, e * e = e → q e = 0 → e = 0 := fun e he h0 => idem_nil_zero e he (hn e h0)
  refine ⟨fun e he => ⟨⟨z e he, fun h => by rw [h, map_zero]⟩, ⟨fun hq a ha hsa => ?_,
    fun hR b hb hsb => ?_⟩⟩, fun ι s => ⟨?_, ?_⟩, fun ι s p h => liftB q hs hn s p h⟩
  · have hqa : q a * q a = q a := by rw [← map_mul, ha]
    rcases hq (q a) hqa ⟨by rw [← map_mul, hsa.1], by rw [← map_mul, hsa.2]⟩ with h0 | h1
    · exact Or.inl (z a ha h0)
    · right
      have hea : (e - a) * (e - a) = e - a := by
        simp only [sub_mul, mul_sub, he, hsa.1, hsa.2, ha]; abel
      have := z _ hea (by rw [map_sub, h1, sub_self])
      exact (sub_eq_zero.1 this).symm
  · have hi : IsIdempotentElem (1 - e) := IsIdempotentElem.one_sub he
    obtain ⟨a, ha, hqa, h1, h2⟩ := exists_isIdempotentElem_mul_eq_zero_of_ker_isNilpotent q
      (fun x hx => hn x hx) b (hs b) hb (1 - e) hi
      (by rw [map_sub, map_one, mul_sub, mul_one, hsb.2, sub_self])
      (by rw [map_sub, map_one, sub_mul, one_mul, hsb.1, sub_self])
    have hsa : Supported e a := by
      constructor
      · rw [sub_mul, one_mul, sub_eq_zero] at h2; exact h2.symm
      · rw [mul_sub, mul_one, sub_eq_zero] at h1; exact h1.symm
    rcases hR a ha hsa with h0 | h0
    · left; rw [← hqa, h0, map_zero]
    · right; rw [← hqa, h0]
  · rintro ⟨p, hp, hne⟩
    refine ⟨fun i => q (p i), (partA q s p hp).1, fun i hi h0 => hne i hi ?_⟩
    exact z _ (hp.1 i hi) h0
  · rintro ⟨p, hp, hne⟩
    obtain ⟨a, ha, hqa⟩ := liftB q hs hn s p hp
    exact ⟨a, ha, fun i hi h0 => hne i hi (by rw [← hqa i hi, h0, map_zero])⟩

universe u v w

theorem sol : type_of% @OMA.S_mo_238155.main.{u, v, w} := by
  refine ⟨fun R S _ _ q ι s p h => partA q s p h, fun R S _ _ q hs hn => partB q hs hn, ?_⟩
  refine ⟨(1 / 2, 1 / 2), (1 / 2, -(1 / 2)), rfl, rfl, ?_⟩
  simp only [compose, ne_eq, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, Prod.mk_add_mk]
  norm_num

end OMA.S_mo_238155.Sol7

theorem OMA.solution : type_of% @OMA.S_mo_238155.main := OMA.S_mo_238155.Sol7.sol
