import OMAReductions.R_Erdos241_erdos_241_R2_H2_R2

/-! Bose–Chowla sets from a cubic finite field. -/

open Polynomial IntermediateField Finset

private lemma liftSum {K : Type} (f : K → ℕ) (s : Multiset ℕ)
    (h : ∀ x ∈ s, ∃ a, f a = x) : ∃ t : Multiset K, t.map f = s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, rfl⟩
  | cons x s ih =>
    obtain ⟨a,rfl⟩ := h x (by simp)
    obtain ⟨t,rfl⟩ := ih fun y hy => h y (by simp [hy])
    exact ⟨a ::ₘ t, by simp⟩

private lemma triple {K E : Type} [Field K] [Field E] [Algebra K E]
    (g : E) (d : (minpoly K g).natDegree = 3)
    (f : K → ℕ) (hf : ∀ a, g ^ f a = g - algebraMap K E a)
    (s t : Multiset K) (hs : s.card = 3) (ht : t.card = 3)
    (he : (s.map f).sum = (t.map f).sum) : s = t := by
  let P := fun u : Multiset K => (u.map fun a => X - C a).prod
  have deg (u : Multiset K) : IsMonicOfDegree (P u) u.card := by
    induction u using Multiset.induction_on with
    | empty => simp [P]
    | cons a u ih =>
      simpa [P, add_comm] using (isMonicOfDegree_X_sub_one a).mul ih
  have ev (u : Multiset K) : aeval g (P u) = g ^ (u.map f).sum := by
    induction u using Multiset.induction_on with
    | empty => simp [P]
    | cons a u ih =>
      simp only [P, Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub,
        aeval_X, aeval_C, Multiset.sum_cons, pow_add, hf]
      rw [show aeval g (P u) = _ from ih]
  have eq : P s - P t = 0 := by
    by_contra hn
    have b := natDegree_le_of_dvd (minpoly.dvd K g
      (show aeval g (P s - P t) = 0 by rw [map_sub, ev, ev, he, sub_self])) hn
    rw [d] at b
    exact (IsMonicOfDegree.natDegree_sub_lt (by decide : 3 ≠ 0)
      (hs ▸ deg s) (ht ▸ deg t)).not_ge b
  simpa [P, roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots (sub_eq_zero.mp eq)

theorem OMA.solution : OMA.R_Erdos241_erdos_241_R2_H2_R2.H2 := by
  classical
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  let E := GaloisField p 3
  let K := ZMod p
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  have top : K⟮(g : E)⟯ = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    by_cases hx : x = 0
    · exact hx.symm ▸ zero_mem _
    obtain ⟨n,_,hn⟩ := mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp
      (hg (Units.mk0 x hx)))
    have e : (g : E) ^ n = x := by simpa using congrArg Units.val hn
    rw [← e]
    exact pow_mem (mem_adjoin_simple_self K _) _
  have d : (minpoly K (g : E)).natDegree = 3 := by
    rw [← adjoin.finrank (Algebra.IsIntegral.isIntegral _), top, finrank_top']
    exact GaloisField.finrank p (by decide)
  have ex (a : K) : ∃ n : ℕ, n ∈ Icc 1 (p^3) ∧
      (g : E) ^ n = (g : E) - algebraMap K E a := by
    have nz : (g : E) - algebraMap K E a ≠ 0 := by
      intro e
      have h : (minpoly K (g : E)).natDegree = 1 :=
        minpoly.natDegree_eq_one_iff.mpr ⟨a,(sub_eq_zero.mp e).symm⟩
      omega
    obtain ⟨n,hn,he⟩ := mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp
      (hg (Units.mk0 _ nz / g)))
    refine ⟨n+1, mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
    · have b : orderOf g ≤ Nat.card Eˣ := orderOf_le_card
      rw [Nat.card_units, GaloisField.card p 3 (by decide)] at b
      exact (mem_range.mp hn).trans_le (b.trans (Nat.sub_le _ _))
    · simpa using congrArg Units.val (show g ^ (n+1) = Units.mk0 _ nz by
        rw [pow_succ, he, div_mul_cancel])
  choose f bound hf using ex
  refine ⟨univ.image f, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨a,_,rfl⟩ := mem_image.mp hn
    exact bound a
  · intro u v hu hv h k e
    obtain ⟨s,rfl⟩ := liftSum f u (by simpa using h)
    obtain ⟨t,rfl⟩ := liftSum f v (by simpa using k)
    exact congrArg (Multiset.map f) (triple _ d f hf s t
      (by simpa using hu) (by simpa using hv) e)
  · have inj : Function.Injective f := by
      intro a b hab
      have h := hf a
      rw [hab, hf] at h
      exact (algebraMap K E).injective (sub_right_inj.mp h.symm)
    rw [card_image_of_injective _ inj, card_univ, ZMod.card]
