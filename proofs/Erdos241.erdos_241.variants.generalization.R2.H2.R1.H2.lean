import OMAReductions.R_Erdos241_erdos_241_variants_generalization_R2_H2_R1

/-! Bose–Chowla sets via discrete logarithms in a finite extension. -/

open Polynomial Finset

private theorem bose {K E : Type} [Field K] [Fintype K] [Field E] [Finite E]
    [Algebra K E] {r : ℕ} (hr : 2 ≤ r) (z : E) (hz : (minpoly K z).natDegree = r) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 (Nat.card E) ∧ A.card = Fintype.card K ∧
      ∀ s t : Multiset ℕ, s.card = r → t.card = r →
        (∀ x ∈ s, x ∈ A) → (∀ x ∈ t, x ∈ A) → s.sum = t.sum → s = t := by
  classical
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic Eˣ)
  have logs (a : K) : ∃ n : ℕ, n ∈ Icc 1 (Nat.card E) ∧
      (g : E) ^ n = z - algebraMap K E a := by
    have hn : z - algebraMap K E a ≠ 0 := by
      intro h
      have hd : minpoly K z ∣ X - C a := minpoly.dvd K z (by simpa using h)
      have hl := natDegree_le_of_dvd hd (X_sub_C_ne_zero a)
      rw [hz, natDegree_X_sub_C] at hl
      omega
    let u := Units.mk0 _ hn
    have hm : u / g ∈ Subgroup.zpowers g := by rw [hg]; trivial
    obtain ⟨i, hi, he⟩ := mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hm)
    have hb := (mem_range.mp hi).trans_le orderOf_le_card
    rw [Nat.card_units] at hb
    refine ⟨i + 1, mem_Icc.mpr (by omega), ?_⟩
    have hu : g ^ (i + 1) = u := by rw [pow_succ, he, div_mul_cancel]
    rw [← Units.val_pow_eq_pow_val, hu]
    rfl
  choose f hf he using logs
  have inj : Function.Injective f := by
    intro a b h
    apply (algebraMap K E).injective
    have hab : z - algebraMap K E a = z - algebraMap K E b := by rw [← he, ← he, h]
    exact sub_right_injective hab
  let d := Function.invFun f
  have back (n : ℕ) (hn : n ∈ univ.image f) : f (d n) = n := by
    obtain ⟨a, _, rfl⟩ := mem_image.mp hn
    exact congrArg f (Function.leftInverse_invFun inj a)
  refine ⟨univ.image f, image_subset_iff.mpr (fun a _ => hf a),
    (card_image_of_injective _ inj).trans (card_univ), ?_⟩
  let P (s : Multiset ℕ) := ((s.map d).map fun a => X - C a).prod
  have ev (s : Multiset ℕ) (hs : ∀ x ∈ s, x ∈ univ.image f) :
      aeval z (P s) = (g : E) ^ s.sum := by
    induction s using Multiset.induction_on with
    | empty => simp [P]
    | @cons n s ih =>
      have h := he (d n)
      rw [back n (hs n (by simp))] at h
      specialize ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
      simp only [P, Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub,
        aeval_X, aeval_C, Multiset.sum_cons, pow_add] at *
      rw [h, ih]
  have deg (s : Multiset ℕ) (hs : s.card = r) : (P s).IsMonicOfDegree r :=
    ⟨(natDegree_multiset_prod_X_sub_C_eq_card _).trans (by simpa using hs),
      monic_multiset_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)⟩
  intro s t hs ht ms mt eq
  have hp : P s = P t := by
    apply sub_eq_zero.mp
    by_contra hn
    have hd : minpoly K z ∣ P s - P t := minpoly.dvd K z (by
      rw [map_sub, ev s ms, ev t mt, eq, sub_self])
    have hl := natDegree_le_of_dvd hd hn
    rw [hz] at hl
    exact (IsMonicOfDegree.natDegree_sub_lt (by omega : r ≠ 0) (deg s hs) (deg t ht)).not_ge hl
  have hm := congrArg Polynomial.roots hp
  simp only [P, roots_multiset_prod_X_sub_C] at hm
  have recover (u : Multiset ℕ) (hu : ∀ x ∈ u, x ∈ univ.image f) :
      (u.map d).map f = u := by
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl (fun x hx => back x (hu x hx))).trans (Multiset.map_id _)
  rw [← recover s ms, hm, recover t mt]

theorem OMA.solution : OMA.R_Erdos241_erdos_241_variants_generalization_R2_H2_R1.H2 := by
  intro r hr p hp
  let _ : Fact p.Prime := ⟨hp⟩
  have hn : r ≠ 0 := by omega
  obtain ⟨z, hz⟩ := Field.exists_primitive_element_of_finite_top (ZMod p) (GaloisField p r)
  have hd := (Field.primitive_element_iff_minpoly_natDegree_eq (ZMod p) z).mp hz
  rw [GaloisField.finrank p hn] at hd
  simpa only [GaloisField.card p r hn, ZMod.card] using bose hr z hd
