import OMAStatements.S_mo_508133

open OMA.S_mo_508133

namespace OMA.P_mo_508133
open AddMonoidAlgebra

lemma weight (p : ℤ × ℕ) : wt p = 2 * p.1 + (p.2 : ℤ) := rfl

lemma shift_coeff (q p : ℤ × ℕ) (a : A) :
    (a * single q 1).coeff (p + q) = a.coeff p := by simp

lemma shift_grade (q : ℤ × ℕ) (e : ℤ) (a : A) :
    a ∈ gr e ↔ a * single q 1 ∈ gr (e + wt q) := by
  constructor
  · intro ha
    exact SetLike.mul_mem_graded (A := gr) ha (single_mem_gradeBy wt q 1)
  · intro ha
    change ∀ p, p ∈ a.coeff.support → wt p = e
    intro p hp
    have hp' : p + q ∈ (a * single q 1).coeff.support := by
      rwa [Finsupp.mem_support_iff, shift_coeff, ← Finsupp.mem_support_iff]
    change ∀ p, p ∈ (a * single q 1).coeff.support → wt p = e + wt q at ha
    have h := ha (p + q) hp'
    rw [map_add] at h
    omega

lemma shift_inj (q : ℤ × ℕ) :
    Function.Injective (fun a : A => a * single q 1) := by
  intro a b h
  apply coeff_injective
  ext p
  have eq := congrArg (fun x : A => x.coeff (p + q)) h
  simpa only [shift_coeff] using eq

lemma shift_surj (q : ℤ × ℕ) (b : A)
    (h : ∀ p ∈ b.coeff.support, q.2 ≤ p.2) :
    ∃ a : A, a * single q 1 = b := by
  classical
  have hi : Function.Injective (fun p : ℤ × ℕ => p + q) :=
    fun _ _ h => add_right_cancel h
  let a : A := ofCoeff (Finsupp.comapDomain (fun p => p + q) b.coeff hi.injOn)
  refine ⟨a, ?_⟩
  apply coeff_injective
  ext p
  by_cases hp : ∃ t : ℤ × ℕ, t + q = p
  · obtain ⟨t, rfl⟩ := hp
    rw [shift_coeff]
    rfl
  · rw [coeff_mul_single_of_forall_add_ne 1 a (fun t ht => hp ⟨t, ht⟩)]
    symm
    apply Finsupp.notMem_support_iff.mp
    intro hs
    apply hp
    refine ⟨(p.1 - q.1, p.2 - q.2), ?_⟩
    exact Prod.ext (by simp) (Nat.sub_add_cancel (h p hs))

end OMA.P_mo_508133

open OMA.P_mo_508133 AddMonoidAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_508133.main := by
  classical
  intro m
  constructor
  · let q : ℤ × ℕ := (m / 2, (m % 2).toNat)
    have hq : wt q = m := by
      rw [weight]
      dsimp [q]
      omega
    refine ⟨fun a => a * single q 1, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro a ha
      change a ∈ gr 0 at ha
      change a * single q 1 ∈ gr m
      simpa only [zero_add, hq] using (shift_grade q 0 a).mp ha
    · intro a _ b _ hab
      exact shift_inj q hab
    · intro b hb
      change b ∈ gr m at hb
      have hs : ∀ p ∈ b.coeff.support, q.2 ≤ p.2 := by
        intro p hp
        change ∀ p, p ∈ b.coeff.support → wt p = m at hb
        have he := hb p hp
        rw [weight] at he
        dsimp [q]
        omega
      obtain ⟨a, ha⟩ := shift_surj q b hs
      refine ⟨a, (shift_grade q 0 a).mpr ?_, ha⟩
      simpa only [ha, zero_add, hq] using hb
    · intro a _ b _
      exact add_mul _ _ _
    · intro r _ a _
      exact mul_assoc _ _ _
  · constructor
    · rintro ⟨φ, hφ⟩
      have h1 : φ 1 ∈ gr m := by
        simpa only [zero_add] using (hφ 0 1).mp (SetLike.one_mem_graded gr)
      obtain ⟨b, hb⟩ := φ.surjective 1
      have he : b * φ 1 = 1 := by
        calc
          b * φ 1 = b • φ 1 := rfl
          _ = φ (b • 1) := (φ.map_smul b 1).symm
          _ = 1 := by simpa using hb
      have hs : (0 : ℤ × ℕ) ∈ (b * φ 1).coeff.support := by
        rw [he, Finsupp.mem_support_iff, coeff_one_zero]
        exact one_ne_zero
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.mem_add.mp (support_coeff_mul_subset b (φ 1) hs)
      change ∀ p, p ∈ (φ 1).coeff.support → wt p = m at h1
      have hw := h1 q hq
      rw [weight] at hw
      have hn : p.2 + q.2 = 0 := congrArg Prod.snd hpq
      refine ⟨q.1, ?_⟩
      omega
    · rintro ⟨k, hk⟩
      let q : ℤ × ℕ := (k, 0)
      let u : Aˣ :=
        { val := single q 1
          inv := single (-k, 0) 1
          val_inv := by simp [q, Prod.mk_add_mk]; rfl
          inv_val := by simp [q, Prod.mk_add_mk]; rfl }
      refine ⟨u.mulRightLinearEquiv A, fun e a => ?_⟩
      have hq : wt q = m := by rw [weight, hk]; dsimp [q]; omega
      change a ∈ gr e ↔ a * single q 1 ∈ gr (e + m)
      rw [← hq]
      exact shift_grade q e a
