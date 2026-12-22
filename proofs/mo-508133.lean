import OMAStatements.S_mo_508133

open OMA.S_mo_508133

namespace OMA.S_mo_508133

lemma gr_mul {d e : ℤ} {a b : A} (ha : a ∈ gr d) (hb : b ∈ gr e) : a * b ∈ gr (d + e) :=
  SetLike.mul_mem_graded ha hb

lemma single_mem_gr (p : ℤ × ℕ) (c : ℂ) : AddMonoidAlgebra.single p c ∈ gr (wt p) :=
  AddMonoidAlgebra.single_mem_gradeBy _ _ _

lemma single_ne (p : ℤ × ℕ) : (AddMonoidAlgebra.single p (1 : ℂ) : A) ≠ 0 := by
  intro h
  have h2 := congrArg (fun x : A => x.coeff p) h
  simp [AddMonoidAlgebra.coeff_single] at h2

lemma wt_apply (p : ℤ × ℕ) : wt p = 2 * p.1 + (p.2 : ℤ) := rfl

lemma exists_pre (u0 : ℤ × ℕ) (b : A) (hb : b ∈ gr (wt u0))
    (hle : ∀ p ∈ b.coeff.support, u0.2 ≤ p.2) :
    ∃ a ∈ gr 0, (AddMonoidAlgebra.single u0 (1 : ℂ) : A) * a = b := by
  refine ⟨b.coeff.sum fun p c => AddMonoidAlgebra.single ((p.1 - u0.1, p.2 - u0.2) : ℤ × ℕ) c, ?_, ?_⟩
  · refine Submodule.sum_mem _ ?_
    intro p hp
    have h1 := single_mem_gr ((p.1 - u0.1, p.2 - u0.2) : ℤ × ℕ) (b.coeff p)
    have h2 : wt ((p.1 - u0.1, p.2 - u0.2) : ℤ × ℕ) = 0 := by
      have h3 := hb p hp
      have h4 := hle p hp
      rw [wt_apply, wt_apply] at h3
      rw [wt_apply]
      push_cast [Nat.cast_sub h4]
      omega
    rwa [h2] at h1
  · conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single b]
    unfold Finsupp.sum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro p hp
    have h4 := hle p hp
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1
    ext
    · simp
    · simp [Nat.add_sub_cancel' h4]

lemma part_one (m : ℤ) :
    ∃ ψ : A → A, Set.BijOn ψ (gr 0 : Set A) (gr m : Set A) ∧
      (∀ a ∈ gr 0, ∀ b ∈ gr 0, ψ (a + b) = ψ a + ψ b) ∧
      (∀ r ∈ gr 0, ∀ a ∈ gr 0, ψ (r * a) = r * ψ a) := by
  obtain ⟨u0, hu0, hpar⟩ : ∃ u0 : ℤ × ℕ, wt u0 = m ∧ (∀ b : A, b ∈ gr m → ∀ p ∈ b.coeff.support, u0.2 ≤ p.2) := by
    rcases Int.even_or_odd' m with ⟨k, hk | hk⟩
    · refine ⟨(k, 0), ?_, ?_⟩
      · rw [wt_apply]; simp [hk]
      · intro b _ p _; exact Nat.zero_le _
    · refine ⟨(k, 1), ?_, ?_⟩
      · rw [wt_apply]; simp [hk]
      · intro b hb p hp
        have h3 := hb p hp
        rw [wt_apply] at h3
        simp only
        omega
  subst hu0
  refine ⟨fun a => AddMonoidAlgebra.single u0 (1 : ℂ) * a, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a ha
    have := gr_mul (single_mem_gr u0 (1 : ℂ)) ha
    simpa using this
  · intro a _ b _ hab
    exact mul_left_cancel₀ (single_ne u0) hab
  · intro b hb
    obtain ⟨a, ha, hab⟩ := exists_pre u0 b hb (hpar b hb)
    exact ⟨a, ha, hab⟩
  · intro a _ b _
    exact mul_add _ _ _
  · intro r _ a _
    ring

/-- evaluation at `y = 0`. -/
noncomputable def ev : A →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (ℤ × ℕ)
    { toFun := fun p => if (Multiplicative.toAdd p).2 = 0 then 1 else 0
      map_one' := by simp
      map_mul' := by
        intro p q
        simp only [toAdd_mul, Prod.snd_add, Nat.add_eq_zero_iff]
        by_cases h1 : (Multiplicative.toAdd p).2 = 0 <;> by_cases h2 : (Multiplicative.toAdd q).2 = 0 <;> simp [h1, h2] }

lemma ev_odd (m : ℤ) (hm : ¬ Even m) (u : A) (hu : u ∈ gr m) : ev u = 0 := by
  unfold ev
  rw [AddMonoidAlgebra.lift_apply]
  unfold Finsupp.sum
  refine Finset.sum_eq_zero ?_
  intro p hp
  have h3 := hu p hp
  rw [wt_apply] at h3
  have h5 : p.2 ≠ 0 := by
    intro h0
    apply hm
    rw [h0] at h3
    exact ⟨p.1, by simp at h3; omega⟩
  simp [h5]

lemma part_two (m : ℤ) :
    (∃ φ : A ≃ₗ[A] A, ∀ (e : ℤ) (a : A), a ∈ gr e ↔ φ a ∈ gr (e + m)) ↔ Even m := by
  constructor
  · rintro ⟨φ, hφ⟩
    by_contra hm
    have h1 : φ 1 ∈ gr (0 + m) := (hφ 0 1).1 (by
      have : (1 : A) = AddMonoidAlgebra.single ((0, 0) : ℤ × ℕ) (1 : ℂ) := rfl
      rw [this]
      have := single_mem_gr ((0, 0) : ℤ × ℕ) (1 : ℂ)
      simpa [wt_apply] using this)
    rw [zero_add] at h1
    obtain ⟨a, ha⟩ := φ.surjective 1
    have h2 : φ a = a * φ 1 := by
      have := φ.map_smul a 1
      simpa using this
    rw [h2] at ha
    have h3 := congrArg ev ha
    rw [map_mul, ev_odd m hm _ h1, mul_zero, map_one] at h3
    exact zero_ne_one h3
  · rintro ⟨k, hk⟩
    have huv : (AddMonoidAlgebra.single ((k, 0) : ℤ × ℕ) (1 : ℂ) : A) *
        AddMonoidAlgebra.single ((-k, 0) : ℤ × ℕ) (1 : ℂ) = 1 := by
      rw [AddMonoidAlgebra.single_mul_single]
      rw [show (((k, 0) : ℤ × ℕ) + ((-k, 0) : ℤ × ℕ)) = 0 by ext <;> simp]
      simp [AddMonoidAlgebra.one_def]
    let U : Aˣ := Units.mkOfMulEqOne _ _ huv
    refine ⟨LinearEquiv.smulOfUnit U, ?_⟩
    intro e a
    have hu : (AddMonoidAlgebra.single ((k, 0) : ℤ × ℕ) (1 : ℂ) : A) ∈ gr m := by
      have := single_mem_gr ((k, 0) : ℤ × ℕ) (1 : ℂ)
      rw [wt_apply] at this
      have h7 : (2 * ((k, 0) : ℤ × ℕ).1 + (((k, 0) : ℤ × ℕ).2 : ℤ)) = m := by simp; omega
      rwa [h7] at this
    have hv : (AddMonoidAlgebra.single ((-k, 0) : ℤ × ℕ) (1 : ℂ) : A) ∈ gr (-m) := by
      have := single_mem_gr ((-k, 0) : ℤ × ℕ) (1 : ℂ)
      rw [wt_apply] at this
      have h7 : (2 * ((-k, 0) : ℤ × ℕ).1 + (((-k, 0) : ℤ × ℕ).2 : ℤ)) = -m := by simp; omega
      rwa [h7] at this
    have hsm : (LinearEquiv.smulOfUnit U) a = (AddMonoidAlgebra.single ((k, 0) : ℤ × ℕ) (1 : ℂ) : A) * a := rfl
    rw [hsm]
    constructor
    · intro ha
      have := gr_mul hu ha
      rwa [add_comm] at this
    · intro ha
      have := gr_mul hv ha
      rw [← mul_assoc, mul_comm (AddMonoidAlgebra.single ((-k, 0) : ℤ × ℕ) (1 : ℂ)), huv, one_mul] at this
      rwa [show -m + (e + m) = e by ring] at this

end OMA.S_mo_508133

theorem OMA.solution : type_of% @OMA.S_mo_508133.main := by
  intro m
  exact ⟨part_one m, part_two m⟩
