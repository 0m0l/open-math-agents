import OMAStatements.S_mo_233605

open OMA.S_mo_233605

namespace OMA.P_mo_233605

theorem der_pow {A : Type*} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A) (J : Ideal A) :
    ∀ (m : ℕ) (x : A), x ∈ J ^ (m + 1) → D x ∈ J ^ m := by
  intro m
  induction m with
  | zero => intro x _; simp
  | succ m ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) ?_
      rw [pow_succ, mul_comm b]
      exact Ideal.mul_mem_mul (ih a ha) hb
    · intro u v hu hv
      rw [map_add]
      exact Ideal.add_mem _ hu hv

theorem iter_pow {A : Type*} [CommRing A] [Algebra ℂ A] (J : Ideal A) :
    ∀ (xs : List (Derivation ℂ A A)) (n : ℕ) (x : A), x ∈ J ^ (n + xs.length) →
      iter xs x ∈ J ^ n := by
  intro xs
  induction xs with
  | nil => intro n x hx; simpa [iter] using hx
  | cons X xs ih =>
    intro n x hx
    show iter xs (X x) ∈ J ^ n
    apply ih
    apply der_pow X J
    simpa [List.length_cons, Nat.add_assoc] using hx

end OMA.P_mo_233605

theorem OMA.solution : type_of% @OMA.S_mo_233605.main := by
  intro A _ _ P e xs
  refine ⟨fun p => (van (e p) xs.length).liftQ (((e p).toLinearMap).comp (iter xs)) ?_, ?_⟩
  · intro x hx
    rw [LinearMap.mem_ker]
    have h1 : iter xs x ∈ RingHom.ker (e p).toRingHom := by
      have := OMA.P_mo_233605.iter_pow (RingHom.ker (e p).toRingHom) xs 1 x
        (by rw [Nat.add_comm]; exact hx)
      simpa using this
    simpa using h1
  · intro f p
    rfl
