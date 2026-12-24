import OMAStatements.S_arxiv_1801_02513
import Mathlib

namespace OMA_H_S

theorem nil {A : Type} [CommRing A] {M : Type} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (J : Ideal A) (h : Module.support A M ⊆ PrimeSpectrum.zeroLocus (J : Set A))
    (a : A) (ha : a ∈ J) : ∃ n : ℕ, ∀ m : M, a ^ n • m = 0 := by
  rw [Module.support_eq_zeroLocus, PrimeSpectrum.zeroLocus_subset_zeroLocus_iff] at h
  obtain ⟨n, hn⟩ := h ha
  exact ⟨n, fun m => Module.mem_annihilator.mp hn m⟩

theorem one (B : Type) [CommRing B] (A : Type) [CommRing A]
      (φ : B →+* A) (𝔭 : Ideal B)
      (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M]
      (h : Module.support A M ⊆ PrimeSpectrum.zeroLocus (Ideal.map φ 𝔭 : Set A))
      (hd : ∀ ψ : M →ₗ[A] M, ψ = 0 ∨ Function.Bijective ψ) :
      Ideal.map φ 𝔭 ≤ Module.annihilator A M := by
  intro a ha
  rw [Module.mem_annihilator]
  intro m
  obtain ⟨n, hn⟩ := nil _ h a ha
  rcases hd (LinearMap.lsmul A M a) with h0 | hb
  · exact LinearMap.congr_fun h0 m
  · have key : ∀ k : ℕ, ∀ x : M, a ^ k • x = 0 → x = 0 := by
      intro k
      induction k with
      | zero => intro x hx; simpa using hx
      | succ k ih =>
        intro x hx
        rw [pow_succ, mul_smul] at hx
        have h1 := ih _ hx
        apply hb.1
        rw [map_zero]
        exact h1
    rw [key n m (hn m), smul_zero]

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_02513.main := by
  refine ⟨OMA_H_S.one, ?_, ?_, ?_, ?_⟩
  · intro K _ B _ A _ _ φ 𝔭 M _ _ _ _ _ h hc
    refine OMA_H_S.one B A φ 𝔭 M h (fun ψ => ?_)
    obtain ⟨c, rfl⟩ := hc ψ
    by_cases h0 : c = 0
    · left; subst h0; simp
    · right
      refine Function.bijective_iff_has_inverse.mpr ⟨fun x => c⁻¹ • x, fun x => ?_, fun x => ?_⟩
      · simp [smul_smul, h0]
      · simp [smul_smul, h0]
  · intro A _ I M _ _
    constructor
    · intro h
      have ht : Module.IsTorsionBySet A M I := fun m a => Module.mem_annihilator.mp (h a.2) m
      exact ⟨ht.module, fun a m => rfl⟩
    · rintro ⟨_, h⟩ a ha
      rw [Module.mem_annihilator]
      intro m
      rw [← h, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_smul]
  · intro B _ 𝔭 ι _ A _ φ M _ _ _ E _ α res hs hres hf hE i
    rw [Ideal.map_le_iff_le_comap]
    intro u hu
    rw [Ideal.mem_comap, Module.mem_annihilator]
    intro m
    have hn : ∀ j, ∃ n : ℕ, ∀ m : M j, (φ j u) ^ n • m = 0 := fun j =>
      OMA_H_S.nil _ (hs j) _ (Ideal.mem_map_of_mem _ hu)
    choose n hn using hn
    have hpow : ∀ j (k : ℕ) (x : M j), res j (α u ^ k) x = (φ j u) ^ k • x := by
      intro j k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        rw [pow_succ, map_mul, Module.End.mul_apply, hres, ih, pow_succ, mul_smul]
    have hz : α u ^ (∑ j, n j) = 0 := by
      apply hf
      intro j
      ext x
      rw [hpow, LinearMap.zero_apply]
      have hle : n j ≤ ∑ j, n j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      rw [hd, add_comm, pow_add, mul_smul, hn, smul_zero]
    have h0 : α u = 0 := by
      rcases hE (α u) with h | h
      · exact h
      · have := h.pow (∑ j, n j)
        rw [hz, isUnit_zero_iff] at this
        calc α u = α u * 1 := (mul_one _).symm
          _ = α u * 0 := by rw [this]
          _ = 0 := mul_zero _
    rw [← hres, h0, map_zero, LinearMap.zero_apply]
  · intro B I₂ I₁ A φ M₁
    letI : Module A M₁ :=
       { smul := fun a m =>
           Quotient.liftOn₂' a m
             (fun p q => Ideal.Quotient.mk I₁ (p * q))
             (fun p₁ q₁ p₂ q₂ hp hq => by
               apply Ideal.Quotient.eq.mpr
               change p₁ * q₁ - p₂ * q₂ ∈ I₁
               have hp' : p₁ - p₂ ∈ I₁ := by
                 have h2 : p₁ - p₂ ∈ I₂ := (Submodule.quotientRel_def I₂).mp hp
                 rw [Ideal.mem_span_singleton] at h2 ⊢
                 exact dvd_trans (dvd_pow_self Polynomial.X (by decide : 2 ≠ 0)) h2
               have hq' : q₁ - q₂ ∈ I₁ := (Submodule.quotientRel_def I₁).mp hq
               rw [show p₁ * q₁ - p₂ * q₂ = (p₁ - p₂) * q₁ + p₂ * (q₁ - q₂) by ring]
               exact I₁.add_mem (I₁.mul_mem_right q₁ hp') (I₁.mul_mem_left p₂ hq'))
         one_smul := fun m => Quotient.inductionOn' m fun q => by
           change Ideal.Quotient.mk I₁ (1 * q) = Ideal.Quotient.mk I₁ q; rw [one_mul]
         mul_smul := fun a b m => Quotient.inductionOn₃' a b m fun p q r => by
           change Ideal.Quotient.mk I₁ ((p * q) * r) = Ideal.Quotient.mk I₁ (p * (q * r)); rw [mul_assoc]
         smul_zero := fun a => Quotient.inductionOn' a fun p => by
           change Ideal.Quotient.mk I₁ (p * 0) = Ideal.Quotient.mk I₁ 0; rw [mul_zero]
         smul_add := fun a m₁ m₂ => Quotient.inductionOn₃' a m₁ m₂ fun p q r => by
           change Ideal.Quotient.mk I₁ (p * (q + r)) =
             Ideal.Quotient.mk I₁ (p * q) + Ideal.Quotient.mk I₁ (p * r)
           rw [mul_add, map_add]
         add_smul := fun a b m => Quotient.inductionOn₃' a b m fun p q r => by
           change Ideal.Quotient.mk I₁ ((p + q) * r) =
             Ideal.Quotient.mk I₁ (p * r) + Ideal.Quotient.mk I₁ (q * r)
           rw [add_mul, map_add]
         zero_smul := fun m => Quotient.inductionOn' m fun q => by
           change Ideal.Quotient.mk I₁ (0 * q) = Ideal.Quotient.mk I₁ 0; rw [zero_mul] }
    have hsm : ∀ p q : B, (φ p : A) • (Ideal.Quotient.mk I₁ q : M₁) = Ideal.Quotient.mk I₁ (p * q) :=
      fun _ _ => rfl
    have hfin : Module.Finite A M₁ := by
      refine ⟨⟨{Ideal.Quotient.mk I₁ 1}, ?_⟩⟩
      rw [eq_top_iff]
      intro m _
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective m
      rw [Finset.coe_singleton, Submodule.mem_span_singleton]
      exact ⟨φ q, by rw [hsm, mul_one]⟩
    have hann : Ideal.map φ I₁ ≤ Module.annihilator A M₁ := by
      rw [Ideal.map_le_iff_le_comap]
      intro p hp
      rw [Ideal.mem_comap, Module.mem_annihilator]
      intro m
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective m
      rw [hsm]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (I₁.mul_mem_right q hp)
    have hX : (Polynomial.X : Polynomial ℂ) ∉ I₂ := by
      intro h
      rw [Ideal.mem_span_singleton] at h
      have := Polynomial.natDegree_le_of_dvd h Polynomial.X_ne_zero
      simp at this
    refine ⟨?_, hfin, ?_, ?_, hann, ?_, ?_, ?_⟩
    · apply Ideal.Quotient.nontrivial_iff.mpr
      rw [Ne, Ideal.span_singleton_eq_top]
      exact Polynomial.not_isUnit_X
    · rw [Module.support_eq_zeroLocus]
      exact PrimeSpectrum.zeroLocus_anti_mono hann
    · intro ψ
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (ψ (Ideal.Quotient.mk I₁ 1))
      refine ⟨r.eval 0, fun m => ?_⟩
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective m
      have e : (Ideal.Quotient.mk I₁ q : M₁) = (φ q : A) • (Ideal.Quotient.mk I₁ 1 : M₁) := by
        rw [hsm, mul_one]
      conv_lhs => rw [e, map_smul, ← hr, hsm]
      change Ideal.Quotient.mk I₁ (q * r) = Ideal.Quotient.mk I₁ (r.eval 0 • q)
      rw [Ideal.Quotient.eq, Polynomial.smul_eq_C_mul, mul_comm (Polynomial.C _), ← mul_sub]
      apply I₁.mul_mem_left
      rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff]
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_sub, Polynomial.eval_C, sub_self]
    · apply Ideal.Quotient.nontrivial_iff.mpr
      rw [Ne, Ideal.span_singleton_eq_top, isUnit_pow_iff (by norm_num)]
      exact Polynomial.not_isUnit_X
    · intro P _
      rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Ideal.map_le_iff_le_comap,
        Ideal.span_le, Set.singleton_subset_iff]
      apply P.isPrime.mem_of_pow_mem 2
      rw [← map_pow]
      have : φ (Polynomial.X ^ 2) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      rw [this]
      exact P.asIdeal.zero_mem
    · intro h
      have h1 := Module.mem_annihilator.mp
        (h (Ideal.mem_map_of_mem φ (Ideal.mem_span_singleton_self Polynomial.X))) 1
      rw [smul_eq_mul, mul_one] at h1
      exact hX (Ideal.Quotient.eq_zero_iff_mem.mp h1)
