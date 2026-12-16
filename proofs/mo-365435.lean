import OMAStatements.S_mo_365435
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

theorem OMA.solution : type_of% @OMA.S_mo_365435.main := by
  intro A B _ _ _ hint m hm hmB_ne
  set mB : Ideal B := m.map (algebraMap A B)
  set A' := OMA.S_mo_365435.pinchSubring A B m
  set ι : A →+* A' := OMA.S_mo_365435.pinchAlgebraMap A B m
  set I' : Ideal A' := OMA.S_mo_365435.pinchIdeal A B m
  have hcomap_mB : mB.comap (algebraMap A B) = m := by
    have hle : m ≤ mB.comap (algebraMap A B) := Ideal.le_comap_map
    have hne : mB.comap (algebraMap A B) ≠ ⊤ := by
      intro htop
      have h1 : (1 : A) ∈ mB.comap (algebraMap A B) := by rw [htop]; trivial
      have h1B : (1 : B) ∈ mB := by simpa [Ideal.mem_comap] using h1
      exact hmB_ne ((Ideal.eq_top_iff_one mB).mpr h1B)
    exact (hm.eq_of_le hne hle).symm
  have hcomap_I' : I'.comap ι = m := by
    ext a
    change algebraMap A B a ∈ mB ↔ a ∈ m
    rw [← Ideal.mem_comap, hcomap_mB]
  let f : A →+* (A' ⧸ I') := (Ideal.Quotient.mk I').comp ι
  have hf_surj : Function.Surjective f := by
    intro q
    rcases Ideal.Quotient.mk_surjective q with ⟨x, rfl⟩
    rcases x.2 with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    change Ideal.Quotient.mk I' (ι a) = Ideal.Quotient.mk I' x
    rw [Ideal.Quotient.eq]
    change (algebraMap A B a - x.1) ∈ mB
    have hneg : algebraMap A B a - x.1 = -(x.1 - algebraMap A B a) := by ring
    rw [hneg]
    exact Submodule.neg_mem _ ha
  have hf_ker : RingHom.ker f = m := by
    ext a
    simp only [RingHom.mem_ker, f, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    change a ∈ I'.comap ι ↔ a ∈ m
    rw [hcomap_I']
  let e : (A ⧸ m) ≃+* (A' ⧸ I') :=
    (Ideal.quotEquivOfEq hf_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hf_surj)
  have hI'_max : I'.IsMaximal := by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    have hfield_Am : IsField (A ⧸ m) :=
      (Ideal.Quotient.maximal_ideal_iff_isField_quotient m).mp hm
    refine ⟨?_, mul_comm, ?_⟩
    · rcases hfield_Am.exists_pair_ne with ⟨x, y, hxy⟩
      exact ⟨e x, e y, fun h => hxy (e.injective h)⟩
    · intro x hx
      have hne : e.symm x ≠ 0 := fun h => hx (by rw [← e.apply_symm_apply x, h, map_zero])
      rcases hfield_Am.mul_inv_cancel hne with ⟨y, hy⟩
      refine ⟨e y, ?_⟩
      calc x * e y = e (e.symm x) * e y := by rw [e.apply_symm_apply]
        _ = e (e.symm x * y) := (map_mul e _ _).symm
        _ = e 1 := by rw [hy]
        _ = 1 := map_one e
  refine ⟨⟨e⟩, hI'_max, hcomap_I', ?_⟩
  intro P hP hP_over
  have hle_P : I' ≤ P := by
    intro x hx
    have hxB : x.1 ∈ mB := hx
    -- Show that every element of mB (viewed in A') lies in P
    have hmem_of_mB : ∀ z : B, z ∈ Submodule.span B ((algebraMap A B) '' (m : Set A)) →
        ∀ (hz : z ∈ A'), (⟨z, hz⟩ : A') ∈ P := by
      intro z hz_span
      induction hz_span using Submodule.span_induction with
      | mem y hy =>
        intro hyA
        rcases hy with ⟨r, hr, rfl⟩
        have hmem_r : ι r ∈ P := by
          rw [← Ideal.mem_comap, hP_over]
          exact hr
        exact hmem_r
      | zero =>
        intro _
        exact P.zero_mem
      | add y₁ y₂ hy₁ hy₂ ih₁ ih₂ =>
        intro hyA
        have hy₁' : y₁ ∈ mB := hy₁
        have hy₂' : y₂ ∈ mB := hy₂
        have hy₁A : y₁ ∈ A' := ⟨0, by simpa using hy₁'⟩
        have hy₂A : y₂ ∈ A' := ⟨0, by simpa using hy₂'⟩
        have hadd : (⟨y₁ + y₂, hyA⟩ : A') = ⟨y₁, hy₁A⟩ + ⟨y₂, hy₂A⟩ := rfl
        rw [hadd]
        exact P.add_mem (ih₁ hy₁A) (ih₂ hy₂A)
      | smul b y hy ihy =>
        intro hbyA
        have hy' : y ∈ mB := hy
        have hyA : y ∈ A' := ⟨0, by simpa using hy'⟩
        let y' : A' := ⟨y, hyA⟩
        let by' : A' := ⟨b * y, hbyA⟩
        have hiy : y' ∈ P := ihy hyA
        have hby_int : IsIntegral A b := hint b
        rcases hby_int with ⟨p, hp_monic, hp_eval⟩
        let n := p.natDegree
        have hpow_eq : by' ^ n =
            - ∑ i ∈ Finset.range n, ι (p.coeff i) * (y' ^ (n - i)) * (by' ^ i) := by
          apply Subtype.ext
          change A'.subtype (by' ^ n) =
            A'.subtype (- ∑ i ∈ Finset.range n, ι (p.coeff i) * (y' ^ (n - i)) * (by' ^ i))
          simp only [map_pow, map_neg, map_sum, map_mul]
          change (b * y) ^ n =
            - ∑ i ∈ Finset.range n, algebraMap A B (p.coeff i) * (y ^ (n - i)) * ((b * y) ^ i)
          have heval_sum : p.eval₂ (algebraMap A B) b =
              b ^ n + ∑ i ∈ Finset.range n, algebraMap A B (p.coeff i) * b ^ i := by
            rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp_monic.coeff_natDegree,
              map_one, one_mul, add_comm]
          have hzero : (b ^ n + ∑ i ∈ Finset.range n, algebraMap A B (p.coeff i) * b ^ i) * y ^ n = 0 := by
            rw [← heval_sum, hp_eval, zero_mul]
          rw [add_mul, Finset.sum_mul] at hzero
          have hterm : ∀ i ∈ Finset.range n,
              algebraMap A B (p.coeff i) * b ^ i * y ^ n =
                algebraMap A B (p.coeff i) * y ^ (n - i) * (b * y) ^ i := by
            intro i hi
            have hil : i ≤ n := le_of_lt (Finset.mem_range.mp hi)
            rw [mul_pow]
            have hysplit : y ^ n = y ^ (n - i) * y ^ i := by
              rw [← pow_add, Nat.sub_add_cancel hil]
            rw [hysplit]
            ring
          have hsum_eq : (∑ i ∈ Finset.range n, algebraMap A B (p.coeff i) * b ^ i * y ^ n) =
              ∑ i ∈ Finset.range n, algebraMap A B (p.coeff i) * y ^ (n - i) * (b * y) ^ i :=
            Finset.sum_congr rfl hterm
          rw [hsum_eq, ← mul_pow] at hzero
          exact eq_neg_of_add_eq_zero_left hzero
        have hpow_mem : by' ^ n ∈ P := by
          rw [hpow_eq]
          apply P.neg_mem
          apply P.sum_mem
          intro i hi
          have hpos : 0 < n - i := Nat.sub_pos_of_lt (Finset.mem_range.mp hi)
          have hy_pow_mem : y' ^ (n - i) ∈ P := by
            obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
            rw [hk, pow_succ]
            exact P.mul_mem_left _ hiy
          exact P.mul_mem_right _ (P.mul_mem_left _ hy_pow_mem)
        exact hP.mem_of_pow_mem n hpow_mem
    exact hmem_of_mB x.1 hxB x.2
  exact (hI'_max.eq_of_le hP.ne_top hle_P).symm
