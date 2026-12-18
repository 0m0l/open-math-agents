-- Credit: @longvvy
import OMAReductions.R_wp_give_a_combinatorial_interpretation_of_the_kronecker_coefficients_R1
import Mathlib

namespace KroneckerH1

open scoped BigOperators Classical Nat
open OMA.S_wp_give_a_combinatorial_interpretation_of_the_kronecker_coefficients
open OMA.R_wp_give_a_combinatorial_interpretation_of_the_kronecker_coefficients_R1

/-! ### 1. Vandermonde expansion via `Matrix.det_projVandermonde` -/

private noncomputable def stairExp {n : ℕ} (σ : Equiv.Perm (Fin n)) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => n - 1 - (σ i).val

private lemma prod_X_pow_eq_monomial {n : ℕ} (e : Fin n → ℕ) :
    (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ e i) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) (1 : ℤ) := by
  have h : ∀ s : Finset (Fin n),
      (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ e i) =
        MvPolynomial.monomial (∑ i ∈ s, Finsupp.single i (e i)) (1 : ℤ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul, mul_one]
  rw [h Finset.univ]
  apply congrArg (fun d => MvPolynomial.monomial d (1 : ℤ))
  ext i
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

private lemma vandermonde_eq_sum (n : ℕ) :
    vandermonde n =
      ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) • MvPolynomial.monomial (stairExp σ) (1 : ℤ)) := by
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℤ) :=
    Matrix.projVandermonde (1 : Fin n → MvPolynomial (Fin n) ℤ) MvPolynomial.X
  have hdet := Matrix.det_projVandermonde (1 : Fin n → MvPolynomial (Fin n) ℤ) MvPolynomial.X
  have hvand : vandermonde n = M.transpose.det := by
    rw [Matrix.det_transpose]
    change vandermonde n = (Matrix.projVandermonde (1 : Fin n → MvPolynomial (Fin n) ℤ) MvPolynomial.X).det
    rw [hdet, vandermonde]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hfilt : Finset.univ.filter (i < ·) = Finset.Ioi i := by
      ext j; simp
    rw [hfilt]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp
  rw [hvand, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hprod : (∏ i : Fin n, M.transpose (σ i) i) = MvPolynomial.monomial (stairExp σ) (1 : ℤ) := by
    have h1 : ∀ i : Fin n,
        M.transpose (σ i) i = (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ (n - 1 - (σ i).val) := by
      intro i
      simp only [M, Matrix.transpose_apply, Matrix.projVandermonde_apply, Pi.one_apply, one_pow,
        one_mul, Fin.val_rev]
      congr 1
      omega
    simp_rw [h1]
    exact prod_X_pow_eq_monomial (fun i => n - 1 - (σ i).val)
  rw [hprod]
  rfl

/-! ### 2. Cycle-type partitions and centralizer sizes -/

private def permPartition {n : ℕ} (π : Equiv.Perm (Fin n)) : Nat.Partition n where
  parts := π.cycleType + Multiset.replicate (n - π.cycleType.sum) 1
  parts_pos := by
    intro a ha
    rcases Multiset.mem_add.mp ha with h | h
    · exact lt_of_lt_of_le (by omega) (Equiv.Perm.two_le_of_mem_cycleType h)
    · rw [Multiset.eq_of_mem_replicate h]; omega
  parts_sum := by
    have hle : π.cycleType.sum ≤ n := by
      simpa [Fintype.card_fin] using Equiv.Perm.sum_cycleType_le π
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    omega

private lemma permPartition_eq_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (ρ : Nat.Partition n) :
    permPartition π = ρ ↔ π.cycleType = ρ.parts.filter (2 ≤ ·) := by
  constructor
  · intro h
    have hp : (permPartition π).parts = ρ.parts := congrArg Nat.Partition.parts h
    rw [← hp]
    simp only [permPartition, Multiset.filter_add]
    have h1 : π.cycleType.filter (2 ≤ ·) = π.cycleType :=
      Multiset.filter_eq_self.mpr fun a ha => Equiv.Perm.two_le_of_mem_cycleType ha
    have h2 : (Multiset.replicate (n - π.cycleType.sum) 1).filter (2 ≤ ·) = 0 :=
      Multiset.filter_eq_nil.mpr fun a ha => by
        rw [Multiset.eq_of_mem_replicate ha]; omega
    rw [h1, h2, add_zero]
  · intro h
    ext1
    change π.cycleType + Multiset.replicate (n - π.cycleType.sum) 1 = ρ.parts
    set ones := ρ.parts.filter (fun a => ¬ 2 ≤ a)
    have hsplit : ρ.parts = ρ.parts.filter (2 ≤ ·) + ones :=
      (Multiset.filter_add_not (2 ≤ ·) ρ.parts).symm
    have hones : ones = Multiset.replicate (Multiset.card ones) 1 := by
      apply Multiset.eq_replicate.mpr
      refine ⟨rfl, fun a ha => ?_⟩
      have hpos : 0 < a := ρ.parts_pos (Multiset.mem_of_mem_filter ha)
      have hlt : ¬ 2 ≤ a := (Multiset.mem_filter.mp ha).2
      omega
    have hones_sum : ones.sum = Multiset.card ones := by
      conv_lhs => rw [hones]
      simp only [Multiset.sum_replicate, smul_eq_mul, mul_one]
    have hsum : ρ.parts.sum = (ρ.parts.filter (2 ≤ ·)).sum + Multiset.card ones := by
      conv_lhs => rw [hsplit]
      rw [Multiset.sum_add, hones_sum]
    rw [ρ.parts_sum, ← h] at hsum
    have hk : Multiset.card ones = n - π.cycleType.sum := by omega
    rw [hsplit, ← h, hones, hk]

private lemma multiset_prod_eq_finset_prod_pow (m : Multiset ℕ) :
    m.prod = ∏ r ∈ m.toFinset, r ^ m.count r := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, ih]
    by_cases ha : a ∈ s.toFinset
    · have hto : (a ::ₘ s).toFinset = s.toFinset := by
        ext x; simp only [Multiset.mem_toFinset, Multiset.mem_cons]
        exact ⟨fun h => by rcases h with rfl | h; exact Multiset.mem_toFinset.mp ha; exact h,
               fun h => Or.inr h⟩
      have h1 : a ^ s.count a * ∏ r ∈ s.toFinset.erase a, r ^ s.count r =
          ∏ r ∈ s.toFinset, r ^ s.count r :=
        Finset.mul_prod_erase s.toFinset (fun r : ℕ => r ^ s.count r) ha
      have h2 : a ^ (a ::ₘ s).count a * ∏ r ∈ s.toFinset.erase a, r ^ (a ::ₘ s).count r =
          ∏ r ∈ s.toFinset, r ^ (a ::ₘ s).count r :=
        Finset.mul_prod_erase s.toFinset (fun r : ℕ => r ^ (a ::ₘ s).count r) ha
      rw [hto, ← h1, ← h2, Multiset.count_cons_self, pow_succ', ← mul_assoc]
      congr 1
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hr)]
    · have ha' : a ∉ s := fun h => ha (Multiset.mem_toFinset.mpr h)
      have hto : (a ::ₘ s).toFinset = insert a s.toFinset := by
        ext x; simp
      rw [hto, Finset.prod_insert ha, Multiset.count_cons_self, Multiset.count_eq_zero.mpr ha',
        pow_one]
      congr 1
      refine Finset.prod_congr rfl fun r hr => ?_
      have hne : r ≠ a := fun h => ha (h ▸ hr)
      rw [Multiset.count_cons_of_ne hne]

private lemma centralizerSize_eq {n : ℕ} (ρ : Nat.Partition n) :
    let m := ρ.parts.filter (2 ≤ ·)
    centralizerSize ρ = (n - m.sum)! * m.prod * ∏ r ∈ m.toFinset, (m.count r)! := by
  intro m
  set ones := ρ.parts.filter (fun a => ¬ 2 ≤ a)
  have hsplit : ρ.parts = m + Multiset.replicate (n - m.sum) 1 := by
    have hs : ρ.parts = m + ones := (Multiset.filter_add_not (2 ≤ ·) ρ.parts).symm
    have hones : ones = Multiset.replicate (Multiset.card ones) 1 := by
      apply Multiset.eq_replicate.mpr
      refine ⟨rfl, fun a ha => ?_⟩
      have hpos := ρ.parts_pos (Multiset.mem_of_mem_filter ha)
      have hlt := (Multiset.mem_filter.mp ha).2
      omega
    have hones_sum : ones.sum = Multiset.card ones := by
      conv_lhs => rw [hones]
      simp only [Multiset.sum_replicate, smul_eq_mul, mul_one]
    have hsum : n = m.sum + Multiset.card ones := by
      rw [← ρ.parts_sum]
      conv_lhs => rw [hs]
      rw [Multiset.sum_add, hones_sum]
    have hk : Multiset.card ones = n - m.sum := by omega
    rw [hs, hones, hk]
  have h1notm : 1 ∉ m := fun h => by
    have := (Multiset.mem_filter.mp h).2; omega
  have hcount1 : ρ.parts.count 1 = n - m.sum := by
    rw [hsplit, Multiset.count_add, Multiset.count_eq_zero.mpr h1notm, zero_add,
      Multiset.count_replicate_self]
  have hcount_ge2 : ∀ r ∈ m.toFinset, ρ.parts.count r = m.count r := by
    intro r hr
    have hr2 : 2 ≤ r := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hr)).2
    rw [hsplit, Multiset.count_add, Multiset.count_replicate, if_neg (by omega), add_zero]
  have hprod_m : ∏ r ∈ m.toFinset, r ^ ρ.parts.count r * (ρ.parts.count r)! =
      m.prod * ∏ r ∈ m.toFinset, (m.count r)! := by
    rw [Finset.prod_mul_distrib, multiset_prod_eq_finset_prod_pow]
    congr 1 <;> refine Finset.prod_congr rfl fun r hr => by rw [hcount_ge2 r hr]
  unfold centralizerSize
  by_cases h1in : 1 ∈ ρ.parts.toFinset
  · have herase : ρ.parts.toFinset.erase 1 = m.toFinset := by
      ext r
      simp only [Finset.mem_erase, Multiset.mem_toFinset]
      rw [hsplit, Multiset.mem_add, Multiset.mem_replicate]
      constructor
      · rintro ⟨hne, h | ⟨_, rfl⟩⟩
        · exact h
        · exact absurd rfl hne
      · intro hr
        exact ⟨fun h => h1notm (h ▸ hr), Or.inl hr⟩
    rw [← Finset.mul_prod_erase ρ.parts.toFinset (fun r => r ^ ρ.parts.count r * (ρ.parts.count r)!) h1in,
      herase, hcount1, one_pow, one_mul, hprod_m, mul_assoc]
  · have hzero : n - m.sum = 0 := by
      rw [← hcount1, Multiset.count_eq_zero]
      exact fun h => h1in (Multiset.mem_toFinset.mpr h)
    have hto : ρ.parts.toFinset = m.toFinset := by
      ext r
      simp only [Multiset.mem_toFinset]
      rw [hsplit, hzero, Multiset.replicate_zero, add_zero]
    rw [hto, hzero, Nat.factorial_zero, one_mul, hprod_m]

private lemma centralizerSize_pos {n : ℕ} (ρ : Nat.Partition n) : 0 < centralizerSize ρ := by
  unfold centralizerSize
  apply Finset.prod_pos
  intro r hr
  have hpos := ρ.parts_pos (Multiset.mem_toFinset.mp hr)
  exact mul_pos (pow_pos hpos _) (Nat.factorial_pos _)

private lemma card_permPartition_mul {n : ℕ} (ρ : Nat.Partition n) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) => permPartition π = ρ).card *
      centralizerSize ρ = n.factorial := by
  set m := ρ.parts.filter (2 ≤ ·)
  have hfilt : (Finset.univ.filter fun π : Equiv.Perm (Fin n) => permPartition π = ρ) =
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) => π.cycleType = m) := by
    ext π
    simp [permPartition_eq_iff, m]
  rw [hfilt, centralizerSize_eq ρ]
  have hm_sum : m.sum ≤ n := by
    have hle : m ≤ ρ.parts := Multiset.filter_le _ _
    obtain ⟨k, hk⟩ := Multiset.le_iff_exists_add.mp hle
    have hsum := ρ.parts_sum
    rw [hk, Multiset.sum_add] at hsum
    omega
  have hm_ge2 : ∀ a ∈ m, 2 ≤ a := fun a ha => (Multiset.mem_filter.mp ha).2
  have hcard := Equiv.Perm.card_of_cycleType_mul_eq (Fin n) m
  simp only [Fintype.card_fin] at hcard
  rw [if_pos ⟨hm_sum, hm_ge2⟩] at hcard
  exact hcard

/-! ### 3. Fixed functions of a permutation and Weighted Burnside -/

private lemma sum_fixed_eq_powerSum {n : ℕ} {I R : Type*} [Fintype I] [CommSemiring R]
    (u : I → R) (π : Equiv.Perm (Fin n)) :
    (∑ f ∈ Finset.univ.filter (fun f : Fin n → I => ∀ m : Fin n, f (π m) = f m),
      ∏ m : Fin n, u (f m)) =
      ((permPartition π).parts.map fun r => ∑ t : I, u t ^ r).prod := by
  set C := π.cycleFactorsFinset
  set Fix := Finset.univ \ π.support
  have hdisjC : (C : Set (Equiv.Perm (Fin n))).PairwiseDisjoint (fun c => c.support) := by
    intro c1 hc1 c2 hc2 hne
    exact Equiv.Perm.Disjoint.disjoint_support
      (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint π hc1 hc2 hne)
  have hbiU : C.biUnion (fun c => c.support) = π.support := by
    ext m
    rw [Finset.mem_biUnion, Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset]
  let rep : C → Fin n := fun c => (Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.2).1.choose
  have hrep_mem : ∀ c : C, rep c ∈ c.1.support := fun c =>
    Equiv.Perm.mem_support.mpr (Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.2).1.choose_spec.1
  let toFun : {f : Fin n → I // ∀ m, f (π m) = f m} → ((c : C) → I) × ((m : Fix) → I) :=
    fun f => (fun c => f.1 (rep c), fun m => f.1 m.1)
  have hconst_cycle : ∀ (f : Fin n → I), (∀ m, f (π m) = f m) →
      ∀ c ∈ C, ∀ x ∈ c.support, ∀ y ∈ c.support, f x = f y := by
    intro f hf c hc x hx y hy
    have hc_cyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
    have hsame : c.SameCycle x y := hc_cyc.sameCycle (Equiv.Perm.mem_support.mp hx)
      (Equiv.Perm.mem_support.mp hy)
    obtain ⟨k, rfl⟩ := hsame
    have hstep : ∀ m ∈ c.support, f (c m) = f m := by
      intro m hm
      have heq := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 m hm
      rw [heq, hf m]
    have hinv_mem : ∀ m ∈ c.support, c⁻¹ m ∈ c.support := by
      intro m hm
      rw [Equiv.Perm.mem_support] at hm ⊢
      intro h0
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h0
      apply hm
      have h1 := congrArg c h0
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h1
      exact h1
    have hstep_inv : ∀ m ∈ c.support, f (c⁻¹ m) = f m := by
      intro m hm
      have := hstep (c⁻¹ m) (hinv_mem m hm)
      simpa using this.symm
    have hpow : ∀ z : ℤ, ∀ m ∈ c.support, f ((c ^ z) m) = f m := by
      intro z
      induction z using Int.induction_on with
      | zero => intro m _; simp
      | succ k ih =>
        intro m hm
        rw [zpow_add_one, Equiv.Perm.mul_apply,
          ih (c m) (Equiv.Perm.apply_mem_support.mpr hm), hstep m hm]
      | pred k ih =>
        intro m hm
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
          ih (c⁻¹ m) (hinv_mem m hm), hstep_inv m hm]
    exact (hpow k x hx).symm
  let invFun : ((c : C) → I) × ((m : Fix) → I) → {f : Fin n → I // ∀ m, f (π m) = f m} :=
    fun ⟨g1, g2⟩ =>
      ⟨fun m =>
        if hm : m ∈ π.support then
          let hex : ∃ c ∈ C, m ∈ c.support := Finset.mem_biUnion.mp (hbiU.symm ▸ hm)
          g1 ⟨hex.choose, hex.choose_spec.1⟩
        else g2 ⟨m, Finset.mem_sdiff.mpr ⟨Finset.mem_univ m, hm⟩⟩,
       by
         intro m
         by_cases hm : m ∈ π.support
         · have hπm : π m ∈ π.support := by
             rw [Equiv.Perm.mem_support] at hm ⊢
             exact fun h => hm (π.injective h)
           simp only [hm, hπm, ↓reduceDIte]
           set hex1 : ∃ c ∈ C, π m ∈ c.support := Finset.mem_biUnion.mp (hbiU.symm ▸ hπm)
           set hex2 : ∃ c ∈ C, m ∈ c.support := Finset.mem_biUnion.mp (hbiU.symm ▸ hm)
           have hsame_c : hex1.choose = hex2.choose := by
             have hmem2 : π m ∈ hex2.choose.support := by
               have hc2 := hex2.choose_spec.1
               have hm2 := hex2.choose_spec.2
               have heq := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc2).2 m hm2
               rw [← heq]
               exact Equiv.Perm.apply_mem_support.mpr hm2
             by_contra hne
             exact Finset.disjoint_left.mp (hdisjC hex1.choose_spec.1 hex2.choose_spec.1 hne)
               hex1.choose_spec.2 hmem2
           congr 1
           exact Subtype.ext hsame_c
         · have hfix : π m = m := Equiv.Perm.notMem_support.mp hm
           rw [hfix]⟩
  have hbij : Function.Bijective toFun := by
    refine ⟨?_, ?_⟩
    · rintro ⟨f1, hf1⟩ ⟨f2, hf2⟩ heq
      have h1 : ∀ c : C, f1 (rep c) = f2 (rep c) := congrFun (congrArg Prod.fst heq)
      have h2 : ∀ m : Fix, f1 m.1 = f2 m.1 := congrFun (congrArg Prod.snd heq)
      apply Subtype.ext
      funext m
      change f1 m = f2 m
      by_cases hm : m ∈ π.support
      · obtain ⟨c, hc, hmc⟩ := Finset.mem_biUnion.mp (hbiU.symm ▸ hm)
        rw [hconst_cycle f1 hf1 c hc m hmc (rep ⟨c, hc⟩) (hrep_mem ⟨c, hc⟩),
            hconst_cycle f2 hf2 c hc m hmc (rep ⟨c, hc⟩) (hrep_mem ⟨c, hc⟩)]
        exact h1 ⟨c, hc⟩
      · exact h2 ⟨m, Finset.mem_sdiff.mpr ⟨Finset.mem_univ m, hm⟩⟩
    · rintro ⟨g1, g2⟩
      refine ⟨invFun (g1, g2), ?_⟩
      ext c
      · dsimp only [toFun, invFun]
        have hx0 : rep c ∈ c.1.support := hrep_mem c
        have hx0_supp : rep c ∈ π.support := hbiU ▸ Finset.mem_biUnion.mpr ⟨c.1, c.2, hx0⟩
        simp only [hx0_supp, ↓reduceDIte]
        set hex : ∃ c' ∈ C, rep c ∈ c'.support := Finset.mem_biUnion.mp (hbiU.symm ▸ hx0_supp)
        have hceq : hex.choose = c.1 := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisjC hex.choose_spec.1 c.2 hne) hex.choose_spec.2 hx0
        congr 1
        exact Subtype.ext hceq
      · dsimp only [toFun, invFun]
        have hnot : c.1 ∉ π.support := (Finset.mem_sdiff.mp c.2).2
        simp only [hnot, ↓reduceDIte]
  let e := Equiv.ofBijective toFun hbij
  have hsum_sub :
      (∑ f ∈ Finset.univ.filter (fun f : Fin n → I => ∀ m : Fin n, f (π m) = f m),
        ∏ m : Fin n, u (f m)) =
      ∑ f : {f : Fin n → I // ∀ m : Fin n, f (π m) = f m}, ∏ m : Fin n, u (f.1 m) := by
    refine Finset.sum_bij (fun f hf => (⟨f, (Finset.mem_filter.mp hf).2⟩ :
      {f : Fin n → I // ∀ m : Fin n, f (π m) = f m})) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro f _; exact ⟨f.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.2⟩, rfl⟩
    · intro _ _; rfl
  rw [hsum_sub]
  have hweight : ∀ f : {f : Fin n → I // ∀ m, f (π m) = f m},
      (∏ m : Fin n, u (f.1 m)) =
        (∏ c : C, u ((e f).1 c) ^ c.1.support.card) * (∏ m : Fix, u ((e f).2 m)) := by
    intro ⟨f, hf⟩
    have huniv : (Finset.univ : Finset (Fin n)) = π.support ∪ Fix := by
      ext m; simp [Fix]
    have hdisj_sf : Disjoint π.support Fix := Finset.disjoint_sdiff
    rw [huniv, Finset.prod_union hdisj_sf]
    congr 1
    · rw [← hbiU, Finset.prod_biUnion hdisjC, ← Finset.prod_coe_sort C]
      refine Finset.prod_congr rfl fun c _ => ?_
      have hconst : ∀ m ∈ c.1.support, u (f m) = u ((e ⟨f, hf⟩).1 c) := by
        intro m hm
        exact congrArg u (hconst_cycle f hf c.1 c.2 m hm (rep c) (hrep_mem c))
      rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    · rw [← Finset.prod_coe_sort Fix]; rfl
  simp_rw [hweight]
  rw [Equiv.sum_comp e (fun p : ((c : C) → I) × ((m : Fix) → I) =>
    (∏ c : C, u (p.1 c) ^ c.1.support.card) * (∏ m : Fix, u (p.2 m)))]
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum]
  rw [← Fintype.prod_sum (fun (c : C) (t : I) => u t ^ c.1.support.card)]
  rw [← Fintype.prod_sum (fun (_ : Fix) (t : I) => u t)]
  simp only [permPartition, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
    Multiset.prod_replicate, pow_one]
  congr 1
  · rw [Finset.prod_coe_sort C (fun c => ∑ t : I, u t ^ c.support.card), Equiv.Perm.cycleType_def]
    simp only [Multiset.map_map, Function.comp_def]
    rfl
  · rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    have hfix_card : Fix.card = n - π.cycleType.sum := by
      have h1 := Equiv.Perm.sum_cycleType π
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, h1]
    rw [hfix_card]

private lemma weighted_burnside {n : ℕ} {I R : Type*} [Fintype I] [CommRing R] [Algebra ℚ R]
    (u : I → R) :
    (∑ ρ : Nat.Partition n,
      (centralizerSize ρ : ℚ)⁻¹ • ((ρ.parts.map fun r => ∑ t : I, u t ^ r).prod)) =
      ∑ a ∈ Finset.univ.filter (fun a : I → Fin (n + 1) => ∑ t : I, (a t).val = n),
        ∏ t : I, u t ^ (a t).val := by
  let Tables := Finset.univ.filter (fun a : I → Fin (n + 1) => ∑ t : I, (a t).val = n)
  let profile : (Fin n → I) → (I → Fin (n + 1)) := fun f t =>
    ⟨(Finset.univ.filter fun m : Fin n => f m = t).card,
      Nat.lt_succ_of_le (by
        calc
          (Finset.univ.filter fun m : Fin n => f m = t).card ≤ (Finset.univ : Finset (Fin n)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
          _ = n := by simp)⟩
  have hprof_mem : ∀ f : Fin n → I, profile f ∈ Tables := by
    intro f
    simp only [Tables, Finset.mem_filter, Finset.mem_univ, true_and, profile]
    have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    simpa [Fintype.card_fin] using h.symm
  have hweight_prof : ∀ f : Fin n → I, (∏ m : Fin n, u (f m)) = ∏ t : I, u t ^ (profile f t).val := by
    intro f
    rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [Finset.prod_congr rfl (fun m hm => congrArg u (Finset.mem_filter.mp hm).2),
      Finset.prod_const]
  let act : Equiv.Perm (Fin n) → (Fin n → I) → (Fin n → I) := fun π f m => f (π⁻¹ m)
  let : MulAction (Equiv.Perm (Fin n)) (Fin n → I) :=
    { smul := act
      one_smul := fun f => by
        funext m
        change f ((1 : Equiv.Perm (Fin n))⁻¹ m) = f m
        rw [inv_one, Equiv.Perm.one_apply]
      mul_smul := fun π₁ π₂ f => by
        funext m
        change f ((π₁ * π₂)⁻¹ m) = f (π₂⁻¹ (π₁⁻¹ m))
        rw [mul_inv_rev, Equiv.Perm.mul_apply] }
  have hstab_iff : ∀ (π : Equiv.Perm (Fin n)) (f : Fin n → I),
      π • f = f ↔ ∀ m : Fin n, f (π m) = f m := by
    intro π f
    constructor
    · intro h m
      have := congrFun h (π m)
      simpa [HSMul.hSMul, SMul.smul, act] using this.symm
    · intro h
      funext m
      have := h (π⁻¹ m)
      simpa [HSMul.hSMul, SMul.smul, act] using this.symm
  have hfib_nonempty : ∀ a ∈ Tables, ∃ f : Fin n → I, profile f = a := by
    intro a ha
    have hsum : ∑ t : I, (a t).val = n := (Finset.mem_filter.mp ha).2
    let L : List I := (Finset.univ : Finset I).toList.flatMap fun t => List.replicate (a t).val t
    have hlen : L.length = n := by
      calc
        L.length = ((Finset.univ : Finset I).toList.map fun t => (a t).val).sum := by
          simp [L, List.length_flatMap, List.length_replicate]
        _ = ∑ t ∈ (Finset.univ : Finset I), (a t).val := by
          rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
        _ = n := hsum
    let f : Fin n → I := fun m => L.get (m.cast hlen.symm)
    refine ⟨f, ?_⟩
    funext t
    apply Fin.ext
    change (Finset.univ.filter fun m : Fin n => L.get (m.cast hlen.symm) = t).card = (a t).val
    have hcount_list : ∀ (xs : List I),
        (Finset.univ.filter fun i : Fin xs.length => xs.get i = t).card = xs.count t := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        rw [Finset.card_filter]
        change (∑ i : Fin (xs.length + 1), if (x :: xs).get i = t then 1 else 0) = List.count t (x :: xs)
        rw [Fin.sum_univ_succ]
        simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
          List.getElem_cons_succ, List.count_cons, beq_iff_eq]
        simp only [List.get_eq_getElem] at ih
        rw [← Finset.card_filter, ih]
        by_cases hxt : x = t
        · subst hxt; simp; omega
        · simp [hxt]
    have hcount : (Finset.univ.filter fun m : Fin n => L.get (m.cast hlen.symm) = t).card =
        L.count t := by
      rw [← hcount_list L]
      refine Finset.card_bij (fun m _ => m.cast hlen.symm) ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢; exact hm
      · intro m1 _ m2 _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro i hi
        refine ⟨i.cast hlen, ?_, Fin.ext rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi
    rw [hcount]
    calc
      L.count t = ((Finset.univ : Finset I).toList.map fun x => if x = t then (a x).val else 0).sum := by
        simp only [L, List.count_flatMap, Function.comp_def, List.count_replicate]
        congr 1
        refine List.map_congr_left fun x _ => ?_
        by_cases h : x = t
        · subst h; simp
        · simp [h]
      _ = ∑ x ∈ (Finset.univ : Finset I), (if x = t then (a x).val else 0) := by
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
      _ = (a t).val := by simp
  have horbit_eq_fib : ∀ f : Fin n → I,
      MulAction.orbit (Equiv.Perm (Fin n)) f = {g : Fin n → I | profile g = profile f} := by
    intro f
    ext g
    simp only [MulAction.mem_orbit_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨π, rfl⟩
      funext t
      apply Fin.ext
      change (Finset.univ.filter fun m : Fin n => f (π⁻¹ m) = t).card =
        (Finset.univ.filter fun m : Fin n => f m = t).card
      refine Finset.card_bij (fun m _ => π⁻¹ m) ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢; exact hm
      · intro m1 _ m2 _ h; exact π⁻¹.injective h
      · intro m hm
        refine ⟨π m, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        simpa using hm
    · intro hprof
      have hcard : ∀ t : I,
          Fintype.card {m : Fin n // f m = t} = Fintype.card {m : Fin n // g m = t} := by
        intro t
        have ht := congrArg Fin.val (congrFun hprof t)
        simpa [profile, Fintype.card_subtype] using ht.symm
      let e_t : ∀ t : I, {m : Fin n // f m = t} ≃ {m : Fin n // g m = t} :=
        fun t => Fintype.equivOfCardEq (hcard t)
      let e_dom : Fin n ≃ Σ t : I, {m : Fin n // f m = t} :=
        { toFun := fun m => ⟨f m, m, rfl⟩
          invFun := fun p => p.2.1
          left_inv := fun _ => rfl
          right_inv := fun ⟨_, _, h⟩ => by subst h; rfl }
      let e_cod : Fin n ≃ Σ t : I, {m : Fin n // g m = t} :=
        { toFun := fun m => ⟨g m, m, rfl⟩
          invFun := fun p => p.2.1
          left_inv := fun _ => rfl
          right_inv := fun ⟨_, _, h⟩ => by subst h; rfl }
      let π : Equiv.Perm (Fin n) := (e_dom.trans (Equiv.sigmaCongrRight e_t)).trans e_cod.symm
      refine ⟨π, ?_⟩
      funext m
      change f (π⁻¹ m) = g m
      have hinv : π⁻¹ m = (e_t (g m)).symm ⟨m, rfl⟩ := rfl
      rw [hinv]
      exact ((e_t (g m)).symm ⟨m, rfl⟩).2
  have hway1 :
      (∑ π : Equiv.Perm (Fin n),
        ∑ f ∈ Finset.univ.filter (fun f : Fin n → I => ∀ m : Fin n, f (π m) = f m),
          ∏ m : Fin n, u (f m)) =
      (n.factorial : ℚ) • ∑ ρ : Nat.Partition n,
        (centralizerSize ρ : ℚ)⁻¹ • ((ρ.parts.map fun r => ∑ t : I, u t ^ r).prod) := by
    simp_rw [sum_fixed_eq_powerSum u]
    rw [← Finset.sum_fiberwise_of_maps_to (g := permPartition) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have hcongr : (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => permPartition π = ρ),
        ((permPartition π).parts.map fun r => ∑ t : I, u t ^ r).prod) =
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => permPartition π = ρ)).card : ℚ) •
        ((ρ.parts.map fun r => ∑ t : I, u t ^ r).prod) := by
      rw [Finset.sum_congr rfl (fun π hπ => by rw [(Finset.mem_filter.mp hπ).2]),
        Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ]
    rw [hcongr, smul_smul]
    congr 1
    have hcm := card_permPartition_mul ρ
    have hcz_ne : (centralizerSize ρ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (centralizerSize_pos ρ).ne'
    have hcmQ : ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => permPartition π = ρ)).card : ℚ) *
        (centralizerSize ρ : ℚ) = (n.factorial : ℚ) := by
      exact_mod_cast hcm
    field_simp [hcz_ne]
    exact hcmQ
  have hway2 :
      (∑ π : Equiv.Perm (Fin n),
        ∑ f ∈ Finset.univ.filter (fun f : Fin n → I => ∀ m : Fin n, f (π m) = f m),
          ∏ m : Fin n, u (f m)) =
      (n.factorial : ℚ) • ∑ a ∈ Tables, ∏ t : I, u t ^ (a t).val := by
    have hswap :
        (∑ π : Equiv.Perm (Fin n),
          ∑ f ∈ Finset.univ.filter (fun f : Fin n → I => ∀ m : Fin n, f (π m) = f m),
            ∏ m : Fin n, u (f m)) =
        ∑ f : Fin n → I,
          ((Finset.univ.filter fun π : Equiv.Perm (Fin n) => ∀ m : Fin n, f (π m) = f m).card : ℚ) •
            ∏ m : Fin n, u (f m) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ]
    rw [hswap]
    rw [← Finset.sum_fiberwise_of_maps_to (g := profile) (t := Tables) (fun f _ => hprof_mem f)]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨f0, hf0⟩ := hfib_nonempty a ha
    have horb_card : ∀ f ∈ Finset.univ.filter (fun f : Fin n → I => profile f = a),
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) => ∀ m : Fin n, f (π m) = f m).card *
          (Finset.univ.filter fun g : Fin n → I => profile g = a).card = n.factorial := by
      intro f hf
      have hf_eq : profile f = a := (Finset.mem_filter.mp hf).2
      have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (Equiv.Perm (Fin n)) f
      have h1 : Fintype.card (MulAction.orbit (Equiv.Perm (Fin n)) f) =
          (Finset.univ.filter fun g : Fin n → I => profile g = a).card := by
        rw [horbit_eq_fib f, hf_eq]
        simp [Fintype.card_subtype]
      have h2 : Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin n)) f) =
          (Finset.univ.filter fun π : Equiv.Perm (Fin n) => ∀ m : Fin n, f (π m) = f m).card := by
        simp only [MulAction.mem_stabilizer_iff, hstab_iff, Fintype.card_subtype]
      have h3 : Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by
        rw [Fintype.card_perm, Fintype.card_fin]
      rw [h1, h2, h3] at hos
      linarith
    have hsum_stab :
        (∑ f ∈ Finset.univ.filter (fun f : Fin n → I => profile f = a),
          ((Finset.univ.filter fun π : Equiv.Perm (Fin n) => ∀ m : Fin n, f (π m) = f m).card : ℚ)) =
        (n.factorial : ℚ) := by
      have hf0_mem : f0 ∈ Finset.univ.filter (fun f : Fin n → I => profile f = a) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf0⟩
      have hcard_pos : 0 < (Finset.univ.filter fun g : Fin n → I => profile g = a).card :=
        Finset.card_pos.mpr ⟨f0, hf0_mem⟩
      have hconst : ∀ f ∈ Finset.univ.filter (fun f : Fin n → I => profile f = a),
          (Finset.univ.filter fun π : Equiv.Perm (Fin n) => ∀ m : Fin n, f (π m) = f m).card =
          (Finset.univ.filter fun π : Equiv.Perm (Fin n) => ∀ m : Fin n, f0 (π m) = f0 m).card := by
        intro f hf
        have h1 := horb_card f hf
        have h2 := horb_card f0 hf0_mem
        exact Nat.eq_of_mul_eq_mul_right hcard_pos (h1.trans h2.symm)
      have hsum_nat :
          (∑ f ∈ Finset.univ.filter (fun f : Fin n → I => profile f = a),
            (Finset.univ.filter fun π : Equiv.Perm (Fin n) => ∀ m : Fin n, f (π m) = f m).card) =
          n.factorial := by
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
        exact horb_card f0 hf0_mem
      exact_mod_cast hsum_nat
    have hterm :
        (∑ f ∈ Finset.univ.filter (fun f : Fin n → I => profile f = a),
          ((Finset.univ.filter fun π : Equiv.Perm (Fin n) => ∀ m : Fin n, f (π m) = f m).card : ℚ) •
            ∏ m : Fin n, u (f m)) =
        (∑ f ∈ Finset.univ.filter (fun f : Fin n → I => profile f = a),
          ((Finset.univ.filter fun π : Equiv.Perm (Fin n) => ∀ m : Fin n, f (π m) = f m).card : ℚ)) •
            ∏ t : I, u t ^ (a t).val := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun f hf => ?_
      rw [hweight_prof f, (Finset.mem_filter.mp hf).2]
    rw [hterm, hsum_stab]
  have heq := hway1.symm.trans hway2
  have hfac_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcancel := congrArg (fun x => (n.factorial : ℚ)⁻¹ • x) heq
  simpa [smul_smul, inv_mul_cancel₀ hfac_ne] using hcancel

/-! ### 4. Three-variable separation and final proof of `H1` -/

private noncomputable def emb {n : ℕ} (c : Fin 3) :
    MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin 3 × Fin n) ℚ :=
  (MvPolynomial.rename (Prod.mk c)).toRingHom.comp (MvPolynomial.map (Int.castRingHom ℚ))

private noncomputable def combExp {n : ℕ} (α₀ α₁ α₂ : Fin n →₀ ℕ) : (Fin 3 × Fin n) →₀ ℕ :=
  Finsupp.mapDomain (Prod.mk (0 : Fin 3)) α₀ +
    Finsupp.mapDomain (Prod.mk (1 : Fin 3)) α₁ +
    Finsupp.mapDomain (Prod.mk (2 : Fin 3)) α₂

private lemma combExp_apply_zero {n : ℕ} (α₀ α₁ α₂ : Fin n →₀ ℕ) (i : Fin n) :
    combExp α₀ α₁ α₂ (0, i) = α₀ i := by
  have h0 : Finsupp.mapDomain (Prod.mk (0 : Fin 3)) α₀ (0, i) = α₀ i :=
    Finsupp.mapDomain_apply (fun _ _ h => (Prod.mk.inj h).2) α₀ i
  have h1 : Finsupp.mapDomain (Prod.mk (1 : Fin 3)) α₁ (0, i) = 0 :=
    Finsupp.mapDomain_of_notMem_range α₁ (0, i) (by simp)
  have h2 : Finsupp.mapDomain (Prod.mk (2 : Fin 3)) α₂ (0, i) = 0 :=
    Finsupp.mapDomain_of_notMem_range α₂ (0, i) (by simp)
  simp [combExp, h0, h1, h2]

private lemma combExp_apply_one {n : ℕ} (α₀ α₁ α₂ : Fin n →₀ ℕ) (j : Fin n) :
    combExp α₀ α₁ α₂ (1, j) = α₁ j := by
  have h0 : Finsupp.mapDomain (Prod.mk (0 : Fin 3)) α₀ (1, j) = 0 :=
    Finsupp.mapDomain_of_notMem_range α₀ (1, j) (by simp)
  have h1 : Finsupp.mapDomain (Prod.mk (1 : Fin 3)) α₁ (1, j) = α₁ j :=
    Finsupp.mapDomain_apply (fun _ _ h => (Prod.mk.inj h).2) α₁ j
  have h2 : Finsupp.mapDomain (Prod.mk (2 : Fin 3)) α₂ (1, j) = 0 :=
    Finsupp.mapDomain_of_notMem_range α₂ (1, j) (by simp)
  simp [combExp, h0, h1, h2]

private lemma combExp_apply_two {n : ℕ} (α₀ α₁ α₂ : Fin n →₀ ℕ) (k : Fin n) :
    combExp α₀ α₁ α₂ (2, k) = α₂ k := by
  have h0 : Finsupp.mapDomain (Prod.mk (0 : Fin 3)) α₀ (2, k) = 0 :=
    Finsupp.mapDomain_of_notMem_range α₀ (2, k) (by simp)
  have h1 : Finsupp.mapDomain (Prod.mk (1 : Fin 3)) α₁ (2, k) = 0 :=
    Finsupp.mapDomain_of_notMem_range α₁ (2, k) (by simp)
  have h2 : Finsupp.mapDomain (Prod.mk (2 : Fin 3)) α₂ (2, k) = α₂ k :=
    Finsupp.mapDomain_apply (fun _ _ h => (Prod.mk.inj h).2) α₂ k
  simp [combExp, h0, h1, h2]

private lemma combExp_eq_iff {n : ℕ} (α₀ α₁ α₂ β₀ β₁ β₂ : Fin n →₀ ℕ) :
    combExp α₀ α₁ α₂ = combExp β₀ β₁ β₂ ↔ α₀ = β₀ ∧ α₁ = β₁ ∧ α₂ = β₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · ext i; have := DFunLike.congr_fun h (0, i); simpa [combExp_apply_zero] using this
    · ext j; have := DFunLike.congr_fun h (1, j); simpa [combExp_apply_one] using this
    · ext k; have := DFunLike.congr_fun h (2, k); simpa [combExp_apply_two] using this
  · rintro ⟨rfl, rfl, rfl⟩; rfl

private lemma emb_monomial {n : ℕ} (c : Fin 3) (d : Fin n →₀ ℕ) (a : ℤ) :
    emb c (MvPolynomial.monomial d a) =
      MvPolynomial.monomial (Finsupp.mapDomain (Prod.mk c) d) (a : ℚ) := by
  simp [emb, MvPolynomial.map_monomial, MvPolynomial.rename_monomial]

private lemma emb_eq_sum {n : ℕ} (c : Fin 3) (p : MvPolynomial (Fin n) ℤ) :
    emb c p = ∑ d ∈ p.support,
      MvPolynomial.monomial (Finsupp.mapDomain (Prod.mk c) d) ((p.coeff d : ℤ) : ℚ) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => emb_monomial c d (p.coeff d)

private lemma coeff_triple_emb {n : ℕ} (p₀ p₁ p₂ : MvPolynomial (Fin n) ℤ)
    (α₀ α₁ α₂ : Fin n →₀ ℕ) :
    MvPolynomial.coeff (combExp α₀ α₁ α₂) (emb 0 p₀ * emb 1 p₁ * emb 2 p₂) =
      ((p₀.coeff α₀ * p₁.coeff α₁ * p₂.coeff α₂ : ℤ) : ℚ) := by
  rw [emb_eq_sum 0 p₀, emb_eq_sum 1 p₁, emb_eq_sum 2 p₂]
  have hprod :
      (∑ d₀ ∈ p₀.support, MvPolynomial.monomial (Finsupp.mapDomain (Prod.mk (0 : Fin 3)) d₀) ((p₀.coeff d₀ : ℤ) : ℚ)) *
      (∑ d₁ ∈ p₁.support, MvPolynomial.monomial (Finsupp.mapDomain (Prod.mk (1 : Fin 3)) d₁) ((p₁.coeff d₁ : ℤ) : ℚ)) *
      (∑ d₂ ∈ p₂.support, MvPolynomial.monomial (Finsupp.mapDomain (Prod.mk (2 : Fin 3)) d₂) ((p₂.coeff d₂ : ℤ) : ℚ)) =
      ∑ d₀ ∈ p₀.support, ∑ d₁ ∈ p₁.support, ∑ d₂ ∈ p₂.support,
        MvPolynomial.monomial (combExp d₀ d₁ d₂)
          (((p₀.coeff d₀ : ℤ) : ℚ) * ((p₁.coeff d₁ : ℤ) : ℚ) * ((p₂.coeff d₂ : ℤ) : ℚ)) := by
    rw [mul_assoc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d₀ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [MvPolynomial.monomial_mul, MvPolynomial.monomial_mul]
    rfl
  rw [hprod]
  simp_rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, combExp_eq_iff]
  have hinner : ∀ d₀ d₁,
      (∑ d₂ ∈ p₂.support, if d₀ = α₀ ∧ d₁ = α₁ ∧ d₂ = α₂ then
        ((p₀.coeff d₀ : ℤ) : ℚ) * ((p₁.coeff d₁ : ℤ) : ℚ) * ((p₂.coeff d₂ : ℤ) : ℚ) else 0) =
      if d₀ = α₀ ∧ d₁ = α₁ then
        ((p₀.coeff d₀ : ℤ) : ℚ) * ((p₁.coeff d₁ : ℤ) : ℚ) * ((p₂.coeff α₂ : ℤ) : ℚ) else 0 := by
    intro d₀ d₁
    by_cases h01 : d₀ = α₀ ∧ d₁ = α₁
    · simp only [h01, true_and, ↓reduceIte]
      by_cases hα2 : α₂ ∈ p₂.support
      · rw [Finset.sum_eq_single α₂]
        · simp
        · intro d₂ _ hne; simp [hne]
        · intro h; exact absurd hα2 h
      · rw [MvPolynomial.notMem_support_iff.mp hα2]
        simp only [Int.cast_zero, mul_zero]
        exact Finset.sum_eq_zero fun d₂ hd₂ => by
          have hne : d₂ ≠ α₂ := fun h => hα2 (h ▸ hd₂)
          simp [hne]
    · simp only [h01, ↓reduceIte]
      exact Finset.sum_eq_zero fun d₂ _ => by
        rw [if_neg (fun h => h01 ⟨h.1, h.2.1⟩)]
  simp_rw [hinner]
  have hmid : ∀ d₀,
      (∑ d₁ ∈ p₁.support, if d₀ = α₀ ∧ d₁ = α₁ then
        ((p₀.coeff d₀ : ℤ) : ℚ) * ((p₁.coeff d₁ : ℤ) : ℚ) * ((p₂.coeff α₂ : ℤ) : ℚ) else 0) =
      if d₀ = α₀ then
        ((p₀.coeff d₀ : ℤ) : ℚ) * ((p₁.coeff α₁ : ℤ) : ℚ) * ((p₂.coeff α₂ : ℤ) : ℚ) else 0 := by
    intro d₀
    by_cases h0 : d₀ = α₀
    · simp only [h0, true_and, ↓reduceIte]
      by_cases hα1 : α₁ ∈ p₁.support
      · rw [Finset.sum_eq_single α₁]
        · simp
        · intro d₁ _ hne; simp [hne]
        · intro h; exact absurd hα1 h
      · rw [MvPolynomial.notMem_support_iff.mp hα1]
        simp only [Int.cast_zero, mul_zero, zero_mul]
        exact Finset.sum_eq_zero fun d₁ hd₁ => by
          have hne : d₁ ≠ α₁ := fun h => hα1 (h ▸ hd₁)
          simp [hne]
    · simp only [h0, false_and, ↓reduceIte]
      exact Finset.sum_eq_zero fun _ _ => rfl
  simp_rw [hmid]
  by_cases hα0 : α₀ ∈ p₀.support
  · rw [Finset.sum_eq_single α₀]
    · simp [Int.cast_mul]
    · intro d₀ _ hne; simp [hne]
    · intro h; exact absurd hα0 h
  · rw [MvPolynomial.notMem_support_iff.mp hα0]
    simp only [Int.cast_zero, zero_mul]
    exact Finset.sum_eq_zero fun d₀ hd₀ => by
      have hne : d₀ ≠ α₀ := fun h => hα0 (h ▸ hd₀)
      simp [hne]

private lemma sum_shiftedExponents {n : ℕ} (lam : Nat.Partition n) :
    (∑ i : Fin n, shiftedExponents lam i) = n + ∑ i : Fin n, (n - 1 - i.val) := by
  have hval : ∀ i : Fin n, shiftedExponents lam i =
      ((lam.parts.sort (· ≥ ·))[i.val]?.getD 0) + (n - 1 - i.val) := fun _ => rfl
  simp_rw [hval]
  rw [Finset.sum_add_distrib]
  congr 1
  set L := lam.parts.sort (· ≥ ·)
  have hsumL_eq : L.sum = n := by
    have h1 : (L : Multiset ℕ) = lam.parts := Multiset.sort_eq lam.parts (· ≥ ·)
    have h2 : L.sum = lam.parts.sum := by rw [← Multiset.sum_coe, h1]
    rw [h2, lam.parts_sum]
  have hlen : L.length ≤ n := by
    have hposL : ∀ x ∈ L, 1 ≤ x := by
      intro x hx
      have hx' : x ∈ lam.parts := (Multiset.mem_sort (· ≥ ·)).mp hx
      exact lam.parts_pos hx'
    have hle : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro hl
        have ha : 1 ≤ a := hl a List.mem_cons_self
        have ht : t.length ≤ t.sum := ih (fun x hx => hl x (List.mem_cons_of_mem a hx))
        simp only [List.length_cons, List.sum_cons]
        omega
    have := hle L hposL
    omega
  have hsum_fin : (∑ i : Fin n, L[i.val]?.getD 0) = L.sum := by
    rw [Fin.sum_univ_eq_sum_range (fun k => L[k]?.getD 0) n]
    have hsplit : (∑ k ∈ Finset.range n, L[k]?.getD 0) =
        (∑ k ∈ Finset.range L.length, L[k]?.getD 0) +
        (∑ k ∈ Finset.Ico L.length n, L[k]?.getD 0) := by
      rw [← Finset.sum_union]
      · congr 1
        ext k
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      · exact Finset.disjoint_left.mpr fun k h1 h2 => by
          simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hsplit]
    have hzero : ∑ k ∈ Finset.Ico L.length n, L[k]?.getD 0 = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hge : L.length ≤ k := (Finset.mem_Ico.mp hk).1
      simp [List.getElem?_eq_none hge]
    rw [hzero, add_zero]
    rw [← Fin.sum_univ_eq_sum_range (fun k => L[k]?.getD 0) L.length]
    have hget : ∀ i : Fin L.length, L[i.val]?.getD 0 = L[i.val] := fun i => by simp
    simp_rw [hget]
    exact (List.sum_ofFn (f := fun i : Fin L.length => L[i.val])).symm.trans (by simp)
  rw [hsum_fin, hsumL_eq]

private lemma sum_stair_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (∑ i : Fin n, (n - 1 - (σ i).val)) = ∑ i : Fin n, (n - 1 - i.val) :=
  Equiv.sum_comp σ (fun i : Fin n => n - 1 - i.val)

private lemma powerSum_triple_eq {n : ℕ} (ρ : Nat.Partition n) :
    let u : (Fin n × Fin n × Fin n) → MvPolynomial (Fin 3 × Fin n) ℚ :=
      fun t => MvPolynomial.X (0, t.1) * MvPolynomial.X (1, t.2.1) * MvPolynomial.X (2, t.2.2)
    emb 0 (powerSumProduct ρ) * emb 1 (powerSumProduct ρ) * emb 2 (powerSumProduct ρ) =
      (ρ.parts.map fun r => ∑ t : Fin n × Fin n × Fin n, u t ^ r).prod := by
  intro u
  have hsingle : ∀ r : ℕ,
      (∑ i : Fin n, (MvPolynomial.X (0, i) : MvPolynomial (Fin 3 × Fin n) ℚ) ^ r) *
      (∑ j : Fin n, (MvPolynomial.X (1, j) : MvPolynomial (Fin 3 × Fin n) ℚ) ^ r) *
      (∑ k : Fin n, (MvPolynomial.X (2, k) : MvPolynomial (Fin 3 × Fin n) ℚ) ^ r) =
      ∑ t : Fin n × Fin n × Fin n, u t ^ r := by
    intro r
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, u, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [Finset.sum_mul_sum]
  have hemb_ps : ∀ c : Fin 3,
      emb c (powerSumProduct ρ) =
        (ρ.parts.map fun r => ∑ i : Fin n, (MvPolynomial.X (c, i) : MvPolynomial (Fin 3 × Fin n) ℚ) ^ r).prod := by
    intro c
    simp only [powerSumProduct, map_multiset_prod, Multiset.map_map, Function.comp_def, map_sum,
      map_pow]
    congr 1
    refine Multiset.map_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [emb]
  rw [hemb_ps 0, hemb_ps 1, hemb_ps 2]
  let P : Fin 3 → Multiset ℕ → MvPolynomial (Fin 3 × Fin n) ℚ := fun c s =>
    (s.map fun r => ∑ i : Fin n, (MvPolynomial.X (c, i) : MvPolynomial (Fin 3 × Fin n) ℚ) ^ r).prod
  change P 0 ρ.parts * P 1 ρ.parts * P 2 ρ.parts = _
  induction ρ.parts using Multiset.induction_on with
  | empty => simp [P]
  | cons r s ih =>
    simp only [P, Multiset.map_cons, Multiset.prod_cons] at ih ⊢
    calc
      ((∑ i : Fin n, MvPolynomial.X (0, i) ^ r) * (s.map fun r => ∑ i : Fin n, MvPolynomial.X (0, i) ^ r).prod) *
          ((∑ j : Fin n, MvPolynomial.X (1, j) ^ r) * (s.map fun r => ∑ j : Fin n, MvPolynomial.X (1, j) ^ r).prod) *
          ((∑ k : Fin n, MvPolynomial.X (2, k) ^ r) * (s.map fun r => ∑ k : Fin n, MvPolynomial.X (2, k) ^ r).prod)
        = ((∑ i : Fin n, MvPolynomial.X (0, i) ^ r) *
            (∑ j : Fin n, MvPolynomial.X (1, j) ^ r) *
            (∑ k : Fin n, MvPolynomial.X (2, k) ^ r)) *
          ((s.map fun r => ∑ i : Fin n, MvPolynomial.X (0, i) ^ r).prod *
            (s.map fun r => ∑ j : Fin n, MvPolynomial.X (1, j) ^ r).prod *
            (s.map fun r => ∑ k : Fin n, MvPolynomial.X (2, k) ^ r).prod) := by ring
      _ = (∑ t : Fin n × Fin n × Fin n, u t ^ r) * (s.map fun r => ∑ t : Fin n × Fin n × Fin n, u t ^ r).prod := by
        rw [hsingle r, ih]

private lemma prod_triple_pow_eq_monomial {n : ℕ}
    (a : Fin n → Fin n → Fin n → Fin (n + 1)) :
    (∏ t : Fin n × Fin n × Fin n,
      ((MvPolynomial.X (0, t.1) : MvPolynomial (Fin 3 × Fin n) ℚ) *
        MvPolynomial.X (1, t.2.1) * MvPolynomial.X (2, t.2.2)) ^ (a t.1 t.2.1 t.2.2).val) =
      MvPolynomial.monomial
        (combExp
          (Finsupp.equivFunOnFinite.symm fun i => ∑ j, ∑ k, (a i j k).val)
          (Finsupp.equivFunOnFinite.symm fun j => ∑ i, ∑ k, (a i j k).val)
          (Finsupp.equivFunOnFinite.symm fun k => ∑ i, ∑ j, (a i j k).val)) (1 : ℚ) := by
  have h1 : ∀ t : Fin n × Fin n × Fin n,
      ((MvPolynomial.X (0, t.1) : MvPolynomial (Fin 3 × Fin n) ℚ) *
        MvPolynomial.X (1, t.2.1) * MvPolynomial.X (2, t.2.2)) ^ (a t.1 t.2.1 t.2.2).val =
      MvPolynomial.monomial
        (Finsupp.single (0, t.1) (a t.1 t.2.1 t.2.2).val +
          Finsupp.single (1, t.2.1) (a t.1 t.2.1 t.2.2).val +
          Finsupp.single (2, t.2.2) (a t.1 t.2.1 t.2.2).val) (1 : ℚ) := by
    intro t
    rw [mul_pow, mul_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul,
      mul_one, mul_one]
  simp_rw [h1]
  have hprod_mon : ∀ (s : Finset (Fin n × Fin n × Fin n)) (g : (Fin n × Fin n × Fin n) → (Fin 3 × Fin n) →₀ ℕ),
      (∏ x ∈ s, MvPolynomial.monomial (g x) (1 : ℚ)) =
        MvPolynomial.monomial (∑ x ∈ s, g x) (1 : ℚ) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, MvPolynomial.monomial_mul, mul_one]
  trans MvPolynomial.monomial
    (∑ t : Fin n × Fin n × Fin n,
      (Finsupp.single (0, t.1) (a t.1 t.2.1 t.2.2).val +
        Finsupp.single (1, t.2.1) (a t.1 t.2.1 t.2.2).val +
        Finsupp.single (2, t.2.2) (a t.1 t.2.1 t.2.2).val)) (1 : ℚ)
  · exact hprod_mon Finset.univ _
  apply congrArg (fun d => MvPolynomial.monomial d (1 : ℚ))
  ext ⟨c, idx⟩
  simp only [Finsupp.finsetSum_apply, Finsupp.add_apply, Finsupp.single_apply]
  have hc : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
  rcases hc with rfl | rfl | rfl
  · rw [combExp_apply_zero]
    change (∑ t : Fin n × Fin n × Fin n,
      ((if (0, t.1) = ((0 : Fin 3), idx) then (a t.1 t.2.1 t.2.2).val else 0) +
       (if (1, t.2.1) = ((0 : Fin 3), idx) then (a t.1 t.2.1 t.2.2).val else 0) +
       (if (2, t.2.2) = ((0 : Fin 3), idx) then (a t.1 t.2.1 t.2.2).val else 0))) =
      ∑ j, ∑ k, (a idx j k).val
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    simp [Finset.sum_ite_eq']
  · rw [combExp_apply_one]
    change (∑ t : Fin n × Fin n × Fin n,
      ((if (0, t.1) = ((1 : Fin 3), idx) then (a t.1 t.2.1 t.2.2).val else 0) +
       (if (1, t.2.1) = ((1 : Fin 3), idx) then (a t.1 t.2.1 t.2.2).val else 0) +
       (if (2, t.2.2) = ((1 : Fin 3), idx) then (a t.1 t.2.1 t.2.2).val else 0))) =
      ∑ i, ∑ k, (a i idx k).val
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    simp only [Prod.mk.injEq, Fin.isValue, zero_ne_one, false_and, ↓reduceIte, true_and,
      Fin.reduceEq, add_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Finset.sum_ite_eq']
  · rw [combExp_apply_two]
    change (∑ t : Fin n × Fin n × Fin n,
      ((if (0, t.1) = ((2 : Fin 3), idx) then (a t.1 t.2.1 t.2.2).val else 0) +
       (if (1, t.2.1) = ((2 : Fin 3), idx) then (a t.1 t.2.1 t.2.2).val else 0) +
       (if (2, t.2.2) = ((2 : Fin 3), idx) then (a t.1 t.2.1 t.2.2).val else 0))) =
      ∑ i, ∑ j, (a i j idx).val
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    simp only [Prod.mk.injEq, Fin.isValue, Fin.reduceEq, false_and, ↓reduceIte, true_and,
      add_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Finset.sum_ite_eq']

theorem h1_proof : H1 := by
  intro n lam μ ν
  let P := Equiv.Perm (Fin n)
  let X := P × P × P × (Fin n → Fin n → Fin n → Fin (n + 1))
  let w : X → ℚ := fun x =>
    ((↑(Equiv.Perm.sign x.1 * Equiv.Perm.sign x.2.1 * Equiv.Perm.sign x.2.2.1) : ℤ) : ℚ)
  let tables := Finset.univ.filter fun x : X =>
    let a := x.2.2.2
    (∀ i, (∑ j, ∑ k, (a i j k).val) + (n - 1 - (x.1 i).val) = shiftedExponents lam i) ∧
    (∀ j, (∑ i, ∑ k, (a i j k).val) + (n - 1 - (x.2.1 j).val) = shiftedExponents μ j) ∧
    (∀ k, (∑ i, ∑ j, (a i j k).val) + (n - 1 - (x.2.2.1 k).val) = shiftedExponents ν k)
  change kronecker lam μ ν = ∑ x ∈ tables, w x
  let target : (Fin 3 × Fin n) →₀ ℕ :=
    combExp (shiftedExponents lam) (shiftedExponents μ) (shiftedExponents ν)
  let u : (Fin n × Fin n × Fin n) → MvPolynomial (Fin 3 × Fin n) ℚ :=
    fun t => MvPolynomial.X (0, t.1) * MvPolynomial.X (1, t.2.1) * MvPolynomial.X (2, t.2.2)
  let G : MvPolynomial (Fin 3 × Fin n) ℚ :=
    ∑ ρ : Nat.Partition n,
      (centralizerSize ρ : ℚ)⁻¹ •
        (emb 0 (powerSumProduct ρ) * emb 1 (powerSumProduct ρ) * emb 2 (powerSumProduct ρ))
  let F : MvPolynomial (Fin 3 × Fin n) ℚ :=
    emb 0 (vandermonde n) * emb 1 (vandermonde n) * emb 2 (vandermonde n) * G
  have hside1 : MvPolynomial.coeff target F = kronecker lam μ ν := by
    dsimp only [F, G]
    rw [Finset.mul_sum, MvPolynomial.coeff_sum]
    unfold kronecker
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [mul_smul_comm, MvPolynomial.coeff_smul, smul_eq_mul]
    have hrearr :
        emb 0 (vandermonde n) * emb 1 (vandermonde n) * emb 2 (vandermonde n) *
          (emb 0 (powerSumProduct ρ) * emb 1 (powerSumProduct ρ) * emb 2 (powerSumProduct ρ)) =
        emb 0 (vandermonde n * powerSumProduct ρ) *
          emb 1 (vandermonde n * powerSumProduct ρ) *
          emb 2 (vandermonde n * powerSumProduct ρ) := by
      simp only [map_mul]
      ring
    rw [hrearr, coeff_triple_emb]
    unfold characterValue
    rw [div_eq_inv_mul]
  have hG : G =
      ∑ a ∈ Finset.univ.filter
        (fun a : Fin n → Fin n → Fin n → Fin (n + 1) =>
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (a i j k).val = n),
        MvPolynomial.monomial
          (combExp
            (Finsupp.equivFunOnFinite.symm fun i => ∑ j, ∑ k, (a i j k).val)
            (Finsupp.equivFunOnFinite.symm fun j => ∑ i, ∑ k, (a i j k).val)
            (Finsupp.equivFunOnFinite.symm fun k => ∑ i, ∑ j, (a i j k).val)) (1 : ℚ) := by
    have h1 : G = ∑ ρ : Nat.Partition n,
        (centralizerSize ρ : ℚ)⁻¹ • ((ρ.parts.map fun r => ∑ t : Fin n × Fin n × Fin n, u t ^ r).prod) := by
      dsimp only [G]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [powerSum_triple_eq ρ]
    rw [h1, weighted_burnside u]
    let eCurry : ((Fin n × Fin n × Fin n) → Fin (n + 1)) ≃
        (Fin n → Fin n → Fin n → Fin (n + 1)) :=
      { toFun := fun g i j k => g (i, j, k)
        invFun := fun a t => a t.1 t.2.1 t.2.2
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine Finset.sum_bij (fun g _ => eCurry g) ?_ ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      simpa [eCurry, Fintype.sum_prod_type] using hg
    · intro g1 _ g2 _ h
      exact eCurry.injective h
    · intro a ha
      refine ⟨eCurry.symm a, ?_, eCurry.apply_symm_apply a⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      simpa [eCurry, Fintype.sum_prod_type] using ha
    · intro g _
      exact prod_triple_pow_eq_monomial (eCurry g)
  have hvand_emb : ∀ c : Fin 3,
      emb c (vandermonde n) =
        ∑ σ : P, ((Equiv.Perm.sign σ : ℤ) : ℚ) •
          MvPolynomial.monomial (Finsupp.mapDomain (Prod.mk c) (stairExp σ)) (1 : ℚ) := by
    intro c
    rw [vandermonde_eq_sum n, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [zsmul_eq_mul, map_mul, emb_monomial]
    have hcast : emb c ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n) ℤ) =
        MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℚ) := by
      simp [emb]
    rw [hcast, MvPolynomial.C_mul', Int.cast_one]
  have hside2 : MvPolynomial.coeff target F = ∑ x ∈ tables, w x := by
    let ValidA := Finset.univ.filter
      (fun a : Fin n → Fin n → Fin n → Fin (n + 1) =>
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (a i j k).val = n)
    have hF_expand : F =
        ∑ σ₁ : P, ∑ σ₂ : P, ∑ σ₃ : P, ∑ a ∈ ValidA,
          w (σ₁, σ₂, σ₃, a) •
            MvPolynomial.monomial
              (combExp
                (Finsupp.equivFunOnFinite.symm fun i =>
                  (∑ j, ∑ k, (a i j k).val) + (n - 1 - (σ₁ i).val))
                (Finsupp.equivFunOnFinite.symm fun j =>
                  (∑ i, ∑ k, (a i j k).val) + (n - 1 - (σ₂ j).val))
                (Finsupp.equivFunOnFinite.symm fun k =>
                  (∑ i, ∑ j, (a i j k).val) + (n - 1 - (σ₃ k).val))) (1 : ℚ) := by
      dsimp only [F]
      rw [hvand_emb 0, hvand_emb 1, hvand_emb 2, hG, mul_assoc, mul_assoc]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ₁ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ₂ _ => ?_
      rw [← mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ₃ _ => ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, MvPolynomial.monomial_mul, mul_one]
      have hw_eq :
          ((Equiv.Perm.sign σ₃ : ℤ) : ℚ) *
            (((Equiv.Perm.sign σ₂ : ℤ) : ℚ) * ((Equiv.Perm.sign σ₁ : ℤ) : ℚ)) =
          w (σ₁, σ₂, σ₃, a) := by
        simp [w, Units.val_mul]
        ring
      rw [hw_eq]
      congr 1
      apply congrArg (fun d => MvPolynomial.monomial d (1 : ℚ))
      ext ⟨c, idx⟩
      have hc : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
      rcases hc with rfl | rfl | rfl
      · simp only [Finsupp.add_apply, combExp_apply_zero]
        have h0 : Finsupp.mapDomain (Prod.mk (0 : Fin 3)) (stairExp σ₁) (0, idx) = n - 1 - (σ₁ idx).val := by
          rw [Finsupp.mapDomain_apply (fun _ _ h => (Prod.mk.inj h).2)]; rfl
        have h1 : Finsupp.mapDomain (Prod.mk (1 : Fin 3)) (stairExp σ₂) (0, idx) = 0 :=
          Finsupp.mapDomain_of_notMem_range (stairExp σ₂) (0, idx) (by simp)
        have h2 : Finsupp.mapDomain (Prod.mk (2 : Fin 3)) (stairExp σ₃) (0, idx) = 0 :=
          Finsupp.mapDomain_of_notMem_range (stairExp σ₃) (0, idx) (by simp)
        rw [h0, h1, h2]
        change n - 1 - (σ₁ idx).val + 0 + 0 + (∑ j, ∑ k, (a idx j k).val) =
          (∑ j, ∑ k, (a idx j k).val) + (n - 1 - (σ₁ idx).val)
        omega
      · simp only [Finsupp.add_apply, combExp_apply_one]
        have h0 : Finsupp.mapDomain (Prod.mk (0 : Fin 3)) (stairExp σ₁) (1, idx) = 0 :=
          Finsupp.mapDomain_of_notMem_range (stairExp σ₁) (1, idx) (by simp)
        have h1 : Finsupp.mapDomain (Prod.mk (1 : Fin 3)) (stairExp σ₂) (1, idx) = n - 1 - (σ₂ idx).val := by
          rw [Finsupp.mapDomain_apply (fun _ _ h => (Prod.mk.inj h).2)]; rfl
        have h2 : Finsupp.mapDomain (Prod.mk (2 : Fin 3)) (stairExp σ₃) (1, idx) = 0 :=
          Finsupp.mapDomain_of_notMem_range (stairExp σ₃) (1, idx) (by simp)
        rw [h0, h1, h2]
        change 0 + (n - 1 - (σ₂ idx).val) + 0 + (∑ i, ∑ k, (a i idx k).val) =
          (∑ i, ∑ k, (a i idx k).val) + (n - 1 - (σ₂ idx).val)
        omega
      · simp only [Finsupp.add_apply, combExp_apply_two]
        have h0 : Finsupp.mapDomain (Prod.mk (0 : Fin 3)) (stairExp σ₁) (2, idx) = 0 :=
          Finsupp.mapDomain_of_notMem_range (stairExp σ₁) (2, idx) (by simp)
        have h1 : Finsupp.mapDomain (Prod.mk (1 : Fin 3)) (stairExp σ₂) (2, idx) = 0 :=
          Finsupp.mapDomain_of_notMem_range (stairExp σ₂) (2, idx) (by simp)
        have h2 : Finsupp.mapDomain (Prod.mk (2 : Fin 3)) (stairExp σ₃) (2, idx) = n - 1 - (σ₃ idx).val := by
          rw [Finsupp.mapDomain_apply (fun _ _ h => (Prod.mk.inj h).2)]; rfl
        rw [h0, h1, h2]
        change 0 + 0 + (n - 1 - (σ₃ idx).val) + (∑ i, ∑ j, (a i j idx).val) =
          (∑ i, ∑ j, (a i j idx).val) + (n - 1 - (σ₃ idx).val)
        omega
    rw [hF_expand]
    simp_rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    have hcond : ∀ (σ₁ σ₂ σ₃ : P) (a : Fin n → Fin n → Fin n → Fin (n + 1)),
        (combExp
          (Finsupp.equivFunOnFinite.symm fun i => (∑ j, ∑ k, (a i j k).val) + (n - 1 - (σ₁ i).val))
          (Finsupp.equivFunOnFinite.symm fun j => (∑ i, ∑ k, (a i j k).val) + (n - 1 - (σ₂ j).val))
          (Finsupp.equivFunOnFinite.symm fun k => (∑ i, ∑ j, (a i j k).val) + (n - 1 - (σ₃ k).val)) =
          target) ↔ (σ₁, σ₂, σ₃, a) ∈ tables := by
      intro σ₁ σ₂ σ₃ a
      rw [combExp_eq_iff]
      simp only [tables, Finset.mem_filter, Finset.mem_univ, true_and, DFunLike.ext_iff]
      rfl
    simp_rw [hcond]
    have hvalid_of_mem : ∀ (σ₁ σ₂ σ₃ : P) (a : Fin n → Fin n → Fin n → Fin (n + 1)),
        (σ₁, σ₂, σ₃, a) ∈ tables → a ∈ ValidA := by
      intro σ₁ σ₂ σ₃ a hmem
      have h1 := (Finset.mem_filter.mp hmem).2.1
      simp only [ValidA, Finset.mem_filter, Finset.mem_univ, true_and]
      have hsum1 : (∑ i : Fin n, ((∑ j, ∑ k, (a i j k).val) + (n - 1 - (σ₁ i).val))) =
          ∑ i : Fin n, shiftedExponents lam i :=
        Finset.sum_congr rfl fun i _ => h1 i
      rw [Finset.sum_add_distrib, sum_stair_perm σ₁, sum_shiftedExponents lam] at hsum1
      omega
    have hinner_extend : ∀ (σ₁ σ₂ σ₃ : P),
        (∑ a ∈ ValidA, if (σ₁, σ₂, σ₃, a) ∈ tables then w (σ₁, σ₂, σ₃, a) else 0) =
        ∑ a : Fin n → Fin n → Fin n → Fin (n + 1),
          if (σ₁, σ₂, σ₃, a) ∈ tables then w (σ₁, σ₂, σ₃, a) else 0 := by
      intro σ₁ σ₂ σ₃
      refine Finset.sum_subset (Finset.subset_univ ValidA) fun a _ hnot => ?_
      rw [if_neg (fun hmem => hnot (hvalid_of_mem σ₁ σ₂ σ₃ a hmem))]
    simp_rw [hinner_extend]
    have hcollapse :
        (∑ σ₁ : P, ∑ σ₂ : P, ∑ σ₃ : P, ∑ a : Fin n → Fin n → Fin n → Fin (n + 1),
          if (σ₁, σ₂, σ₃, a) ∈ tables then w (σ₁, σ₂, σ₃, a) else 0) =
        ∑ x : X, if x ∈ tables then w x else 0 := by
      symm
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σ₁ _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σ₂ _ => ?_
      rw [Fintype.sum_prod_type]
    rw [hcollapse, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact hside1.symm.trans hside2

end KroneckerH1

theorem OMA.solution :
    OMA.R_wp_give_a_combinatorial_interpretation_of_the_kronecker_coefficients_R1.H1 :=
  KroneckerH1.h1_proof
