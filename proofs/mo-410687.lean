import OMAStatements.S_mo_410687
import Mathlib

open OMA.S_mo_410687

private lemma cycT_pow (n : ℕ) [NeZero n] (k : ℕ) :
    cycT n ^ k = AddMonoidAlgebra.single (k : ZMod n) (1 : ℤ) := by
  induction k with
  | zero => simp; rfl
  | succ k ih =>
    rw [pow_succ, ih, cycT, AddMonoidAlgebra.single_mul_single, mul_one, Nat.cast_succ]

private lemma cycN_mul_coeff (n : ℕ) [NeZero n] (p : AddMonoidAlgebra ℤ (ZMod n)) (j : ZMod n) :
    (cycN n * p).coeff j = cycAug n p := by
  rw [cycN, Finset.sum_mul, show (∑ i : ZMod n, AddMonoidAlgebra.single i (1 : ℤ) * p).coeff j =
      ∑ i : ZMod n, (AddMonoidAlgebra.single i (1 : ℤ) * p).coeff j by
    induction (Finset.univ : Finset (ZMod n)) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      rw [AddMonoidAlgebra.coeff_add]; change (AddMonoidAlgebra.single a 1 * p).coeff j + _ = _; rw [ih]]
  have hsingle : ∀ i : ZMod n, (AddMonoidAlgebra.single i (1 : ℤ) * p).coeff j = p.coeff (j - i) := by
    intro i
    rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]
  simp_rw [hsingle]
  exact Fintype.sum_equiv (Equiv.subLeft j) _ _ (fun _ => rfl)

private lemma cycT_sub_one_mul_coeff (n : ℕ) [NeZero n] (p : AddMonoidAlgebra ℤ (ZMod n)) (j : ZMod n) :
    ((cycT n - 1) * p).coeff j = p.coeff (j - 1) - p.coeff j := by
  rw [sub_mul, one_mul]
  change (cycT n * p).coeff j - p.coeff j = _
  rw [cycT, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]

theorem OMA.solution : type_of% @OMA.S_mo_410687.main := by
  intro n hn
  have haug_single : ∀ (i : ZMod n) (a : ℤ), cycAug n (AddMonoidAlgebra.single i a) = a := by
    intro i a
    change ∑ j : ZMod n, (AddMonoidAlgebra.single i a).coeff j = a
    rw [AddMonoidAlgebra.coeff_single, Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  have haug_surj : Function.Surjective (cycAug n) :=
    fun a => ⟨AddMonoidAlgebra.single 0 a, haug_single 0 a⟩
  have haug_tm1 : cycAug n (cycT n - 1) = 0 := by
    rw [map_sub, map_one, cycT, haug_single, sub_self]
  have hN_tm1 : cycN n * (cycT n - 1) = 0 := by
    apply AddMonoidAlgebra.coeff_injective; ext j
    rw [cycN_mul_coeff, haug_tm1]; rfl
  have htm1_N : (cycT n - 1) * cycN n = 0 := by
    apply AddMonoidAlgebra.coeff_injective; ext j
    rw [cycT_sub_one_mul_coeff]
    have hconst : ∀ x : ZMod n, (cycN n).coeff x = 1 := by
      intro x
      have h : (cycN n).coeff x = ∑ i : ZMod n, (AddMonoidAlgebra.single i (1 : ℤ)).coeff x := by
        rw [cycN]
        induction (Finset.univ : Finset (ZMod n)) using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          rw [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, ih]
      rw [h, Finset.sum_eq_single x]
      · simp [AddMonoidAlgebra.coeff_single]
      · intro b _ hb; simp [AddMonoidAlgebra.coeff_single, hb.symm]
      · intro h0; exact absurd (Finset.mem_univ x) h0
    rw [hconst, hconst, sub_self]; rfl
  have hker_aug : ∀ p : AddMonoidAlgebra ℤ (ZMod n), cycAug n p = 0 ↔ ∃ q, (cycT n - 1) * q = p := by
    intro p
    constructor
    · intro h0
      refine ⟨∑ k ∈ Finset.range n, (p.coeff (k : ZMod n)) • ∑ r ∈ Finset.range k, cycT n ^ r, ?_⟩
      rw [Finset.mul_sum]
      have hterm : ∀ k ∈ Finset.range n,
          (cycT n - 1) * ((p.coeff (k : ZMod n)) • ∑ r ∈ Finset.range k, cycT n ^ r) =
            (p.coeff (k : ZMod n)) • (cycT n ^ k - 1) := by
        intro k _
        rw [mul_smul_comm, mul_geom_sum]
      rw [Finset.sum_congr rfl hterm]
      have hsplit : ∑ k ∈ Finset.range n, (p.coeff (k : ZMod n)) • (cycT n ^ k - 1) =
          (∑ k ∈ Finset.range n, (p.coeff (k : ZMod n)) • cycT n ^ k) -
            (∑ k ∈ Finset.range n, p.coeff (k : ZMod n)) • (1 : AddMonoidAlgebra ℤ (ZMod n)) := by
        simp_rw [smul_sub]
        rw [Finset.sum_sub_distrib, Finset.sum_smul]
      rw [hsplit]
      have hsum_eq : ∑ k ∈ Finset.range n, p.coeff (k : ZMod n) = cycAug n p := by
        change ∑ k ∈ Finset.range n, p.coeff (k : ZMod n) = ∑ i : ZMod n, p.coeff i
        have hbij : Finset.univ.image (fun i : ZMod n => i.val) = Finset.range n := by
          ext k
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
          constructor
          · rintro ⟨i, rfl⟩; exact ZMod.val_lt i
          · intro hk; exact ⟨(k : ZMod n), ZMod.val_natCast_of_lt hk⟩
        rw [← hbij, Finset.sum_image (fun a _ b _ h => ZMod.val_injective n h)]
        refine Finset.sum_congr rfl fun i _ => by rw [ZMod.natCast_zmod_val]
      rw [hsum_eq, h0, zero_smul, sub_zero]
      apply AddMonoidAlgebra.coeff_injective; ext j
      have hsum_c : (∑ k ∈ Finset.range n, (p.coeff (k : ZMod n)) • cycT n ^ k).coeff j =
          ∑ k ∈ Finset.range n, (p.coeff (k : ZMod n)) * (cycT n ^ k).coeff j := by
        induction (Finset.range n) using Finset.induction with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          rw [AddMonoidAlgebra.coeff_add]; change (p.coeff (a : ZMod n) • cycT n ^ a).coeff j + _ = _; rw [ih, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      rw [hsum_c]
      rw [Finset.sum_eq_single j.val]
      · rw [ZMod.natCast_zmod_val, cycT_pow, ZMod.natCast_zmod_val,
          AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_pos rfl, mul_one]
      · intro k hk hne
        rw [cycT_pow, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        have hklt : k < n := Finset.mem_range.mp hk
        have hkne : (k : ZMod n) ≠ j := fun h => hne (by
          rw [← ZMod.val_natCast_of_lt hklt, h])
        rw [if_neg hkne, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (ZMod.val_lt j)) hnot
    · rintro ⟨q, rfl⟩
      rw [map_mul, haug_tm1, zero_mul]
  have hker_N : ∀ p : AddMonoidAlgebra ℤ (ZMod n), cycN n * p = 0 ↔ ∃ q, (cycT n - 1) * q = p := by
    intro p
    rw [← hker_aug p]
    constructor
    · intro h0
      have := congrArg (fun r => r.coeff 0) h0
      rwa [cycN_mul_coeff] at this
    · intro h0
      apply AddMonoidAlgebra.coeff_injective; ext j
      rw [cycN_mul_coeff, h0]; rfl
  have hker_tm1 : ∀ p : AddMonoidAlgebra ℤ (ZMod n), (cycT n - 1) * p = 0 ↔ ∃ q, cycN n * q = p := by
    intro p
    constructor
    · intro h0
      have hstep : ∀ j : ZMod n, p.coeff (j - 1) = p.coeff j := by
        intro j
        have := congrArg (fun r => r.coeff j) h0
        rw [cycT_sub_one_mul_coeff] at this
        exact sub_eq_zero.mp this
      have hnat : ∀ k : ℕ, p.coeff (k : ZMod n) = p.coeff 0 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have h := hstep ((k + 1 : ℕ) : ZMod n)
          rw [show ((k + 1 : ℕ) : ZMod n) - 1 = (k : ZMod n) by push_cast; ring] at h
          rw [← h, ih]
      refine ⟨AddMonoidAlgebra.single 0 (p.coeff 0), ?_⟩
      apply AddMonoidAlgebra.coeff_injective; ext j
      rw [cycN_mul_coeff, haug_single, ← ZMod.natCast_zmod_val j, hnat]
    · rintro ⟨q, rfl⟩
      rw [← mul_assoc, htm1_N, zero_mul]
  refine ⟨⟨haug_surj, haug_tm1, htm1_N, hN_tm1, hker_aug, hker_N, hker_tm1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · -- coboundary composition is zero
    intro k
    ext
    by_cases hk : k % 2 = 0
    · simp [cycCobound, hk]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp [cycCobound, hk, hk1]
  · -- H^0 = Z
    have hker0 : LinearMap.ker (cycCobound n 0) = ⊤ := by simp [cycCobound]
    exact ⟨{
      toFun := fun x => x.1
      invFun := fun z => ⟨z, by rw [hker0]; trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }⟩
  · -- H^{2j+1} = 0
    intro j
    have heven : (2 * j) % 2 = 0 := by omega
    have hodd : (2 * j + 1) % 2 = 1 := by omega
    have hker_bot : LinearMap.ker (cycCobound n (2 * j + 1)) = ⊥ := by
      ext x
      simp only [LinearMap.mem_ker, cycCobound, hodd, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
        LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, Submodule.mem_bot]
      have hne : (n : ℤ) ≠ 0 := by exact_mod_cast hn.out
      exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hne, fun h => by rw [h, mul_zero]⟩
    refine subsingleton_iff.mpr fun q1 q2 => ?_
    induction q1 using Submodule.Quotient.induction_on with
    | H x =>
      induction q2 using Submodule.Quotient.induction_on with
      | H y =>
        have hx : x.1 = 0 := by simpa [hker_bot] using x.2
        have hy : y.1 = 0 := by simpa [hker_bot] using y.2
        have : x = y := Subtype.ext (hx.trans hy.symm)
        rw [this]
  · -- H^{2j+2} = ZMod n
    intro j
    have hodd : (2 * j + 1) % 2 = 1 := by omega
    have heven : (2 * j + 2) % 2 = 0 := by omega
    let f : ↥(LinearMap.ker (cycCobound n (2 * j + 2))) →+ ZMod n :=
      { toFun := fun x => (x.1 : ZMod n)
        map_zero' := by change ((0 : ℤ) : ZMod n) = 0; simp
        map_add' := fun _ _ => by push_cast; rfl }
    have hker_f : LinearMap.ker f.toIntLinearMap =
        (LinearMap.range (cycCobound n (2 * j + 1))).comap
          (LinearMap.ker (cycCobound n (2 * j + 2))).subtype := by
      ext x
      change (x.1 : ZMod n) = 0 ↔ ∃ c : ℤ, cycCobound n (2 * j + 1) c = x.1
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hco : ∀ c : ℤ, cycCobound n (2 * j + 1) c = (n : ℤ) * c := fun c => by
        simp [cycCobound, hodd]
      simp_rw [hco]
      exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
    have hf_surj : Function.Surjective f := fun z =>
      ⟨⟨(z.val : ℤ), by simp [cycCobound, heven]⟩, by simp [f]⟩
    let Q := ↥(LinearMap.ker (cycCobound n (2 * j + 2))) ⧸
      (LinearMap.range (cycCobound n (2 * j + 1))).comap
        (LinearMap.ker (cycCobound n (2 * j + 2))).subtype
    let g : Q →+ ZMod n :=
      QuotientAddGroup.lift _ f (fun x hx => by
        exact (SetLike.ext_iff.mp hker_f x).mpr hx)
    refine ⟨AddEquiv.ofBijective g ⟨?_, ?_⟩⟩
    · intro q1 q2 hq
      induction q1 using Submodule.Quotient.induction_on with
      | H x =>
        induction q2 using Submodule.Quotient.induction_on with
        | H y =>
          rw [Submodule.Quotient.eq]
          have hfx : f (x - y) = 0 := by
            rw [map_sub]
            have : f x = f y := hq
            rw [this, sub_self]
          have hmem : x - y ∈ f.toIntLinearMap.ker := hfx
          exact (SetLike.ext_iff.mp hker_f (x - y)).mp hmem
    · intro z
      obtain ⟨x, rfl⟩ := hf_surj z
      exact ⟨QuotientAddGroup.mk x, rfl⟩
  · -- Polynomial quotient Z[T]/(nT) ≃+ Z x (Nat ->0 ZMod n) and order n of T^{j+1}
    let I : Ideal (Polynomial ℤ) := Ideal.span {Polynomial.C (n : ℤ) * Polynomial.X}
    let Q := Polynomial ℤ ⧸ I
    let φ : Polynomial ℤ →+ ℤ × (ℕ →₀ ZMod n) :=
      { toFun := fun p =>
          (p.coeff 0,
            p.toFinsupp.coeff.sum fun k a => if k = 0 then 0 else Finsupp.single (k - 1) (a : ZMod n))
        map_zero' := by simp
        map_add' := fun p q => by
          apply Prod.ext
          · simp
          · change (p + q).toFinsupp.coeff.sum (fun k a => if k = 0 then 0 else Finsupp.single (k - 1) (a : ZMod n)) = _
            rw [Polynomial.toFinsupp_add, AddMonoidAlgebra.coeff_add]
            exact Finsupp.sum_add_index'
              (fun k => by split_ifs <;> simp)
              (fun k a b => by split_ifs <;> simp [Int.cast_add, Finsupp.single_add]) }
    have hφ_mon : ∀ (k : ℕ) (a : ℤ),
        φ (Polynomial.monomial k a) =
          if k = 0 then (a, 0) else (0, Finsupp.single (k - 1) (a : ZMod n)) := by
      intro k a
      have hφ_def : φ (Polynomial.monomial k a) =
          ((Polynomial.monomial k a).coeff 0,
            (Polynomial.monomial k a).toFinsupp.coeff.sum
              fun r b => if r = 0 then (0 : ℕ →₀ ZMod n) else Finsupp.single (r - 1) (b : ZMod n)) := rfl
      rw [hφ_def, Polynomial.toFinsupp_monomial, AddMonoidAlgebra.coeff_single,
        Finsupp.sum_single_index (by split_ifs <;> simp)]
      apply Prod.ext
      · dsimp only
        split_ifs with hk
        · subst hk; simp
        · simp [Polynomial.coeff_monomial, hk]
      · dsimp only
        split_ifs <;> simp
    have hker_φ : ∀ p : Polynomial ℤ, p ∈ I ↔ φ p = 0 := by
      intro p
      constructor
      · intro hp
        rw [Ideal.mem_span_singleton] at hp
        obtain ⟨q, rfl⟩ := hp
        have hq : Polynomial.C (n : ℤ) * Polynomial.X * q =
            ∑ k ∈ q.support, Polynomial.monomial (k + 1) ((n : ℤ) * q.coeff k) := by
          conv_lhs => rw [q.as_sum_support, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
            Polynomial.C_mul, pow_succ]; ring
        rw [hq, map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [hφ_mon (k + 1), if_neg (Nat.succ_ne_zero k)]
        apply Prod.ext
        · rfl
        · change Finsupp.single k (((n : ℤ) * q.coeff k : ℤ) : ZMod n) = 0
          rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, Finsupp.single_zero]
      · intro h0
        rw [Ideal.mem_span_singleton]
        have hc0 : p.coeff 0 = 0 := congrArg Prod.fst h0
        have hcj : ∀ j : ℕ, (p.coeff (j + 1) : ZMod n) = 0 := by
          intro j
          have h := congrArg (fun x : ℤ × (ℕ →₀ ZMod n) => x.2 j) h0
          change (p.toFinsupp.coeff.sum fun k a => if k = 0 then 0 else Finsupp.single (k - 1) (a : ZMod n)) j = 0 at h
          rw [Finsupp.sum, Finsupp.finsetSum_apply] at h
          by_cases hmem : j + 1 ∈ p.toFinsupp.coeff.support
          · rw [Finset.sum_eq_single (j + 1)
              (fun k _ hne => by
                split_ifs with hk0
                · simp
                · simp [show k - 1 ≠ j by omega])
              (fun hnot => absurd hmem hnot)] at h
            simpa [Nat.succ_ne_zero, Polynomial.coeff] using h
          · have : p.coeff (j + 1) = 0 := Finsupp.notMem_support_iff.mp hmem
            simp [this]
        have hdvd : ∀ j : ℕ, (n : ℤ) ∣ p.coeff (j + 1) :=
          fun j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp (hcj j)
        choose qf hqf using hdvd
        refine ⟨∑ k ∈ p.support.erase 0, Polynomial.monomial (k - 1) (qf (k - 1)), ?_⟩
        conv_lhs => rw [p.as_sum_support]
        rw [Finset.mul_sum]
        have hsub : p.support ⊆ insert 0 (p.support.erase 0) := by
          intro x hx; by_cases hx0 : x = 0 <;> simp [hx0, hx]
        have heq_sum : ∑ k ∈ p.support, Polynomial.monomial k (p.coeff k) =
            ∑ k ∈ p.support.erase 0, Polynomial.monomial k (p.coeff k) := by
          symm
          refine Finset.sum_subset (Finset.erase_subset 0 p.support) fun k hk hne => ?_
          have hk0 : k = 0 := by
            by_contra h; exact hne (Finset.mem_erase.mpr ⟨h, hk⟩)
          subst hk0; rw [hc0, map_zero]
        rw [heq_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
        have hk_eq : k - 1 + 1 = k := by omega
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
          show Polynomial.C (n : ℤ) * Polynomial.X * (Polynomial.C (qf (k - 1)) * Polynomial.X ^ (k - 1)) =
            Polynomial.C ((n : ℤ) * qf (k - 1)) * Polynomial.X ^ (k - 1 + 1) by
            rw [Polynomial.C_mul, pow_succ]; ring,
          ← hqf (k - 1), hk_eq]
    let eHom : Q →+ ℤ × (ℕ →₀ ZMod n) :=
      QuotientAddGroup.lift I.toAddSubgroup φ (fun p hp => (hker_φ p).mp hp)
    have hsurj : Function.Surjective eHom := by
      rintro ⟨a, f⟩
      refine ⟨Ideal.Quotient.mk I (Polynomial.C a + f.sum fun j z => Polynomial.monomial (j + 1) (z.val : ℤ)), ?_⟩
      change φ (Polynomial.C a + f.sum fun j z => Polynomial.monomial (j + 1) (z.val : ℤ)) = (a, f)
      rw [map_add, show Polynomial.C a = Polynomial.monomial 0 a from rfl, hφ_mon 0 a, if_pos rfl]
      have hsf : φ (f.sum fun j z => Polynomial.monomial (j + 1) (z.val : ℤ)) = (0, f) := by
        rw [Finsupp.sum, map_sum]
        apply Prod.ext
        · rw [Prod.fst_sum]; simp [hφ_mon]
        · rw [Prod.snd_sum]
          have : ∀ x, (φ ((Polynomial.monomial (x + 1)) ((f x).val : ℤ))).2 = Finsupp.single x (f x) := fun x => by rw [hφ_mon (x + 1), if_neg (Nat.succ_ne_zero x), Nat.add_sub_cancel, Int.cast_natCast, ZMod.natCast_zmod_val]
          simp_rw [this]; exact Finsupp.sum_single f
      rw [hsf]; simp
    have hinj : Function.Injective eHom := by
      intro q1 q2 hq
      induction q1 using QuotientAddGroup.induction_on with
      | H p1 =>
        induction q2 using QuotientAddGroup.induction_on with
        | H p2 =>
          have h0 : φ (-p1 + p2) = 0 := by
            rw [map_add, map_neg]
            have : φ p1 = φ p2 := hq
            rw [this, neg_add_cancel]
          exact QuotientAddGroup.eq.mpr ((hker_φ (-p1 + p2)).mpr h0)
    let e : Q ≃+ ℤ × (ℕ →₀ ZMod n) := AddEquiv.ofBijective eHom ⟨hinj, hsurj⟩
    refine ⟨e, ?_, ?_, ?_⟩
    · change φ (Polynomial.monomial 0 1) = (1, 0)
      rw [hφ_mon 0 1, if_pos rfl]
    · intro j
      rw [show (Polynomial.X : Polynomial ℤ) ^ (j + 1) = Polynomial.monomial (j + 1) 1 by rw [← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul]]; change φ (Polynomial.monomial (j + 1) 1) = (0, Finsupp.single j 1)
      rw [hφ_mon (j + 1) 1, if_neg (Nat.succ_ne_zero j)]
      simp
    · intro j
      have hej : e (Ideal.Quotient.mk I (Polynomial.X ^ (j + 1))) = (0, Finsupp.single j 1) := by
        rw [show (Polynomial.X : Polynomial ℤ) ^ (j + 1) = Polynomial.monomial (j + 1) 1 by rw [← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul]]; change φ (Polynomial.monomial (j + 1) 1) = (0, Finsupp.single j 1)
        rw [hφ_mon (j + 1) 1, if_neg (Nat.succ_ne_zero j)]; simp
      rw [← e.addOrderOf_eq (Ideal.Quotient.mk I (Polynomial.X ^ (j + 1))),
        hej]
      refine addOrderOf_eq_iff (Nat.pos_of_ne_zero hn.out) |>.mpr ⟨?_, ?_⟩
      · apply Prod.ext
        · simp
        · simp [Finsupp.smul_single]
      · intro m hm_lt hm_pos h0
        have := congrArg (fun x : ℤ × (ℕ →₀ ZMod n) => x.2 j) h0
        simp only [Prod.smul_snd, Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul,
          Finsupp.single_eq_same, mul_one, Prod.snd_zero, Finsupp.coe_zero, Pi.zero_apply] at this
        have hdvd := (ZMod.natCast_eq_zero_iff m n).mp this
        exact absurd (Nat.le_of_dvd hm_pos hdvd) (not_le.mpr hm_lt)
