import OMAStatements.S_mo_230965
import Mathlib

open OMA.S_mo_230965 IsLocalRing Module Matrix TensorProduct
open scoped TensorProduct
namespace Curve
noncomputable section
variable {R : Type} [CommRing R] {r n s k : ℕ}

lemma cyc (I J : Ideal R) (h : I ≤ J) :
    length R ((R ⧸ I) ⊗[R] (R ⧸ J)) = length R (R ⧸ J) := by
  rw [(quotTensorEquivQuotSMul (R ⧸ J) I).length_eq]
  apply LinearEquiv.length_eq
  apply Submodule.quotEquivOfEqBot
  apply eq_bot_iff.mpr
  rw [Submodule.smul_le]
  intro a ha x _
  rw [Submodule.mem_bot, Algebra.smul_def]
  change Ideal.Quotient.mk J a * x = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (h ha), zero_mul]

section DVR
variable (R) [IsDomain R] [IsDiscreteValuationRing R]
open IsDiscreteValuationRing
abbrev Q (i : ℕ) := R ⧸ IsLocalRing.maximalIdeal R ^ i
abbrev Model (d : Fin r → ℕ) := R × (∀ i, Q R (d i))

lemma clen (i j : ℕ) :
    length R (Q R i ⊗[R] Q R j) = ↑(min i j) := by
  rcases le_total j i with h|h
  · rw [cyc _ _ (Ideal.pow_le_pow_right h), min_eq_right h, length_quotient_pow_maximalIdeal]
  · rw [(TensorProduct.comm R _ _).length_eq, cyc _ _ (Ideal.pow_le_pow_right h),
      min_eq_left h, length_quotient_pow_maximalIdeal]

lemma mlen (d : Fin r → ℕ) (i : ℕ) :
    length R (Q R i ⊗[R] Model R d) = ↑(i + ∑ j, min i (d j)) := by
  rw [(prodRight R R (Q R i) R (∀ j, Q R (d j))).length_eq, length_prod,
    (TensorProduct.rid R _).length_eq, (piRight R R (Q R i) (fun j => Q R (d j))).length_eq,
    length_pi_of_fintype]
  simp only [clen, Nat.cast_add, Nat.cast_sum]
  rw [length_quotient_pow_maximalIdeal]

def cnt (d : Fin r → ℕ) (i : ℕ) := (Finset.univ.filter fun j => i < d j).card

lemma step (d : Fin r → ℕ) (i : ℕ) :
    (∑ j, min (i+1) (d j)) = (∑ j, min i (d j)) + cnt d i := by
  rw [cnt, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split <;> omega

lemma cle {d e : Fin r → ℕ} (hd : Monotone d) (he : Monotone e)
    (h : ∀ i, cnt d i = cnt e i) (j : Fin r) : d j ≤ e j := by
  by_contra! hh
  refine (ne_of_lt ?_) (h (e j)).symm
  apply Finset.card_lt_card
  constructor
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
    exact hh.trans_le (hd (le_of_not_ge fun hl' => hl.not_ge (he hl')))
  · intro h'
    have := h' (show j ∈ Finset.univ.filter (fun l => e j < d l) by simp [hh])
    simp at this

lemma uniqueD {d e : Fin r → ℕ} (hd : Monotone d) (he : Monotone e)
    (f : Model R d ≃ₗ[R] Model R e) : d = e := by
  have H (i : ℕ) : (∑ j, min i (d j)) = ∑ j, min i (e j) := by
    have t := (TensorProduct.congr (LinearEquiv.refl R (Q R i)) f).length_eq
    rw [mlen, mlen] at t
    exact Nat.add_left_cancel (Nat.cast_injective (R := ℕ∞) t)
  have hc (i : ℕ) : cnt d i = cnt e i := by
    have t := H (i+1)
    rw [step, step, H i] at t
    exact Nat.add_left_cancel t
  exact funext fun j => le_antisymm (cle hd he hc j) (cle he hd (fun i => (hc i).symm) j)

lemma fld (K M : Type) [Field K] [AddCommGroup M] [Module K M] [Module.Finite K M] :
    length K M = ↑(finrank K M) := by
  rw [length_of_free_of_finite, length_eq_one, mul_one]

lemma dimM (d : Fin r → ℕ) :
    finrank (ResidueField R) (ResidueField R ⊗[R] Model R d) = 1 + cnt d 0 := by
  have t := mlen R d 1
  unfold Q at t
  rw [pow_one] at t
  change length R (ResidueField R ⊗[R] Model R d) = _ at t
  rw [length_eq_of_surjective (residue_surjective (R := R)), fld] at t
  rw [Nat.cast_inj] at t
  simpa [step d 0] using t
end DVR

lemma rows {m : ℕ} (A : Matrix (Fin s) (Fin n) R) (B : Matrix (Fin m) (Fin n) R)
    (h : ∀ i, A i ∈ Submodule.span R (Set.range B)) (k : ℕ) :
    minorIdeal A k ≤ minorIdeal B k := by
  classical
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun R).mp (h i)
  apply Ideal.span_le.mpr
  rintro _ ⟨u,v,rfl⟩
  let D := (detRowAlternating (n := Fin k) (R := R)).toMultilinearMap
  let g (i : Fin k) (j : Fin m) := c (u i) j • (fun l => B j (v l))
  have E : A.submatrix u v = fun i => ∑ j, g i j := by
    funext i l
    change A (u i) (v l) = _
    rw [← hc]
    simp [Finset.sum_apply, g]
  change D (A.submatrix u v) ∈ minorIdeal B k
  rw [E, D.map_sum g]
  apply Ideal.sum_mem
  intro w _
  rw [show (fun i => g i (w i)) =
    (fun i => c (u i) (w i) • B.submatrix w v i) from rfl,
    D.map_smul_univ (fun i => c (u i) (w i)) (B.submatrix w v)]
  exact Submodule.smul_mem _ _ (Ideal.subset_span ⟨w,v,rfl⟩)

lemma tr (A : Matrix (Fin s) (Fin n) R) (k : ℕ) :
    minorIdeal A.transpose k ≤ minorIdeal A k := by
  apply Ideal.span_le.mpr
  rintro _ ⟨u,v,rfl⟩
  exact Ideal.subset_span ⟨v,u,det_transpose (A.submatrix v u)⟩

lemma cols (A : Matrix (Fin s) (Fin n) R)
    (L : (Fin n → R) →ₗ[R] (Fin n → R)) (k : ℕ) :
    minorIdeal (fun i => L (A i)) k ≤ minorIdeal A k := by
  let B : Matrix (Fin s) (Fin n) R := fun i => L (A i)
  have h : ∀ i, B.transpose i ∈ Submodule.span R (Set.range A.transpose) := by
    intro i
    apply (Submodule.mem_span_range_iff_exists_fun R).mpr
    let b := Pi.basisFun R (Fin n)
    refine ⟨fun j => L (b j) i, ?_⟩
    funext l
    have e := congrArg (fun x => L x i) (b.sum_repr (A l))
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b,
      Pi.basisFun_repr] at e
    change (∑ j, L (b j) i • A.transpose j) l = L (A l) i
    simpa only [b, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, transpose_apply, mul_comm]
      using e
  exact le_trans (tr B.transpose k) ((rows _ _ h k).trans (tr A k))

def diagRows (a : Fin r → R) (f : Fin r → Fin n) : Matrix (Fin r) (Fin n) R :=
  fun i => a i • Pi.single (f i) 1

lemma low (a : Fin r → R) {f : Fin r → Fin n} (hf : Function.Injective f)
    {u : Fin k → Fin r} (hu : Function.Injective u) :
    (∏ i, a (u i)) ∈ minorIdeal (diagRows a f) k := by
  apply Ideal.subset_span
  refine ⟨u, f ∘ u, ?_⟩
  have E : (diagRows a f).submatrix u (f ∘ u) = diagonal (fun i => a (u i)) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [diagRows]
    · simp [diagRows, diagonal_apply_ne _ h, Pi.single_eq_of_ne (show f (u j) ≠ f (u i) from (hf.comp hu).ne (Ne.symm h))]
  rw [E, det_diagonal]

lemma high (a : Fin r → R) (f : Fin r → Fin n) (I : Ideal R)
    (H : ∀ u : Fin k → Fin r, Function.Injective u → (∏ i, a (u i)) ∈ I) :
    minorIdeal (diagRows a f) k ≤ I := by
  apply Ideal.span_le.mpr
  rintro _ ⟨u,v,rfl⟩
  by_cases hu : Function.Injective u
  · let D := (detRowAlternating (n := Fin k) (R := R)).toMultilinearMap
    let B : Matrix (Fin k) (Fin k) R := fun i j => (Pi.single (f (u i)) 1 : Fin n → R) (v j)
    change D (fun i => a (u i) • B i) ∈ I
    rw [D.map_smul_univ (fun i => a (u i)) B, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (H u hu)
  · unfold Function.Injective at hu
    push Not at hu
    obtain ⟨i,j,h,ne⟩ := hu
    have e : (diagRows a f).submatrix u v i = (diagRows a f).submatrix u v j := by
      funext l
      simp [h]
    rw [det_zero_of_row_eq ne e]
    exact I.zero_mem

lemma rankEq {a : Fin n → R} (ha : ∀ i, a i ≠ 0) {f : Fin n → Fin (r+1)}
    (hf : Function.Injective f) [IsDomain R]
    (h : minorIdeal (diagRows a f) r ≠ ⊥)
    (h' : minorIdeal (diagRows a f) (r+1) = ⊥) : n = r := by
  apply le_antisymm
  · by_contra! hnr
    have t := low a hf (Fin.castLE_injective (show r+1 ≤ n from hnr))
    rw [h', Submodule.mem_bot] at t
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => ha _) t
  · by_contra! hnr
    apply h
    apply eq_bot_iff.mpr
    apply high
    intro u hu
    have t := Fintype.card_le_of_injective u hu
    simp at t
    omega

lemma sumFirst (d : Fin r → ℕ) (h : k ≤ r) :
    (∑ i : Fin r with i.val < k, d i) = ∑ i : Fin k, d (Fin.castLE h i) := by
  symm
  apply Finset.sum_bij (fun i _ => Fin.castLE h i)
  · intro i _
    simp
  · exact fun _ _ _ _ e => Fin.castLE_injective h e
  · intro i hi
    exact ⟨⟨i.val,(Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
  · intros; rfl

lemma sumMin {d : Fin r → ℕ} (hd : Monotone d) (h : k ≤ r)
    (u : Fin k → Fin r) (hu : Function.Injective u) :
    (∑ i : Fin k, d (Fin.castLE h i)) ≤ ∑ i, d (u i) := by
  let p := Tuple.sort u
  have hm : StrictMono (u ∘ p) := (Tuple.monotone_sort u).strictMono_of_injective
    (hu.comp p.injective)
  rw [← Equiv.sum_comp p (fun i => d (u i))]
  apply Finset.sum_le_sum
  intro i _
  apply hd
  change i.val ≤ (u (p i)).val
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
   induction i using Fin.induction with
   | zero => exact Nat.zero_le _
   | succ i ih => exact Nat.lt_of_le_of_lt (ih (Finset.mem_univ _)) (hm Fin.castSucc_lt_succ)

lemma partials [IsDomain R] [IsDiscreteValuationRing R] {a : Fin r → R}
    {f : Fin r → Fin n} (hf : Function.Injective f) {d : Fin r → ℕ} (hd : Monotone d)
    (ha : ∀ i, Ideal.span {a i} = maximalIdeal R ^ d i) (h : k ≤ r) :
    minorIdeal (diagRows a f) k = maximalIdeal R ^ (∑ i : Fin r with i.val < k, d i) := by
  have E (u : Fin k → Fin r) :
      Ideal.span {∏ i, a (u i)} = maximalIdeal R ^ (∑ i, d (u i)) := by
    rw [← Ideal.prod_span_singleton]
    simp_rw [ha, Finset.prod_pow_eq_pow_sum]
  rw [sumFirst d h]
  apply le_antisymm
  · apply high
    intro u hu
    rw [← Ideal.span_singleton_le_iff_mem, E]
    exact Ideal.pow_le_pow_right (sumMin hd h u hu)
  · rw [← E (Fin.castLE h), Ideal.span_singleton_le_iff_mem]
    exact low a hf (Fin.castLE_injective h)

lemma normal (A : Matrix (Fin s) (Fin n) R) [IsDomain R] [IsDiscreteValuationRing R] :
    ∃ (m : ℕ) (a : Fin m → R) (f : Fin m → Fin n) (d : Fin m → ℕ)
      (L : (Fin n → R) ≃ₗ[R] (Fin n → R)), Function.Injective f ∧ (∀ i, a i ≠ 0) ∧
      Monotone d ∧ (∀ i, Ideal.span {a i} = maximalIdeal R ^ d i) ∧
      (Submodule.span R (Set.range A)).map L.toLinearMap =
        Submodule.span R (Set.range (diagRows a f)) := by
  let N := Submodule.span R (Set.range A)
  obtain ⟨m,b⟩ := N.smithNormalForm (Pi.basisFun R (Fin n))
  have hn (i) : b.a i ≠ 0 := by
    intro h
    apply b.bN.ne_zero i
    apply Subtype.ext
    rw [b.snf, h, zero_smul]
    rfl
  obtain ⟨x,hx⟩ := IsDiscreteValuationRing.exists_irreducible R
  choose t ht using fun i => IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
    (Ideal.span_singleton_eq_bot.not.mpr (hn i)) hx
  let p := Tuple.sort t
  refine ⟨m, b.a ∘ p, b.f ∘ p, t ∘ p, b.bM.equivFun, b.f.injective.comp p.injective,
    fun i => hn _, Tuple.monotone_sort t, ?_, ?_⟩
  · intro i
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer x).mp hx, Ideal.span_singleton_pow]
    exact ht _
  · have H : N = Submodule.span R (Set.range fun i => (b.bN i).val) := by
      have e := congrArg (Submodule.map N.subtype) b.bN.span_eq
      rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, N.range_subtype] at e
      exact e.symm
    change N.map _ = _
    refine (congrArg (Submodule.map b.bM.equivFun.toLinearMap) H).trans ?_
    rw [Submodule.map_span, ← Set.range_comp, ← p.surjective.range_comp]
    congr 2
    funext i
    ext j
    simp [b.snf, diagRows, Finsupp.single_apply, Pi.single_apply, eq_comm]

lemma missing {f : Fin r → Fin (r+1)} (hf : Function.Injective f) :
    ∃ j, (∀ i, f i ≠ j) ∧ ∀ l, l = j ∨ ∃ i, f i = l := by
  have hn : ¬ Function.Surjective f := by
    intro h
    simpa using Fintype.card_le_of_surjective f h
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨j,hj⟩ := hn
  let g : Fin (r+1) → Fin (r+1) := Fin.cons j f
  have hg : Function.Injective g := by
    intro i l
    cases i using Fin.cases <;> cases l using Fin.cases <;>
      simp [g, hj, Ne.symm (hj _), hf.eq_iff]
  refine ⟨j,hj,fun l => ?_⟩
  obtain ⟨i,rfl⟩ := hg.bijective_of_finite.surjective l
  cases i using Fin.cases with
  | zero => exact Or.inl rfl
  | succ i => exact Or.inr ⟨i, by simp [g]⟩

abbrev Cok (A : Matrix (Fin s) (Fin n) R) :=
  (Fin n → R) ⧸ Submodule.span R (Set.range A)

lemma decomposition [IsDomain R] [IsDiscreteValuationRing R] {a : Fin r → R}
    {f : Fin r → Fin (r+1)} (hf : Function.Injective f) {d : Fin r → ℕ}
    (ha : ∀ i, Ideal.span {a i} = maximalIdeal R ^ d i) :
    Nonempty (Cok (diagRows a f) ≃ₗ[R] Model R d) := by
  classical
  obtain ⟨j,hj,hall⟩ := missing hf
  let I := fun i => maximalIdeal R ^ d i
  let T : (Fin (r+1) → R) →ₗ[R] Model R d :=
    (LinearMap.proj j).prod (LinearMap.pi fun i => (I i).mkQ.comp (LinearMap.proj (f i)))
  have sur : Function.Surjective T := by
    rintro ⟨y,z⟩
    choose w hw using fun i => Ideal.Quotient.mk_surjective (z i)
    refine ⟨fun l => if l = j then y else Function.extend f w (fun _ => 0) l, Prod.ext ?_ ?_⟩
    · simp [T]
    · funext i
      change Ideal.Quotient.mk (I i) (if f i = j then y else Function.extend f w _ (f i)) = z i
      rw [if_neg (hj i), hf.extend_apply]
      exact hw i
  have ker : Submodule.span R (Set.range (diagRows a f)) = LinearMap.ker T := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply LinearMap.mem_ker.mpr
      apply Prod.ext
      · change diagRows a f i j = 0
        simp [diagRows, Pi.single_eq_of_ne (Ne.symm (hj i))]
      · funext l
        change Ideal.Quotient.mk (I l) (diagRows a f i (f l)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, show I l = _ from (ha l).symm]
        by_cases h : l = i
        · subst l
          simp [diagRows]
        · simp [diagRows, Pi.single_eq_of_ne (hf.ne h)]
    · intro x hx
      have h := LinearMap.mem_ker.mp hx
      have h0 : x j = 0 := congrArg Prod.fst h
      have hi (i) : a i ∣ x (f i) := by
        rw [← Ideal.mem_span_singleton, ha, ← Ideal.Quotient.eq_zero_iff_mem]
        exact congrFun (congrArg Prod.snd h) i
      choose w hw using hi
      apply (Submodule.mem_span_range_iff_exists_fun R).mpr
      refine ⟨w, ?_⟩
      funext l
      rw [Finset.sum_apply]
      rcases hall l with rfl|⟨i,rfl⟩
      · simp [diagRows, hj, h0]
      · rw [Finset.sum_eq_single i]
        · simp [diagRows, hw, mul_comm]
        · intro l _ hl
          simp [diagRows, Pi.single_eq_of_ne (hf.ne (Ne.symm hl))]
        · simp
  exact ⟨(Submodule.quotEquivOfEq _ _ ker).trans (T.quotKerEquivOfSurjective sur)⟩

lemma present {S M N : Type} [CommRing S] [Algebra S R]
    [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    (b : Basis (Fin n) S M) (g : M →ₗ[S] N) (hg : Function.Surjective g)
    (w : Fin s → M) (hw : LinearMap.ker g = Submodule.span S (Set.range w))
    (A : Matrix (Fin s) (Fin n) R)
    (hA : ∀ i j, algebraMap S R (b.repr (w i) j) = A i j) :
    Nonempty ((R ⊗[S] N) ≃ₗ[R] Cok A) := by
  have H : LinearMap.ker (g.baseChange R) = (LinearMap.ker g).baseChange R := by
    ext x
    exact lTensor_exact R g.exact_subtype_ker_map hg x
  refine ⟨((g.baseChange R).quotKerEquivOfSurjective
    (LinearMap.baseChange_surjective R hg)).symm.trans
      (Submodule.Quotient.equiv _ _ (b.baseChange R).equivFun ?_)⟩
  rw [H, hw, Submodule.baseChange_span, Submodule.map_span, ← Set.range_comp,
    ← Set.range_comp]
  congr 2
  funext i j
  change (b.baseChange R).repr (1 ⊗ₜ[S] w i) j = _
  rw [Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one, hA]

open MvPolynomial
lemma diff {S : Type} [CommRing S] [Algebra ℂ S] [Algebra S R]
    (P : Algebra.Generators ℂ S (Fin n))
    (F : Fin s → MvPolynomial (Fin n) ℂ)
    (hk : Ideal.span (Set.range F) = P.toExtension.ker)
    (A : Matrix (Fin s) (Fin n) R)
    (hA : ∀ i j, algebraMap S R (aeval P.val (pderiv j (F i))) = A i j) :
    Nonempty ((R ⊗[S] Ω[S⁄ℂ]) ≃ₗ[R] Cok A) := by
  let E := P.toExtension
  have ht := Algebra.Extension.Cotangent.span_eq_top_of_span_eq_ker (P := E) F hk
  have hh := congrArg (Submodule.map E.cotangentComplex) ht
  rw [Submodule.map_top, Submodule.map_span, ← Set.range_comp] at hh
  refine present P.cotangentSpaceBasis E.toKaehler E.toKaehler_surjective _
    (E.exact_cotangentComplex_toKaehler.linearMap_ker_eq.trans hh.symm) A ?_
  intro i j
  simp only [Function.comp_apply, Algebra.Extension.cotangentComplex_mk]
  exact (congrArg (algebraMap S R) (P.cotangentSpaceBasis_repr_one_tmul (F i) j)).trans (hA i j)

lemma jac (F : Fin s → MvPolynomial (Fin (r+1)) ℂ) (R : Type)
    [CommRing R] [Algebra (CoordRing F) R] :
    Nonempty ((R ⊗[CoordRing F] Ω[CoordRing F⁄ℂ]) ≃ₗ[R] Cok (jacobianMatrix F R)) := by
  let I := Ideal.span (Set.range F)
  let q := Ideal.Quotient.mkₐ ℂ I
  let v := fun i => q (X i)
  have he : aeval (R := ℂ) v = q := by ext; simp [v]
  let P := Algebra.Generators.ofSurjective (R := ℂ) v
    (by rw [he]; exact Ideal.Quotient.mk_surjective)
  refine diff P F ?_ _ ?_
  · ext x
    change x ∈ I ↔ algebraMap P.Ring (CoordRing F) x = 0
    rw [P.algebraMap_apply]
    change x ∈ I ↔ aeval v x = 0
    rw [he]
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  · intro i j
    change algebraMap (CoordRing F) R (aeval v _) = _
    rw [he]
    rfl

lemma transport (A : Matrix (Fin s) (Fin n) R) (B : Matrix (Fin r) (Fin n) R)
    (L : (Fin n → R) ≃ₗ[R] (Fin n → R))
    (h : (Submodule.span R (Set.range A)).map L.toLinearMap =
      Submodule.span R (Set.range B)) (k : ℕ) :
    minorIdeal A k = minorIdeal B k := by
  apply le_antisymm
  · refine le_trans ?_ (cols B L.symm.toLinearMap k)
    apply rows
    intro i
    have H : L (A i) ∈ Submodule.span R (Set.range B) := by
      rw [← h]
      exact ⟨A i, Submodule.subset_span (⟨i,rfl⟩), rfl⟩
    have t := Submodule.mem_map_of_mem (f := L.symm.toLinearMap) H
    erw [Submodule.map_span, ← Set.range_comp] at t
    change L.symm (L (A i)) ∈ Submodule.span R (Set.range (L.symm ∘ B)) at t
    rw [L.symm_apply_apply] at t
    exact t
  · refine le_trans ?_ (cols A L.toLinearMap k)
    apply rows
    intro i
    have t : B i ∈ (Submodule.span R (Set.range A)).map L.toLinearMap := by
      rw [h]
      exact Submodule.subset_span (⟨i,rfl⟩)
    erw [Submodule.map_span, ← Set.range_comp] at t
    exact t

lemma unitCrit [IsDomain R] [IsDiscreteValuationRing R] (d : Fin r → ℕ) :
    (∀ i, d i = 0) ↔ maximalIdeal R ^ (∑ i : Fin r with i.val < r, d i) = ⊤ := by
  simp only [Fin.is_lt, Finset.filter_true]
  constructor
  · intro h
    simp [h]
  · intro h
    have hz : ∑ i, d i = 0 := by
      by_contra! hne
      have hh : maximalIdeal R ^ (∑ i, d i) ≤ maximalIdeal R :=
        Ideal.pow_le_self hne
      rw [h] at hh
      exact (maximalIdeal.isMaximal R).ne_top (top_unique hh)
    exact fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz i
      (Finset.mem_univ _)

end
end Curve

open Curve

theorem OMA.solution : type_of% @OMA.S_mo_230965.main := by
  intro r s F R cr loc alg dom dvr hr hz
  let A := jacobianMatrix F R
  obtain ⟨m,a,f,d,L,hf,hn,hd,ha,hL⟩ := normal A
  have E := transport A (diagRows a f) L hL
  change minorIdeal A r ≠ ⊥ at hr
  change minorIdeal A (r+1) = ⊥ at hz
  rw [E] at hr hz
  have hm := rankEq hn hf hr hz
  subst m
  obtain ⟨u⟩ := jac F R
  obtain ⟨v⟩ := decomposition hf ha
  let e := (u.trans (Submodule.Quotient.equiv _ _ L hL)).trans v
  have H (k : ℕ) (h : k ≤ r) := (E k).trans (partials hf hd ha h)
  refine ⟨d,hd,⟨e⟩,H,?_,?_,?_⟩
  · exact (e.baseChange R (ResidueField R) _ _).finrank_eq.trans (dimM R d)
  · change _ ↔ minorIdeal A r = ⊤
    rw [H r le_rfl]
    exact unitCrit d
  · rintro d' hd' ⟨e'⟩
    exact uniqueD R hd' hd (e'.symm.trans e)
