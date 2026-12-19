import OMAStatements.S_mo_111585
import Mathlib

/-!
# Proof of MathOverflow #111585: A *complete Noetherian *local Z-graded ring is complete in the graded category

Source: https://mathoverflow.net/questions/111585
Credit: @Andyi955

Let `(R, m)` be a Noetherian `*local` Z-graded commutative ring with degree-zero local ring
`(R_0, m_0)` (`m_0 = m ∩ R_0`), and assume `R_0` is `m_0`-adically complete. We show that
for every `n : ℤ`, the canonical map `R_n → lim_k R_n / (m ^ k ∩ R_n)` is bijective:

1. Every degree-`n` component `R_n` is a Noetherian (hence finitely generated) `R_0`-module,
   and `R_0` is a Noetherian ring, since `(N · R) ∩ R_n = N` for every `R_0`-submodule `N ⊆ R_n`.
2. Since `R_0` is Noetherian and `m_0`-adically complete and `R_n` is a finite `R_0`-module,
   `R_n` is `m_0`-adically complete.
3. For every `n : ℤ`, there exists `M > 0` such that `m ^ (k * M) ∩ R_n ⊆ m_0 ^ k • R_n`
   for all `k : ℕ`:
   - If `R` has a homogeneous unit of nonzero degree, let `u ∈ R_dˣ` have positive degree `d > 0`.
     By the pigeonhole principle on `ℤ / dℤ`, `m ^ d ⊆ m_0 · R`, whence
     `m ^ (k * d) ∩ R_n ⊆ m_0 ^ k • R_n`.
   - If `R` has no homogeneous unit of nonzero degree, then every homogeneous element of
     nonzero degree lies in `m`, and `R` is finitely generated as an `R_0`-algebra by
     homogeneous elements. By greedy reordering and the pigeonhole principle on bounded
     prefix sums, every product of at least `k * (2 * D + |n| + 1)` homogeneous generators
     of `m` having total degree `n` factors off `k` nonempty degree-`0` subproducts in `m_0`.
4. Since `m_0 ^ k • R_n ⊆ m ^ k ∩ R_n` and `m ^ (k * M) ∩ R_n ⊆ m_0 ^ k • R_n`, the
   `(m ^ k ∩ R_n)`-adic and `m_0`-adic topologies on `R_n` coincide, so `R_n` is complete
   for the `(m ^ k ∩ R_n)`-filtration.
-/

namespace OMA.S_mo_111585.Proof

open DirectSum Submodule
open scoped TensorProduct

section BasicGraded

variable {R : Type*} [CommRing R] (A : ℤ → AddSubgroup R) [GradedRing A]

/-- The degree-`n` homogeneous component `A n` viewed as an `(A 0)`-submodule of `R`. -/
def gradeSubmodule (n : ℤ) : Submodule (A 0) R where
  carrier := (A n : Set R)
  zero_mem' := (A n).zero_mem
  add_mem' := (A n).add_mem
  smul_mem' c x hx := by
    change (c : R) * x ∈ A n
    simpa [zero_add] using SetLike.GradedMul.mul_mem c.2 hx

lemma decompose_mem_of_mem_ideal_span {n : ℤ} (N : Submodule (A 0) R)
    (hN : N ≤ gradeSubmodule A n) {r : R} (hr : r ∈ Ideal.span (N : Set R)) :
    (DirectSum.decompose A r n : R) ∈ N := by
  classical
  rw [Ideal.span, Finsupp.mem_span_iff_linearCombination] at hr
  obtain ⟨c, rfl⟩ := hr
  rw [← GradedRing.proj_apply, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine N.sum_mem fun y _ => ?_
  rw [GradedRing.proj_apply, smul_eq_mul]
  have hyA : (y : R) ∈ A n := hN y.2
  have hmul : (DirectSum.decompose A (c y * (y : R)) n : R) =
      (DirectSum.decompose A (c y) 0 : R) * (y : R) := by
    have h := DirectSum.coe_decompose_mul_add_of_right_mem A (i := (0 : ℤ)) (j := n) (a := c y) hyA
    rwa [zero_add] at h
  rw [hmul]
  exact N.smul_mem (DirectSum.decompose A (c y) 0) y.2

lemma mem_of_mem_ideal_span {n : ℤ} (N : Submodule (A 0) R) (hN : N ≤ gradeSubmodule A n)
    {x : R} (hx : x ∈ A n) (hspan : x ∈ Ideal.span (N : Set R)) : x ∈ N := by
  have h := decompose_mem_of_mem_ideal_span A N hN hspan
  rwa [DirectSum.decompose_of_mem_same A hx] at h

/-- If `R` is Noetherian and `ℤ`-graded, then `A 0` is a Noetherian ring. -/
lemma isNoetherianRing_gradeZero [IsNoetherianRing R] : IsNoetherianRing (A 0) := by
  rw [isNoetherianRing_iff, isNoetherian_iff']
  have : WellFoundedGT (Ideal R) := isNoetherian_iff'.mp (isNoetherianRing_iff.mp inferInstance)
  let f : Ideal (A 0) → Ideal R := fun I => Ideal.map (algebraMap (A 0) R) I
  have hstrict : StrictMono f := by
    intro I J hIJ
    refine lt_of_le_of_ne (Ideal.map_mono hIJ.le) fun heq => hIJ.ne (le_antisymm hIJ.le ?_)
    intro x hxJ
    let N : Submodule (A 0) R := Submodule.map (Algebra.linearMap (A 0) R) I
    have hmem : (x : R) ∈ Ideal.span (N : Set R) := by
      have h1 : (x : R) ∈ f J := Ideal.mem_map_of_mem (algebraMap (A 0) R) hxJ
      rw [← heq] at h1
      have h2 : f I = Ideal.span (N : Set R) := by
        apply le_antisymm
        · exact Ideal.map_le_iff_le_comap.mpr fun a ha =>
            Ideal.subset_span ⟨a, ha, rfl⟩
        · rw [Ideal.span_le]
          rintro _ ⟨a, ha, rfl⟩
          exact Ideal.mem_map_of_mem (algebraMap (A 0) R) ha
      rwa [← h2]
    have hle : N ≤ gradeSubmodule A 0 := by
      rintro _ ⟨a, _, rfl⟩
      exact a.2
    have hxI := mem_of_mem_ideal_span A N hle x.2 hmem
    rcases hxI with ⟨a, ha, hax⟩
    have : a = x := Subtype.ext hax
    rwa [← this]
  exact hstrict.wellFoundedGT

/-- If `R` is Noetherian and `ℤ`-graded, then every `gradeSubmodule A n` is a Noetherian
`(A 0)`-module. -/
lemma isNoetherian_gradeSubmodule [IsNoetherianRing R] (n : ℤ) :
    IsNoetherian (A 0) (gradeSubmodule A n) := by
  rw [isNoetherian_iff']
  have : WellFoundedGT (Ideal R) := isNoetherian_iff'.mp (isNoetherianRing_iff.mp inferInstance)
  let f : Submodule (A 0) (gradeSubmodule A n) → Ideal R :=
    fun M => Ideal.span ((M.map (gradeSubmodule A n).subtype : Submodule (A 0) R) : Set R)
  have hstrict : StrictMono f := by
    intro M₁ M₂ hM
    refine lt_of_le_of_ne (Ideal.span_mono (Submodule.map_mono hM.le)) fun heq =>
      hM.ne (le_antisymm hM.le ?_)
    intro x hx₂
    have hmem : (x : R) ∈ f M₁ := by
      rw [heq]
      exact Ideal.subset_span ⟨x, hx₂, rfl⟩
    have hle : M₁.map (gradeSubmodule A n).subtype ≤ gradeSubmodule A n := by
      rintro _ ⟨y, _, rfl⟩
      exact y.2
    have hx₁ := mem_of_mem_ideal_span A (M₁.map (gradeSubmodule A n).subtype) hle x.2 hmem
    rcases hx₁ with ⟨y, hy, hyx⟩
    have : y = x := Subtype.ext hyx
    rwa [← this]
  exact hstrict.wellFoundedGT

/-- A finitely generated module over a Noetherian `I`-adically complete ring is `I`-adically
complete. -/
lemma isAdicComplete_of_finite.{u} {S : Type u} [CommRing S] [IsNoetherianRing S]
    (I : Ideal S) [IsAdicComplete I S]
    (M : Type u) [AddCommGroup M] [Module S M] [Module.Finite S M] :
    IsAdicComplete I M := by
  rw [← AdicCompletion.of_bijective_iff]
  have hS : Function.Bijective (AdicCompletion.of I S) :=
    AdicCompletion.of_bijective_iff.mpr inferInstance
  let e₁ : S ≃ₗ[S] AdicCompletion I S := LinearEquiv.ofBijective (AdicCompletion.of I S) hS
  let e₂ : S ⊗[S] M ≃ₗ[S] AdicCompletion I S ⊗[S] M :=
    TensorProduct.congr e₁ (LinearEquiv.refl S M)
  let e₃ : AdicCompletion I S ⊗[S] M ≃ₗ[S] AdicCompletion I M :=
    (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian I M).restrictScalars S
  let e : M ≃ₗ[S] AdicCompletion I M := (TensorProduct.lid S M).symm.trans (e₂.trans e₃)
  have he : (e : M → AdicCompletion I M) = AdicCompletion.of I M := by
    funext x
    change e₃ (e₂ ((TensorProduct.lid S M).symm x)) = AdicCompletion.of I M x
    have h1 : (TensorProduct.lid S M).symm x = (1 : S) ⊗ₜ[S] x := rfl
    rw [h1]
    have h2 : e₂ ((1 : S) ⊗ₜ[S] x) = (AdicCompletion.of I S 1) ⊗ₜ[S] x := rfl
    rw [h2]
    have h3 : AdicCompletion.of I S 1 = (1 : AdicCompletion I S) := rfl
    rw [h3]
    change AdicCompletion.ofTensorProduct I M ((1 : AdicCompletion I S) ⊗ₜ[S] x) =
      AdicCompletion.of I M x
    rw [AdicCompletion.ofTensorProduct_tmul, one_smul]
  rw [← he]
  exact e.bijective

lemma listProd_mem_grade (l : List (ℤ × R)) (hl : ∀ p ∈ l, p.2 ∈ A p.1) :
    (l.map Prod.snd).prod ∈ A (l.map Prod.fst).sum := by
  induction l with
  | nil =>
    simpa using SetLike.GradedOne.one_mem (A := A)
  | cons p t ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact SetLike.GradedMul.mul_mem (hl p (List.mem_cons_self ..))
      (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))

lemma isUnit_of_not_mem_starLocal {m : Ideal R} (hloc : IsStarLocal A m)
    {d : ℤ} {x : R} (hx : x ∈ A d) (hxm : x ∉ m) : IsUnit x := by
  have hhom : (Ideal.span {x}).IsHomogeneous A :=
    Ideal.homogeneous_span A {x} (fun y hy => by rw [Set.mem_singleton_iff.mp hy]; exact ⟨d, hx⟩)
  by_contra hnu
  have hne : Ideal.span {x} ≠ ⊤ := by
    intro htop
    exact hnu (Ideal.span_singleton_eq_top.mp htop)
  exact hxm (hloc.2.2 _ hhom hne (Ideal.subset_span (Set.mem_singleton x)))

lemma inv_mem_neg_grade {d : ℤ} (u : Rˣ) (hu : (u : R) ∈ A d) :
    ((u⁻¹ : Rˣ) : R) ∈ A (-d) := by
  have h1 := DirectSum.coe_decompose_mul_add_of_left_mem A (i := d) (j := -d)
    (b := ((u⁻¹ : Rˣ) : R)) hu
  rw [add_neg_cancel, Units.mul_inv] at h1
  have h2 : (DirectSum.decompose A (1 : R) 0 : R) = 1 :=
    DirectSum.decompose_of_mem_same A SetLike.GradedOne.one_mem
  rw [h2] at h1
  have h3 : ((u⁻¹ : Rˣ) : R) = (DirectSum.decompose A ((u⁻¹ : Rˣ) : R) (-d) : R) := by
    calc ((u⁻¹ : Rˣ) : R)
        = ((u⁻¹ : Rˣ) : R) * 1 := (mul_one _).symm
      _ = ((u⁻¹ : Rˣ) : R) * ((u : R) * (DirectSum.decompose A ((u⁻¹ : Rˣ) : R) (-d) : R)) := by
          rw [h1]
      _ = (((u⁻¹ : Rˣ) : R) * (u : R)) * (DirectSum.decompose A ((u⁻¹ : Rˣ) : R) (-d) : R) := by
          rw [mul_assoc]
      _ = (DirectSum.decompose A ((u⁻¹ : Rˣ) : R) (-d) : R) := by
          rw [Units.inv_mul, one_mul]
  rw [h3]
  exact (DirectSum.decompose A ((u⁻¹ : Rˣ) : R) (-d)).2

lemma zpow_mem_grade {d : ℤ} (u : Rˣ) (hu : (u : R) ∈ A d) (q : ℤ) :
    ((u ^ q : Rˣ) : R) ∈ A (q * d) := by
  induction q using Int.induction_on with
  | zero =>
    simpa using SetLike.GradedOne.one_mem (A := A)
  | succ k ih =>
    have hmul : ((u ^ ((k : ℤ) + 1) : Rˣ) : R) = ((u ^ (k : ℤ) : Rˣ) : R) * (u : R) := by
      rw [zpow_add, zpow_one, Units.val_mul]
    rw [hmul, show ((k : ℤ) + 1) * d = (k : ℤ) * d + d by ring]
    exact SetLike.GradedMul.mul_mem ih hu
  | pred k ih =>
    have hmul : ((u ^ (-(k : ℤ) - 1) : Rˣ) : R) = ((u ^ (-(k : ℤ)) : Rˣ) : R) * ((u⁻¹ : Rˣ) : R) := by
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul]
    rw [hmul, show (-(k : ℤ) - 1) * d = (-(k : ℤ)) * d + (-d) by ring]
    exact SetLike.GradedMul.mul_mem ih (inv_mem_neg_grade A u hu)

lemma mem_pow_smul_of_mem_map_pow (m₀ : Ideal (A 0)) (k : ℕ) (n : ℤ)
    (x : gradeSubmodule A n) (hx : (x : R) ∈ (m₀ ^ k).map (algebraMap (A 0) R)) :
    x ∈ (m₀ ^ k • ⊤ : Submodule (A 0) (gradeSubmodule A n)) := by
  classical
  rw [Ideal.map, Ideal.span, Finsupp.mem_span_iff_linearCombination] at hx
  obtain ⟨c, hc⟩ := hx
  have hdec : (x : R) = GradedRing.proj A n (x : R) := by
    rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same A x.2]
  have hx_eq : x = ∑ y ∈ c.support,
      (⟨(y : R), by
        rcases y.2 with ⟨a, _, ha⟩
        rw [← ha]; exact a.2⟩ : A 0) •
      (⟨(DirectSum.decompose A (c y) n : R), (DirectSum.decompose A (c y) n).2⟩ :
        gradeSubmodule A n) := by
    apply Subtype.ext
    rw [hdec, ← hc, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
      AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [GradedRing.proj_apply, smul_eq_mul]
    rcases y.2 with ⟨a, _, ha⟩
    have hy0 : (y : R) ∈ A 0 := by rw [← ha]; exact a.2
    have hmul : (DirectSum.decompose A (c y * (y : R)) n : R) =
        (DirectSum.decompose A (c y) n : R) * (y : R) :=
      DirectSum.coe_decompose_mul_of_right_mem_zero A hy0
    change (DirectSum.decompose A (c y * (y : R)) n : R) = (y : R) * (DirectSum.decompose A (c y) n : R)
    rw [hmul, mul_comm]
  rw [hx_eq]
  refine Submodule.sum_mem _ fun y _ => ?_
  rcases y.2 with ⟨a, ha, hay⟩
  have ha_eq : (⟨(y : R), by rw [← hay]; exact a.2⟩ : A 0) = a := Subtype.ext hay.symm
  rw [ha_eq]
  exact Submodule.smul_mem_smul ha Submodule.mem_top

lemma mem_pow_of_mem_pow_smul {m : Ideal R} (k : ℕ) (n : ℤ)
    (x : gradeSubmodule A n)
    (hx : x ∈ ((m.comap (algebraMap (A 0) R)) ^ k • ⊤ : Submodule (A 0) (gradeSubmodule A n))) :
    (x : R) ∈ m ^ k := by
  have hmap : ((m.comap (algebraMap (A 0) R)) ^ k).map (algebraMap (A 0) R) ≤ m ^ k := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono Ideal.map_comap_le k
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr y _
    have hr' : (r : R) ∈ m ^ k := hmap (Ideal.mem_map_of_mem (algebraMap (A 0) R) hr)
    change (r : R) * (y : R) ∈ m ^ k
    exact Ideal.mul_mem_right _ _ hr'
  · intro a b ha hb
    exact (m ^ k).add_mem ha hb

end BasicGraded

section CaseWithUnit

variable {R : Type*} [CommRing R] (A : ℤ → AddSubgroup R) [GradedRing A]

/-- If `m` is homogeneous and `u ∈ A d` is a homogeneous unit with `d > 0`, then `m ^ d ≤ m₀ · R`. -/
lemma pow_le_map_of_unit {m : Ideal R} (hm : m.IsHomogeneous A)
    {d : ℕ} (hd : 0 < d) (u : Rˣ) (hu : (u : R) ∈ A (d : ℤ)) :
    m ^ d ≤ (m.comap (algebraMap (A 0) R)).map (algebraMap (A 0) R) := by
  classical
  let m₀ : Ideal (A 0) := m.comap (algebraMap (A 0) R)
  let I₀ : Ideal R := m₀.map (algebraMap (A 0) R)
  have hmul_mem_I₀ : ∀ (q : ℤ) (a : R), a ∈ m → a ∈ A (q * (d : ℤ)) → a ∈ I₀ := by
    intro q a ham haA
    have huq := zpow_mem_grade A u hu (-q)
    have hbA : ((u ^ (-q) : Rˣ) : R) * a ∈ A 0 := by
      have := SetLike.GradedMul.mul_mem huq haA
      simpa [neg_mul, neg_add_cancel] using this
    have hbm : (⟨((u ^ (-q) : Rˣ) : R) * a, hbA⟩ : A 0) ∈ m₀ := by
      change ((u ^ (-q) : Rˣ) : R) * a ∈ m
      exact m.mul_mem_left _ ham
    have ha_eq : a = ((u ^ q : Rˣ) : R) * algebraMap (A 0) R ⟨((u ^ (-q) : Rˣ) : R) * a, hbA⟩ := by
      change a = ((u ^ q : Rˣ) : R) * (((u ^ (-q) : Rˣ) : R) * a)
      rw [← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_mul]
    rw [ha_eq]
    exact I₀.mul_mem_left _ (Ideal.mem_map_of_mem (algebraMap (A 0) R) hbm)
  have hpow_le : ∀ k : ℕ, m ^ k ≤ Ideal.span
      {x : R | ∃ l : List (ℤ × R), l.length = k ∧ (∀ p ∈ l, p.2 ∈ A p.1 ∧ p.2 ∈ m) ∧
        x = (l.map Prod.snd).prod} := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top]
      intro r _
      have h1 : (1 : R) ∈ Ideal.span
          {x : R | ∃ l : List (ℤ × R), l.length = 0 ∧ (∀ p ∈ l, p.2 ∈ A p.1 ∧ p.2 ∈ m) ∧
            x = (l.map Prod.snd).prod} :=
        Ideal.subset_span ⟨[], rfl, by simp, by simp⟩
      have hmul := Ideal.mul_mem_left _ r h1
      rwa [mul_one] at hmul
    | succ k ih =>
      rw [pow_succ, Ideal.mul_le]
      intro a ha b hb
      have ha' := ih ha
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha'
      · rintro _ ⟨l, hlen, hl, rfl⟩
        rw [← DirectSum.sum_support_decompose A b, Finset.mul_sum]
        refine Ideal.sum_mem _ fun j _ => ?_
        have hbj : (DirectSum.decompose A b j : R) ∈ m := (hm.mem_iff.mp hb) j
        have hmem : (DirectSum.decompose A b j : R) * (l.map Prod.snd).prod ∈
            Ideal.span {x : R | ∃ l' : List (ℤ × R), l'.length = k + 1 ∧
              (∀ p ∈ l', p.2 ∈ A p.1 ∧ p.2 ∈ m) ∧ x = (l'.map Prod.snd).prod} := by
          refine Ideal.subset_span ⟨(j, (DirectSum.decompose A b j : R)) :: l, by simp [hlen], ?_, by simp⟩
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hpl
          · exact ⟨(DirectSum.decompose A b j).2, hbj⟩
          · exact hl p hpl
        simpa [mul_comm] using hmem
      · simp
      · intro x y _ _ hx hy
        rw [add_mul]
        exact Ideal.add_mem _ hx hy
      · intro s x _ hx
        rw [smul_eq_mul, mul_assoc]
        exact Ideal.mul_mem_left _ s hx
  refine (hpow_le d).trans (Ideal.span_le.mpr ?_)
  rintro _ ⟨l, hlen, hl, rfl⟩
  have : NeZero d := ⟨hd.ne'⟩
  let pref : Fin (d + 1) → ZMod d := fun j =>
    (((l.take j.1).map Prod.fst).sum : ZMod d)
  have hcard : Fintype.card (ZMod d) < Fintype.card (Fin (d + 1)) := by
    rw [ZMod.card, Fintype.card_fin]
    exact Nat.lt_succ_self d
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt pref hcard
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  let p1 := l.take i.1
  let p2 := (l.drop i.1).take (j.1 - i.1)
  let p3 := l.drop j.1
  have htake : l.take j.1 = p1 ++ p2 := by
    have : l.take j.1 = l.take (i.1 + (j.1 - i.1)) := by
      congr 1; omega
    rw [this, List.take_add]
  have hsplit : l = p1 ++ p2 ++ p3 := by
    rw [← htake, List.take_append_drop]
  have hp2_ne : p2 ≠ [] := by
    intro hemp
    have hlen2 : p2.length = j.1 - i.1 := by
      simp only [p2, List.length_take, List.length_drop, hlen]
      omega
    rw [hemp] at hlen2
    simp at hlen2
    omega
  have hsum_take : (l.take j.1).map Prod.fst = p1.map Prod.fst ++ p2.map Prod.fst := by
    rw [htake, List.map_append]
  have hdiv : (d : ℤ) ∣ (p2.map Prod.fst).sum := by
    have hmod : (((p2.map Prod.fst).sum : ℤ) : ZMod d) = 0 := by
      have hj : pref j = pref i + (((p2.map Prod.fst).sum : ℤ) : ZMod d) := by
        simp only [pref, hsum_take, List.sum_append, Int.cast_add]
        rfl
      rw [heq] at hj
      have := congrArg (fun z : ZMod d => z - pref i) hj
      simpa using this.symm
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp hmod
  obtain ⟨q, hq⟩ := hdiv
  have hp2_sub : ∀ p ∈ p2, p ∈ l := fun p hp => by
    rw [hsplit]
    exact List.mem_append_left _ (List.mem_append_right _ hp)
  have hp2_mem_A : (p2.map Prod.snd).prod ∈ A (q * (d : ℤ)) := by
    have hmem := listProd_mem_grade A p2 (fun p hp => (hl p (hp2_sub p hp)).1)
    rwa [hq, mul_comm] at hmem
  have hp2_mem_m : (p2.map Prod.snd).prod ∈ m := by
    cases hp2_eq : p2 with
    | nil => exact absurd hp2_eq hp2_ne
    | cons hd_p tl_p =>
      simp only [List.map_cons, List.prod_cons]
      have hmem_l : hd_p ∈ l := hp2_sub hd_p (by rw [hp2_eq]; exact List.mem_cons_self ..)
      exact m.mul_mem_right _ (hl hd_p hmem_l).2
  have hp2_I₀ : (p2.map Prod.snd).prod ∈ I₀ := hmul_mem_I₀ q _ hp2_mem_m hp2_mem_A
  have hprod : (l.map Prod.snd).prod =
      (p1.map Prod.snd).prod * (p3.map Prod.snd).prod * (p2.map Prod.snd).prod := by
    conv_lhs => rw [hsplit]
    simp only [List.map_append, List.prod_append]
    ring
  rw [hprod]
  exact I₀.mul_mem_left _ hp2_I₀

end CaseWithUnit

section GreedyPigeonhole

/-- Greedy bounded-prefix-sum reordering of a list of integers with `|a| ≤ D`. -/
lemma exists_perm_bounded_prefix_sums {α : Type*} (deg : α → ℤ) (D : ℕ) (n : ℤ) :
    ∀ (l : List α) (s : ℤ),
      (∀ x ∈ l, (deg x).natAbs ≤ D) →
      s + (l.map deg).sum = n →
      min 0 n - (D : ℤ) ≤ s →
      s ≤ max 0 n + (D : ℤ) →
      ∃ l' : List α, l'.Perm l ∧
        ∀ k ≤ l'.length,
          min 0 n - (D : ℤ) ≤ s + ((l'.take k).map deg).sum ∧
          s + ((l'.take k).map deg).sum ≤ max 0 n + (D : ℤ) := by
  intro l
  induction hlen : l.length generalizing l with
  | zero =>
    intro s _ _ hlo hhi
    rw [List.length_eq_zero_iff] at hlen
    subst hlen
    refine ⟨[], List.Perm.refl _, fun k hk => ?_⟩
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    simp only [List.take_zero, List.map_nil, List.sum_nil, add_zero]
    exact ⟨hlo, hhi⟩
  | succ m ih =>
    intro s hD hsum hlo hhi
    have hne : l ≠ [] := fun h => by simp [h] at hlen
    have hex : ∃ a ∈ l, min 0 n - (D : ℤ) ≤ s + deg a ∧ s + deg a ≤ max 0 n + (D : ℤ) := by
      by_cases hsn : s ≤ n
      · have hpos : ∃ a ∈ l, 0 ≤ deg a := by
          by_contra hneg
          push Not at hneg
          have hlt : (l.map deg).sum < 0 := by
            cases l with
            | nil => exact absurd rfl hne
            | cons x xs =>
              simp only [List.map_cons, List.sum_cons]
              have hx : deg x < 0 := hneg x (List.mem_cons_self ..)
              have hxs : (xs.map deg).sum ≤ 0 := by
                have hle : ∀ z ∈ xs.map deg, z ≤ 0 := by
                  rintro z hz
                  rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
                  exact (hneg y (List.mem_cons_of_mem _ hy)).le
                clear hx hlen hne hD hsum hlo hhi hsn hneg ih
                induction xs with
                | nil => simp
                | cons w ws ihw =>
                  simp only [List.map_cons, List.sum_cons] at hle ⊢
                  have h1 : deg w ≤ 0 := hle (deg w) (List.mem_cons_self ..)
                  have h2 : (ws.map deg).sum ≤ 0 := ihw fun z hz => hle z (List.mem_cons_of_mem _ hz)
                  omega
              omega
          omega
        obtain ⟨a, hal, ha0⟩ := hpos
        have haD : deg a ≤ (D : ℤ) := by
          have := hD a hal
          omega
        refine ⟨a, hal, ?_, ?_⟩ <;> omega
      · have hneg : ∃ a ∈ l, deg a < 0 := by
          by_contra hpos
          push Not at hpos
          have hge : 0 ≤ (l.map deg).sum := by
            have : ∀ z ∈ l.map deg, 0 ≤ z := by
              rintro z hz
              rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
              exact hpos y hy
            clear hlen hne hD hsum hlo hhi hsn hpos ih
            induction l with
            | nil => simp
            | cons w ws ihw =>
              simp only [List.map_cons, List.sum_cons] at this ⊢
              have h1 : 0 ≤ deg w := this (deg w) (List.mem_cons_self ..)
              have h2 : 0 ≤ (ws.map deg).sum := ihw fun z hz => this z (List.mem_cons_of_mem _ hz)
              omega
          omega
        obtain ⟨a, hal, ha0⟩ := hneg
        have haD : -(D : ℤ) ≤ deg a := by
          have := hD a hal
          omega
        refine ⟨a, hal, ?_, ?_⟩ <;> omega
    obtain ⟨a, hal, hlo', hhi'⟩ := hex
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hal
    let rest := l₁ ++ l₂
    have hperm_step : (a :: rest).Perm (l₁ ++ a :: l₂) := List.perm_middle.symm
    have hlen_rest : rest.length = m := by
      have := hperm_step.length_eq
      simp only [List.length_cons] at this
      omega
    have hD_rest : ∀ x ∈ rest, (deg x).natAbs ≤ D := fun x hx =>
      hD x (hperm_step.subset (List.mem_cons_of_mem a hx))
    have hsum_rest : (s + deg a) + (rest.map deg).sum = n := by
      have hms : ((a :: rest).map deg).sum = ((l₁ ++ a :: l₂).map deg).sum :=
        (hperm_step.map deg).sum_eq
      simp only [List.map_cons, List.sum_cons] at hms
      omega
    obtain ⟨rest', hperm', hbound'⟩ := ih rest hlen_rest (s + deg a) hD_rest hsum_rest hlo' hhi'
    refine ⟨a :: rest', (List.Perm.cons a hperm').trans hperm_step, ?_⟩
    intro k hk
    cases k with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, add_zero]
      exact ⟨hlo, hhi⟩
    | succ k' =>
      have hk' : k' ≤ rest'.length := by simpa using hk
      have hb := hbound' k' hk'
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      rw [← add_assoc]
      exact hb

/-- Pigeonhole peeling step: any list of length `≥ 2*D + |n| + 1` with elements of degree
in `[-D, D]` and total sum `n` splits (up to permutation) into a nonempty zero-sum sublist
of length `≤ 2*D + |n| + 1` and a remainder of sum `n`. -/
lemma exists_zero_sum_peel {α : Type*} (deg : α → ℤ) (D : ℕ) (n : ℤ) (l : List α)
    (hD : ∀ x ∈ l, (deg x).natAbs ≤ D)
    (hsum : (l.map deg).sum = n)
    (hlen : 2 * D + n.natAbs + 1 ≤ l.length) :
    ∃ (mid rest : List α),
      (mid ++ rest).Perm l ∧
      mid ≠ [] ∧
      mid.length ≤ 2 * D + n.natAbs + 1 ∧
      (mid.map deg).sum = 0 ∧
      (rest.map deg).sum = n := by
  classical
  let M : ℕ := 2 * D + n.natAbs + 1
  have hlo0 : min 0 n - (D : ℤ) ≤ 0 := by omega
  have hhi0 : (0 : ℤ) ≤ max 0 n + (D : ℤ) := by omega
  obtain ⟨l', hperm, hbound⟩ :=
    exists_perm_bounded_prefix_sums deg D n l 0 hD (by simpa using hsum) hlo0 hhi0
  let lo : ℤ := min 0 n - (D : ℤ)
  let hi : ℤ := max 0 n + (D : ℤ)
  let I : Finset ℤ := Finset.Icc lo hi
  have hcard_I : I.card = M := by
    simp only [I, Int.card_Icc, lo, hi, M]
    omega
  have hlen' : M ≤ l'.length := by rw [hperm.length_eq]; exact hlen
  let f : Fin (M + 1) → I := fun j =>
    ⟨((l'.take j.1).map deg).sum, by
      have hj : j.1 ≤ l'.length := le_trans (Nat.le_of_lt_succ j.2) hlen'
      have hb := hbound j.1 hj
      simp only [zero_add] at hb
      exact Finset.mem_Icc.mpr hb⟩
  have hcard : Fintype.card I < Fintype.card (Fin (M + 1)) := by
    rw [Fintype.card_coe, hcard_I, Fintype.card_fin]
    exact Nat.lt_succ_self M
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  let p1 := l'.take i.1
  let mid := (l'.drop i.1).take (j.1 - i.1)
  let p3 := l'.drop j.1
  let rest := p1 ++ p3
  have htake_j : l'.take j.1 = p1 ++ mid := by
    have : l'.take j.1 = l'.take (i.1 + (j.1 - i.1)) := by congr 1; omega
    rw [this, List.take_add]
  have hsplit : l' = p1 ++ mid ++ p3 := by
    rw [← htake_j, List.take_append_drop]
  have hperm_mr : (mid ++ rest).Perm l := by
    have h1 : (mid ++ rest).Perm l' := by
      rw [hsplit]
      have ha : (mid ++ (p1 ++ p3)).Perm ((mid ++ p1) ++ p3) := by
        rw [List.append_assoc]
      have hb : ((mid ++ p1) ++ p3).Perm ((p1 ++ mid) ++ p3) :=
        List.Perm.append_right p3 List.perm_append_comm
      exact ha.trans hb
    exact h1.trans hperm
  have hj_le : j.1 ≤ l'.length := le_trans (Nat.le_of_lt_succ j.2) hlen'
  have hmid_len : mid.length = j.1 - i.1 := by
    simp only [mid, List.length_take, List.length_drop]
    omega
  have hmid_ne : mid ≠ [] := by
    intro h
    rw [h] at hmid_len
    simp at hmid_len
    omega
  have hmid_le : mid.length ≤ M := by
    rw [hmid_len]
    omega
  have hmid_sum : (mid.map deg).sum = 0 := by
    have hval : ((l'.take i.1).map deg).sum = ((l'.take j.1).map deg).sum :=
      congrArg Subtype.val heq
    rw [htake_j, List.map_append, List.sum_append] at hval
    change (p1.map deg).sum = (p1.map deg).sum + (mid.map deg).sum at hval
    omega
  have hrest_sum : (rest.map deg).sum = n := by
    have htot : ((mid ++ rest).map deg).sum = (l.map deg).sum := (hperm_mr.map deg).sum_eq
    rw [List.map_append, List.sum_append, hmid_sum, zero_add, hsum] at htot
    exact htot
  exact ⟨mid, rest, hperm_mr, hmid_ne, hmid_le, hmid_sum, hrest_sum⟩

end GreedyPigeonhole

section CaseWithoutUnit

variable {R : Type*} [CommRing R] [IsNoetherianRing R] (A : ℤ → AddSubgroup R) [GradedRing A]

/-- Helper: in a Noetherian ring, any ideal `Ideal.span T` is generated by a finite subset of `T`. -/
lemma exists_finset_span_eq (T : Set R) :
    ∃ s : Finset R, (s : Set R) ⊆ T ∧ Ideal.span (s : Set R) = Ideal.span T := by
  classical
  have hfg : (Ideal.span T).FG := IsNoetherian.noetherian _
  obtain ⟨g, hg⟩ := hfg
  have hsub : ∀ x ∈ g, ∃ s : Finset R, (s : Set R) ⊆ T ∧ x ∈ Ideal.span (s : Set R) := by
    intro x hx
    have hmem : x ∈ Ideal.span T := by rw [← hg]; exact Ideal.subset_span hx
    rw [Ideal.span, Finsupp.mem_span_iff_linearCombination] at hmem
    obtain ⟨c, rfl⟩ := hmem
    refine ⟨c.support.image Subtype.val, ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨y, _, rfl⟩
      exact y.2
    · rw [Finsupp.linearCombination_apply, Finsupp.sum]
      refine Ideal.sum_mem _ fun y hy => Ideal.mul_mem_left _ (c y) (Ideal.subset_span ?_)
      exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
  choose f hf_sub hf_mem using hsub
  let s : Finset R := g.attach.biUnion fun x => f x.1 x.2
  refine ⟨s, ?_, le_antisymm (Ideal.span_mono ?_) ?_⟩
  · intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨x, _, hyx⟩
    exact hf_sub x.1 x.2 hyx
  · intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨x, _, hyx⟩
    exact hf_sub x.1 x.2 hyx
  · rw [← hg, Ideal.span_le]
    intro x hx
    have hle : (f x hx : Set R) ⊆ (s : Set R) := by
      intro y hy
      exact Finset.mem_biUnion.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, hy⟩
    exact Ideal.span_mono hle (hf_mem x hx)

/-- A Noetherian `ℤ`-graded ring is finitely generated as an `(A 0)`-algebra by homogeneous
elements of nonzero degree. -/
lemma exists_finset_nonzero_alg_gen :
    ∃ G : Finset (ℤ × R),
      (∀ p ∈ G, p.1 ≠ 0 ∧ p.2 ∈ A p.1) ∧
      Algebra.adjoin (A 0) (Prod.snd '' (G : Set (ℤ × R))) = ⊤ := by
  classical
  have : IsNoetherianRing (A 0) := isNoetherianRing_gradeZero A
  -- Positive part
  let Tpos : Set R := {x : R | ∃ d : ℤ, 0 < d ∧ x ∈ A d}
  obtain ⟨spos, hspos_sub, hspos_eq⟩ := exists_finset_span_eq Tpos
  have hdeg_pos : ∀ x ∈ spos, ∃ d : ℕ, 0 < d ∧ x ∈ A (d : ℤ) := by
    intro x hx
    rcases hspos_sub hx with ⟨d, hd, hxd⟩
    refine ⟨d.toNat, by omega, ?_⟩
    have : ((d.toNat : ℤ)) = d := Int.toNat_of_nonneg hd.le
    rwa [this]
  choose dpos hdpos_pos hdpos_mem using hdeg_pos
  let Dpos : ℕ := spos.attach.sup fun x => dpos x.1 x.2
  have hfg_grade : ∀ k : ℤ, ∃ s : Finset (gradeSubmodule A k),
      Submodule.span (A 0) (s : Set (gradeSubmodule A k)) = ⊤ := fun k => by
    have : IsNoetherian (A 0) (gradeSubmodule A k) := isNoetherian_gradeSubmodule A k
    exact IsNoetherian.noetherian _
  choose genMod hgenMod using hfg_grade
  let Gpos : Finset (ℤ × R) :=
    (Finset.Icc 1 Dpos).biUnion fun k =>
      (genMod (k : ℤ)).image fun x : gradeSubmodule A (k : ℤ) => ((k : ℤ), x.1)
  -- Negative part
  let Tneg : Set R := {x : R | ∃ d : ℤ, d < 0 ∧ x ∈ A d}
  obtain ⟨sneg, hsneg_sub, hsneg_eq⟩ := exists_finset_span_eq Tneg
  have hdeg_neg : ∀ x ∈ sneg, ∃ d : ℕ, 0 < d ∧ x ∈ A (-(d : ℤ)) := by
    intro x hx
    rcases hsneg_sub hx with ⟨d, hd, hxd⟩
    refine ⟨(-d).toNat, by omega, ?_⟩
    have : -(((-d).toNat : ℤ)) = d := by omega
    rwa [this]
  choose dneg hdneg_pos hdneg_mem using hdeg_neg
  let Dneg : ℕ := sneg.attach.sup fun x => dneg x.1 x.2
  let Gneg : Finset (ℤ × R) :=
    (Finset.Icc 1 Dneg).biUnion fun k =>
      (genMod (-(k : ℤ))).image fun x : gradeSubmodule A (-(k : ℤ)) => ((-(k : ℤ)), x.1)
  let G : Finset (ℤ × R) := Gpos ∪ Gneg
  refine ⟨G, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · rcases Finset.mem_biUnion.mp hp with ⟨k, hk, hpk⟩
      rcases Finset.mem_image.mp hpk with ⟨x, _, rfl⟩
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      exact ⟨by omega, x.2⟩
    · rcases Finset.mem_biUnion.mp hp with ⟨k, hk, hpk⟩
      rcases Finset.mem_image.mp hpk with ⟨x, _, rfl⟩
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      exact ⟨by omega, x.2⟩
  · let B : Subalgebra (A 0) R := Algebra.adjoin (A 0) (Prod.snd '' (G : Set (ℤ × R)))
    have hpos_base : ∀ k : ℕ, 1 ≤ k → k ≤ Dpos → ∀ x ∈ A (k : ℤ), x ∈ B := by
      intro k hk1 hkD x hx
      have htop : (⟨x, hx⟩ : gradeSubmodule A (k : ℤ)) ∈
          Submodule.span (A 0) ((genMod (k : ℤ) : Finset _) : Set (gradeSubmodule A (k : ℤ))) := by
        rw [hgenMod (k : ℤ)]; exact Submodule.mem_top
      have hmem : ∀ y : gradeSubmodule A (k : ℤ),
          y ∈ Submodule.span (A 0) ((genMod (k : ℤ) : Finset _) : Set (gradeSubmodule A (k : ℤ))) →
          (y : R) ∈ B := by
        intro y hy
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
        · intro z hz
          apply Algebra.subset_adjoin
          refine ⟨((k : ℤ), z.1), ?_, rfl⟩
          exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkD⟩, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩)
        · exact B.zero_mem
        · intro a b _ _ ha hb; exact B.add_mem ha hb
        · intro c a _ ha; exact B.smul_mem ha c
      exact hmem ⟨x, hx⟩ htop
    have hpos_all : ∀ k : ℕ, 0 < k → ∀ x ∈ A (k : ℤ), x ∈ B := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk x hx
        by_cases hkD : k ≤ Dpos
        · exact hpos_base k hk hkD x hx
        · have hxI : x ∈ Ideal.span (spos : Set R) := by
            rw [hspos_eq]
            exact Ideal.subset_span ⟨(k : ℤ), by omega, hx⟩
          rw [Ideal.span, Finsupp.mem_span_iff_linearCombination] at hxI
          obtain ⟨c, hc⟩ := hxI
          have hdec : x = GradedRing.proj A (k : ℤ) x := by
            rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same A hx]
          rw [hdec, ← hc, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
          refine B.sum_mem fun y _ => ?_
          rw [GradedRing.proj_apply, smul_eq_mul]
          have hy_d : dpos y.1 y.2 ≤ Dpos :=
            Finset.le_sup (f := fun z : {a // a ∈ spos} => dpos z.1 z.2) (Finset.mem_attach _ y)
          have hy_pos : 0 < dpos y.1 y.2 := hdpos_pos y.1 y.2
          have hy_mem : (y : R) ∈ A (dpos y.1 y.2 : ℤ) := hdpos_mem y.1 y.2
          have hmul : (DirectSum.decompose A (c y * (y : R)) (k : ℤ) : R) =
              (DirectSum.decompose A (c y) ((k - dpos y.1 y.2 : ℕ) : ℤ) : R) * (y : R) := by
            have hk_eq : ((k - dpos y.1 y.2 : ℕ) : ℤ) + (dpos y.1 y.2 : ℤ) = (k : ℤ) := by omega
            have h := DirectSum.coe_decompose_mul_add_of_right_mem A
              (i := ((k - dpos y.1 y.2 : ℕ) : ℤ)) (j := (dpos y.1 y.2 : ℤ)) (a := c y) hy_mem
            rwa [hk_eq] at h
          rw [hmul]
          have h1 : (DirectSum.decompose A (c y) ((k - dpos y.1 y.2 : ℕ) : ℤ) : R) ∈ B :=
            ih (k - dpos y.1 y.2) (by omega) (by omega) _ (DirectSum.decompose A (c y) _).2
          have h2 : (y : R) ∈ B := hpos_base (dpos y.1 y.2) hy_pos hy_d y.1 hy_mem
          exact B.mul_mem h1 h2
    have hneg_base : ∀ k : ℕ, 1 ≤ k → k ≤ Dneg → ∀ x ∈ A (-(k : ℤ)), x ∈ B := by
      intro k hk1 hkD x hx
      have htop : (⟨x, hx⟩ : gradeSubmodule A (-(k : ℤ))) ∈
          Submodule.span (A 0) ((genMod (-(k : ℤ)) : Finset _) : Set (gradeSubmodule A (-(k : ℤ)))) := by
        rw [hgenMod (-(k : ℤ))]; exact Submodule.mem_top
      have hmem : ∀ y : gradeSubmodule A (-(k : ℤ)),
          y ∈ Submodule.span (A 0) ((genMod (-(k : ℤ)) : Finset _) : Set (gradeSubmodule A (-(k : ℤ)))) →
          (y : R) ∈ B := by
        intro y hy
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
        · intro z hz
          apply Algebra.subset_adjoin
          refine ⟨(-(k : ℤ), z.1), ?_, rfl⟩
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkD⟩, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩)
        · exact B.zero_mem
        · intro a b _ _ ha hb; exact B.add_mem ha hb
        · intro c a _ ha; exact B.smul_mem ha c
      exact hmem ⟨x, hx⟩ htop
    have hneg_all : ∀ k : ℕ, 0 < k → ∀ x ∈ A (-(k : ℤ)), x ∈ B := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk x hx
        by_cases hkD : k ≤ Dneg
        · exact hneg_base k hk hkD x hx
        · have hxI : x ∈ Ideal.span (sneg : Set R) := by
            rw [hsneg_eq]
            exact Ideal.subset_span ⟨-(k : ℤ), by omega, hx⟩
          rw [Ideal.span, Finsupp.mem_span_iff_linearCombination] at hxI
          obtain ⟨c, hc⟩ := hxI
          have hdec : x = GradedRing.proj A (-(k : ℤ)) x := by
            rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same A hx]
          rw [hdec, ← hc, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
          refine B.sum_mem fun y _ => ?_
          rw [GradedRing.proj_apply, smul_eq_mul]
          have hy_d : dneg y.1 y.2 ≤ Dneg :=
            Finset.le_sup (f := fun z : {a // a ∈ sneg} => dneg z.1 z.2) (Finset.mem_attach _ y)
          have hy_pos : 0 < dneg y.1 y.2 := hdneg_pos y.1 y.2
          have hy_mem : (y : R) ∈ A (-(dneg y.1 y.2 : ℤ)) := hdneg_mem y.1 y.2
          have hmul : (DirectSum.decompose A (c y * (y : R)) (-(k : ℤ)) : R) =
              (DirectSum.decompose A (c y) (-((k - dneg y.1 y.2 : ℕ) : ℤ)) : R) * (y : R) := by
            have hk_eq : -((k - dneg y.1 y.2 : ℕ) : ℤ) + (-(dneg y.1 y.2 : ℤ)) = -(k : ℤ) := by omega
            have h := DirectSum.coe_decompose_mul_add_of_right_mem A
              (i := -((k - dneg y.1 y.2 : ℕ) : ℤ)) (j := -(dneg y.1 y.2 : ℤ)) (a := c y) hy_mem
            rwa [hk_eq] at h
          rw [hmul]
          have h1 : (DirectSum.decompose A (c y) (-((k - dneg y.1 y.2 : ℕ) : ℤ)) : R) ∈ B :=
            ih (k - dneg y.1 y.2) (by omega) (by omega) _ (DirectSum.decompose A (c y) _).2
          have h2 : (y : R) ∈ B := hneg_base (dneg y.1 y.2) hy_pos hy_d y.1 hy_mem
          exact B.mul_mem h1 h2
    rw [eq_top_iff]
    intro r _
    rw [← DirectSum.sum_support_decompose A r]
    refine B.sum_mem fun d _ => ?_
    rcases lt_trichotomy d 0 with hd | rfl | hd
    · have hk : 0 < (-d).toNat := by omega
      have hdeq : -(((-d).toNat : ℤ)) = d := by omega
      exact hneg_all (-d).toNat hk _ (hdeq.symm ▸ (DirectSum.decompose A r d).2)
    · exact B.algebraMap_mem (DirectSum.decompose A r 0)
    · have hk : 0 < d.toNat := by omega
      have hdeq : (d.toNat : ℤ) = d := by omega
      exact hpos_all d.toNat hk _ (hdeq.symm ▸ (DirectSum.decompose A r d).2)

/-- Core comparison in the case with no homogeneous units of nonzero degree. -/
lemma exists_mul_pow_inter_le_of_no_unit {m : Ideal R} (hloc : IsStarLocal A m)
    (hno : ¬ ∃ (d : ℤ) (u : Rˣ), d ≠ 0 ∧ (u : R) ∈ A d) (n : ℤ) :
    ∃ M : ℕ, 0 < M ∧ ∀ k : ℕ, ∀ x : gradeSubmodule A n,
      (x : R) ∈ m ^ (k * M) →
      x ∈ ((m.comap (algebraMap (A 0) R)) ^ k • ⊤ : Submodule (A 0) (gradeSubmodule A n)) := by
  classical
  have : IsNoetherianRing (A 0) := isNoetherianRing_gradeZero A
  let m₀ : Ideal (A 0) := m.comap (algebraMap (A 0) R)
  have hmem_m_of_ne : ∀ d : ℤ, d ≠ 0 → ∀ x ∈ A d, x ∈ m := by
    intro d hd x hx
    by_contra hxm
    have hu : IsUnit x := isUnit_of_not_mem_starLocal A hloc hx hxm
    obtain ⟨u, rfl⟩ := hu
    exact hno ⟨d, u, hd, hx⟩
  obtain ⟨G, hG_prop, hG_gen⟩ := exists_finset_nonzero_alg_gen A
  obtain ⟨g₀, hg₀⟩ := (IsNoetherian.noetherian m₀ : m₀.FG)
  let G₀ : Finset (ℤ × R) := g₀.image fun a : A 0 => ((0 : ℤ), a.1)
  let Z : Finset (ℤ × R) := G ∪ G₀
  have hZ_prop : ∀ p ∈ Z, p.2 ∈ A p.1 ∧ p.2 ∈ m := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨hne, hA⟩ := hG_prop p hp
      exact ⟨hA, hmem_m_of_ne p.1 hne p.2 hA⟩
    · rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
      have ham₀ : a ∈ m₀ := by rw [← hg₀]; exact Ideal.subset_span ha
      exact ⟨a.2, ham₀⟩
  let S : ℕ → Submodule (A 0) R := fun N =>
    Submodule.span (A 0)
      {x : R | ∃ l : List (ℤ × R), (∀ p ∈ l, p ∈ Z) ∧ N ≤ l.length ∧ x = (l.map Prod.snd).prod}
  have hS0 : S 0 = ⊤ := by
    let B : Subalgebra (A 0) R :=
      { carrier := (S 0 : Set R)
        mul_mem' := fun {a b} ha hb => by
          refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
          · rintro _ ⟨l₁, hl₁, _, rfl⟩
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
            · rintro _ ⟨l₂, hl₂, _, rfl⟩
              refine Submodule.subset_span ⟨l₁ ++ l₂, ?_, Nat.zero_le _, by simp⟩
              intro p hp
              rcases List.mem_append.mp hp with h | h
              · exact hl₁ p h
              · exact hl₂ p h
            · simp
            · intro x y _ _ hx hy; rw [mul_add]; exact (S 0).add_mem hx hy
            · intro c x _ hx; rw [mul_smul_comm]; exact (S 0).smul_mem c hx
          · simp
          · intro x y _ _ hx hy; rw [add_mul]; exact (S 0).add_mem hx hy
          · intro c x _ hx; rw [smul_mul_assoc]; exact (S 0).smul_mem c hx
        one_mem' := Submodule.subset_span ⟨[], by simp, Nat.zero_le _, by simp⟩
        add_mem' := (S 0).add_mem
        zero_mem' := (S 0).zero_mem
        algebraMap_mem' := fun c => by
          have h1 : (1 : R) ∈ S 0 := Submodule.subset_span ⟨[], by simp, Nat.zero_le _, by simp⟩
          simpa [Algebra.algebraMap_eq_smul_one] using (S 0).smul_mem c h1 }
    have hGB : Algebra.adjoin (A 0) (Prod.snd '' (G : Set (ℤ × R))) ≤ B := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨p, hp, rfl⟩
      exact Submodule.subset_span
        ⟨[p], fun q hq => Finset.mem_union_left _ (by rwa [List.mem_singleton.mp hq]),
          Nat.zero_le _, by simp⟩
    rw [hG_gen] at hGB
    rw [eq_top_iff]
    intro r _
    exact hGB trivial
  have hS1 : ∀ a ∈ m, a ∈ S 1 := by
    intro a ham
    rw [← DirectSum.sum_support_decompose A a]
    refine (S 1).sum_mem fun d _ => ?_
    have had : (DirectSum.decompose A a d : R) ∈ m := (hloc.1.mem_iff.mp ham) d
    by_cases hd0 : d = 0
    · subst hd0
      have hm₀_mem : DirectSum.decompose A a 0 ∈ m₀ := had
      rw [← hg₀, Finsupp.mem_span_iff_linearCombination] at hm₀_mem
      obtain ⟨c, hc⟩ := hm₀_mem
      have hval : (DirectSum.decompose A a 0 : R) =
          ∑ y ∈ c.support, (c y) • ((y.1 : A 0) : R) := by
        rw [← hc, Finsupp.linearCombination_apply, Finsupp.sum, AddSubmonoidClass.coe_finsetSum]
        rfl
      rw [hval]
      refine (S 1).sum_mem fun y _ => (S 1).smul_mem (c y) ?_
      refine Submodule.subset_span ⟨[((0 : ℤ), y.1.1)], ?_, le_rfl, by simp⟩
      intro p hp
      rw [List.mem_singleton.mp hp]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y.1, y.2, rfl⟩)
    · have haS0 : (DirectSum.decompose A a d : R) ∈ S 0 := by rw [hS0]; trivial
      rw [Finsupp.mem_span_iff_linearCombination] at haS0
      obtain ⟨c, hc⟩ := haS0
      have hdec : (DirectSum.decompose A a d : R) =
          GradedRing.proj A d (DirectSum.decompose A a d : R) := by
        rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same A (DirectSum.decompose A a d).2]
      rw [hdec, ← hc, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      refine (S 1).sum_mem fun y _ => ?_
      rw [GradedRing.proj_apply]
      rcases y.2 with ⟨l, hlZ, _, hyl⟩
      have hlA : (l.map Prod.snd).prod ∈ A (l.map Prod.fst).sum :=
        listProd_mem_grade A l fun p hp => (hZ_prop p (hlZ p hp)).1
      have hsmul : (c y) • (y : R) ∈ A (l.map Prod.fst).sum := by
        change ((c y : A 0) : R) * (y : R) ∈ A (l.map Prod.fst).sum
        rw [hyl]
        simpa [zero_add] using SetLike.GradedMul.mul_mem (c y).2 hlA
      by_cases hsum : (l.map Prod.fst).sum = d
      · have hsmul' : (c y) • (y : R) ∈ A d := hsum ▸ hsmul
        rw [DirectSum.decompose_of_mem_same A hsmul']
        have hl_ne : l ≠ [] := by
          intro h
          rw [h] at hsum
          simp at hsum
          exact hd0 hsum.symm
        have hl_len : 1 ≤ l.length := Nat.pos_of_ne_zero (List.length_pos_iff.mpr hl_ne).ne'
        exact (S 1).smul_mem (c y) (Submodule.subset_span ⟨l, hlZ, hl_len, hyl⟩)
      · rw [DirectSum.decompose_of_mem_ne A hsmul hsum]
        exact (S 1).zero_mem
  have hSN : ∀ N : ℕ, ∀ a ∈ m ^ N, a ∈ S N := by
    intro N
    induction N with
    | zero => intro a _; rw [hS0]; trivial
    | succ N ih =>
      intro a ha
      rw [pow_succ] at ha
      refine Submodule.mul_induction_on ha ?_ ?_
      · intro x hx y hy
        have hxS := ih x hx
        have hyS := hS1 y hy
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hxS
        · rintro _ ⟨l₁, hl₁, hlen₁, rfl⟩
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hyS
          · rintro _ ⟨l₂, hl₂, hlen₂, rfl⟩
            refine Submodule.subset_span ⟨l₁ ++ l₂, ?_, by simp; omega, by simp⟩
            intro p hp
            rcases List.mem_append.mp hp with h | h
            · exact hl₁ p h
            · exact hl₂ p h
          · simp
          · intro u v _ _ hu hv; rw [mul_add]; exact (S (N + 1)).add_mem hu hv
          · intro c u _ hu; rw [mul_smul_comm]; exact (S (N + 1)).smul_mem c hu
        · simp
        · intro u v _ _ hu hv; rw [add_mul]; exact (S (N + 1)).add_mem hu hv
        · intro c u _ hu; rw [smul_mul_assoc]; exact (S (N + 1)).smul_mem c hu
      · intro u v hu hv
        exact (S (N + 1)).add_mem hu hv
  let D : ℕ := Z.sup fun p => p.1.natAbs
  let M : ℕ := 2 * D + n.natAbs + 1
  refine ⟨M, by omega, fun k x hx => ?_⟩
  have hpeel : ∀ (k : ℕ) (l : List (ℤ × R)),
      (∀ p ∈ l, p ∈ Z) →
      (l.map Prod.fst).sum = n →
      k * M ≤ l.length →
      ∀ (w : gradeSubmodule A n), (w : R) = (l.map Prod.snd).prod →
        w ∈ (m₀ ^ k • ⊤ : Submodule (A 0) (gradeSubmodule A n)) := by
    intro k
    induction k with
    | zero =>
      intro l _ _ _ w _
      rw [Submodule.pow_zero, Ideal.one_eq_top, top_smul]
      exact Submodule.mem_top
    | succ k ih =>
      intro l hlZ hsum hlen w hw
      have hD_l : ∀ p ∈ l, p.1.natAbs ≤ D := fun p hp =>
        Finset.le_sup (f := fun q : ℤ × R => q.1.natAbs) (hlZ p hp)
      have hlen_M : 2 * D + n.natAbs + 1 ≤ l.length := by
        have : M ≤ (k + 1) * M := Nat.le_mul_of_pos_left M (Nat.succ_pos k)
        exact le_trans this hlen
      obtain ⟨mid, rest, hperm, hmid_ne, hmid_le, hmid_sum, hrest_sum⟩ :=
        exists_zero_sum_peel Prod.fst D n l hD_l hsum hlen_M
      have hmid_Z : ∀ p ∈ mid, p ∈ Z := fun p hp =>
        hlZ p (hperm.subset (List.mem_append_left _ hp))
      have hrest_Z : ∀ p ∈ rest, p ∈ Z := fun p hp =>
        hlZ p (hperm.subset (List.mem_append_right _ hp))
      have hrest_len : k * M ≤ rest.length := by
        have htot := hperm.length_eq
        rw [List.length_append] at htot
        have : (k + 1) * M = k * M + M := by ring
        omega
      have hmid_A0 : (mid.map Prod.snd).prod ∈ A 0 := by
        have h := listProd_mem_grade A mid fun p hp => (hZ_prop p (hmid_Z p hp)).1
        rwa [hmid_sum] at h
      have hmid_m : (mid.map Prod.snd).prod ∈ m := by
        cases hmid_eq : mid with
        | nil => exact absurd hmid_eq hmid_ne
        | cons hd_p tl_p =>
          simp only [List.map_cons, List.prod_cons]
          exact m.mul_mem_right _
            (hZ_prop hd_p (hmid_Z hd_p (by rw [hmid_eq]; exact List.mem_cons_self ..))).2
      have hrest_An : (rest.map Prod.snd).prod ∈ A n := by
        have h := listProd_mem_grade A rest fun p hp => (hZ_prop p (hrest_Z p hp)).1
        rwa [hrest_sum] at h
      let a₀ : A 0 := ⟨(mid.map Prod.snd).prod, hmid_A0⟩
      let w' : gradeSubmodule A n := ⟨(rest.map Prod.snd).prod, hrest_An⟩
      have ha₀ : a₀ ∈ m₀ := hmid_m
      have hrest_ih : w' ∈ (m₀ ^ k • ⊤ : Submodule (A 0) (gradeSubmodule A n)) :=
        ih rest hrest_Z hrest_sum hrest_len w' rfl
      have hprod_eq : w = a₀ • w' := by
        apply Subtype.ext
        rw [hw]
        change (l.map Prod.snd).prod = (mid.map Prod.snd).prod * (rest.map Prod.snd).prod
        have hp := (hperm.map Prod.snd).prod_eq
        rw [List.map_append, List.prod_append] at hp
        exact hp.symm
      rw [hprod_eq, Submodule.pow_succ]
      refine Submodule.smul_induction_on hrest_ih ?_ ?_
      · intro r hr y _
        rw [smul_smul, mul_comm a₀ r]
        exact Submodule.smul_mem_smul (Ideal.mul_mem_mul hr ha₀) Submodule.mem_top
      · intro u v hu hv
        have hadd : a₀ • (u + v) = a₀ • u + a₀ • v := Subtype.ext (mul_add a₀.1 u.1 v.1)
        rw [hadd]
        exact Submodule.add_mem _ hu hv
  have hxS : (x : R) ∈ S (k * M) := hSN (k * M) x.1 hx
  rw [Finsupp.mem_span_iff_linearCombination] at hxS
  obtain ⟨c, hc⟩ := hxS
  have hdec : (x : R) = GradedRing.proj A n (x : R) := by
    rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same A x.2]
  have hx_eq : x = ∑ y ∈ c.support,
      (⟨(DirectSum.decompose A ((c y) • (y : R)) n : R),
        (DirectSum.decompose A ((c y) • (y : R)) n).2⟩ : gradeSubmodule A n) := by
    apply Subtype.ext
    rw [hdec, ← hc, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
      AddSubmonoidClass.coe_finsetSum]
    rfl
  rw [hx_eq]
  refine Submodule.sum_mem _ fun y _ => ?_
  rcases y.2 with ⟨l, hlZ, hlen_l, hyl⟩
  have hlA : (l.map Prod.snd).prod ∈ A (l.map Prod.fst).sum :=
    listProd_mem_grade A l fun p hp => (hZ_prop p (hlZ p hp)).1
  have hsmul : (c y) • (y : R) ∈ A (l.map Prod.fst).sum := by
    change ((c y : A 0) : R) * (y : R) ∈ A (l.map Prod.fst).sum
    rw [hyl]
    simpa [zero_add] using SetLike.GradedMul.mul_mem (c y).2 hlA
  by_cases hsum : (l.map Prod.fst).sum = n
  · have hsmul' : (c y) • (y : R) ∈ A n := hsum ▸ hsmul
    have hterm_eq :
        (⟨(DirectSum.decompose A ((c y) • (y : R)) n : R),
          (DirectSum.decompose A ((c y) • (y : R)) n).2⟩ : gradeSubmodule A n) =
        (c y) • (⟨(l.map Prod.snd).prod, hsum ▸ hlA⟩ : gradeSubmodule A n) := by
      apply Subtype.ext
      rw [DirectSum.decompose_of_mem_same A hsmul', hyl]
      rfl
    rw [hterm_eq]
    exact Submodule.smul_mem _ (c y) (hpeel k l hlZ hsum hlen_l ⟨(l.map Prod.snd).prod, hsum ▸ hlA⟩ rfl)
  · have hzero :
        (⟨(DirectSum.decompose A ((c y) • (y : R)) n : R),
          (DirectSum.decompose A ((c y) • (y : R)) n).2⟩ : gradeSubmodule A n) = 0 := by
      apply Subtype.ext
      exact DirectSum.decompose_of_mem_ne A hsmul hsum
    rw [hzero]
    exact Submodule.zero_mem _

end CaseWithoutUnit

section MainProof

variable {R : Type*} [CommRing R] [IsNoetherianRing R] (A : ℤ → AddSubgroup R) [GradedRing A]

/-- Combining both cases (with or without a homogeneous unit of nonzero degree). -/
lemma exists_mul_pow_inter_le {m : Ideal R} (hloc : IsStarLocal A m) (n : ℤ) :
    ∃ M : ℕ, 0 < M ∧ ∀ k : ℕ, ∀ x : gradeSubmodule A n,
      (x : R) ∈ m ^ (k * M) →
      x ∈ ((m.comap (algebraMap (A 0) R)) ^ k • ⊤ : Submodule (A 0) (gradeSubmodule A n)) := by
  by_cases hunit : ∃ (d : ℤ) (u : Rˣ), d ≠ 0 ∧ (u : R) ∈ A d
  · obtain ⟨d₀, u₀, hd₀, hu₀⟩ := hunit
    have hex_pos : ∃ d : ℕ, 0 < d ∧ ∃ u : Rˣ, (u : R) ∈ A (d : ℤ) := by
      rcases lt_or_gt_of_ne hd₀ with hlt | hgt
      · refine ⟨(-d₀).toNat, by omega, u₀⁻¹, ?_⟩
        have h : ((-d₀).toNat : ℤ) = -d₀ := by omega
        rw [h]
        exact inv_mem_neg_grade A u₀ hu₀
      · refine ⟨d₀.toNat, by omega, u₀, ?_⟩
        have h : (d₀.toNat : ℤ) = d₀ := by omega
        rw [h]
        exact hu₀
    obtain ⟨d, hd, u, hu⟩ := hex_pos
    refine ⟨d, hd, fun k x hx => ?_⟩
    have hpow : m ^ (k * d) ≤ ((m.comap (algebraMap (A 0) R)) ^ k).map (algebraMap (A 0) R) := by
      calc m ^ (k * d) = (m ^ d) ^ k := by rw [mul_comm, pow_mul]
        _ ≤ ((m.comap (algebraMap (A 0) R)).map (algebraMap (A 0) R)) ^ k :=
            Ideal.pow_right_mono (pow_le_map_of_unit A hloc.1 hd u hu) k
        _ = ((m.comap (algebraMap (A 0) R)) ^ k).map (algebraMap (A 0) R) :=
            (Ideal.map_pow _ _ _).symm
    exact mem_pow_smul_of_mem_map_pow A (m.comap (algebraMap (A 0) R)) k n x (hpow hx)
  · exact exists_mul_pow_inter_le_of_no_unit A hloc hunit n

/-- Bijectivity of `toGradedCompletionComponent A m n` for each `n : ℤ`. -/
lemma bijective_toGradedCompletionComponent {m : Ideal R} (hloc : IsStarLocal A m)
    (hcomp : IsAdicComplete (m.comap (algebraMap (A 0) R)) (A 0)) (n : ℤ) :
    Function.Bijective (toGradedCompletionComponent A m n) := by
  classical
  have : IsNoetherianRing (A 0) := isNoetherianRing_gradeZero A
  have : IsNoetherian (A 0) (gradeSubmodule A n) := isNoetherian_gradeSubmodule A n
  let m₀ : Ideal (A 0) := m.comap (algebraMap (A 0) R)
  have : IsAdicComplete m₀ (A 0) := hcomp
  have : IsAdicComplete m₀ (gradeSubmodule A n) :=
    isAdicComplete_of_finite m₀ (gradeSubmodule A n)
  obtain ⟨M, hMpos, hM⟩ := exists_mul_pow_inter_le A hloc n
  constructor
  · intro x y hxy
    have hdiff : ∀ k : ℕ, ((x - y : A n) : R) ∈ m ^ k := by
      intro k
      have hk := congrArg (fun f : GradedCompletionComponent A m n => f.val k) hxy
      change QuotientAddGroup.mk x = QuotientAddGroup.mk y at hk
      rw [QuotientAddGroup.eq] at hk
      have hmem : -x + y ∈ gradePowSubgroup A m n k := hk
      have hneg : -(-x + y) ∈ gradePowSubgroup A m n k := (gradePowSubgroup A m n k).neg_mem hmem
      have hsub : x - y = -(-x + y) := by abel
      rw [hsub]
      exact hneg
    have hzero : (⟨((x - y : A n) : R), (x - y).2⟩ : gradeSubmodule A n) = 0 :=
      IsHausdorff.haus (I := m₀) (M := gradeSubmodule A n) inferInstance
        ⟨((x - y : A n) : R), (x - y).2⟩ fun k => by
          rw [SModEq.zero]
          exact hM k ⟨((x - y : A n) : R), (x - y).2⟩ (hdiff (k * M))
    have hsub0 : x - y = 0 := by
      apply Subtype.ext
      exact congrArg Subtype.val hzero
    exact sub_eq_zero.mp hsub0
  · intro f
    have hlift : ∀ k : ℕ, ∃ y : A n, QuotientAddGroup.mk y = f.val k := fun k =>
      QuotientAddGroup.mk_surjective (f.val k)
    choose y hy using hlift
    let g : ℕ → gradeSubmodule A n := fun k => ⟨(y (k * M) : R), (y (k * M)).2⟩
    have hcauchy : ∀ {i j : ℕ}, i ≤ j →
        g i ≡ g j [SMOD (m₀ ^ i • ⊤ : Submodule (A 0) (gradeSubmodule A n))] := by
      intro i j hij
      have hle : i * M ≤ j * M := Nat.mul_le_mul_right M hij
      have hcompat := f.property hle
      rw [← hy (j * M), ← hy (i * M)] at hcompat
      change (QuotientAddGroup.mk (y (j * M)) : A n ⧸ gradePowSubgroup A m n (i * M)) =
        QuotientAddGroup.mk (y (i * M)) at hcompat
      rw [QuotientAddGroup.eq] at hcompat
      have hmem : (-(y (j * M)) + y (i * M)) ∈ gradePowSubgroup A m n (i * M) := hcompat
      have hmem' : ((y (i * M) - y (j * M) : A n) : R) ∈ m ^ (i * M) := by
        have : y (i * M) - y (j * M) = -(y (j * M)) + y (i * M) := by abel
        rw [this]
        exact hmem
      rw [SModEq.sub_mem]
      exact hM i (g i - g j) hmem'
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := m₀) (M := gradeSubmodule A n) inferInstance hcauchy
    refine ⟨⟨L.1, L.2⟩, ?_⟩
    apply Subtype.ext
    funext k
    have hle : k ≤ k * M := Nat.le_mul_of_pos_right k hMpos
    have hcompat := f.property hle
    rw [← hy (k * M)] at hcompat
    rw [← hcompat]
    change (QuotientAddGroup.mk (⟨L.1, L.2⟩ : A n) : A n ⧸ gradePowSubgroup A m n k) =
      QuotientAddGroup.mk (y (k * M))
    rw [QuotientAddGroup.eq]
    have hLk : g k - L ∈ (m₀ ^ k • ⊤ : Submodule (A 0) (gradeSubmodule A n)) :=
      SModEq.sub_mem.mp (hL k)
    have hpow : ((g k - L : gradeSubmodule A n) : R) ∈ m ^ k :=
      mem_pow_of_mem_pow_smul A k n (g k - L) hLk
    change ((-(⟨L.1, L.2⟩ : A n) + y (k * M) : A n) : R) ∈ m ^ k
    have heq : ((-(⟨L.1, L.2⟩ : A n) + y (k * M) : A n) : R) = ((g k - L : gradeSubmodule A n) : R) := by
      change -(L.1) + (y (k * M) : R) = (y (k * M) : R) - L.1
      ring
    rw [heq]
    exact hpow

end MainProof

end OMA.S_mo_111585.Proof

theorem OMA.solution : type_of% @OMA.S_mo_111585.main := by
  intro R _ _ A _ m hloc hcomp n
  exact OMA.S_mo_111585.Proof.bijective_toGradedCompletionComponent A hloc hcomp n
