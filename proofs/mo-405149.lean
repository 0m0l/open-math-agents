import OMAStatements.S_mo_405149
import Mathlib
-- Credit: @pankajarm
open scoped TensorProduct DirectSum

namespace X150W2e
open OMA.S_mo_405149 (cycles boundaries Cohomology cohomClass signMap tensorDeg tensorDiff
  tensorCycles tensorBoundaries TensorCohomology tensorCohomClass IsKunnethMap IsTensorQuasiIso)

universe u v

section gen
variable {R : Type u} [CommRing R] (A B : OMA.S_mo_405149.CochainComplex.{u, v} R)

instance instKunACG (n : ℤ) :
    AddCommGroup (⨁ j : ℤ, Cohomology A j ⊗[R] Cohomology B (n - j)) :=
  letI : ∀ j, AddCommGroup (Cohomology A j ⊗[R] Cohomology B (n - j)) := fun _ => inferInstance
  inferInstance

theorem lin_ext_hom {f g : A.carrier →ₗ[R] A.carrier}
    (h : ∀ i, ∀ x ∈ A.deg i, f x = g x) : f = g := by
  ext x
  induction x using DirectSum.Decomposition.inductionOn A.deg with
  | zero => simp
  | homogeneous m => exact h _ _ m.2
  | add x y hx hy => rw [map_add, map_add, hx, hy]

def sg (i : ℤ) : R := (-1 : R) ^ i.natAbs

theorem sg_succ (i : ℤ) : sg (R := R) (i + 1) = - sg i := by
  unfold sg
  rcases Int.even_or_odd i with h | h
  · have h1 : Even i.natAbs := Int.natAbs_even.2 h
    have h2 : ¬ Even (i + 1).natAbs := by
      rw [Int.natAbs_even]; intro h3; exact (Int.not_even_iff_odd.2 h.add_one) h3
    rw [h1.neg_one_pow, (Nat.not_even_iff_odd.1 h2).neg_one_pow]
  · have h1 : ¬ Even i.natAbs := by
      rw [Int.natAbs_even]; exact Int.not_even_iff_odd.2 h
    have h2 : Even (i + 1).natAbs := Int.natAbs_even.2 h.add_one
    rw [h2.neg_one_pow, (Nat.not_even_iff_odd.1 h1).neg_one_pow, neg_neg]

theorem sg_mul_self (i : ℤ) : sg (R := R) i * sg i = 1 := by
  unfold sg; rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]

theorem sign_hom (i : ℤ) (x : A.carrier) (hx : x ∈ A.deg i) : signMap A x = sg (R := R) i • x := by
  unfold signMap
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    DirectSum.decomposeLinearEquiv_apply]
  rw [DirectSum.decompose_of_mem A.deg hx, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
  rfl

theorem sign_mem (i : ℤ) (x : A.carrier) (hx : x ∈ A.deg i) : signMap A x ∈ A.deg i := by
  rw [sign_hom A i x hx]; exact Submodule.smul_mem _ _ hx

theorem sign_sign (x : A.carrier) : signMap A (signMap A x) = x := by
  have : signMap A ∘ₗ signMap A = LinearMap.id := by
    refine lin_ext_hom A fun i x hx => ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [sign_hom A i x hx, map_smul, sign_hom A i x hx, smul_smul, sg_mul_self, one_smul]
  exact LinearMap.congr_fun this x

theorem d_sign (x : A.carrier) : A.d (signMap A x) = - signMap A (A.d x) := by
  have : A.d ∘ₗ signMap A = - (signMap A ∘ₗ A.d) := by
    refine lin_ext_hom A fun i x hx => ?_
    simp only [LinearMap.comp_apply, LinearMap.neg_apply]
    rw [sign_hom A i x hx, sign_hom A (i + 1) _ (A.d_deg i x hx), map_smul, sg_succ, neg_smul,
      neg_neg]
  exact LinearMap.congr_fun this x

theorem mem_tensorDeg {i l n : ℤ} {a : A.carrier} {b : B.carrier} (ha : a ∈ A.deg i)
    (hb : b ∈ B.deg l) (h : i + l = n) : a ⊗ₜ[R] b ∈ tensorDeg A B n := by
  obtain rfl : l = n - i := by omega
  exact Submodule.mem_iSup_of_mem i ⟨⟨a, ha⟩ ⊗ₜ ⟨b, hb⟩, rfl⟩

theorem tensorDeg_le (n : ℤ) (S : Submodule R (A.carrier ⊗[R] B.carrier))
    (h : ∀ (i l : ℤ) (a : A.carrier) (b : B.carrier), a ∈ A.deg i → b ∈ B.deg l → i + l = n →
      a ⊗ₜ[R] b ∈ S) : tensorDeg A B n ≤ S := by
  refine iSup_le fun j => ?_
  rintro _ ⟨t, rfl⟩
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => exact h j (n - j) a b a.2 b.2 (by ring)
  | add x y hx hy => rw [map_add]; exact S.add_mem hx hy

theorem D_tmul (a : A.carrier) (b : B.carrier) :
    tensorDiff A B (a ⊗ₜ b) = A.d a ⊗ₜ b + signMap A a ⊗ₜ B.d b := rfl

theorem part1a (n : ℤ) (x : A.carrier ⊗[R] B.carrier) (hx : x ∈ tensorDeg A B n) :
    tensorDiff A B x ∈ tensorDeg A B (n + 1) := by
  have : tensorDeg A B n ≤ (tensorDeg A B (n + 1)).comap (tensorDiff A B) := by
    apply tensorDeg_le
    intro i l a b ha hb h
    simp only [Submodule.mem_comap, D_tmul]
    exact Submodule.add_mem _ (mem_tensorDeg A B (A.d_deg i a ha) hb (by omega))
      (mem_tensorDeg A B (sign_mem A i a ha) (B.d_deg l b hb) (by omega))
  exact this hx

theorem part1b (x : A.carrier ⊗[R] B.carrier) : tensorDiff A B (tensorDiff A B x) = 0 := by
  have : tensorDiff A B ∘ₗ tensorDiff A B = 0 := by
    apply TensorProduct.ext'
    intro a b
    simp only [LinearMap.comp_apply, D_tmul, map_add, A.d_comp_d, B.d_comp_d, d_sign,
      sign_sign, TensorProduct.zero_tmul, TensorProduct.tmul_zero, TensorProduct.neg_tmul,
      LinearMap.zero_apply]
    abel
  exact LinearMap.congr_fun this x

theorem pure_mem (n j : ℤ) (a : cycles A j) (b : cycles B (n - j)) :
    a.1 ⊗ₜ[R] b.1 ∈ tensorCycles A B n := by
  refine ⟨mem_tensorDeg A B a.2.1 b.2.1 (by ring), ?_⟩
  show _ ∈ LinearMap.ker (tensorDiff A B)
  rw [LinearMap.mem_ker, D_tmul, LinearMap.mem_ker.1 a.2.2, LinearMap.mem_ker.1 b.2.2]
  simp


theorem tc_eq_of_sub (n : ℤ) (z w : tensorCycles A B n)
    (h : z.1 - w.1 ∈ LinearMap.range (tensorDiff A B)) :
    tensorCohomClass A B n z = tensorCohomClass A B n w := by
  unfold tensorCohomClass
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  refine ⟨?_, h⟩
  exact Submodule.sub_mem _ z.2.1 w.2.1

theorem tc_zero_of (n : ℤ) (z : tensorCycles A B n)
    (h : z.1 ∈ LinearMap.range (tensorDiff A B)) : tensorCohomClass A B n z = 0 := by
  have := tc_eq_of_sub A B n z 0 (by simpa using h)
  rw [this, map_zero]

/-- the bilinear map on cycles -/
noncomputable def mu (n j : ℤ) : cycles A j →ₗ[R] cycles B (n - j) →ₗ[R] TensorCohomology A B n :=
  LinearMap.mk₂ R (fun a b => tensorCohomClass A B n ⟨a.1 ⊗ₜ b.1, pure_mem A B n j a b⟩)
    (fun a a' b => by
      rw [← map_add]; congr 1; ext; simp [TensorProduct.add_tmul])
    (fun r a b => by
      rw [← map_smul]; congr 1)
    (fun a b b' => by
      rw [← map_add]; congr 1; ext; simp [TensorProduct.tmul_add])
    (fun r a b => by
      rw [← map_smul]; congr 1; ext; simp [TensorProduct.tmul_smul])

theorem mu_apply (n j : ℤ) (a : cycles A j) (b : cycles B (n - j)) :
    mu A B n j a b = tensorCohomClass A B n ⟨a.1 ⊗ₜ b.1, pure_mem A B n j a b⟩ := rfl

theorem mu_bdryB (n j : ℤ) (a : cycles A j) (b : cycles B (n - j))
    (hb : b ∈ boundaries B (n - j)) : mu A B n j a b = 0 := by
  rw [mu_apply]
  apply tc_zero_of
  obtain ⟨y, hy⟩ := hb.2
  refine ⟨sg (R := R) j • (a.1 ⊗ₜ y), ?_⟩
  rw [map_smul, D_tmul, LinearMap.mem_ker.1 a.2.2, hy, sign_hom A j a.1 a.2.1]
  simp only [TensorProduct.zero_tmul, zero_add, TensorProduct.smul_tmul', smul_smul,
    sg_mul_self, one_smul]
  rfl

theorem mu_bdryA (n j : ℤ) (a : cycles A j) (b : cycles B (n - j))
    (ha : a ∈ boundaries A j) : mu A B n j a b = 0 := by
  rw [mu_apply]
  apply tc_zero_of
  obtain ⟨x, hx⟩ := ha.2
  refine ⟨x ⊗ₜ b.1, ?_⟩
  rw [D_tmul, LinearMap.mem_ker.1 b.2.2, hx]
  simp

noncomputable def nu1 (n j : ℤ) : cycles A j →ₗ[R] Cohomology B (n - j) →ₗ[R] TensorCohomology A B n where
  toFun a := (boundaries B (n - j)).liftQ (mu A B n j a) (fun b hb => mu_bdryB A B n j a b hb)
  map_add' a a' := by
    apply Submodule.linearMap_qext; ext b; simp <;> rfl
  map_smul' r a := by
    apply Submodule.linearMap_qext; ext b; simp <;> rfl

noncomputable def nu2 (n j : ℤ) : Cohomology A j →ₗ[R] Cohomology B (n - j) →ₗ[R] TensorCohomology A B n :=
  (boundaries A j).liftQ (nu1 A B n j) (fun a ha => by
    apply Submodule.linearMap_qext; ext b
    simp only [nu1, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      LinearMap.coe_mk, AddHom.coe_mk, Submodule.liftQ_apply, LinearMap.zero_apply]
    exact mu_bdryA A B n j a b ha)

noncomputable def Phi0 (n : ℤ) :
    (⨁ j : ℤ, Cohomology A j ⊗[R] Cohomology B (n - j)) →ₗ[R] TensorCohomology A B n :=
  DirectSum.toModule R ℤ _ fun j => TensorProduct.lift (nu2 A B n j)

theorem Phi0_spec (n : ℤ) : IsKunnethMap A B n (Phi0 A B n) := by
  intro j a b hab
  rw [← DirectSum.lof_eq_of R, Phi0, DirectSum.toModule_lof, TensorProduct.lift.tmul]
  unfold cohomClass
  simp only [nu2, nu1, Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.coe_mk,
    AddHom.coe_mk]
  rfl

theorem kun_unique (n : ℤ) (Φ Ψ : (⨁ j : ℤ, Cohomology A j ⊗[R] Cohomology B (n - j)) →ₗ[R]
    TensorCohomology A B n) (hΦ : IsKunnethMap A B n Φ) (hΨ : IsKunnethMap A B n Ψ) : Φ = Ψ := by
  apply DirectSum.linearMap_ext
  intro j
  apply TensorProduct.ext'
  intro x y
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have h1 := hΦ j a b (pure_mem A B n j a b)
  have h2 := hΨ j a b (pure_mem A B n j a b)
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of]
  unfold cohomClass at h1 h2
  simp only [Submodule.mkQ_apply] at h1 h2
  rw [h1, h2]

theorem tb_le_ker (n : ℤ) {X : Type*} [AddCommGroup X] [Module R X]
    (f : A.carrier ⊗[R] B.carrier →ₗ[R] X) (hf : ∀ w, f (tensorDiff A B w) = 0) :
    tensorBoundaries A B n ≤ LinearMap.ker (f.comp (tensorCycles A B n).subtype) := by
  intro z hz
  obtain ⟨w, hw⟩ := hz.2
  have hz' : (z : A.carrier ⊗[R] B.carrier) = tensorDiff A B w := hw.symm
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, hz']
  exact hf w

noncomputable def liftTC (n : ℤ) {X : Type*} [AddCommGroup X] [Module R X]
    (f : A.carrier ⊗[R] B.carrier →ₗ[R] X) (hf : ∀ w, f (tensorDiff A B w) = 0) :
    TensorCohomology A B n →ₗ[R] X :=
  (tensorBoundaries A B n).liftQ (f.comp (tensorCycles A B n).subtype) (tb_le_ker A B n f hf)

theorem liftTC_apply (n : ℤ) {X : Type*} [AddCommGroup X] [Module R X]
    (f : A.carrier ⊗[R] B.carrier →ₗ[R] X) (hf : ∀ w, f (tensorDiff A B w) = 0)
    (z : tensorCycles A B n) : liftTC A B n f hf (tensorCohomClass A B n z) = f z.1 := rfl

theorem part1 :
    (∀ (R : Type u) [CommRing R] (A B : OMA.S_mo_405149.CochainComplex.{u, v} R),
      (∀ n x, x ∈ tensorDeg A B n → tensorDiff A B x ∈ tensorDeg A B (n + 1)) ∧
      (∀ x, tensorDiff A B (tensorDiff A B x) = 0) ∧
      (∀ (n j : ℤ) (a : cycles A j) (b : cycles B (n - j)),
        a.1 ⊗ₜ[R] b.1 ∈ tensorCycles A B n) ∧
      (∀ n : ℤ, ∃! Φ, IsKunnethMap A B n Φ)) := by
  intro R _ A B
  exact ⟨part1a A B, part1b A B, pure_mem A B, fun n =>
    ⟨Phi0 A B n, Phi0_spec A B n, fun Ψ hΨ => kun_unique A B n Ψ _ hΨ (Phi0_spec A B n)⟩⟩

end gen


section field
variable {k : Type u} [Field k] (A B : OMA.S_mo_405149.CochainComplex.{u, v} k)

theorem gen_inv {V W : Type v} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (d : V →ₗ[k] W) : ∃ g : W →ₗ[k] V, ∀ x, d (g (d x)) = d x := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective d.rangeRestrict
    (LinearMap.range_rangeRestrict d)
  obtain ⟨t, ht⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.range d).subtype
    (Submodule.ker_subtype _)
  refine ⟨s ∘ₗ t, fun x => ?_⟩
  have h1 : t (d x) = d.rangeRestrict x := LinearMap.congr_fun ht (d.rangeRestrict x)
  have h2 := congrArg Subtype.val (LinearMap.congr_fun hs (d.rangeRestrict x))
  simp only [LinearMap.comp_apply, h1]
  exact h2

theorem deg_cast {i j : ℤ} (h : i = j) {x : A.carrier} (hx : x ∈ A.deg i) : x ∈ A.deg j :=
  h ▸ hx

noncomputable def delta (j : ℤ) : A.deg (j - 1) →ₗ[k] A.deg j :=
  (A.d ∘ₗ (A.deg (j - 1)).subtype).codRestrict (A.deg j)
    (fun x => deg_cast A (sub_add_cancel j 1) (A.d_deg (j - 1) x x.2))

noncomputable def gam (j : ℤ) : A.deg j →ₗ[k] A.deg (j - 1) :=
  Classical.choose (gen_inv (delta A j))

theorem gam_spec (j : ℤ) (x : A.deg (j - 1)) : delta A j (gam A j (delta A j x)) = delta A j x :=
  Classical.choose_spec (gen_inv (delta A j)) x

noncomputable def gmap : A.carrier →ₗ[k] A.carrier :=
  (DirectSum.toModule k ℤ A.carrier fun j => (A.deg (j - 1)).subtype ∘ₗ gam A j) ∘ₗ
    (DirectSum.decomposeLinearEquiv A.deg).toLinearMap

theorem g_hom (j : ℤ) (x : A.carrier) (hx : x ∈ A.deg j) :
    gmap A x = (gam A j ⟨x, hx⟩ : A.carrier) := by
  unfold gmap
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    DirectSum.decomposeLinearEquiv_apply]
  rw [DirectSum.decompose_of_mem A.deg hx, ← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
  rfl

theorem g_mem (j : ℤ) (x : A.carrier) (hx : x ∈ A.deg j) : gmap A x ∈ A.deg (j - 1) := by
  rw [g_hom A j x hx]; exact (gam A j ⟨x, hx⟩).2

theorem dgd (x : A.carrier) : A.d (gmap A (A.d x)) = A.d x := by
  have : A.d ∘ₗ gmap A ∘ₗ A.d = A.d := by
    refine lin_ext_hom A fun i x hx => ?_
    simp only [LinearMap.comp_apply]
    have hx' : x ∈ A.deg (i + 1 - 1) := deg_cast A (by ring) hx
    rw [g_hom A (i + 1) _ (A.d_deg i x hx)]
    have e : (⟨A.d x, A.d_deg i x hx⟩ : A.deg (i + 1)) = delta A (i + 1) ⟨x, hx'⟩ := rfl
    rw [e]
    have := congrArg Subtype.val (gam_spec A (i + 1) ⟨x, hx'⟩)
    exact this
  exact LinearMap.congr_fun this x

noncomputable def Pm : A.carrier →ₗ[k] A.carrier :=
  LinearMap.id - A.d ∘ₗ gmap A - gmap A ∘ₗ A.d

theorem P_apply (x : A.carrier) : Pm A x = x - A.d (gmap A x) - gmap A (A.d x) := rfl

theorem dP (x : A.carrier) : A.d (Pm A x) = 0 := by
  rw [P_apply, map_sub, map_sub, A.d_comp_d, dgd]; abel

theorem Pd (x : A.carrier) : Pm A (A.d x) = 0 := by
  rw [P_apply, dgd, A.d_comp_d, map_zero]; abel

theorem P_mem (i : ℤ) (x : A.carrier) (hx : x ∈ A.deg i) : Pm A x ∈ A.deg i := by
  rw [P_apply]
  refine Submodule.sub_mem _ (Submodule.sub_mem _ hx ?_) ?_
  · exact deg_cast A (by ring) (A.d_deg _ _ (g_mem A i x hx))
  · exact deg_cast A (by ring) (g_mem A _ _ (A.d_deg i x hx))

theorem g_sign (x : A.carrier) : gmap A (signMap A x) = - signMap A (gmap A x) := by
  have : gmap A ∘ₗ signMap A = - (signMap A ∘ₗ gmap A) := by
    refine lin_ext_hom A fun i x hx => ?_
    simp only [LinearMap.comp_apply, LinearMap.neg_apply]
    rw [sign_hom A i x hx, map_smul, sign_hom A (i - 1) _ (g_mem A i x hx)]
    have := sg_succ (R := k) (i - 1)
    rw [sub_add_cancel] at this
    rw [this, neg_smul]
  exact LinearMap.congr_fun this x

theorem P_sign (x : A.carrier) : Pm A (signMap A x) = signMap A (Pm A x) := by
  have : Pm A ∘ₗ signMap A = signMap A ∘ₗ Pm A := by
    refine lin_ext_hom A fun i x hx => ?_
    simp only [LinearMap.comp_apply]
    rw [sign_hom A i x hx, map_smul, sign_hom A i _ (P_mem A i x hx)]
  exact LinearMap.congr_fun this x

theorem P_class (j : ℤ) (a : cycles A j) : a.1 - Pm A a.1 ∈ LinearMap.range A.d := by
  rw [P_apply, LinearMap.mem_ker.1 a.2.2, map_zero, sub_zero, sub_sub_cancel]
  exact ⟨_, rfl⟩

theorem P_cyc (j : ℤ) (x : A.carrier) (hx : x ∈ A.deg j) : Pm A x ∈ cycles A j :=
  ⟨P_mem A j x hx, LinearMap.mem_ker.2 (dP A x)⟩

theorem class_P (j : ℤ) (a : cycles A j) :
    cohomClass A j ⟨Pm A a.1, P_cyc A j a.1 a.2.1⟩ = cohomClass A j a := by
  unfold cohomClass
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  refine ⟨Submodule.sub_mem _ (P_mem A j _ a.2.1) a.2.1, ?_⟩
  have := P_class A j a
  rw [← neg_sub]
  exact Submodule.neg_mem _ this


noncomputable def PP : A.carrier ⊗[k] B.carrier →ₗ[k] A.carrier ⊗[k] B.carrier :=
  TensorProduct.map (Pm A) (Pm B)

noncomputable def Kh : A.carrier ⊗[k] B.carrier →ₗ[k] A.carrier ⊗[k] B.carrier :=
  TensorProduct.map (gmap A) LinearMap.id + TensorProduct.map (signMap A ∘ₗ Pm A) (gmap B)

theorem homotopy (w : A.carrier ⊗[k] B.carrier) :
    tensorDiff A B (Kh A B w) + Kh A B (tensorDiff A B w) = w - PP A B w := by
  have : tensorDiff A B ∘ₗ Kh A B + Kh A B ∘ₗ tensorDiff A B = LinearMap.id - PP A B := by
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, Kh, PP, TensorProduct.map_tmul, D_tmul, map_add]
    simp only [LinearMap.comp_apply, LinearMap.id_apply, TensorProduct.map_tmul, d_sign, dP,
      Pd, sign_sign, g_sign, P_sign, map_zero, neg_zero, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, add_zero, zero_add, TensorProduct.neg_tmul]
    have hx : A.d (gmap A x) + gmap A (A.d x) = x - Pm A x := by rw [P_apply]; abel
    have hy : B.d (gmap B y) + gmap B (B.d y) = y - Pm B y := by rw [P_apply]; abel
    have e1 : A.d (gmap A x) ⊗ₜ[k] y + gmap A (A.d x) ⊗ₜ[k] y = (x - Pm A x) ⊗ₜ[k] y := by
      rw [← hx, TensorProduct.add_tmul]
    have e2 : Pm A x ⊗ₜ[k] B.d (gmap B y) + Pm A x ⊗ₜ[k] gmap B (B.d y) =
        Pm A x ⊗ₜ[k] (y - Pm B y) := by
      rw [← hy, TensorProduct.tmul_add]
    rw [TensorProduct.sub_tmul] at e1
    rw [TensorProduct.tmul_sub] at e2
    linear_combination (norm := abel) e1 + e2
  exact LinearMap.congr_fun this w

theorem PP_cyc (n : ℤ) (w : A.carrier ⊗[k] B.carrier) (hw : w ∈ tensorDeg A B n) :
    PP A B w ∈ tensorCycles A B n := by
  refine ⟨?_, ?_⟩
  · have : tensorDeg A B n ≤ (tensorDeg A B n).comap (PP A B) := by
      apply tensorDeg_le
      intro i l a b ha hb h
      simp only [Submodule.mem_comap, PP, TensorProduct.map_tmul]
      exact mem_tensorDeg A B (P_mem A i a ha) (P_mem B l b hb) h
    exact this hw
  · show _ ∈ LinearMap.ker (tensorDiff A B)
    rw [LinearMap.mem_ker]
    have : tensorDiff A B ∘ₗ PP A B = 0 := by
      apply TensorProduct.ext'
      intro x y
      simp [PP, D_tmul, dP]
    exact LinearMap.congr_fun this w


noncomputable def proj (i : ℤ) : A.carrier →ₗ[k] A.carrier :=
  (A.deg i).subtype ∘ₗ (DirectSum.component k ℤ (fun i => A.deg i) i) ∘ₗ
    (DirectSum.decomposeLinearEquiv A.deg).toLinearMap

theorem proj_apply (i : ℤ) (x : A.carrier) :
    proj A i x = ((DirectSum.decompose A.deg x) i : A.carrier) := rfl

theorem proj_mem (i : ℤ) (x : A.carrier) : proj A i x ∈ A.deg i := by
  rw [proj_apply]; exact (DirectSum.decompose A.deg x i).2

noncomputable def piH (i : ℤ) : A.carrier →ₗ[k] Cohomology A i :=
  (boundaries A i).mkQ ∘ₗ (Pm A ∘ₗ proj A i).codRestrict (cycles A i)
    (fun x => P_cyc A i _ (proj_mem A i x))

theorem piH_d (i : ℤ) (x : A.carrier) : piH A i (A.d x) = 0 := by
  induction x using DirectSum.Decomposition.inductionOn A.deg with
  | zero => simp
  | @homogeneous l m =>
    obtain ⟨m, hm⟩ := m
    simp only [piH, LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [Submodule.Quotient.mk_eq_zero]
    have hdm := A.d_deg l m hm
    have : (Pm A ∘ₗ proj A i) (A.d m) = 0 := by
      simp only [LinearMap.comp_apply, proj_apply]
      by_cases h : l + 1 = i
      · subst h; rw [DirectSum.decompose_of_mem_same A.deg hdm, Pd]
      · rw [DirectSum.decompose_of_mem_ne A.deg hdm h, map_zero]
    have h0 : (LinearMap.codRestrict (cycles A i) (Pm A ∘ₗ proj A i)
        (fun x => P_cyc A i _ (proj_mem A i x))) (A.d m) = 0 := Subtype.ext this
    rw [h0]; exact Submodule.zero_mem _
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

theorem piH_cyc (j : ℤ) (a : cycles A j) : piH A j a.1 = cohomClass A j a := by
  rw [← class_P A j a]
  simp only [piH, LinearMap.comp_apply]
  unfold cohomClass
  congr 1
  apply Subtype.ext
  simp only [LinearMap.codRestrict_apply, LinearMap.comp_apply, proj_apply]
  rw [DirectSum.decompose_of_mem_same A.deg a.2.1]

noncomputable def betaI (n i : ℤ) :
    A.deg i →ₗ[k] B.carrier →ₗ[k] (⨁ j : ℤ, Cohomology A j ⊗[k] Cohomology B (n - j)) :=
  LinearMap.mk₂ k (fun v y => DirectSum.lof k ℤ (fun j => Cohomology A j ⊗[k] Cohomology B (n - j)) i
      (piH A i v ⊗ₜ piH B (n - i) y))
    (fun a a' b => by simp [TensorProduct.add_tmul])
    (fun r a b => by simp; rw [← TensorProduct.smul_tmul', map_smul])
    (fun a b b' => by simp [TensorProduct.tmul_add])
    (fun r a b => by simp [TensorProduct.tmul_smul])

noncomputable def rho' (n : ℤ) :
    A.carrier ⊗[k] B.carrier →ₗ[k] (⨁ j : ℤ, Cohomology A j ⊗[k] Cohomology B (n - j)) :=
  TensorProduct.lift ((DirectSum.toModule k ℤ _ fun i => betaI A B n i) ∘ₗ
    (DirectSum.decomposeLinearEquiv A.deg).toLinearMap)

theorem rho'_hom (n j : ℤ) (a : A.carrier) (ha : a ∈ A.deg j) (b : B.carrier) :
    rho' A B n (a ⊗ₜ b) = DirectSum.lof k ℤ (fun j => Cohomology A j ⊗[k] Cohomology B (n - j)) j
      (piH A j a ⊗ₜ piH B (n - j) b) := by
  simp only [rho', TensorProduct.lift.tmul, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, DirectSum.decomposeLinearEquiv_apply]
  rw [DirectSum.decompose_of_mem A.deg ha, ← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
  rfl

theorem rho'_D (n : ℤ) (w : A.carrier ⊗[k] B.carrier) : rho' A B n (tensorDiff A B w) = 0 := by
  have h1 : ∀ (x : A.carrier) (y : B.carrier), rho' A B n (A.d x ⊗ₜ y) = 0 := by
    intro x y
    induction x using DirectSum.Decomposition.inductionOn A.deg with
    | zero => simp
    | homogeneous m =>
      rw [rho'_hom A B n _ _ (A.d_deg _ m.1 m.2), piH_d]
      simp
    | add x x' hx hx' => rw [map_add, TensorProduct.add_tmul, map_add, hx, hx', add_zero]
  have h2 : ∀ (u : A.carrier) (y : B.carrier), rho' A B n (u ⊗ₜ B.d y) = 0 := by
    intro u y
    induction u using DirectSum.Decomposition.inductionOn A.deg with
    | zero => simp
    | homogeneous m =>
      rw [rho'_hom A B n _ _ m.2, piH_d]
      simp
    | add x x' hx hx' => rw [TensorProduct.add_tmul, map_add, hx, hx', add_zero]
  have : rho' A B n ∘ₗ tensorDiff A B = 0 := by
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.comp_apply, D_tmul, map_add, h1, h2, add_zero, LinearMap.zero_apply]
  exact LinearMap.congr_fun this w

noncomputable def rho (n : ℤ) :
    TensorCohomology A B n →ₗ[k] (⨁ j : ℤ, Cohomology A j ⊗[k] Cohomology B (n - j)) :=
  liftTC (R := k) (X := ⨁ j : ℤ, Cohomology A j ⊗[k] Cohomology B (n - j)) A B n
    (rho' A B n) (rho'_D A B n)

theorem rho_Phi (n : ℤ) (c : ⨁ j : ℤ, Cohomology A j ⊗[k] Cohomology B (n - j)) :
    rho A B n (Phi0 A B n c) = c := by
  have : rho A B n ∘ₗ Phi0 A B n = LinearMap.id := by
    apply DirectSum.linearMap_ext
    intro j
    apply TensorProduct.ext'
    intro x y
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have h1 := Phi0_spec A B n j a b (pure_mem A B n j a b)
    unfold cohomClass at h1
    simp only [Submodule.mkQ_apply] at h1
    simp only [LinearMap.comp_apply, LinearMap.id_comp, DirectSum.lof_eq_of]
    rw [h1, rho, liftTC_apply]
    rw [rho'_hom A B n j a.1 a.2.1, piH_cyc A j a, piH_cyc B (n - j) b, DirectSum.lof_eq_of]
    rfl
  exact LinearMap.congr_fun this c

theorem Phi_surj (n : ℤ) : Function.Surjective (Phi0 A B n) := by
  let S : Submodule k (A.carrier ⊗[k] B.carrier) :=
    { carrier := {w | ∃ (h : PP A B w ∈ tensorCycles A B n) (c : _),
        Phi0 A B n c = tensorCohomClass A B n ⟨PP A B w, h⟩}
      add_mem' := by
        rintro w w' ⟨h, c, hc⟩ ⟨h', c', hc'⟩
        refine ⟨by rw [map_add]; exact Submodule.add_mem _ h h', c + c', ?_⟩
        rw [map_add, hc, hc', ← map_add]
        congr 1; apply Subtype.ext; simp
      zero_mem' := ⟨by rw [map_zero]; exact Submodule.zero_mem _, 0, by
        rw [map_zero]; symm; rw [← map_zero (tensorCohomClass A B n)]; congr 1⟩
      smul_mem' := by
        rintro r w ⟨h, c, hc⟩
        refine ⟨by rw [map_smul]; exact Submodule.smul_mem _ r h, r • c, ?_⟩
        rw [map_smul, hc, ← map_smul]
        congr 1; apply Subtype.ext; simp }
  have hS : tensorDeg A B n ≤ S := by
    apply tensorDeg_le
    intro i l a b ha hb h
    obtain rfl : l = n - i := by omega
    have hPa := P_cyc A i a ha
    have hPb := P_cyc B (n - i) b hb
    refine ⟨PP_cyc A B n _ (mem_tensorDeg A B ha hb h),
      DirectSum.lof k ℤ (fun j => Cohomology A j ⊗[k] Cohomology B (n - j)) i
        (cohomClass A i ⟨_, hPa⟩ ⊗ₜ cohomClass B (n - i) ⟨_, hPb⟩), ?_⟩
    rw [DirectSum.lof_eq_of, Phi0_spec A B n i ⟨_, hPa⟩ ⟨_, hPb⟩ (pure_mem A B n i _ _)]
    rfl
  intro z
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨h, c, hc⟩ := hS z.2.1
  refine ⟨c, ?_⟩
  rw [hc]
  apply tc_eq_of_sub
  have := homotopy A B z.1
  rw [LinearMap.mem_ker.1 z.2.2, map_zero, add_zero] at this
  rw [← neg_sub, ← this]
  exact Submodule.neg_mem _ ⟨_, rfl⟩

theorem part2 (n : ℤ) : ∃! Φ, IsKunnethMap A B n Φ ∧ Function.Bijective Φ :=
  ⟨Phi0 A B n, ⟨Phi0_spec A B n,
      Function.LeftInverse.injective (g := rho A B n) (rho_Phi A B n), Phi_surj A B n⟩,
    fun Ψ hΨ => kun_unique A B n Ψ _ hΨ.1 (Phi0_spec A B n)⟩

end field


theorem part3 (k : Type u) [Field k] (A B C : OMA.S_mo_405149.CochainComplex.{u, v} k)
      (u' : (A.carrier ⊗[k] B.carrier) →ₗ[k] C.carrier)
      (hu : IsTensorQuasiIso A B C u') (n : ℤ) :
      ∃ Ψ : (⨁ j : ℤ, Cohomology A j ⊗[k] Cohomology B (n - j)) →ₗ[k] Cohomology C n,
        (∀ (j : ℤ) (a : cycles A j) (b : cycles B (n - j))
          (hab : u' (a.1 ⊗ₜ[k] b.1) ∈ cycles C n),
          Ψ (DirectSum.of (fun i : ℤ => Cohomology A i ⊗[k] Cohomology B (n - i)) j
            (cohomClass A j a ⊗ₜ[k] cohomClass B (n - j) b)) =
            cohomClass C n ⟨u' (a.1 ⊗ₜ[k] b.1), hab⟩) ∧
        Function.Bijective Ψ := by
  obtain ⟨H, hH, hbij⟩ := hu.2.2 n
  refine ⟨H ∘ₗ Phi0 A B n, fun j a b hab => ?_, hbij.comp ⟨?_, Phi_surj A B n⟩⟩
  · rw [LinearMap.comp_apply, Phi0_spec A B n j a b (pure_mem A B n j a b)]
    exact hH ⟨_, pure_mem A B n j a b⟩ hab
  · exact Function.LeftInverse.injective (g := rho A B n) (rho_Phi A B n)

section counter

def degE (n : ℤ) : Submodule ℤ (ℤ × ℤ) where
  carrier := {x | (n ≠ 0 → x.1 = 0) ∧ (n ≠ 1 → x.2 = 0)}
  add_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨fun h => by simp [h1 h, h3 h], fun h => by simp [h2 h, h4 h]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  smul_mem' := by
    rintro c x ⟨h1, h2⟩
    exact ⟨fun h => by simp [h1 h], fun h => by simp [h2 h]⟩

theorem mem_degE (n : ℤ) (x : ℤ × ℤ) : x ∈ degE n ↔ (n ≠ 0 → x.1 = 0) ∧ (n ≠ 1 → x.2 = 0) :=
  Iff.rfl

def decE (x : ℤ × ℤ) : ⨁ i : ℤ, degE i :=
  DirectSum.of (fun i => degE i) 0 ⟨(x.1, 0), fun h => absurd rfl h, fun _ => rfl⟩ +
    DirectSum.of (fun i => degE i) 1 ⟨(0, x.2), fun _ => rfl, fun h => absurd rfl h⟩

theorem decE_add (x y : ℤ × ℤ) : decE (x + y) = decE x + decE y := by
  unfold decE
  have e1 : (⟨((x + y).1, 0), fun h => absurd rfl h, fun _ => rfl⟩ : degE 0) =
      ⟨(x.1, 0), fun h => absurd rfl h, fun _ => rfl⟩ + ⟨(y.1, 0), fun h => absurd rfl h, fun _ => rfl⟩ := by
    apply Subtype.ext; simp
  have e2 : (⟨(0, (x + y).2), fun _ => rfl, fun h => absurd rfl h⟩ : degE 1) =
      ⟨(0, x.2), fun _ => rfl, fun h => absurd rfl h⟩ + ⟨(0, y.2), fun _ => rfl, fun h => absurd rfl h⟩ := by
    apply Subtype.ext; simp
  rw [e1, e2, map_add, map_add]; abel

theorem decE_zero : decE 0 = 0 := by
  unfold decE
  have e1 : (⟨((0 : ℤ × ℤ).1, 0), fun h => absurd rfl h, fun _ => rfl⟩ : degE 0) = 0 :=
    Subtype.ext rfl
  have e2 : (⟨(0, (0 : ℤ × ℤ).2), fun _ => rfl, fun h => absurd rfl h⟩ : degE 1) = 0 :=
    Subtype.ext rfl
  rw [e1, e2, map_zero, map_zero, add_zero]

instance decompE : DirectSum.Decomposition degE where
  decompose' := decE
  left_inv x := by
    unfold decE
    rw [map_add, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
    simp
  right_inv y := by
    induction y using DirectSum.induction_on with
    | zero =>
      rw [map_zero]; exact decE_zero
    | of i v =>
      rw [DirectSum.coeAddMonoidHom_of]
      obtain ⟨v, h1, h2⟩ := v
      by_cases hi0 : i = 0
      · subst hi0
        unfold decE
        have hv2 : v.2 = 0 := h2 (by decide)
        have e2 : (⟨(0, v.2), fun _ => rfl, fun h => absurd rfl h⟩ : degE 1) = 0 :=
          Subtype.ext (by simp [hv2])
        rw [e2, map_zero, add_zero]
        congr 1; apply Subtype.ext; ext <;> simp [hv2]
      · by_cases hi1 : i = 1
        · subst hi1
          unfold decE
          have hv1 : v.1 = 0 := h1 (by decide)
          have e1 : (⟨(v.1, 0), fun h => absurd rfl h, fun _ => rfl⟩ : degE 0) = 0 :=
            Subtype.ext (by simp [hv1])
          rw [e1, map_zero, zero_add]
          congr 1; apply Subtype.ext; ext <;> simp [hv1]
        · have hv : v = 0 := Prod.ext (h1 hi0) (h2 hi1)
          subst hv
          have e3 : (⟨(0 : ℤ × ℤ), h1, h2⟩ : degE i) = 0 := rfl
          rw [e3, map_zero]
          exact decE_zero
    | add x y hx hy =>
      rw [map_add, decE_add, hx, hy]

def dE : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) := LinearMap.inr ℤ ℤ ℤ ∘ₗ ((2 : ℤ) • LinearMap.fst ℤ ℤ ℤ)

theorem dE_apply (x : ℤ × ℤ) : dE x = (0, 2 * x.1) := by simp [dE]

abbrev E : OMA.S_mo_405149.CochainComplex.{0, 0} ℤ where
  carrier := ℤ × ℤ
  deg := degE
  d := dE
  d_deg n x hx := by
    rw [dE_apply, mem_degE]
    refine ⟨fun _ => rfl, fun h => ?_⟩
    have : n ≠ 0 := by omega
    simp [hx.1 this]
  d_comp_d x := by rw [dE_apply, dE_apply]; simp


theorem cycE_key (j : ℤ) (hj : j ≠ 1) (x : ℤ × ℤ) (hx1 : x ∈ degE j) (hd : dE x = 0) :
    x = 0 := by
  rw [dE_apply] at hd
  have h2 : x.2 = 0 := hx1.2 hj
  by_cases h0 : j = 0
  · have : x.1 = 0 := by
      have := congrArg Prod.snd hd; simp at this; exact this
    exact Prod.ext this h2
  · exact Prod.ext (hx1.1 h0) h2

theorem cycE (j : ℤ) (hj : j ≠ 1) (x : cycles E j) : x = 0 := by
  obtain ⟨x, hx1, hx2⟩ := x
  apply Subtype.ext
  exact cycE_key j hj x hx1 hx2

theorem HE_sub (j : ℤ) (hj : j ≠ 1) : Subsingleton (Cohomology E j) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [cycE j hj a, cycE j hj b]

theorem tens_sub_left {M N : Type} [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]
    (h : Subsingleton M) : Subsingleton (M ⊗[ℤ] N) := by
  have : ∀ z : M ⊗[ℤ] N, z = 0 := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul m n => rw [Subsingleton.elim m 0, TensorProduct.zero_tmul]
    | add a b ha hb => rw [ha, hb, add_zero]
  exact ⟨fun x y => by rw [this x, this y]⟩

theorem tens_sub_right {M N : Type} [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]
    (h : Subsingleton N) : Subsingleton (M ⊗[ℤ] N) := by
  have : ∀ z : M ⊗[ℤ] N, z = 0 := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul m n => rw [Subsingleton.elim n 0, TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  exact ⟨fun x y => by rw [this x, this y]⟩

theorem sumE_sub : Subsingleton (⨁ j : ℤ, Cohomology E j ⊗[ℤ] Cohomology E (1 - j)) := by
  have hj : ∀ j : ℤ, Subsingleton (Cohomology E j ⊗[ℤ] Cohomology E (1 - j)) := by
    intro j
    by_cases h : j = 1
    · subst h; exact tens_sub_right (HE_sub _ (by decide))
    · exact tens_sub_left (HE_sub j h)
  refine ⟨fun x y => ?_⟩
  apply DFinsupp.ext
  intro j
  exact (hj j).elim _ _

def lamE : (ℤ × ℤ) ⊗[ℤ] (ℤ × ℤ) →ₗ[ℤ] ZMod 2 :=
  TensorProduct.lift (LinearMap.mk₂ ℤ (fun x y => ((x.2 * y.1 : ℤ) : ZMod 2))
    (fun a a' b => by push_cast [Prod.snd_add]; ring)
    (fun r a b => by push_cast [Prod.smul_snd]; simp; ring)
    (fun a b b' => by push_cast [Prod.fst_add]; ring)
    (fun r a b => by push_cast [Prod.smul_fst]; simp; ring))

theorem lamE_tmul (x y : ℤ × ℤ) : lamE (x ⊗ₜ y) = ((x.2 * y.1 : ℤ) : ZMod 2) := rfl

theorem lamE_D (w : E.carrier ⊗[ℤ] E.carrier) : lamE (tensorDiff E E w) = 0 := by
  have : lamE ∘ₗ tensorDiff E E = 0 := by
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.comp_apply, D_tmul, map_add, LinearMap.zero_apply]
    change ((((dE x).2 * (y : ℤ × ℤ).1 : ℤ)) : ZMod 2) +
      ((((signMap E x : ℤ × ℤ)).2 * (dE y).1 : ℤ) : ZMod 2) = 0
    rw [dE_apply, dE_apply]
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl]
    ring
  exact LinearMap.congr_fun this w

def zE : (ℤ × ℤ) ⊗[ℤ] (ℤ × ℤ) :=
  ((0, 1) : ℤ × ℤ) ⊗ₜ ((1, 0) : ℤ × ℤ) + ((1, 0) : ℤ × ℤ) ⊗ₜ ((0, 1) : ℤ × ℤ)

theorem e0_mem : ((1, 0) : ℤ × ℤ) ∈ degE 0 := by rw [mem_degE]; simp
theorem e1_mem : ((0, 1) : ℤ × ℤ) ∈ degE 1 := by rw [mem_degE]; simp

theorem zE_cyc : zE ∈ tensorCycles E E 1 := by
  refine ⟨Submodule.add_mem _ (mem_tensorDeg E E e1_mem e0_mem (by norm_num))
    (mem_tensorDeg E E e0_mem e1_mem (by norm_num)), ?_⟩
  show _ ∈ LinearMap.ker (tensorDiff E E)
  rw [LinearMap.mem_ker, zE, map_add, D_tmul, D_tmul, sign_hom E 1 _ e1_mem]
  change dE ((0, 1) : ℤ × ℤ) ⊗ₜ[ℤ] ((1, 0) : ℤ × ℤ) +
      (sg (R := ℤ) 1 • ((0, 1) : ℤ × ℤ)) ⊗ₜ[ℤ] dE ((1, 0) : ℤ × ℤ) +
    (dE ((1, 0) : ℤ × ℤ) ⊗ₜ[ℤ] ((0, 1) : ℤ × ℤ) + signMap E ((1, 0) : ℤ × ℤ) ⊗ₜ[ℤ]
      dE ((0, 1) : ℤ × ℤ)) = 0
  simp only [dE_apply]
  have h2 : ((0, 2 * (1, 0).1) : ℤ × ℤ) = (2 : ℤ) • ((0, 1) : ℤ × ℤ) := by simp
  have h0 : ((0, 2 * (0, 1).1) : ℤ × ℤ) = 0 := by simp
  have hz : ((0, 2 * (0, 1).1) : ℤ × ℤ) = 0 := by simp
  rw [h2, h0, TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero, zero_add,
    TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul]
  simp [sg]
  rw [← TensorProduct.add_tmul]
  simp only [Prod.mk_add_mk, add_zero, neg_add_cancel]
  exact TensorProduct.zero_tmul _ _

theorem part4 : ∃ (A B : OMA.S_mo_405149.CochainComplex.{0, 0} ℤ),
      Subsingleton (⨁ j : ℤ, Cohomology A j ⊗[ℤ] Cohomology B (1 - j)) ∧
      Nontrivial (TensorCohomology A B 1) ∧
      ∀ Φ, IsKunnethMap A B 1 Φ → ¬ Function.Surjective Φ := by
  have hne : tensorCohomClass E E 1 ⟨zE, zE_cyc⟩ ≠ 0 := by
    intro h
    unfold tensorCohomClass at h
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
    obtain ⟨w, hw⟩ := h.2
    have h1 := lamE_D w
    have hw' : tensorDiff E E w = zE := hw
    rw [hw', zE, map_add, lamE_tmul, lamE_tmul] at h1
    revert h1; decide
  have hnt : Nontrivial (TensorCohomology E E 1) := ⟨⟨_, 0, hne⟩⟩
  refine ⟨E, E, sumE_sub, hnt, fun Φ _ hs => ?_⟩
  obtain ⟨c, hc⟩ := hs (tensorCohomClass E E 1 ⟨zE, zE_cyc⟩)
  obtain ⟨c0, hc0⟩ := hs 0
  have : c = c0 := sumE_sub.elim _ _
  rw [this, hc0] at hc
  exact hne hc.symm

end counter

end X150W2e

theorem OMA.solution : type_of% @OMA.S_mo_405149.main :=
  ⟨X150W2e.part1, fun _ _ A B n => X150W2e.part2 A B n,
    fun k _ A B C u hu n => X150W2e.part3 k A B C u hu n, X150W2e.part4⟩
