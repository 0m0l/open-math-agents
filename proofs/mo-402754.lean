import OMAStatements.S_mo_402754

/-!
# Proof of `OMA.S_mo_402754.main`

We construct the shuffle Hopf algebra `Sh` on two letters (`Bool`) over `ℚ`, whose underlying
`ℚ`-vector space is `List Bool →₀ ℚ`, equipped with:
* multiplication given by the recursive shuffle product,
* comultiplication given by deconcatenation of words,
* counit picking out the coefficient of the empty word `[]`, and
* antipode sending a word `w` to `(-1) ^ w.length • w.reverse`.

We prove:
1. `Sh` is a connected Hopf algebra over `ℚ` (every nonzero subcoalgebra contains `1 = []`,
   by projecting onto a longest word in the support via `(coeff w ⊗ id) ∘ comul`).
2. Its primitive space equals `span { [false], [true] }`, hence is finite-dimensional.
3. The words `w_i = false^i ++ [true]` (`i ≥ 0`) are algebraically independent in `Sh` (proved
   by minimal `(totalDegree, minIndex)` descent under the shuffle derivations `D_false`, `D_true`),
   yielding polynomial growth of degree at least `d + 1` on `S = {w_0, ..., w_d}` for every `d`.
-/

namespace OMA.P_mo_402754

open OMA.S_mo_402754
open scoped TensorProduct
open Classical

noncomputable section

/-- The shuffle algebra on `List Bool` over `ℚ`. -/
private structure Sh where
  toFinsupp : List Bool →₀ ℚ

private lemma Sh.ext {x y : Sh} (h : x.toFinsupp = y.toFinsupp) : x = y := by
  cases x; cases y; congr 1

private lemma Sh.toFinsupp_injective : Function.Injective Sh.toFinsupp :=
  fun _ _ h => Sh.ext h

instance : Zero Sh := ⟨⟨0⟩⟩
instance : Add Sh := ⟨fun x y => ⟨x.toFinsupp + y.toFinsupp⟩⟩
instance : Neg Sh := ⟨fun x => ⟨-x.toFinsupp⟩⟩
instance : Sub Sh := ⟨fun x y => ⟨x.toFinsupp - y.toFinsupp⟩⟩
instance : SMul ℕ Sh := ⟨fun n x => ⟨n • x.toFinsupp⟩⟩
instance : SMul ℤ Sh := ⟨fun z x => ⟨z • x.toFinsupp⟩⟩
instance : SMul ℚ Sh := ⟨fun q x => ⟨q • x.toFinsupp⟩⟩

@[simp] private lemma toFinsupp_zero : (0 : Sh).toFinsupp = 0 := rfl
@[simp] private lemma toFinsupp_add (x y : Sh) : (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl
@[simp] private lemma toFinsupp_neg (x : Sh) : (-x).toFinsupp = -x.toFinsupp := rfl
@[simp] private lemma toFinsupp_sub (x y : Sh) : (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := rfl
@[simp] private lemma toFinsupp_nsmul (n : ℕ) (x : Sh) : (n • x).toFinsupp = n • x.toFinsupp := rfl
@[simp] private lemma toFinsupp_zsmul (z : ℤ) (x : Sh) : (z • x).toFinsupp = z • x.toFinsupp := rfl
@[simp] private lemma toFinsupp_smul (q : ℚ) (x : Sh) : (q • x).toFinsupp = q • x.toFinsupp := rfl

private instance instAddCommGroupSh : AddCommGroup Sh :=
  Sh.toFinsupp_injective.addCommGroup Sh.toFinsupp rfl toFinsupp_add toFinsupp_neg toFinsupp_sub
    (fun x n => toFinsupp_nsmul n x) (fun x z => toFinsupp_zsmul z x)

private instance instModuleSh : Module ℚ Sh :=
  Sh.toFinsupp_injective.module ℚ
    { toFun := Sh.toFinsupp, map_add' := toFinsupp_add, map_zero' := toFinsupp_zero }
    toFinsupp_smul

private def Sh.toLinearEquiv : Sh ≃ₗ[ℚ] (List Bool →₀ ℚ) where
  toFun := Sh.toFinsupp
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' := toFinsupp_add
  map_smul' := toFinsupp_smul

private def basis (w : List Bool) : Sh := ⟨Finsupp.single w 1⟩

private def lift {M : Type*} [AddCommMonoid M] [Module ℚ M] (f : List Bool → M) : Sh →ₗ[ℚ] M :=
  (Finsupp.linearCombination ℚ f).comp Sh.toLinearEquiv.toLinearMap

@[simp] private lemma lift_basis {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f : List Bool → M) (w : List Bool) : lift f (basis w) = f w := by
  simp [lift, basis, Sh.toLinearEquiv]

private lemma lhom_ext {M : Type*} [AddCommMonoid M] [Module ℚ M]
    {g h : Sh →ₗ[ℚ] M} (H : ∀ w : List Bool, g (basis w) = h (basis w)) : g = h := by
  have h1 : g.comp Sh.toLinearEquiv.symm.toLinearMap =
      h.comp Sh.toLinearEquiv.symm.toLinearMap := by
    apply Finsupp.lhom_ext'
    intro w
    apply LinearMap.ext_ring
    simpa [Sh.toLinearEquiv, basis] using H w
  ext x
  have := LinearMap.congr_fun h1 x.toFinsupp
  simpa [Sh.toLinearEquiv] using this

private def coeff (w : List Bool) : Sh →ₗ[ℚ] ℚ :=
  (Finsupp.lapply w).comp Sh.toLinearEquiv.toLinearMap

@[simp] private lemma coeff_basis (w u : List Bool) :
    coeff w (basis u) = if u = w then 1 else 0 := by
  simp [coeff, basis, Sh.toLinearEquiv, Finsupp.single_apply]

private lemma ext_coeff {x y : Sh} (h : ∀ w, coeff w x = coeff w y) : x = y := by
  apply Sh.ext
  ext w
  exact h w

private lemma eq_finset_sum (x : Sh) :
    x = ∑ w ∈ x.toFinsupp.support, (coeff w x) • basis w := by
  apply ext_coeff
  intro u
  rw [map_sum]
  simp only [map_smul, coeff_basis, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hu : u ∈ x.toFinsupp.support
  · rw [Finset.sum_eq_single u]
    · simp [coeff, Sh.toLinearEquiv]
    · intro w _ hwu; simp [hwu]
    · intro hnu; exact absurd hu hnu
  · rw [Finset.sum_eq_zero]
    · have : x.toFinsupp u = 0 := Finsupp.notMem_support_iff.mp hu
      simpa [coeff, Sh.toLinearEquiv] using this
    · intro w hw
      have hwu : w ≠ u := fun h => hu (h ▸ hw)
      simp [hwu]

private def cons (a : Bool) : Sh →ₗ[ℚ] Sh :=
  lift (fun w => basis (a :: w))

@[simp] private lemma cons_basis (a : Bool) (w : List Bool) :
    cons a (basis w) = basis (a :: w) :=
  lift_basis _ w

private def snoc (a : Bool) : Sh →ₗ[ℚ] Sh :=
  lift (fun w => basis (w ++ [a]))

@[simp] private lemma snoc_basis (a : Bool) (w : List Bool) :
    snoc a (basis w) = basis (w ++ [a]) :=
  lift_basis _ w

private lemma cons_snoc (a b : Bool) (x : Sh) :
    cons a (snoc b x) = snoc b (cons a x) := by
  have h : (cons a).comp (snoc b) = (snoc b).comp (cons a) := by
    apply lhom_ext; intro w; simp
  simpa using LinearMap.congr_fun h x

private def shuffleWords : List Bool → List Bool → Sh
  | [], v => basis v
  | a :: u, [] => basis (a :: u)
  | a :: u, b :: v => cons a (shuffleWords u (b :: v)) + cons b (shuffleWords (a :: u) v)

@[simp] private lemma shuffleWords_nil_left (v : List Bool) : shuffleWords [] v = basis v := by
  unfold shuffleWords; rfl

@[simp] private lemma shuffleWords_nil_right (u : List Bool) : shuffleWords u [] = basis u := by
  cases u <;> unfold shuffleWords <;> rfl

private lemma shuffleWords_cons_cons (a b : Bool) (u v : List Bool) :
    shuffleWords (a :: u) (b :: v) =
      cons a (shuffleWords u (b :: v)) + cons b (shuffleWords (a :: u) v) := by
  conv_lhs => unfold shuffleWords

private def mulLinear : Sh →ₗ[ℚ] Sh →ₗ[ℚ] Sh :=
  lift (fun u => lift (fun v => shuffleWords u v))

@[simp] private lemma mulLinear_basis (u v : List Bool) :
    mulLinear (basis u) (basis v) = shuffleWords u v := by
  simp [mulLinear]

private lemma mulLinear_one_left (x : Sh) : mulLinear (basis []) x = x := by
  have h : mulLinear (basis []) = LinearMap.id := by
    apply lhom_ext; intro v; simp
  simpa using LinearMap.congr_fun h x

private lemma mulLinear_one_right (x : Sh) : mulLinear x (basis []) = x := by
  have h : (LinearMap.flip mulLinear) (basis []) = LinearMap.id := by
    apply lhom_ext; intro u; simp
  simpa using LinearMap.congr_fun h x

private lemma shuffleWords_comm_aux :
    ∀ (n : ℕ) (u v : List Bool), u.length + v.length = n → shuffleWords u v = shuffleWords v u := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u v hlen
    cases u with
    | nil => simp
    | cons a u =>
      cases v with
      | nil => simp
      | cons b v =>
        rw [shuffleWords_cons_cons, shuffleWords_cons_cons, add_comm]
        have h1 : shuffleWords u (b :: v) = shuffleWords (b :: v) u :=
          ih (u.length + (b :: v).length) (by simp at hlen; simp; omega) u (b :: v) rfl
        have h2 : shuffleWords (a :: u) v = shuffleWords v (a :: u) :=
          ih ((a :: u).length + v.length) (by simp at hlen; simp; omega) (a :: u) v rfl
        rw [h1, h2]

private lemma mulLinear_comm (x y : Sh) : mulLinear x y = mulLinear y x := by
  have h : mulLinear = LinearMap.flip mulLinear := by
    apply lhom_ext; intro u
    apply lhom_ext; intro v
    simp [shuffleWords_comm_aux (u.length + v.length) u v rfl]
  simpa using LinearMap.congr_fun (LinearMap.congr_fun h x) y

private lemma mul_cons_cons (a b : Bool) (x y : Sh) :
    mulLinear (cons a x) (cons b y) =
      cons a (mulLinear x (cons b y)) + cons b (mulLinear (cons a x) y) := by
  have hy : ∀ u : List Bool, mulLinear (cons a (basis u)) (cons b y) =
      cons a (mulLinear (basis u) (cons b y)) + cons b (mulLinear (cons a (basis u)) y) := by
    intro u
    have hm : (mulLinear (cons a (basis u))).comp (cons b) =
        ((cons a).comp ((mulLinear (basis u)).comp (cons b))) +
          ((cons b).comp (mulLinear (cons a (basis u)))) := by
      apply lhom_ext; intro v; simp [shuffleWords_cons_cons]
    simpa using LinearMap.congr_fun hm y
  have hm : (LinearMap.flip mulLinear (cons b y)).comp (cons a) =
      ((cons a).comp (LinearMap.flip mulLinear (cons b y))) +
        ((cons b).comp ((LinearMap.flip mulLinear y).comp (cons a))) := by
    apply lhom_ext; intro u; simpa using hy u
  simpa using LinearMap.congr_fun hm x

private lemma mulLinear_assoc_words :
    ∀ (n : ℕ) (u v w : List Bool), u.length + v.length + w.length = n →
      mulLinear (mulLinear (basis u) (basis v)) (basis w) =
        mulLinear (basis u) (mulLinear (basis v) (basis w)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u v w hlen
    cases u with
    | nil => simp [mulLinear_one_left]
    | cons a u =>
      cases v with
      | nil => simp [mulLinear_one_right]
      | cons b v =>
        cases w with
        | nil => simp [mulLinear_one_right]
        | cons c w =>
          have ha1 : mulLinear (mulLinear (basis u) (basis (b :: v))) (basis (c :: w)) =
              mulLinear (basis u) (mulLinear (basis (b :: v)) (basis (c :: w))) :=
            ih _ (by simp at hlen; simp; omega) u (b :: v) (c :: w) rfl
          have ha2 : mulLinear (mulLinear (basis (a :: u)) (basis v)) (basis (c :: w)) =
              mulLinear (basis (a :: u)) (mulLinear (basis v) (basis (c :: w))) :=
            ih _ (by simp at hlen; simp; omega) (a :: u) v (c :: w) rfl
          have ha3 : mulLinear (mulLinear (basis (a :: u)) (basis (b :: v))) (basis w) =
              mulLinear (basis (a :: u)) (mulLinear (basis (b :: v)) (basis w)) :=
            ih _ (by simp at hlen; simp; omega) (a :: u) (b :: v) w rfl
          rw [mulLinear_basis, shuffleWords_cons_cons, map_add, LinearMap.add_apply,
            ← cons_basis c w, mul_cons_cons a c, mul_cons_cons b c, cons_basis c w]
          conv_rhs =>
            rw [mulLinear_basis (b :: v) (c :: w), shuffleWords_cons_cons, map_add,
              ← cons_basis a u, mul_cons_cons a b, mul_cons_cons a c, cons_basis a u]
          rw [add_add_add_comm (cons a _), ← map_add (cons c), ← LinearMap.add_apply,
            ← map_add mulLinear, ← shuffleWords_cons_cons a b u v]
          conv_rhs =>
            rw [add_add_add_comm, ← map_add (cons a), ← map_add (mulLinear (basis u)),
              ← shuffleWords_cons_cons b c v w]
          simp only [mulLinear_basis] at ha1 ha2 ha3
          rw [ha1, ← ha2, ha3]
          abel

private lemma mulLinear_assoc (x y z : Sh) :
    mulLinear (mulLinear x y) z = mulLinear x (mulLinear y z) := by
  have h1 : ∀ u v z', mulLinear (mulLinear (basis u) (basis v)) z' =
      mulLinear (basis u) (mulLinear (basis v) z') := by
    intro u v z'
    have hmap : mulLinear (mulLinear (basis u) (basis v)) =
        (mulLinear (basis u)).comp (mulLinear (basis v)) := by
      apply lhom_ext; intro w; exact mulLinear_assoc_words _ u v w rfl
    simpa using LinearMap.congr_fun hmap z'
  have h2 : ∀ u y' z', mulLinear (mulLinear (basis u) y') z' =
      mulLinear (basis u) (mulLinear y' z') := by
    intro u y' z'
    have hmap : (LinearMap.flip mulLinear z').comp (mulLinear (basis u)) =
        (mulLinear (basis u)).comp (LinearMap.flip mulLinear z') := by
      apply lhom_ext; intro v; exact h1 u v z'
    simpa using LinearMap.congr_fun hmap y'
  have hmap : (LinearMap.flip mulLinear z).comp (LinearMap.flip mulLinear y) =
      LinearMap.flip mulLinear (mulLinear y z) := by
    apply lhom_ext; intro u; exact h2 u y z
  simpa using LinearMap.congr_fun hmap x

private instance instCommRingSh : CommRing Sh where
  one := basis []
  mul x y := mulLinear x y
  mul_assoc := mulLinear_assoc
  one_mul := mulLinear_one_left
  mul_one := mulLinear_one_right
  left_distrib x y z := map_add (mulLinear x) y z
  right_distrib x y z := by
    change mulLinear (x + y) z = mulLinear x z + mulLinear y z
    rw [map_add, LinearMap.add_apply]
  zero_mul x := by
    change mulLinear 0 x = 0
    simp
  mul_zero x := by
    change mulLinear x 0 = 0
    simp
  mul_comm := mulLinear_comm

private lemma one_def : (1 : Sh) = basis [] := rfl
private lemma mul_def (x y : Sh) : x * y = mulLinear x y := rfl

private instance instAlgebraSh : Algebra ℚ Sh where
  algebraMap :=
    { toFun := fun q => q • (1 : Sh)
      map_one' := by simp
      map_mul' := fun a b => by
        change (a * b) • (1 : Sh) = (a • (1 : Sh)) * (b • (1 : Sh))
        rw [mul_def]
        simp only [map_smul, LinearMap.smul_apply, one_def, mulLinear_one_left, smul_smul, mul_comm]
      map_zero' := by simp
      map_add' := fun a b => by simp [add_smul] }
  commutes' q x := by simp [mul_comm]
  smul_def' q x := by
    change q • x = (q • (1 : Sh)) * x
    rw [mul_def]
    simp only [map_smul, LinearMap.smul_apply, one_def, mulLinear_one_left]

private lemma basis_nil : basis [] = (1 : Sh) := rfl

@[simp] private lemma support_basis (u : List Bool) : (basis u).toFinsupp.support = {u} := by
  ext w; simp [basis, eq_comm]

@[simp] private lemma toFinsupp_finsetSum {ι : Type*} (s : Finset ι) (f : ι → Sh) :
    (∑ i ∈ s, f i).toFinsupp = ∑ i ∈ s, (f i).toFinsupp :=
  map_sum Sh.toLinearEquiv.toLinearMap f s

@[simp] private lemma lift_one {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f : List Bool → M) : lift f 1 = f [] :=
  lift_basis f []

@[simp] private lemma coeff_one (w : List Bool) :
    coeff w 1 = if w = [] then 1 else 0 := by
  simp only [one_def, coeff_basis]
  by_cases hw : w = [] <;> simp [hw, eq_comm]

@[simp] private lemma cons_one (a : Bool) : cons a 1 = basis [a] :=
  cons_basis a []

@[simp] private lemma snoc_one (a : Bool) : snoc a 1 = basis [a] :=
  snoc_basis a []

@[simp] private lemma basis_mul_basis (u v : List Bool) :
    basis u * basis v = shuffleWords u v :=
  mulLinear_basis u v

private lemma cons_mul_cons (a b : Bool) (x y : Sh) :
    cons a x * cons b y = cons a (x * cons b y) + cons b (cons a x * y) :=
  mul_cons_cons a b x y

private lemma mul_snoc_snoc_words :
    ∀ (n : ℕ) (a b : Bool) (u v : List Bool), u.length + v.length = n →
      snoc a (basis u) * snoc b (basis v) =
        snoc a (basis u * snoc b (basis v)) + snoc b (snoc a (basis u) * basis v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b u v hlen
    cases u with
    | nil =>
      cases v with
      | nil =>
        simp only [snoc_basis, List.nil_append]
        rw [← cons_one a, ← cons_one b, cons_mul_cons]
        simp [cons_basis, snoc_basis]
        abel
      | cons d v =>
        have ih' := ih _ (by simp at hlen; simp; omega) a b [] v rfl
        simp only [snoc_basis, List.nil_append, List.cons_append] at ih' ⊢
        rw [← cons_one a, ← cons_basis d (v ++ [b]), cons_mul_cons,
          cons_basis d (v ++ [b]), basis_nil, one_mul]
        rw [cons_one a, ih', map_add (cons d), cons_snoc d a, cons_snoc d b,
          basis_nil, one_mul, cons_basis d (v ++ [b])]
        have hterm1 : cons a (basis (d :: (v ++ [b]))) = snoc b (cons a (basis (d :: v))) := by
          rw [cons_basis, show a :: d :: (v ++ [b]) = (a :: d :: v) ++ [b] by simp,
            ← snoc_basis, ← cons_basis a (d :: v)]
        rw [hterm1, add_left_comm, ← map_add (snoc b),
          ← cons_one a, ← cons_basis d v, ← one_mul (cons d (basis v)),
          ← cons_mul_cons, cons_one a, cons_basis d v, one_mul]
    | cons c u =>
      cases v with
      | nil =>
        have ih' := ih _ (by simp at hlen; simp; omega) a b u [] rfl
        simp only [snoc_basis, List.nil_append, List.cons_append] at ih' ⊢
        rw [← cons_basis c (u ++ [a]), ← cons_one b, cons_mul_cons,
          cons_basis c (u ++ [a]), basis_nil, mul_one]
        rw [cons_one b, ih', map_add (cons c), cons_snoc c a, cons_snoc c b,
          basis_nil, mul_one, cons_basis c (u ++ [a])]
        have hterm3 : cons b (basis (c :: (u ++ [a]))) = snoc a (cons b (basis (c :: u))) := by
          rw [cons_basis, show b :: c :: (u ++ [a]) = (b :: c :: u) ++ [a] by simp,
            ← snoc_basis, ← cons_basis b (c :: u)]
        rw [hterm3, add_right_comm, ← map_add (snoc a),
          ← cons_basis c u, ← cons_one b, ← mul_one (cons c (basis u)),
          ← cons_mul_cons, cons_basis c u, cons_one b, mul_one]
      | cons d v =>
        have ih1 := ih _ (by simp at hlen; simp; omega) a b u (d :: v) rfl
        have ih2 := ih _ (by simp at hlen; simp; omega) a b (c :: u) v rfl
        simp only [snoc_basis, List.cons_append] at ih1 ih2 ⊢
        rw [← cons_basis c (u ++ [a]), ← cons_basis d (v ++ [b]), cons_mul_cons,
          cons_basis, cons_basis, ih1, ih2]
        rw [map_add (cons c), map_add (cons d), cons_snoc c a, cons_snoc c b,
          cons_snoc d a, cons_snoc d b]
        rw [add_add_add_comm, ← map_add (snoc a), ← map_add (snoc b)]
        have hleft : basis (c :: u) * basis (d :: (v ++ [b])) =
            cons c (basis u * basis (d :: (v ++ [b]))) +
              cons d (basis (c :: u) * basis (v ++ [b])) := by
          rw [← cons_basis c u, ← cons_basis d (v ++ [b]), cons_mul_cons, cons_basis, cons_basis]
        have hright : basis (c :: (u ++ [a])) * basis (d :: v) =
            cons c (basis (u ++ [a]) * basis (d :: v)) +
              cons d (basis (c :: (u ++ [a])) * basis v) := by
          rw [← cons_basis c (u ++ [a]), ← cons_basis d v, cons_mul_cons, cons_basis, cons_basis]
        rw [hleft, hright, map_add (snoc a), map_add (snoc b)]

private lemma snoc_mul_snoc (a b : Bool) (x y : Sh) :
    snoc a x * snoc b y = snoc a (x * snoc b y) + snoc b (snoc a x * y) := by
  have hy : ∀ u : List Bool, snoc a (basis u) * snoc b y =
      snoc a (basis u * snoc b y) + snoc b (snoc a (basis u) * y) := by
    intro u
    have hm : (mulLinear (snoc a (basis u))).comp (snoc b) =
        ((snoc a).comp ((mulLinear (basis u)).comp (snoc b))) +
          ((snoc b).comp (mulLinear (snoc a (basis u)))) := by
      apply lhom_ext; intro v; simpa [mul_def] using mul_snoc_snoc_words _ a b u v rfl
    simpa [mul_def] using LinearMap.congr_fun hm y
  have hm : (LinearMap.flip mulLinear (snoc b y)).comp (snoc a) =
      ((snoc a).comp (LinearMap.flip mulLinear (snoc b y))) +
        ((snoc b).comp ((LinearMap.flip mulLinear y).comp (snoc a))) := by
    apply lhom_ext; intro u; simpa [mul_def] using hy u
  simpa [mul_def] using LinearMap.congr_fun hm x

/-! ### Derivations `D_a` -/

private def deriv (a : Bool) : Sh →ₗ[ℚ] Sh :=
  lift (fun w => match w with | [] => 0 | b :: u => if a = b then basis u else 0)

@[simp] private lemma deriv_one (a : Bool) : deriv a 1 = 0 := by
  simp [deriv]

@[simp] private lemma deriv_cons (a b : Bool) (x : Sh) :
    deriv a (cons b x) = if a = b then x else 0 := by
  by_cases hab : a = b
  · have h : (deriv a).comp (cons b) = LinearMap.id := by
      apply lhom_ext; intro w; simp [deriv, hab]
    simpa [hab] using LinearMap.congr_fun h x
  · have h : (deriv a).comp (cons b) = 0 := by
      apply lhom_ext; intro w; simp [deriv, hab]
    simpa [hab] using LinearMap.congr_fun h x

private lemma deriv_mul_words :
    ∀ (n : ℕ) (a : Bool) (u v : List Bool), u.length + v.length = n →
      deriv a (basis u * basis v) = deriv a (basis u) * basis v + basis u * deriv a (basis v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a u v hlen
    cases u with
    | nil =>
      rw [basis_nil, one_mul, deriv_one, zero_mul, zero_add, one_mul]
    | cons b u =>
      cases v with
      | nil =>
        rw [basis_nil, mul_one, deriv_one, mul_zero, add_zero, mul_one]
      | cons c v =>
        have ih1 := ih _ (by simp at hlen; simp; omega) a u (c :: v) rfl
        have ih2 := ih _ (by simp at hlen; simp; omega) a (b :: u) v rfl
        rw [← cons_basis b u, ← cons_basis c v, cons_mul_cons, map_add, deriv_cons, deriv_cons,
          deriv_cons, deriv_cons]
        by_cases hba : a = b <;> by_cases hca : a = c <;> simp [hba, hca, cons_basis]

private lemma deriv_mul (a : Bool) (x y : Sh) :
    deriv a (x * y) = deriv a x * y + x * deriv a y := by
  have h1 : ∀ u v, deriv a (basis u * basis v) =
      deriv a (basis u) * basis v + basis u * deriv a (basis v) :=
    fun u v => deriv_mul_words _ a u v rfl
  have h2 : ∀ u y', deriv a (basis u * y') =
      deriv a (basis u) * y' + basis u * deriv a y' := by
    intro u y'
    have hl : (deriv a).comp (mulLinear (basis u)) =
        (mulLinear (deriv a (basis u))) + (mulLinear (basis u)).comp (deriv a) := by
      apply lhom_ext; intro v
      simpa [mul_def] using h1 u v
    simpa [mul_def] using LinearMap.congr_fun hl y'
  have hl : (deriv a).comp (LinearMap.flip mulLinear y) =
      (LinearMap.flip mulLinear y).comp (deriv a) + LinearMap.flip mulLinear (deriv a y) := by
    apply lhom_ext; intro u
    simpa [mul_def] using h2 u y
  simpa [mul_def] using LinearMap.congr_fun hl x

private lemma coeff_deriv (a : Bool) (w : List Bool) (x : Sh) :
    coeff w (deriv a x) = coeff (a :: w) x := by
  have h : (coeff w).comp (deriv a) = coeff (a :: w) := by
    apply lhom_ext; intro u
    cases u with
    | nil => simp [deriv]
    | cons b u =>
      simp only [LinearMap.comp_apply, deriv, lift_basis, coeff_basis]
      by_cases hab : a = b
      · subst hab; by_cases hu : u = w <;> simp [hu]
      · simp [hab, Ne.symm hab]
  exact LinearMap.congr_fun h x

private lemma eq_zero_of_counit_deriv {x : Sh} (h0 : coeff [] x = 0)
    (hf : deriv false x = 0) (ht : deriv true x = 0) : x = 0 := by
  apply ext_coeff
  intro w
  rw [map_zero]
  cases w with
  | nil => exact h0
  | cons a u =>
    rw [← coeff_deriv a u x]
    cases a
    · simp [hf]
    · simp [ht]

/-! ### Coalgebra, Bialgebra, and HopfAlgebra structures -/

private def comulWords : List Bool → Sh ⊗[ℚ] Sh
  | [] => (1 : Sh) ⊗ₜ[ℚ] (1 : Sh)
  | a :: u => (1 : Sh) ⊗ₜ[ℚ] basis (a :: u) + TensorProduct.map (cons a) LinearMap.id (comulWords u)

private def comulLinear : Sh →ₗ[ℚ] Sh ⊗[ℚ] Sh :=
  lift comulWords

private def counitLinear : Sh →ₗ[ℚ] ℚ :=
  coeff []

@[simp] private lemma comul_basis (w : List Bool) : comulLinear (basis w) = comulWords w :=
  lift_basis _ w

@[simp] private lemma counit_basis (w : List Bool) :
    counitLinear (basis w) = if w = [] then 1 else 0 := by
  simp [counitLinear]

@[simp] private lemma comulLinear_one : comulLinear 1 = (1 : Sh) ⊗ₜ[ℚ] (1 : Sh) := by
  simp [comulLinear, one_def, comulWords]

@[simp] private lemma counitLinear_one : counitLinear 1 = 1 := by
  simp [counitLinear]

private lemma comul_cons (a : Bool) (x : Sh) :
    comulLinear (cons a x) =
      (1 : Sh) ⊗ₜ[ℚ] cons a x + TensorProduct.map (cons a) LinearMap.id (comulLinear x) := by
  have h : comulLinear.comp (cons a) =
      (TensorProduct.mk ℚ Sh Sh 1).comp (cons a) +
        (TensorProduct.map (cons a) LinearMap.id).comp comulLinear := by
    apply lhom_ext; intro w
    simp [comulWords]
  simpa using LinearMap.congr_fun h x

private lemma coassoc_words (w : List Bool) :
    (TensorProduct.assoc ℚ Sh Sh Sh : (Sh ⊗[ℚ] Sh) ⊗[ℚ] Sh →ₗ[ℚ] Sh ⊗[ℚ] (Sh ⊗[ℚ] Sh))
        (LinearMap.rTensor Sh comulLinear (comulWords w)) =
      LinearMap.lTensor Sh comulLinear (comulWords w) := by
  induction w with
  | nil =>
    simp [comulWords]
  | cons a w ih =>
    simp only [comulWords]
    rw [map_add, map_add, map_add]
    have hleft1 : (TensorProduct.assoc ℚ Sh Sh Sh : (Sh ⊗[ℚ] Sh) ⊗[ℚ] Sh →ₗ[ℚ] Sh ⊗[ℚ] (Sh ⊗[ℚ] Sh))
        (LinearMap.rTensor Sh comulLinear ((1 : Sh) ⊗ₜ[ℚ] basis (a :: w))) =
        (1 : Sh) ⊗ₜ[ℚ] ((1 : Sh) ⊗ₜ[ℚ] basis (a :: w)) := by
      simp
    have hright1 : LinearMap.lTensor Sh comulLinear ((1 : Sh) ⊗ₜ[ℚ] basis (a :: w)) =
        (1 : Sh) ⊗ₜ[ℚ] ((1 : Sh) ⊗ₜ[ℚ] basis (a :: w) +
          TensorProduct.map (cons a) LinearMap.id (comulWords w)) := by
      simp [comulWords]
    have hleft2 : ∀ t : Sh ⊗[ℚ] Sh,
        (TensorProduct.assoc ℚ Sh Sh Sh : (Sh ⊗[ℚ] Sh) ⊗[ℚ] Sh →ₗ[ℚ] Sh ⊗[ℚ] (Sh ⊗[ℚ] Sh))
            (LinearMap.rTensor Sh comulLinear (TensorProduct.map (cons a) LinearMap.id t)) =
          (1 : Sh) ⊗ₜ[ℚ] TensorProduct.map (cons a) LinearMap.id t +
            TensorProduct.map (cons a) LinearMap.id
              ((TensorProduct.assoc ℚ Sh Sh Sh : (Sh ⊗[ℚ] Sh) ⊗[ℚ] Sh →ₗ[ℚ] Sh ⊗[ℚ] (Sh ⊗[ℚ] Sh))
                (LinearMap.rTensor Sh comulLinear t)) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul p q =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.rTensor_tmul,
          comul_cons, TensorProduct.add_tmul, map_add]
        have hpass : (TensorProduct.assoc ℚ Sh Sh Sh)
            ((TensorProduct.map (cons a) LinearMap.id (comulLinear p)) ⊗ₜ[ℚ] q) =
            TensorProduct.map (cons a) LinearMap.id
              ((TensorProduct.assoc ℚ Sh Sh Sh) (comulLinear p ⊗ₜ[ℚ] q)) := by
          induction (comulLinear p) using TensorProduct.induction_on with
          | zero => simp
          | tmul r s => simp
          | add u1 u2 hu1 hu2 => simp [TensorProduct.add_tmul, map_add, hu1, hu2]
        exact congrArg ((1 : Sh) ⊗ₜ[ℚ] ((cons a p) ⊗ₜ[ℚ] q) + ·) hpass
      | add t1 t2 ht1 ht2 =>
        simp only [map_add, ht1, ht2, TensorProduct.tmul_add]
        abel
    have hright2 : ∀ t : Sh ⊗[ℚ] Sh,
        LinearMap.lTensor Sh comulLinear (TensorProduct.map (cons a) LinearMap.id t) =
          TensorProduct.map (cons a) LinearMap.id (LinearMap.lTensor Sh comulLinear t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul p q => simp
      | add t1 t2 ht1 ht2 => simp [ht1, ht2]
    rw [hleft1, hright1, hleft2 (comulWords w), hright2 (comulWords w), ih, TensorProduct.tmul_add]
    abel

private lemma rTensor_counit_words (w : List Bool) :
    LinearMap.rTensor Sh counitLinear (comulWords w) = 1 ⊗ₜ[ℚ] basis w := by
  induction w with
  | nil => simp [comulWords, ← one_def]
  | cons a w _ =>
    have h0 : ∀ t : Sh ⊗[ℚ] Sh,
        LinearMap.rTensor Sh counitLinear (TensorProduct.map (cons a) LinearMap.id t) = 0 := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul p q =>
        have hcp : counitLinear (cons a p) = 0 := by
          have : counitLinear.comp (cons a) = 0 := by
            apply lhom_ext; intro u; simp [counitLinear]
          simpa using LinearMap.congr_fun this p
        simp [hcp]
      | add t1 t2 ht1 ht2 => simp [ht1, ht2]
    simp [comulWords, h0]

private lemma lTensor_counit_words (w : List Bool) :
    LinearMap.lTensor Sh counitLinear (comulWords w) = basis w ⊗ₜ[ℚ] 1 := by
  induction w with
  | nil => simp [comulWords, ← one_def]
  | cons a w ih =>
    have h0 : ∀ t : Sh ⊗[ℚ] Sh,
        LinearMap.lTensor Sh counitLinear (TensorProduct.map (cons a) LinearMap.id t) =
          TensorProduct.map (cons a) LinearMap.id (LinearMap.lTensor Sh counitLinear t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul p q => simp
      | add t1 t2 ht1 ht2 => simp [ht1, ht2]
    simp [comulWords, h0, ih]

private instance instCoalgebraSh : Coalgebra ℚ Sh where
  comul := comulLinear
  counit := counitLinear
  coassoc := by
    apply lhom_ext; intro w
    simpa [comulLinear] using coassoc_words w
  rTensor_counit_comp_comul := by
    apply lhom_ext; intro w
    simpa [comulLinear, counitLinear] using rTensor_counit_words w
  lTensor_counit_comp_comul := by
    apply lhom_ext; intro w
    simpa [comulLinear, counitLinear] using lTensor_counit_words w

private lemma counit_mul_words (u v : List Bool) :
    counitLinear (basis u * basis v) = counitLinear (basis u) * counitLinear (basis v) := by
  cases u with
  | nil => simp [basis_nil, one_mul]
  | cons a u =>
    cases v with
    | nil => simp [basis_nil, mul_one]
    | cons b v =>
      have hc : ∀ x, counitLinear (cons a x) = 0 := fun x => by
        have : counitLinear.comp (cons a) = 0 := by apply lhom_ext; intro w; simp [counitLinear]
        simpa using LinearMap.congr_fun this x
      have hc2 : ∀ x, counitLinear (cons b x) = 0 := fun x => by
        have : counitLinear.comp (cons b) = 0 := by apply lhom_ext; intro w; simp [counitLinear]
        simpa using LinearMap.congr_fun this x
      simp [shuffleWords_cons_cons, hc, hc2]

private lemma comul_mul_words :
    ∀ (n : ℕ) (u v : List Bool), u.length + v.length = n →
      comulLinear (basis u * basis v) = comulLinear (basis u) * comulLinear (basis v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u v hlen
    cases u with
    | nil =>
      rw [basis_nil, one_mul, comulLinear_one, ← Algebra.TensorProduct.one_def, one_mul]
    | cons a u =>
      cases v with
      | nil =>
        rw [basis_nil, mul_one, comulLinear_one, ← Algebra.TensorProduct.one_def, mul_one]
      | cons b v =>
        have h1 : comulLinear (basis u * basis (b :: v)) =
            comulLinear (basis u) * comulLinear (basis (b :: v)) :=
          ih _ (by simp at hlen; simp; omega) u (b :: v) rfl
        have h2 : comulLinear (basis (a :: u) * basis v) =
            comulLinear (basis (a :: u)) * comulLinear (basis v) :=
          ih _ (by simp at hlen; simp; omega) (a :: u) v rfl
        have hl : comulLinear (basis (a :: u) * basis (b :: v)) =
            (1 : Sh) ⊗ₜ[ℚ] (basis (a :: u) * basis (b :: v)) +
              TensorProduct.map (cons a) LinearMap.id
                (comulLinear (basis u) * comulLinear (basis (b :: v))) +
              TensorProduct.map (cons b) LinearMap.id
                (comulLinear (basis (a :: u)) * comulLinear (basis v)) := by
          rw [basis_mul_basis, shuffleWords_cons_cons, map_add, comul_cons, comul_cons,
            ← basis_mul_basis u (b :: v), ← basis_mul_basis (a :: u) v, h1, h2]
          rw [add_add_add_comm ((1 : Sh) ⊗ₜ[ℚ] _), ← TensorProduct.tmul_add,
            ← cons_basis a u, ← cons_basis b v, ← cons_mul_cons a b (basis u) (basis v)]
          simp only [cons_basis]
          abel
        have hcross : ∀ s t : Sh ⊗[ℚ] Sh,
            TensorProduct.map (cons a) LinearMap.id s *
                TensorProduct.map (cons b) LinearMap.id t =
              TensorProduct.map (cons a) LinearMap.id
                  (s * TensorProduct.map (cons b) LinearMap.id t) +
                TensorProduct.map (cons b) LinearMap.id
                  (TensorProduct.map (cons a) LinearMap.id s * t) := by
          intro s t
          induction s using TensorProduct.induction_on with
          | zero => simp
          | tmul s1 s2 =>
            induction t using TensorProduct.induction_on with
            | zero => simp
            | tmul t1 t2 =>
              simp only [TensorProduct.map_tmul, LinearMap.id_apply,
                Algebra.TensorProduct.tmul_mul_tmul, cons_mul_cons]
              rw [TensorProduct.add_tmul]
            | add t1 t2 ht1 ht2 =>
              simp only [map_add, mul_add, ht1, ht2]
              abel
          | add s1 s2 hs1 hs2 =>
            simp only [map_add, add_mul, hs1, hs2]
            abel
        have hleft1 : ∀ (y : Sh) (t : Sh ⊗[ℚ] Sh),
            ((1 : Sh) ⊗ₜ[ℚ] y) * TensorProduct.map (cons b) LinearMap.id t =
              TensorProduct.map (cons b) LinearMap.id (((1 : Sh) ⊗ₜ[ℚ] y) * t) := by
          intro y t
          induction t using TensorProduct.induction_on with
          | zero => simp
          | tmul t1 t2 => simp [Algebra.TensorProduct.tmul_mul_tmul]
          | add t1 t2 ht1 ht2 => simp [mul_add, ht1, ht2]
        have hright1 : ∀ (s : Sh ⊗[ℚ] Sh) (y : Sh),
            TensorProduct.map (cons a) LinearMap.id s * ((1 : Sh) ⊗ₜ[ℚ] y) =
              TensorProduct.map (cons a) LinearMap.id (s * ((1 : Sh) ⊗ₜ[ℚ] y)) := by
          intro s y
          induction s using TensorProduct.induction_on with
          | zero => simp
          | tmul s1 s2 => simp [Algebra.TensorProduct.tmul_mul_tmul]
          | add s1 s2 hs1 hs2 => simp [add_mul, hs1, hs2]
        rw [hl]
        rw [← cons_basis a u, ← cons_basis b v, comul_cons, comul_cons]
        simp only [add_mul, mul_add]
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hleft1, hright1, hcross]
        simp only [map_add]
        abel

private instance instBialgebraSh : Bialgebra ℚ Sh where
  counit_one := by simp [CoalgebraStruct.counit]
  mul_compr₂_counit := by
    apply lhom_ext; intro u
    apply lhom_ext; intro v
    simpa [CoalgebraStruct.counit] using counit_mul_words u v
  comul_one := by
    simp [CoalgebraStruct.comul, Algebra.TensorProduct.one_def]
  mul_compr₂_comul := by
    apply lhom_ext; intro u
    apply lhom_ext; intro v
    simpa [CoalgebraStruct.comul, comulLinear, mul_def] using
      comul_mul_words (u.length + v.length) u v rfl

private def antipodeLinear : Sh →ₗ[ℚ] Sh :=
  lift (fun w => ((-1 : ℚ) ^ w.length) • basis w.reverse)

@[simp] private lemma antipode_basis (w : List Bool) :
    antipodeLinear (basis w) = ((-1 : ℚ) ^ w.length) • basis w.reverse :=
  lift_basis _ w

@[simp] private lemma antipode_one : antipodeLinear 1 = 1 := by
  simp [one_def]

private lemma counit_mul (x y : Sh) :
    counitLinear (x * y) = counitLinear x * counitLinear y := by
  have hy : ∀ u : List Bool, counitLinear (basis u * y) = counitLinear (basis u) * counitLinear y := by
    intro u
    by_cases hu : u = []
    · subst hu; simp [basis_nil, one_mul]
    · have hm : counitLinear.comp (mulLinear (basis u)) = 0 := by
        apply lhom_ext; intro v
        dsimp only [LinearMap.comp_apply, LinearMap.zero_apply]
        rw [← mul_def, counit_mul_words, counit_basis, if_neg hu, zero_mul]
      simpa [mul_def, hu] using LinearMap.congr_fun hm y
  have hm : counitLinear.comp (LinearMap.flip mulLinear y) = counitLinear y • counitLinear := by
    apply lhom_ext; intro u
    simpa [mul_def, smul_eq_mul] using hy u
  simpa [mul_def, smul_eq_mul, mul_comm] using LinearMap.congr_fun hm x

private def mulS : Sh →ₗ[ℚ] Sh :=
  LinearMap.mul' ℚ Sh ∘ₗ LinearMap.lTensor Sh antipodeLinear ∘ₗ comulLinear

private lemma counit_mulS_eq_zero {w : List Bool} (hw : w ≠ []) :
    counitLinear (mulS (basis w)) = 0 := by
  have h : counitLinear.comp mulS = counitLinear := by
    apply lhom_ext; intro u
    cases u with
    | nil => simp [mulS, basis_nil]
    | cons a u =>
      have hl : mulS (basis (a :: u)) = (1 : Sh) * antipodeLinear (basis (a :: u)) +
          LinearMap.mul' ℚ Sh (LinearMap.lTensor Sh antipodeLinear
            (TensorProduct.map (cons a) LinearMap.id (comulWords u))) := by
        simp [mulS, comulWords]
      dsimp only [LinearMap.comp_apply]
      rw [hl, map_add, one_mul, antipode_basis, map_smul, counit_basis]
      have hne : (a :: u).reverse ≠ [] := by simp
      simp only [hne, ↓reduceIte, smul_zero, zero_add]
      have h0 : ∀ t : Sh ⊗[ℚ] Sh,
          counitLinear (LinearMap.mul' ℚ Sh (LinearMap.lTensor Sh antipodeLinear
            (TensorProduct.map (cons a) LinearMap.id t))) = 0 := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul p q =>
          have hcp : counitLinear (cons a p) = 0 := by
            have : counitLinear.comp (cons a) = 0 := by
              apply lhom_ext; intro v; simp [counitLinear]
            simpa using LinearMap.congr_fun this p
          have hm : counitLinear (cons a p * antipodeLinear q) =
              counitLinear (cons a p) * counitLinear (antipodeLinear q) :=
            counit_mul (cons a p) (antipodeLinear q)
          simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.lTensor_tmul,
            LinearMap.mul'_apply]
          rw [hm, hcp, zero_mul]
        | add t1 t2 ht1 ht2 =>
          rw [map_add, map_add, map_add, map_add, ht1, ht2, add_zero]
      rw [h0 _, counit_basis]
      simp
  have hw_app := LinearMap.congr_fun h (basis w)
  dsimp only [LinearMap.comp_apply] at hw_app
  rw [hw_app, counit_basis]
  simp [hw]

private lemma comulWords_concat_snoc (u : List Bool) (b : Bool) :
    comulWords (u ++ [b]) = (basis (u ++ [b])) ⊗ₜ[ℚ] (1 : Sh) +
      TensorProduct.map LinearMap.id (snoc b) (comulWords u) := by
  induction u with
  | nil =>
    simp [comulWords]
    abel
  | cons a u ih =>
    simp only [List.cons_append, comulWords, ih, map_add]
    have hcomm : ∀ t : Sh ⊗[ℚ] Sh,
        TensorProduct.map (cons a) LinearMap.id (TensorProduct.map LinearMap.id (snoc b) t) =
          TensorProduct.map LinearMap.id (snoc b) (TensorProduct.map (cons a) LinearMap.id t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul p q => simp
      | add t1 t2 ht1 ht2 => simp [ht1, ht2]
    rw [hcomm]
    have h1 : TensorProduct.map (cons a) LinearMap.id ((basis (u ++ [b])) ⊗ₜ[ℚ] (1 : Sh)) =
        basis (a :: (u ++ [b])) ⊗ₜ[ℚ] (1 : Sh) := by
      simp [cons_basis]
    have h2 : TensorProduct.map LinearMap.id (snoc b) ((1 : Sh) ⊗ₜ[ℚ] basis (a :: u)) =
        (1 : Sh) ⊗ₜ[ℚ] basis (a :: (u ++ [b])) := by
      simp [snoc_basis]
    rw [h1, h2]
    abel

private lemma deriv_antipode_snoc (c b : Bool) (x : Sh) :
    deriv c (antipodeLinear (snoc b x)) = if c = b then -antipodeLinear x else 0 := by
  by_cases hcb : c = b
  · have h : (deriv c).comp (antipodeLinear.comp (snoc b)) = -antipodeLinear := by
      apply lhom_ext; intro v
      simp [deriv, hcb, pow_succ, mul_neg, neg_smul]
    simpa [hcb] using LinearMap.congr_fun h x
  · have h : (deriv c).comp (antipodeLinear.comp (snoc b)) = 0 := by
      apply lhom_ext; intro v
      simp [deriv, hcb]
    simpa [hcb] using LinearMap.congr_fun h x

private lemma deriv_mul_lTensor_antipode_snoc (c b : Bool) (t : Sh ⊗[ℚ] Sh) :
    deriv c (LinearMap.mul' ℚ Sh (LinearMap.lTensor Sh (antipodeLinear.comp (snoc b)) t)) =
      LinearMap.mul' ℚ Sh (LinearMap.lTensor Sh (antipodeLinear.comp (snoc b))
        (LinearMap.rTensor Sh (deriv c) t)) +
      (if c = b then -LinearMap.mul' ℚ Sh (LinearMap.lTensor Sh antipodeLinear t) else 0) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    simp only [LinearMap.lTensor_tmul, LinearMap.mul'_apply, deriv_mul, LinearMap.rTensor_tmul]
    have hd : deriv c ((antipodeLinear.comp (snoc b)) q) =
        if c = b then -antipodeLinear q else 0 :=
      deriv_antipode_snoc c b q
    rw [hd]
    by_cases hcb : c = b <;> simp [hcb]
  | add t1 t2 ht1 ht2 =>
    simp only [map_add, ht1, ht2]
    by_cases hcb : c = b <;> simp [hcb]; abel

private lemma mulS_snoc (b : Bool) (u : List Bool) :
    mulS (basis (u ++ [b])) = basis (u ++ [b]) +
      LinearMap.mul' ℚ Sh (LinearMap.lTensor Sh (antipodeLinear.comp (snoc b)) (comulWords u)) := by
  have h : LinearMap.lTensor Sh antipodeLinear (TensorProduct.map LinearMap.id (snoc b) (comulWords u)) =
      LinearMap.lTensor Sh (antipodeLinear.comp (snoc b)) (comulWords u) := by
    induction (comulWords u) using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp
    | add t1 t2 ht1 ht2 => simp [ht1, ht2]
  simp [mulS, comulWords_concat_snoc, h]

private lemma exists_snoc_of_ne_nil {α : Type*} :
    ∀ l : List α, l ≠ [] → ∃ m a, l = m ++ [a]
  | [], h => absurd rfl h
  | [a], _ => ⟨[], a, rfl⟩
  | a :: b :: l, _ =>
    let ⟨m, c, hm⟩ := exists_snoc_of_ne_nil (b :: l) (by simp)
    ⟨a :: m, c, by simp [hm]⟩

private lemma mulS_words_eq_zero :
    ∀ (n : ℕ) (w : List Bool), w.length = n → n ≠ 0 → mulS (basis w) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hlen hnz
    cases w with
    | nil => simp at hlen; omega
    | cons a u =>
      cases u with
      | nil =>
        simp [mulS, comulWords, antipode_basis]
      | cons d u' =>
        obtain ⟨m, b, hm⟩ := exists_snoc_of_ne_nil (d :: u') (by simp)
        have hsplit : a :: d :: u' = (a :: m) ++ [b] := by
          simp [hm]
        have hlen_m : (m ++ [b]).length < n := by
          have := congrArg List.length hm
          simp at hlen this; simp; omega
        have hlen_am : (a :: m).length < n := by
          have := congrArg List.length hm
          simp at hlen this; simp; omega
        have hm_zero : mulS (basis (m ++ [b])) = 0 :=
          ih (m ++ [b]).length hlen_m (m ++ [b]) rfl (by simp)
        have ham_zero : mulS (basis (a :: m)) = 0 :=
          ih (a :: m).length hlen_am (a :: m) rfl (by simp)
        have hc : counitLinear (mulS (basis (a :: d :: u'))) = 0 :=
          counit_mulS_eq_zero (by simp)
        have hderiv : ∀ c : Bool, deriv c (mulS (basis (a :: d :: u'))) = 0 := by
          intro c
          rw [hsplit, mulS_snoc b (a :: m), map_add, deriv_mul_lTensor_antipode_snoc]
          have hrt : LinearMap.rTensor Sh (deriv c) (comulWords (a :: m)) =
              if c = a then comulWords m else 0 := by
            simp only [comulWords, map_add, LinearMap.rTensor_tmul, deriv_one, TensorProduct.zero_tmul,
              zero_add]
            have hrm : ∀ t : Sh ⊗[ℚ] Sh,
                LinearMap.rTensor Sh (deriv c) (TensorProduct.map (cons a) LinearMap.id t) =
                  if c = a then t else 0 := by
              intro t
              induction t using TensorProduct.induction_on with
              | zero => simp
              | tmul p q =>
                simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.rTensor_tmul,
                  deriv_cons]
                split_ifs <;> simp
              | add t1 t2 ht1 ht2 =>
                simp only [map_add, ht1, ht2]
                split_ifs <;> simp
            exact hrm (comulWords m)
          have hdb : deriv c (basis ((a :: m) ++ [b])) =
              if c = a then basis (m ++ [b]) else 0 := by
            rw [List.cons_append, ← cons_basis a (m ++ [b]), deriv_cons]
          have hright : LinearMap.mul' ℚ Sh (LinearMap.lTensor Sh antipodeLinear (comulWords (a :: m))) =
              mulS (basis (a :: m)) := by
            simp [mulS]
          rw [hdb, hrt, hright, ham_zero]
          split_ifs with hca hcb
          · simp [← mulS_snoc b m, hm_zero]
          · simp [← mulS_snoc b m, hm_zero]
          · simp
          · simp
        exact eq_zero_of_counit_deriv hc (hderiv false) (hderiv true)

private def reverseLinear : Sh →ₗ[ℚ] Sh :=
  lift (fun w => basis w.reverse)

@[simp] private lemma reverseLinear_basis (w : List Bool) :
    reverseLinear (basis w) = basis w.reverse :=
  lift_basis _ w

@[simp] private lemma reverseLinear_one : reverseLinear 1 = 1 := by
  simpa [one_def] using reverseLinear_basis []

private lemma reverseLinear_involutive (x : Sh) : reverseLinear (reverseLinear x) = x := by
  have h : reverseLinear.comp reverseLinear = LinearMap.id := by
    apply lhom_ext; intro w; simp
  exact LinearMap.congr_fun h x

private lemma reverseLinear_snoc (a : Bool) (x : Sh) :
    reverseLinear (cons a x) = snoc a (reverseLinear x) := by
  have h : reverseLinear.comp (cons a) = (snoc a).comp reverseLinear := by
    apply lhom_ext; intro w; simp
  simpa using LinearMap.congr_fun h x

private lemma reverseLinear_mul_words :
    ∀ (n : ℕ) (u v : List Bool), u.length + v.length = n →
      reverseLinear (basis u * basis v) = reverseLinear (basis u) * reverseLinear (basis v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u v hlen
    cases u with
    | nil => simp [basis_nil, one_mul]
    | cons a u =>
      cases v with
      | nil => simp [basis_nil, mul_one]
      | cons b v =>
        have ih1 := ih _ (by simp at hlen; simp; omega) u (b :: v) rfl
        have ih2 := ih _ (by simp at hlen; simp; omega) (a :: u) v rfl
        rw [← cons_basis a u, ← cons_basis b v, cons_mul_cons, map_add, reverseLinear_snoc,
          reverseLinear_snoc, cons_basis, cons_basis, ih1, ih2, reverseLinear_basis,
          reverseLinear_basis]
        simp only [reverseLinear_basis, List.reverse_cons, ← snoc_basis]
        rw [snoc_mul_snoc]

private lemma reverseLinear_mul (x y : Sh) :
    reverseLinear (x * y) = reverseLinear x * reverseLinear y := by
  have h1 : ∀ u y', reverseLinear (basis u * y') = reverseLinear (basis u) * reverseLinear y' := by
    intro u y'
    have hmap : reverseLinear.comp (mulLinear (basis u)) =
        (mulLinear (reverseLinear (basis u))).comp reverseLinear := by
      apply lhom_ext; intro v; simpa [mul_def] using reverseLinear_mul_words _ u v rfl
    simpa [mul_def] using LinearMap.congr_fun hmap y'
  have hmap : reverseLinear.comp (LinearMap.flip mulLinear y) =
      (LinearMap.flip mulLinear (reverseLinear y)).comp reverseLinear := by
    apply lhom_ext; intro u; simpa [mul_def] using h1 u y
  simpa [mul_def] using LinearMap.congr_fun hmap x

private lemma comulWords_reverse (w : List Bool) :
    TensorProduct.map reverseLinear reverseLinear
        ((TensorProduct.comm ℚ Sh Sh : Sh ⊗[ℚ] Sh →ₗ[ℚ] Sh ⊗[ℚ] Sh) (comulWords w)) =
      comulWords w.reverse := by
  induction w with
  | nil => simp [comulWords]
  | cons a u ih =>
    simp only [comulWords, map_add, List.reverse_cons]
    have hcomm : ∀ t : Sh ⊗[ℚ] Sh,
        TensorProduct.map reverseLinear reverseLinear
            ((TensorProduct.comm ℚ Sh Sh : Sh ⊗[ℚ] Sh →ₗ[ℚ] Sh ⊗[ℚ] Sh)
              (TensorProduct.map (cons a) LinearMap.id t)) =
          TensorProduct.map LinearMap.id (snoc a)
            (TensorProduct.map reverseLinear reverseLinear
              ((TensorProduct.comm ℚ Sh Sh : Sh ⊗[ℚ] Sh →ₗ[ℚ] Sh ⊗[ℚ] Sh) t)) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul p q => simp [reverseLinear_snoc]
      | add t1 t2 ht1 ht2 =>
        rw [map_add, map_add, map_add, map_add, map_add, map_add, ht1, ht2]
    rw [hcomm, ih]
    have h1 : TensorProduct.map reverseLinear reverseLinear
        ((TensorProduct.comm ℚ Sh Sh : Sh ⊗[ℚ] Sh →ₗ[ℚ] Sh ⊗[ℚ] Sh)
          ((1 : Sh) ⊗ₜ[ℚ] basis (a :: u))) =
        basis (u.reverse ++ [a]) ⊗ₜ[ℚ] (1 : Sh) := by
      simp
    rw [h1, comulWords_concat_snoc]

private lemma mul_antipode_lTensor_eq :
    mulS = Algebra.linearMap ℚ Sh ∘ₗ counitLinear := by
  apply lhom_ext; intro w
  cases w with
  | nil => simp [mulS, basis_nil]
  | cons a u =>
    rw [mulS_words_eq_zero (a :: u).length (a :: u) rfl (by simp)]
    simp

private lemma mul_antipode_rTensor_eq :
    LinearMap.mul' ℚ Sh ∘ₗ LinearMap.rTensor Sh antipodeLinear ∘ₗ comulLinear =
      Algebra.linearMap ℚ Sh ∘ₗ counitLinear := by
  apply lhom_ext; intro w
  have hrev : reverseLinear (LinearMap.mul' ℚ Sh (LinearMap.rTensor Sh antipodeLinear
      (comulWords w))) = mulS (basis w.reverse) := by
    have ht : ∀ t : Sh ⊗[ℚ] Sh,
        reverseLinear (LinearMap.mul' ℚ Sh (LinearMap.rTensor Sh antipodeLinear t)) =
          LinearMap.mul' ℚ Sh (LinearMap.lTensor Sh antipodeLinear
            (TensorProduct.map reverseLinear reverseLinear
              ((TensorProduct.comm ℚ Sh Sh : Sh ⊗[ℚ] Sh →ₗ[ℚ] Sh ⊗[ℚ] Sh) t))) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul p q =>
        simp only [LinearMap.rTensor_tmul, LinearMap.mul'_apply, reverseLinear_mul,
          LinearEquiv.coe_coe, TensorProduct.comm_tmul, TensorProduct.map_tmul,
          LinearMap.lTensor_tmul]
        rw [mul_comm (reverseLinear (antipodeLinear p)) (reverseLinear q)]
        congr 1
        have hpa : reverseLinear (antipodeLinear p) = antipodeLinear (reverseLinear p) := by
          have : reverseLinear.comp antipodeLinear = antipodeLinear.comp reverseLinear := by
            apply lhom_ext; intro u; simp
          simpa using LinearMap.congr_fun this p
        exact hpa
      | add t1 t2 ht1 ht2 => simp [ht1, ht2]
    rw [ht (comulWords w), comulWords_reverse]
    simp [mulS]
  have hms := LinearMap.congr_fun mul_antipode_lTensor_eq (basis w.reverse)
  rw [hms] at hrev
  have h2 := congrArg reverseLinear hrev
  rw [reverseLinear_involutive] at h2
  cases w with
  | nil =>
    simpa [comulLinear, counitLinear, basis_nil] using h2
  | cons a u =>
    have hw : (a :: u).reverse ≠ [] := by simp
    simpa [comulLinear, counitLinear, hw] using h2

private instance instHopfAlgebraSh : HopfAlgebra ℚ Sh where
  antipode := antipodeLinear
  mul_antipode_rTensor_comul := mul_antipode_rTensor_eq
  mul_antipode_lTensor_comul := mul_antipode_lTensor_eq

/-! ### Part 1: `Sh` is connected -/

private lemma coeff_nil_cons (a : Bool) (p : Sh) : coeff [] (cons a p) = 0 := by
  have : (coeff []).comp (cons a) = 0 := by apply lhom_ext; intro v; simp
  simpa using LinearMap.congr_fun this p

private lemma coeff_cons_cons (c a : Bool) (w : List Bool) (p : Sh) :
    coeff (c :: w) (cons a p) = if c = a then coeff w p else 0 := by
  by_cases hca : c = a
  · have : (coeff (c :: w)).comp (cons a) = coeff w := by
      apply lhom_ext; intro v; simp [hca]
    simpa [hca] using LinearMap.congr_fun this p
  · have : (coeff (c :: w)).comp (cons a) = 0 := by
      apply lhom_ext; intro v; simp [hca, Ne.symm hca]
    simpa [hca] using LinearMap.congr_fun this p

private lemma lid_map_coeff_comulWords (w u : List Bool) :
    (TensorProduct.lid ℚ Sh) (TensorProduct.map (coeff w) LinearMap.id (comulWords u)) =
      if ∃ v, u = w ++ v then basis (u.drop w.length) else 0 := by
  induction u generalizing w with
  | nil =>
    simp only [comulWords, TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul,
      coeff_one]
    by_cases hw : w = []
    · subst hw; simp [basis_nil]
    · have hno : ¬ ∃ v, ([] : List Bool) = w ++ v := by
        rintro ⟨v, hv⟩; apply hw; exact (List.append_eq_nil_iff.mp hv.symm).1
      simp [hw, hno]
  | cons a u ih =>
    simp only [comulWords, map_add, TensorProduct.map_tmul, LinearMap.id_apply,
      TensorProduct.lid_tmul]
    have hcomp : ∀ (w' : List Bool) (t : Sh ⊗[ℚ] Sh),
        (TensorProduct.lid ℚ Sh) (TensorProduct.map (coeff w') LinearMap.id
          (TensorProduct.map (cons a) LinearMap.id t)) =
          match w' with
          | [] => 0
          | c :: w'' => if c = a then
              (TensorProduct.lid ℚ Sh) (TensorProduct.map (coeff w'') LinearMap.id t) else 0 := by
      intro w' t
      induction t using TensorProduct.induction_on with
      | zero => cases w' <;> simp
      | tmul p q =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul]
        cases w' with
        | nil => simp [coeff_nil_cons]
        | cons c w'' =>
          rw [coeff_cons_cons]
          by_cases hca : c = a <;> simp [hca]
      | add t1 t2 ht1 ht2 =>
        simp only [map_add, ht1, ht2]
        cases w' with
        | nil => simp
        | cons c w'' => by_cases hca : c = a <;> simp [hca]
    rw [hcomp w (comulWords u)]
    cases w with
    | nil =>
      simp
    | cons c w =>
      simp only [coeff_one, reduceCtorEq, ↓reduceIte, zero_smul, zero_add]
      by_cases hca : c = a
      · subst hca
        simp only [↓reduceIte, ih w]
        by_cases hex1 : ∃ v, u = w ++ v
        · have hex2 : ∃ v, c :: u = (c :: w) ++ v :=
            let ⟨v, hv⟩ := hex1; ⟨v, by simp [hv]⟩
          simp [hex1, hex2]
        · have hex2 : ¬ ∃ v, c :: u = (c :: w) ++ v := by
            rintro ⟨v, hv⟩; apply hex1; exact ⟨v, by simpa using hv⟩
          simp [hex1, hex2]
      · have hno : ¬ ∃ v, a :: u = (c :: w) ++ v := by
          rintro ⟨v, hv⟩
          simp only [List.cons_append, List.cons.injEq] at hv
          exact hca hv.1.symm
        simp [hca, Ne.symm hca]

private lemma connected_Sh : IsConnectedHopfAlgebra ℚ Sh := by
  intro C hsub hne
  have hne' : ∃ x : Sh, x ∈ C ∧ x ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    ext x
    simp only [Submodule.mem_bot]
    exact ⟨fun hx => h x hx, fun hx => hx ▸ C.zero_mem⟩
  obtain ⟨z, hzC, hz0⟩ := hne'
  have hsupp : z.toFinsupp.support.Nonempty := Finsupp.support_nonempty_iff.mpr (by
    intro h0; apply hz0; exact Sh.ext h0)
  obtain ⟨w, hwmem, hwmax⟩ := z.toFinsupp.support.exists_max_image List.length hsupp
  have hcom : Coalgebra.comul (R := ℚ) z ∈ LinearMap.range (TensorProduct.map C.subtype C.subtype) :=
    hsub z hzC
  obtain ⟨t, ht⟩ := hcom
  let proj : Sh ⊗[ℚ] Sh →ₗ[ℚ] Sh :=
    (TensorProduct.lid ℚ Sh).comp (TensorProduct.map (coeff w) LinearMap.id)
  have hproj_mem : ∀ t' : C ⊗[ℚ] C, proj (TensorProduct.map C.subtype C.subtype t') ∈ C := by
    intro t'
    induction t' using TensorProduct.induction_on with
    | zero => simp [C.zero_mem]
    | tmul a b =>
      simp only [proj, LinearMap.comp_apply, TensorProduct.map_tmul, Submodule.coe_subtype,
        LinearMap.id_apply, TensorProduct.lid_tmul]
      exact C.smul_mem _ b.2
    | add t1 t2 ht1 ht2 =>
      rw [map_add, map_add]
      exact C.add_mem ht1 ht2
  have hmemC : proj (Coalgebra.comul (R := ℚ) z) ∈ C := by
    rw [← ht]
    exact hproj_mem t
  have hval : proj (Coalgebra.comul (R := ℚ) z) = (z.toFinsupp w) • (1 : Sh) := by
    conv_lhs => rw [eq_finset_sum z]
    change proj (comulLinear (∑ u ∈ z.toFinsupp.support, coeff u z • basis u)) = _
    rw [map_sum, map_sum]
    have hterm : ∀ u ∈ z.toFinsupp.support,
        proj (comulLinear (coeff u z • basis u)) =
          if u = w then (z.toFinsupp w) • (1 : Sh) else 0 := by
      intro u hu
      rw [map_smul, comul_basis, map_smul]
      change coeff u z • (TensorProduct.lid ℚ Sh)
          (TensorProduct.map (coeff w) LinearMap.id (comulWords u)) = _
      rw [lid_map_coeff_comulWords w u]
      by_cases huw : u = w
      · subst huw
        have hex : ∃ v, u = u ++ v := ⟨[], by simp⟩
        simp [hex, basis_nil, coeff, Sh.toLinearEquiv]
      · by_cases hex : ∃ v, u = w ++ v
        · rcases hex with ⟨v, hv⟩
          have hlen := hwmax u hu
          have hlen2 := congrArg List.length hv
          simp at hlen2
          have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hv0
          simp at hv
          exact absurd hv huw
        · simp [huw, hex]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [hwmem]
  rw [hval] at hmemC
  have hzw : z.toFinsupp w ≠ 0 := Finsupp.mem_support_iff.mp hwmem
  simpa [hzw] using C.smul_mem (z.toFinsupp w)⁻¹ hmemC

/-! ### Part 2: Finite-dimensional primitive space -/

private lemma mul_coeff_comulWords (u v z : List Bool) :
    (LinearMap.mul' ℚ ℚ) (TensorProduct.map (coeff u) (coeff v) (comulWords z)) =
      if z = u ++ v then 1 else 0 := by
  induction z generalizing u v with
  | nil =>
    simp only [comulWords, TensorProduct.map_tmul, LinearMap.mul'_apply, coeff_one]
    by_cases hu : u = [] <;> by_cases hv : v = [] <;> simp [hu, hv, eq_comm]
  | cons a z ih =>
    simp only [comulWords, map_add, TensorProduct.map_tmul, LinearMap.mul'_apply]
    have hcomp : ∀ (u' v' : List Bool) (t : Sh ⊗[ℚ] Sh),
        (LinearMap.mul' ℚ ℚ) (TensorProduct.map (coeff u') (coeff v')
          (TensorProduct.map (cons a) LinearMap.id t)) =
          match u' with
          | [] => 0
          | c :: u'' => if c = a then
              (LinearMap.mul' ℚ ℚ) (TensorProduct.map (coeff u'') (coeff v') t) else 0 := by
      intro u' v' t
      induction t using TensorProduct.induction_on with
      | zero => cases u' <;> simp
      | tmul p q =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mul'_apply]
        cases u' with
        | nil => simp [coeff_nil_cons]
        | cons c u'' =>
          rw [coeff_cons_cons]
          by_cases hca : c = a <;> simp [hca]
      | add t1 t2 ht1 ht2 =>
        simp only [map_add, ht1, ht2]
        cases u' with
        | nil => simp
        | cons c u'' => by_cases hca : c = a <;> simp [hca]
    rw [hcomp u v (comulWords z)]
    cases u with
    | nil =>
      simp only [coeff_one, ↓reduceIte, one_mul, add_zero, List.nil_append]
      by_cases hv : v = a :: z
      · simp [hv]
      · simp [Ne.symm hv]
    | cons c u =>
      simp only [coeff_one, reduceCtorEq, ↓reduceIte, zero_mul, zero_add]
      by_cases hca : c = a
      · subst hca
        rw [ih u v]
        by_cases hz : z = u ++ v <;> simp [hz]
      · have hne2 : ¬ (a :: z = (c :: u) ++ v) := by
          intro h; simp only [List.cons_append, List.cons.injEq] at h; exact hca h.1.symm
        simp [hca, Ne.symm hca]

private lemma mul_coeff_comul (u v : List Bool) (x : Sh) :
    (LinearMap.mul' ℚ ℚ) (TensorProduct.map (coeff u) (coeff v) (Coalgebra.comul (R := ℚ) x)) =
      coeff (u ++ v) x := by
  have h : (LinearMap.mul' ℚ ℚ).comp ((TensorProduct.map (coeff u) (coeff v)).comp
      (Coalgebra.comul (R := ℚ))) = coeff (u ++ v) := by
    apply lhom_ext; intro z
    change (LinearMap.mul' ℚ ℚ) (TensorProduct.map (coeff u) (coeff v) (comulLinear (basis z))) = _
    rw [comul_basis, mul_coeff_comulWords u v z, coeff_basis]
  exact LinearMap.congr_fun h x

private lemma finiteDimensional_primitiveSpace_Sh :
    FiniteDimensional ℚ (primitiveSpace ℚ Sh) := by
  let P : Submodule ℚ Sh := Submodule.span ℚ {basis [false], basis [true]}
  have hle : primitiveSpace ℚ Sh ≤ P := by
    intro x hx
    change Coalgebra.comul (R := ℚ) x = x ⊗ₜ[ℚ] (1 : Sh) + (1 : Sh) ⊗ₜ[ℚ] x at hx
    have h0 : coeff [] x = 0 := by
      have hm := congrArg ((LinearMap.mul' ℚ ℚ).comp (TensorProduct.map (coeff []) (coeff []))) hx
      rw [LinearMap.comp_apply, mul_coeff_comul [] [] x] at hm
      simp only [List.nil_append, LinearMap.comp_apply, map_add, TensorProduct.map_tmul,
        LinearMap.mul'_apply, coeff_one, ↓reduceIte, mul_one, one_mul] at hm
      linarith
    have hge2 : ∀ (a : Bool) (b : Bool) (t : List Bool), coeff (a :: b :: t) x = 0 := by
      intro a b t
      have hm := congrArg
        ((LinearMap.mul' ℚ ℚ).comp (TensorProduct.map (coeff [a]) (coeff (b :: t)))) hx
      rw [LinearMap.comp_apply, mul_coeff_comul [a] (b :: t) x] at hm
      simp only [List.singleton_append, LinearMap.comp_apply, map_add, TensorProduct.map_tmul,
        LinearMap.mul'_apply, coeff_one, reduceCtorEq, ↓reduceIte, mul_zero, zero_mul,
        add_zero] at hm
      exact hm
    have hx_eq : x = (coeff [false] x) • basis [false] + (coeff [true] x) • basis [true] := by
      apply ext_coeff
      intro w
      rw [map_add, map_smul, map_smul, coeff_basis, coeff_basis]
      cases w with
      | nil => simp [h0]
      | cons a t =>
        cases t with
        | nil =>
          cases a <;> simp
        | cons b t' =>
          simp [hge2 a b t']
    rw [hx_eq]
    exact P.add_mem (P.smul_mem _ (Submodule.subset_span (by simp)))
      (P.smul_mem _ (Submodule.subset_span (by simp)))
  have : FiniteDimensional ℚ P :=
    FiniteDimensional.span_of_finite ℚ (Set.toFinite _)
  exact Submodule.finiteDimensional_of_le hle

/-! ### Part 3: Algebraic independence and infinite Gelfand–Kirillov dimension -/

private def genWord (i : ℕ) : List Bool := List.replicate i false ++ [true]

private def gen (i : ℕ) : Sh := basis (genWord i)

private lemma deriv_true_gen (i : ℕ) :
    deriv true (gen i) = if i = 0 then 1 else 0 := by
  cases i with
  | zero => simp [gen, genWord, deriv, basis_nil]
  | succ i => simp [gen, genWord, List.replicate_succ, deriv]

private lemma deriv_false_gen (i : ℕ) :
    deriv false (gen i) = match i with | 0 => 0 | j + 1 => gen j := by
  cases i with
  | zero => simp [gen, genWord, deriv]
  | succ i => simp [gen, genWord, List.replicate_succ, deriv]

private def polyAlgHom (d : ℕ) : MvPolynomial (Fin (d + 1)) ℚ →ₐ[ℚ] Sh :=
  MvPolynomial.aeval (fun i => gen i.val)

private def shiftVar {d : ℕ} (p : MvPolynomial (Fin (d + 1)) ℚ) :
    MvPolynomial (Fin (d + 1)) ℚ :=
  ∑ i : Fin (d + 1),
    if h : i.val = 0 then 0
    else MvPolynomial.X ⟨i.val - 1, by omega⟩ * MvPolynomial.pderiv i p

private lemma deriv_true_polyAlgHom (d : ℕ) (p : MvPolynomial (Fin (d + 1)) ℚ) :
    deriv true (polyAlgHom d p) = polyAlgHom d (MvPolynomial.pderiv 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [polyAlgHom, MvPolynomial.aeval_C, MvPolynomial.pderiv_C, map_zero]
    rw [Algebra.algebraMap_eq_smul_one, map_smul, deriv_one, smul_zero]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, deriv_mul, hp, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply,
      map_add, map_mul, map_mul]
    congr 2
    simp only [polyAlgHom, MvPolynomial.aeval_X, deriv_true_gen]
    by_cases hi : i = 0
    · subst hi; simp
    · have hiv : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [hi, hiv]

private lemma deriv_false_polyAlgHom (d : ℕ) (p : MvPolynomial (Fin (d + 1)) ℚ) :
    deriv false (polyAlgHom d p) = polyAlgHom d (shiftVar p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [polyAlgHom, MvPolynomial.aeval_C, shiftVar, MvPolynomial.pderiv_C, mul_zero,
      dite_eq_ite, ite_self, Finset.sum_const_zero, map_zero]
    rw [Algebra.algebraMap_eq_smul_one, map_smul, deriv_one, smul_zero]
  | add p q hp hq =>
    have hs : shiftVar (p + q) = shiftVar p + shiftVar q := by
      simp only [shiftVar, map_add, mul_add]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [map_add, map_add, hp, hq, hs, map_add]
  | mul_X p i hp =>
    have hs : shiftVar (p * MvPolynomial.X i) =
        shiftVar p * MvPolynomial.X i +
          p * (if h : i.val = 0 then 0 else MvPolynomial.X ⟨i.val - 1, by omega⟩) := by
      simp only [shiftVar, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply,
        Finset.sum_mul]
      have hsplit : (∑ j : Fin (d + 1),
          if hj : j.val = 0 then 0
          else MvPolynomial.X ⟨j.val - 1, by omega⟩ *
            (MvPolynomial.pderiv j p * MvPolynomial.X i + p * (if i = j then 1 else 0))) =
          (∑ j : Fin (d + 1),
            (if hj : j.val = 0 then 0
            else MvPolynomial.X ⟨j.val - 1, by omega⟩ * MvPolynomial.pderiv j p) *
              MvPolynomial.X i) +
          (∑ j : Fin (d + 1),
            if hj : j.val = 0 then 0
            else MvPolynomial.X ⟨j.val - 1, by omega⟩ * (p * (if i = j then 1 else 0))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      rw [hsplit]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, mul_one]
        by_cases hi0 : i.val = 0 <;> simp [hi0, mul_comm]
      · intro j _ hji
        simp only [hji.symm, ↓reduceIte, mul_zero]
        by_cases hj0 : j.val = 0 <;> simp [hj0]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [map_mul, deriv_mul, hp, hs, map_add, map_mul, map_mul]
    congr 1
    simp only [polyAlgHom, MvPolynomial.aeval_X]
    rw [deriv_false_gen]
    by_cases hi0 : i.val = 0
    · simp [hi0]
    · rcases Nat.exists_eq_succ_of_ne_zero hi0 with ⟨m, hm⟩
      simp [hi0, hm]

private lemma pderiv_eq_zero_iff_support {d : ℕ} {p : MvPolynomial (Fin (d + 1)) ℚ}
    {i : Fin (d + 1)} :
    MvPolynomial.pderiv i p = 0 ↔ ∀ m ∈ p.support, m i = 0 := by
  constructor
  · intro hz m hm
    by_contra hmi
    have hmi_pos : 0 < m i := Nat.pos_of_ne_zero hmi
    let m' : Fin (d + 1) →₀ ℕ := m - Finsupp.single i 1
    have hm_eq : m' + Finsupp.single i 1 = m := by
      ext j
      simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte]; omega
      · simp [hji, Ne.symm hji]
    have hc := congrArg (fun f => MvPolynomial.coeff m' f) hz
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero] at hc
    have hmi_eq : m' i + 1 = m i := by
      have := congrArg (fun f => f i) hm_eq
      simpa using this
    have hmi_q_eq : ((m' i : ℚ) + 1) = (m i : ℚ) := by exact_mod_cast hmi_eq
    rw [hm_eq, hmi_q_eq] at hc
    have hm_nz : MvPolynomial.coeff m p ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have hmi_q : (m i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hmi
    exact (mul_ne_zero hm_nz hmi_q) hc
  · intro h
    ext m
    simp only [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero]
    by_cases hm : m + Finsupp.single i 1 ∈ p.support
    · have h0 := h _ hm
      simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte] at h0
      omega
    · simp [MvPolynomial.notMem_support_iff.mp hm]

private lemma pderiv_pderiv_eq_zero {d : ℕ} {p : MvPolynomial (Fin (d + 1)) ℚ}
    {k j : Fin (d + 1)} (hk : MvPolynomial.pderiv k p = 0) :
    MvPolynomial.pderiv k (MvPolynomial.pderiv j p) = 0 := by
  rw [pderiv_eq_zero_iff_support] at hk ⊢
  intro m hm
  have hm' : m + Finsupp.single j 1 ∈ p.support := by
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    intro h0
    apply hm
    simp [MvPolynomial.coeff_pderiv, h0]
  have h0 := hk _ hm'
  simp only [Finsupp.add_apply, Finsupp.single_apply] at h0
  by_cases hkj : j = k
  · subst hkj; simp at h0
  · simp [hkj] at h0; exact h0

private lemma totalDegree_eq_zero_of_forall_pderiv {d : ℕ} {p : MvPolynomial (Fin (d + 1)) ℚ}
    (h : ∀ i : Fin (d + 1), MvPolynomial.pderiv i p = 0) :
    p.totalDegree = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro m hm
  have hm0 : ∀ i, m i = 0 := fun i => pderiv_eq_zero_iff_support.mp (h i) m hm
  simp [Finsupp.sum, hm0]

private lemma pderiv_shiftVar_of_lt {d : ℕ} {p : MvPolynomial (Fin (d + 1)) ℚ}
    {k : Fin (d + 1)} (hk0 : k.val ≠ 0)
    (hmin : ∀ j : Fin (d + 1), j.val < k.val → MvPolynomial.pderiv j p = 0) :
    MvPolynomial.pderiv ⟨k.val - 1, by omega⟩ (shiftVar p) = MvPolynomial.pderiv k p := by
  let km1 : Fin (d + 1) := ⟨k.val - 1, by omega⟩
  have h1 : ∀ j : Fin (d + 1),
      MvPolynomial.pderiv km1 (if hj : j.val = 0 then (0 : MvPolynomial (Fin (d + 1)) ℚ)
        else MvPolynomial.X ⟨j.val - 1, by omega⟩ * MvPolynomial.pderiv j p) =
        if j = k then MvPolynomial.pderiv k p else 0 := by
    intro j
    by_cases hj0 : j.val = 0
    · by_cases hjk : j = k
      · subst hjk; exact absurd hj0 hk0
      · simp [hj0, hjk]
    · by_cases hjk : j = k
      · subst hjk
        simp only [dif_neg hj0, ↓reduceIte]
        have hkm1_eq : (⟨j.val - 1, by omega⟩ : Fin (d + 1)) = km1 := rfl
        have hlt_km1 : km1.val < j.val := by dsimp [km1]; omega
        rw [hkm1_eq, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul,
          pderiv_pderiv_eq_zero (hmin km1 hlt_km1), mul_zero, add_zero]
      · simp only [dif_neg hj0, hjk, ↓reduceIte]
        by_cases hlt : j.val < k.val
        · rw [hmin j hlt, mul_zero, map_zero]
        · have hgt : k.val < j.val := by
            have hne : j.val ≠ k.val := fun h => hjk (Fin.ext h)
            omega
          let jm1 : Fin (d + 1) := ⟨j.val - 1, by omega⟩
          have hne_idx : km1 ≠ jm1 := by
            intro h
            have hval := congrArg Fin.val h
            dsimp [km1, jm1] at hval
            omega
          have hlt_km1 : km1.val < k.val := by dsimp [km1]; omega
          change MvPolynomial.pderiv km1 (MvPolynomial.X jm1 * MvPolynomial.pderiv j p) = 0
          rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne hne_idx.symm, zero_mul,
            zero_add, pderiv_pderiv_eq_zero (hmin km1 hlt_km1), mul_zero]
  simp only [shiftVar, map_sum]
  rw [Finset.sum_congr rfl (fun j _ => h1 j)]
  simp

private lemma totalDegree_pderiv_lt {d : ℕ} (i : Fin (d + 1))
    {p : MvPolynomial (Fin (d + 1)) ℚ} (hp : MvPolynomial.pderiv i p ≠ 0) :
    (MvPolynomial.pderiv i p).totalDegree < p.totalDegree := by
  classical
  have hsupp : (MvPolynomial.pderiv i p).support.Nonempty :=
    MvPolynomial.support_nonempty.mpr hp
  obtain ⟨m0, hm0, hdeg0⟩ := Finset.exists_mem_eq_sup _ hsupp (fun s : Fin (d + 1) →₀ ℕ => s.sum fun _ e => e)
  have hmem : m0 + Finsupp.single i 1 ∈ p.support := by
    rw [MvPolynomial.mem_support_iff] at hm0 ⊢
    intro h0
    apply hm0
    simp [MvPolynomial.coeff_pderiv, h0]
  have hle : (m0 + Finsupp.single i 1).sum (fun _ e => e) ≤ p.totalDegree :=
    MvPolynomial.le_totalDegree hmem
  have hsum : (m0 + Finsupp.single i 1).sum (fun _ e => e) =
      (m0.sum fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  change (MvPolynomial.pderiv i p).support.sup (fun s => s.sum fun _ e => e) < p.totalDegree
  omega

private lemma totalDegree_finsetSum_le {d : ℕ} (s : Finset (Fin (d + 1)))
    (f : Fin (d + 1) → MvPolynomial (Fin (d + 1)) ℚ) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup (fun i => (f i).totalDegree) := by
  induction s using Finset.induction with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.sum_insert his, Finset.sup_insert]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (le_max_left _ _) (ih.trans (le_max_right _ _)))

private lemma totalDegree_shiftVar_le {d : ℕ} (p : MvPolynomial (Fin (d + 1)) ℚ) :
    (shiftVar p).totalDegree ≤ p.totalDegree := by
  refine (totalDegree_finsetSum_le (d := d) Finset.univ _).trans ?_
  rw [Finset.sup_le_iff]
  intro i _
  by_cases hi0 : i.val = 0
  · simp [hi0]
  · simp only [dif_neg hi0]
    by_cases hp : MvPolynomial.pderiv i p = 0
    · simp [hp]
    · have h1 : (MvPolynomial.X (R := ℚ) (⟨i.val - 1, by omega⟩ : Fin (d + 1)) *
          MvPolynomial.pderiv i p).totalDegree ≤ 1 + (MvPolynomial.pderiv i p).totalDegree := by
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        simp [MvPolynomial.totalDegree_X]
      have h2 := totalDegree_pderiv_lt i hp
      omega

private lemma polyAlgHom_injective (d : ℕ) : Function.Injective (polyAlgHom d) := by
  classical
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  by_contra hbad
  push Not at hbad
  let S_bad : Set ℕ := {deg : ℕ | ∃ p : MvPolynomial (Fin (d + 1)) ℚ,
      p ≠ 0 ∧ polyAlgHom d p = 0 ∧ p.totalDegree = deg}
  have hne : S_bad.Nonempty := by
    obtain ⟨p, hpz, hp0⟩ := hbad
    exact ⟨p.totalDegree, p, hp0, hpz, rfl⟩
  let d0 := Nat.find hne
  have hd0_spec := Nat.find_spec hne
  have hd0_pos : 0 < d0 := by
    by_contra h0
    have hd00 : d0 = 0 := by omega
    obtain ⟨p, hp0, hpz, hdeg⟩ := hd0_spec
    change p.totalDegree = d0 at hdeg
    rw [hd00] at hdeg
    have hc_eq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg
    let c := MvPolynomial.coeff 0 p
    change p = MvPolynomial.C c at hc_eq
    rw [hc_eq] at hp0 hpz
    have hc : c ≠ 0 := by simpa using hp0
    have hz : polyAlgHom d (MvPolynomial.C c) = c • (1 : Sh) := by
      simp [polyAlgHom, Algebra.algebraMap_eq_smul_one]
    rw [hz] at hpz
    have h10 : (c • (1 : Sh)).toFinsupp [] = 0 := by rw [hpz]; rfl
    simp [one_def, basis] at h10
    exact hc h10
  let V_bad : Set ℕ := {k : ℕ | ∃ p : MvPolynomial (Fin (d + 1)) ℚ,
      p ≠ 0 ∧ polyAlgHom d p = 0 ∧ p.totalDegree = d0 ∧
      ∃ hk : k < d + 1, MvPolynomial.pderiv (⟨k, hk⟩ : Fin (d + 1)) p ≠ 0}
  have hVne : V_bad.Nonempty := by
    obtain ⟨p, hp0, hpz, hdeg⟩ := hd0_spec
    have hex : ∃ k : Fin (d + 1), MvPolynomial.pderiv k p ≠ 0 := by
      by_contra hnv
      push Not at hnv
      have hdeg0 : p.totalDegree = 0 := totalDegree_eq_zero_of_forall_pderiv hnv
      change p.totalDegree = d0 at hdeg
      omega
    obtain ⟨k, hk⟩ := hex
    exact ⟨k.val, p, hp0, hpz, hdeg, k.isLt, hk⟩
  let k0 := Nat.find hVne
  obtain ⟨p, hp0, hpz, hdeg, hk0, hk_deriv⟩ := Nat.find_spec hVne
  let kfin : Fin (d + 1) := ⟨k0, hk0⟩
  by_cases hkzero : k0 = 0
  · have hkfin0 : kfin = 0 := Fin.ext hkzero
    change MvPolynomial.pderiv kfin p ≠ 0 at hk_deriv
    rw [hkfin0] at hk_deriv
    have hpdz : polyAlgHom d (MvPolynomial.pderiv 0 p) = 0 := by
      rw [← deriv_true_polyAlgHom, hpz, map_zero]
    have hlt : (MvPolynomial.pderiv 0 p).totalDegree < d0 := by
      change p.totalDegree = d0 at hdeg
      rw [← hdeg]
      exact totalDegree_pderiv_lt 0 hk_deriv
    exact Nat.find_min hne hlt ⟨MvPolynomial.pderiv 0 p, hk_deriv, hpdz, rfl⟩
  · have hmin : ∀ j : Fin (d + 1), j.val < k0 → MvPolynomial.pderiv j p = 0 := by
      intro j hj
      by_contra hjnz
      exact Nat.find_min hVne hj ⟨p, hp0, hpz, hdeg, j.isLt, hjnz⟩
    let q := shiftVar p
    let km1 : Fin (d + 1) := ⟨k0 - 1, by omega⟩
    have hqd : MvPolynomial.pderiv km1 q = MvPolynomial.pderiv kfin p :=
      pderiv_shiftVar_of_lt (k := kfin) hkzero hmin
    have hqd_nz : MvPolynomial.pderiv km1 q ≠ 0 := hqd ▸ hk_deriv
    have hq_nz : q ≠ 0 := fun hq0 => hqd_nz (by simp [hq0])
    have hqz : polyAlgHom d q = 0 := by
      rw [← deriv_false_polyAlgHom, hpz, map_zero]
    have hq_deg_le : q.totalDegree ≤ d0 := (totalDegree_shiftVar_le p).trans_eq hdeg
    have hq_deg_ge : d0 ≤ q.totalDegree := by
      by_contra hlt
      rw [not_le] at hlt
      exact Nat.find_min hne hlt ⟨q, hq_nz, hqz, rfl⟩
    have hq_deg : q.totalDegree = d0 := le_antisymm hq_deg_le hq_deg_ge
    exact Nat.find_min hVne (by omega : k0 - 1 < k0) ⟨q, hq_nz, hqz, hq_deg, km1.isLt, hqd_nz⟩

private lemma shuffleWords_length (u v w : List Bool)
    (hw : w ∈ (basis u * basis v).toFinsupp.support) : w.length = u.length + v.length := by
  induction hn : u.length + v.length using Nat.strong_induction_on generalizing u v w with
  | h n ih =>
    cases u with
    | nil =>
      rw [basis_nil, one_mul, support_basis, Finset.mem_singleton] at hw
      subst hw; simp [← hn]
    | cons a u =>
      cases v with
      | nil =>
        rw [basis_nil, mul_one, support_basis, Finset.mem_singleton] at hw
        subst hw; simp [← hn]
      | cons b v =>
        rw [← cons_basis a u, ← cons_basis b v, cons_mul_cons, cons_basis, cons_basis] at hw
        have hsub := Finsupp.support_add hw
        rcases Finset.mem_union.mp hsub with hw1 | hw2
        · have hsum : cons a (basis u * basis (b :: v)) =
              ∑ r ∈ (basis u * basis (b :: v)).toFinsupp.support,
                coeff r (basis u * basis (b :: v)) • basis (a :: r) := by
            conv_lhs => rw [eq_finset_sum (basis u * basis (b :: v))]
            simp [map_sum, map_smul, cons_basis]
          rw [hsum, toFinsupp_finsetSum] at hw1
          obtain ⟨r, hr, hwr⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw1)
          have h1 := Finsupp.support_smul.subset hwr
          simp only [support_basis, Finset.coe_singleton, Set.mem_singleton_iff] at h1
          have hlen := ih _ (by simp at hn; simp; omega) u (b :: v) r hr rfl
          subst h1
          simp only [List.length_cons] at hn hlen ⊢
          omega
        · have hsum : cons b (basis (a :: u) * basis v) =
              ∑ r ∈ (basis (a :: u) * basis v).toFinsupp.support,
                coeff r (basis (a :: u) * basis v) • basis (b :: r) := by
            conv_lhs => rw [eq_finset_sum (basis (a :: u) * basis v)]
            simp [map_sum, map_smul, cons_basis]
          rw [hsum, toFinsupp_finsetSum] at hw2
          obtain ⟨r, hr, hwr⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw2)
          have h1 := Finsupp.support_smul.subset hwr
          simp only [support_basis, Finset.coe_singleton, Set.mem_singleton_iff] at h1
          have hlen := ih _ (by simp at hn; simp; omega) (a :: u) v r hr rfl
          subst h1
          simp only [List.length_cons] at hn hlen ⊢
          omega

private lemma mul_length_le {L1 L2 : ℕ} {x y : Sh}
    (hx : ∀ w ∈ x.toFinsupp.support, w.length ≤ L1)
    (hy : ∀ w ∈ y.toFinsupp.support, w.length ≤ L2) :
    ∀ w ∈ (x * y).toFinsupp.support, w.length ≤ L1 + L2 := by
  intro w hw
  conv_lhs at hw =>
    rw [eq_finset_sum x, eq_finset_sum y, Finset.sum_mul]
  rw [toFinsupp_finsetSum] at hw
  obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
  rw [Finset.mul_sum, toFinsupp_finsetSum] at hwu
  obtain ⟨v, hv, hwuv⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hwu)
  rw [smul_mul_assoc, mul_smul_comm] at hwuv
  have h3 := Finsupp.support_smul.subset (Finsupp.support_smul.subset hwuv)
  have hlen := shuffleWords_length u v w h3
  have hlu := hx u hu
  have hlv := hy v hv
  omega

private def wordsUpTo : ℕ → Finset (List Bool)
  | 0 => {[]}
  | m + 1 => insert [] ((wordsUpTo m).image (false :: ·) ∪ (wordsUpTo m).image (true :: ·))

private lemma mem_wordsUpTo {w : List Bool} {m : ℕ} (hm : w.length ≤ m) :
    w ∈ wordsUpTo m := by
  induction m generalizing w with
  | zero =>
    have : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hm)
    subst this; simp [wordsUpTo]
  | succ m ih =>
    cases w with
    | nil => simp [wordsUpTo]
    | cons a w =>
      simp only [wordsUpTo, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      right
      have hwm : w.length ≤ m := by simp at hm; omega
      cases a
      · left; exact ⟨w, ih hwm, rfl⟩
      · right; exact ⟨w, ih hwm, rfl⟩

private lemma finiteDimensional_wordSpan (d n : ℕ) :
    FiniteDimensional ℚ (wordSpan ℚ ((Finset.range (d + 1)).image gen) n) := by
  let S := (Finset.range (d + 1)).image gen
  let B := (wordsUpTo (n * (d + 1))).image basis
  have hgen_len : ∀ a ∈ S, ∀ w ∈ a.toFinsupp.support, w.length ≤ d + 1 := by
    intro a ha w hw
    rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
    have hi' : i < d + 1 := Finset.mem_range.mp hi
    dsimp only [gen] at hw
    rw [support_basis, Finset.mem_singleton] at hw
    subst hw
    simp [genWord]
    omega
  have hprod_len : ∀ l : List Sh, l.length ≤ n → (∀ a ∈ l, a ∈ S) →
      ∀ w ∈ l.prod.toFinsupp.support, w.length ≤ n * (d + 1) := by
    intro l
    induction l generalizing n with
    | nil =>
      intro _ _ w hw
      rw [List.prod_nil, ← basis_nil, support_basis, Finset.mem_singleton] at hw
      subst hw; simp
    | cons a l ih =>
      intro hl ha w hw
      cases n with
      | zero => simp at hl
      | succ m =>
        have hm : l.length ≤ m := by simp at hl; omega
        have haS : a ∈ S := ha a List.mem_cons_self
        have hlS : ∀ x ∈ l, x ∈ S := fun x hx => ha x (List.mem_cons_of_mem _ hx)
        rw [List.prod_cons] at hw
        have hmul := mul_length_le (hgen_len a haS) (ih m hm hlS) w hw
        have : d + 1 + m * (d + 1) = (m + 1) * (d + 1) := by ring
        omega
  have hle : wordSpan ℚ S n ≤ Submodule.span ℚ (B : Set Sh) := by
    apply Submodule.span_le.mpr
    rintro x ⟨l, hl, ha, rfl⟩
    rw [eq_finset_sum l.prod]
    apply Submodule.sum_mem
    intro w hw
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (mem_wordsUpTo (hprod_len l hl ha w hw)))
  have hfinB : FiniteDimensional ℚ (Submodule.span ℚ (B : Set Sh)) :=
    FiniteDimensional.span_of_finite ℚ B.finite_toSet
  exact Submodule.finiteDimensional_of_le hle

private lemma prod_mem_wordSpan {d : ℕ} {S : Finset Sh}
    (hS : S = (Finset.range (d + 1)).image gen)
    (s : Finset (Fin (d + 1))) (e : Fin (d + 1) → ℕ) :
    ∃ l : List Sh, l.length = ∑ i ∈ s, e i ∧ (∀ a ∈ l, a ∈ S) ∧
      l.prod = ∏ i ∈ s, (gen i.val) ^ (e i) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨[], by simp⟩
  | insert i s his ih =>
    obtain ⟨l, hlen, ha, hprod⟩ := ih
    let li := List.replicate (e i) (gen i.val)
    refine ⟨li ++ l, ?_, ?_, ?_⟩
    · simp [li, hlen, Finset.sum_insert his]
    · intro a ha'
      rcases List.mem_append.mp ha' with h1 | h2
      · rw [List.mem_replicate.mp h1 |>.2]
        rw [hS]
        exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr i.isLt)
      · exact ha a h2
    · rw [List.prod_append, hprod, Finset.prod_insert his]
      simp [li, List.prod_replicate]

private lemma hasInfiniteGKDim_Sh : HasInfiniteGKDim ℚ Sh := by
  intro d
  let S : Finset Sh := (Finset.range (d + 1)).image gen
  refine ⟨S, fun C => ?_⟩
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((max C 0 + 1) * ((d + 1 : ℝ) ^ (d + 1)))
  refine ⟨max N0 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N0 1).trans hn
  have hn_gt : (max C 0 + 1) * ((d + 1 : ℝ) ^ (d + 1)) < (n : ℝ) :=
    lt_of_lt_of_le hN0 (Nat.cast_le.mpr ((le_max_left N0 1).trans hn))
  let r : ℕ := n / (d + 1)
  let I := Fin (d + 1) → Fin (r + 1)
  let monom : I → Sh := fun e => ∏ i : Fin (d + 1), (gen i.val) ^ (e i).val
  have hmem : ∀ e : I, monom e ∈ wordSpan ℚ S n := by
    intro e
    obtain ⟨l, hlen, hlS, hlprod⟩ := prod_mem_wordSpan rfl Finset.univ (fun i => (e i).val)
    have hsum_le : ∑ i : Fin (d + 1), (e i).val ≤ n := by
      calc ∑ i : Fin (d + 1), (e i).val
          ≤ ∑ _i : Fin (d + 1), r := Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (e i).isLt
        _ = (d + 1) * r := by simp
        _ ≤ n := Nat.mul_div_le n (d + 1)
    exact Submodule.subset_span ⟨l, hlen ▸ hsum_le, hlS, hlprod.symm⟩
  let toExp : I → (Fin (d + 1) →₀ ℕ) := fun e =>
    Finsupp.equivFunOnFinite.symm (fun i => (e i).val)
  have htoExp_inj : Function.Injective toExp := by
    intro e1 e2 he
    ext i
    have := congrArg (fun f => f i) (Finsupp.equivFunOnFinite.symm.injective he)
    exact this
  have hmonom_eq : ∀ e : I, monom e = polyAlgHom d (MvPolynomial.monomial (toExp e) 1) := by
    intro e
    simp only [polyAlgHom, MvPolynomial.aeval_monomial, map_one, one_mul, monom]
    rw [Finsupp.prod_fintype _ _ (fun _ => by simp)]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [toExp]
  have hlin_mv : LinearIndependent ℚ (fun e : I => MvPolynomial.monomial (toExp e) (1 : ℚ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc e0
    have hcoeff := congrArg (MvPolynomial.coeff (toExp e0)) hc
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero] at hcoeff
    have hsingle : (∑ x : I, c x * if toExp x = toExp e0 then (1 : ℚ) else 0) = c e0 := by
      rw [Finset.sum_eq_single e0]
      · simp
      · intro x _ hne
        have : toExp x ≠ toExp e0 := fun heq => hne (htoExp_inj heq)
        simp [this]
      · intro he; exact absurd (Finset.mem_univ e0) he
    rw [hsingle] at hcoeff
    exact hcoeff
  have hlin : LinearIndependent ℚ monom := by
    have hfun : monom = (polyAlgHom d).toLinearMap ∘ (fun e : I => MvPolynomial.monomial (toExp e) 1) := by
      ext e; exact hmonom_eq e
    rw [hfun]
    exact hlin_mv.map' (polyAlgHom d).toLinearMap
      (LinearMap.ker_eq_bot.mpr (polyAlgHom_injective d))
  let monomSub : I → wordSpan ℚ S n := fun e => ⟨monom e, hmem e⟩
  have hlin_sub : LinearIndependent ℚ monomSub := by
    have hfun : monom = (wordSpan ℚ S n).subtype ∘ monomSub := rfl
    have h1 : LinearIndependent ℚ ((wordSpan ℚ S n).subtype ∘ monomSub) := hlin
    exact h1.of_comp (wordSpan ℚ S n).subtype
  have : FiniteDimensional ℚ (wordSpan ℚ S n) := finiteDimensional_wordSpan d n
  have hcard : Fintype.card I ≤ Module.finrank ℚ (wordSpan ℚ S n) :=
    hlin_sub.fintype_card_le_finrank
  have hcard_eq : Fintype.card I = (r + 1) ^ (d + 1) := by
    simp [I]
  have hr_gt : (n : ℝ) / ((d + 1 : ℕ) : ℝ) < ((r + 1 : ℕ) : ℝ) := by
    have hnat : n < (r + 1) * (d + 1) := by
      have hdiv : (n / (d + 1)) * (d + 1) + n % (d + 1) = n := Nat.div_add_mod' n (d + 1)
      have hmod : n % (d + 1) < d + 1 := Nat.mod_lt n (Nat.succ_pos d)
      dsimp [r]
      rw [Nat.add_mul, one_mul]
      omega
    rw [div_lt_iff₀ (by positivity)]
    exact_mod_cast hnat
  have hpow_gt : ((n : ℝ) / ((d + 1 : ℕ) : ℝ)) ^ (d + 1) < ((r + 1 : ℕ) : ℝ) ^ (d + 1) := by
    exact pow_lt_pow_left₀ hr_gt (by positivity) (Nat.succ_ne_zero d)
  have hfin_gt : ((n : ℝ) / ((d + 1 : ℕ) : ℝ)) ^ (d + 1) <
      (Module.finrank ℚ (wordSpan ℚ S n) : ℝ) := by
    refine hpow_gt.trans_le ?_
    exact_mod_cast (hcard_eq ▸ hcard)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  calc C * (n : ℝ) ^ d
      ≤ max C 0 * (n : ℝ) ^ d := by
        exact mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
    _ < (max C 0 + 1) * (n : ℝ) ^ d := by
        exact mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
    _ < ((n : ℝ) / ((d + 1 : ℕ) : ℝ) ^ (d + 1)) * (n : ℝ) ^ d := by
        have hdiv : max C 0 + 1 < (n : ℝ) / ((d + 1 : ℕ) : ℝ) ^ (d + 1) := by
          rw [lt_div_iff₀ (by positivity)]
          simpa using hn_gt
        exact mul_lt_mul_of_pos_right hdiv (by positivity)
    _ = ((n : ℝ) / ((d + 1 : ℕ) : ℝ)) ^ (d + 1) := by
        rw [div_pow, div_mul_eq_mul_div, ← pow_succ']
    _ < (Module.finrank ℚ (wordSpan ℚ S n) : ℝ) := hfin_gt

end

end OMA.P_mo_402754

theorem OMA.solution : type_of% @OMA.S_mo_402754.main := by
  refine ⟨OMA.P_mo_402754.Sh, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · exact OMA.P_mo_402754.connected_Sh
  · exact OMA.P_mo_402754.finiteDimensional_primitiveSpace_Sh
  · exact OMA.P_mo_402754.hasInfiniteGKDim_Sh
