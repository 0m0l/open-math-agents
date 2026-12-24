import OMAStatements.S_mo_218830
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #188590 by xor2k.

open OMA.S_mo_218830
open ExteriorAlgebra (ι)
open scoped BigOperators

namespace MOSquareZero

variable {R : Type*} [CommRing R]
variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

abbrev D (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] :=
  ExteriorAlgebra.exteriorPower R 2 M

abbrev S (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] :=
  {a : ExteriorAlgebra R M // a ∈ D R M ∧ a * a = 0}

abbrev F (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] (y : M) :=
  {a : ExteriorAlgebra R M // a ∈ D R M ∧ a * a = 0 ∧ ι R y * a = 0}

lemma wedge_mem (u v : M) : ι R u * ι R v ∈ D R M := by
  change _ ∈ (LinearMap.range (ι R : M →ₗ[R] ExteriorAlgebra R M)) ^ 2
  rw [pow_two]
  exact Submodule.mul_mem_mul ⟨u, rfl⟩ ⟨v, rfl⟩

lemma ind {P : ExteriorAlgebra R M → Prop}
    (gen : ∀ u v : M, P (ι R u * ι R v))
    (add : ∀ a b, P a → P b → P (a + b))
    {a : ExteriorAlgebra R M} (ha : a ∈ D R M) : P a := by
  change a ∈ (LinearMap.range (ι R : M →ₗ[R] ExteriorAlgebra R M)) ^ 2 at ha
  rw [pow_two] at ha
  refine Submodule.mul_induction_on (C := P) ha ?_ add
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
  exact gen u v

lemma map_mem (g : M →ₗ[R] N) {a : ExteriorAlgebra R M}
    (ha : a ∈ D R M) : ExteriorAlgebra.map g a ∈ D R N := by
  refine ind (P := fun b => ExteriorAlgebra.map g b ∈ D R N) ?_ ?_ ha
  · intro u v
    simpa only [map_mul, ExteriorAlgebra.map_apply_ι] using wedge_mem (R := R) (g u) (g v)
  · intro u v hu hv
    rw [map_add]
    exact Submodule.add_mem _ hu hv

lemma swap (u v : M) : ι R u * ι R v = -(ι R v * ι R u) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

lemma wedge_square (u v : M) :
    (ι R u * ι R v) * (ι R u * ι R v) = 0 := by
  calc
    _ = ι R u * ((ι R v * ι R u) * ι R v) := by simp only [mul_assoc]
    _ = 0 := by
      rw [swap (R := R) v u]
      simp only [neg_mul, mul_neg, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, neg_zero]

lemma degree_comm {a : ExteriorAlgebra R M} (ha : a ∈ D R M) (v : M) :
    a * ι R v = ι R v * a := by
  refine ind (P := fun b => b * ι R v = ι R v * b) ?_ ?_ ha
  · intro u w
    calc
      (ι R u * ι R w) * ι R v = ι R u * (ι R w * ι R v) := mul_assoc _ _ _
      _ = -((ι R u * ι R v) * ι R w) := by
        rw [swap (R := R) w v, mul_neg, ← mul_assoc]
      _ = ι R v * (ι R u * ι R w) := by
        rw [swap (R := R) u v, neg_mul, neg_neg, mul_assoc]
  · intro b c hb hc
    simp only [add_mul, mul_add, hb, hc]

noncomputable abbrev ctr (f : M →ₗ[R] R) : ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) f

lemma ctr_mul (f : M →ₗ[R] R) (u : M) (a : ExteriorAlgebra R M) :
    ctr f (ι R u * a) = f u • a - ι R u * ctr f a :=
  CliffordAlgebra.contractLeft_ι_mul f u a

lemma ctr_gen (f : M →ₗ[R] R) (u : M) :
    ctr f (ι R u) = algebraMap R (ExteriorAlgebra R M) (f u) :=
  CliffordAlgebra.contractLeft_ι (0 : QuadraticForm R M) f u

lemma ctr_degree (f : M →ₗ[R] R) {a : ExteriorAlgebra R M}
    (ha : a ∈ D R M) : ∃ z : M, ctr f a = ι R z := by
  refine ind (P := fun b => ∃ z : M, ctr f b = ι R z) ?_ ?_ ha
  · intro u v
    refine ⟨f u • v - f v • u, ?_⟩
    rw [ctr_mul, ctr_gen, ← Algebra.commutes, ← Algebra.smul_def,
      map_sub, map_smul, map_smul]
  · rintro b c ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u + v, by rw [map_add, hu, hv, map_add]⟩

lemma ctr_map (g : M →ₗ[R] N) (f : N →ₗ[R] R) (hf : ∀ u, f (g u) = 0)
    {a : ExteriorAlgebra R M} (ha : a ∈ D R M) : ctr f (ExteriorAlgebra.map g a) = 0 := by
  refine ind (P := fun b => ctr f (ExteriorAlgebra.map g b) = 0) ?_ ?_ ha
  · intro u v
    simp only [map_mul, ExteriorAlgebra.map_apply_ι, ctr_mul, ctr_gen,
      hf, zero_smul, map_zero, mul_zero, sub_zero]
  · intro b c hb hc
    simp only [map_add, hb, hc, add_zero]

noncomputable def wedgeEquiv (y : M) (f : M →ₗ[R] R) (hf : f y = 1) :
    {z : M // f z = 0} ≃ F R y := by
  let w : {z : M // f z = 0} → F R y := fun z =>
    ⟨ι R y * ι R z.1, wedge_mem y z.1, wedge_square y z.1,
      by rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]⟩
  refine Equiv.ofBijective w ⟨?_, ?_⟩
  · intro u v h
    apply Subtype.ext
    apply (ExteriorAlgebra.ι_inj R u.1 v.1).mp
    have hh := congrArg (fun a : F R y => ctr f a.1) h
    change ctr f (ι R y * ι R u.1) = ctr f (ι R y * ι R v.1) at hh
    simpa only [ctr_mul, ctr_gen, hf, u.property, v.property,
      map_zero, one_smul, mul_zero, sub_zero] using hh
  · intro a
    obtain ⟨z, hz⟩ := ctr_degree f a.property.1
    have hz0 : f z = 0 := by
      have hh := CliffordAlgebra.contractLeft_contractLeft
        (Q := (0 : QuadraticForm R M)) f a.1
      change ctr f (ctr f a.1) = 0 at hh
      rw [hz, ctr_gen] at hh
      exact (ExteriorAlgebra.algebraMap_eq_zero_iff (M := M) (f z)).mp hh
    have hh := congrArg (ctr f) a.property.2.2
    rw [map_zero, ctr_mul, hf, one_smul, hz, sub_eq_zero] at hh
    exact ⟨⟨z, hz0⟩, Subtype.ext hh.symm⟩

section

variable (R : Type*) [CommRing R] (n : ℕ)

def ins : (Fin n → R) →ₗ[R] (Fin (n + 1) → R) where
  toFun x := Fin.cons 0 x
  map_add' x y := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp [Pi.add_apply]
  map_smul' r x := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp [Pi.smul_apply]

def tl : (Fin (n + 1) → R) →ₗ[R] (Fin n → R) where
  toFun x j := x j.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def hd : (Fin (n + 1) → R) →ₗ[R] R := LinearMap.proj 0

def first : Fin (n + 1) → R := Fin.cons 1 (0 : Fin n → R)

lemma tl_ins (x : Fin n → R) : tl R n (ins R n x) = x := by
  funext j
  change Fin.cons (α := fun _ => R) (0 : R) x j.succ = x j
  simp

lemma hd_ins (x : Fin n → R) : hd R n (ins R n x) = 0 := by
  change Fin.cons (α := fun _ => R) (0 : R) x 0 = 0
  simp

lemma tl_first : tl R n (first R n) = 0 := by
  funext j
  change Fin.cons (α := fun _ => R) (1 : R) (0 : Fin n → R) j.succ = 0
  simp

lemma hd_first : hd R n (first R n) = 1 := by
  change Fin.cons (α := fun _ => R) (1 : R) (0 : Fin n → R) 0 = 1
  simp

lemma split_vector (x : Fin (n + 1) → R) :
    ins R n (tl R n x) + hd R n x • first R n = x := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · change Fin.cons (α := fun _ => R) (0 : R) (fun i : Fin n => x i.succ) 0 +
      x 0 * Fin.cons (α := fun _ => R) (1 : R) (0 : Fin n → R) 0 = x 0
    simp
  · change Fin.cons (α := fun _ => R) (0 : R) (fun j : Fin n => x j.succ) i.succ +
      x 0 * Fin.cons (α := fun _ => R) (1 : R) (0 : Fin n → R) i.succ = x i.succ
    simp

lemma map_tl_ins (a : ExteriorAlgebra R (Fin n → R)) :
    ExteriorAlgebra.map (tl R n) (ExteriorAlgebra.map (ins R n) a) = a := by
  have h : (tl R n).comp (ins R n) = LinearMap.id :=
    LinearMap.ext (tl_ins R n)
  change ((ExteriorAlgebra.map (tl R n)).comp (ExteriorAlgebra.map (ins R n))) a = a
  simp only [ExteriorAlgebra.map_comp_map, h, ExteriorAlgebra.map_id, AlgHom.id_apply]

noncomputable def encode (a : ExteriorAlgebra R (Fin n → R)) (y : Fin n → R) :
    ExteriorAlgebra R (Fin (n + 1) → R) :=
  ExteriorAlgebra.map (ins R n) a + ι R (first R n) * ι R (ins R n y)

lemma encode_mem {a : ExteriorAlgebra R (Fin n → R)}
    (ha : a ∈ D R (Fin n → R)) (y : Fin n → R) :
    encode R n a y ∈ D R (Fin (n + 1) → R) :=
  Submodule.add_mem _ (map_mem (ins R n) ha) (wedge_mem (first R n) (ins R n y))

lemma tl_encode (a : ExteriorAlgebra R (Fin n → R)) (y : Fin n → R) :
    ExteriorAlgebra.map (tl R n) (encode R n a y) = a := by
  simp only [encode, map_add, map_mul, map_tl_ins, ExteriorAlgebra.map_apply_ι,
    tl_first, map_zero, zero_mul, add_zero]

lemma ctr_encode {a : ExteriorAlgebra R (Fin n → R)}
    (ha : a ∈ D R (Fin n → R)) (y : Fin n → R) :
    ctr (hd R n) (encode R n a y) = ι R (ins R n y) := by
  have h := ctr_map (ins R n) (hd R n) (hd_ins R n) ha
  simp only [encode, map_add, h, ctr_mul, ctr_gen, hd_first,
    hd_ins, map_zero, one_smul, mul_zero, sub_zero, zero_add]

lemma encode_surj {b : ExteriorAlgebra R (Fin (n + 1) → R)}
    (hb : b ∈ D R (Fin (n + 1) → R)) :
    ∃ a : ExteriorAlgebra R (Fin n → R), a ∈ D R (Fin n → R) ∧
      ∃ y : Fin n → R, encode R n a y = b := by
  refine ind
    (P := fun b => ∃ a : ExteriorAlgebra R (Fin n → R), a ∈ D R (Fin n → R) ∧
      ∃ y : Fin n → R, encode R n a y = b) ?_ ?_ hb
  · intro u v
    let x := tl R n u
    let z := tl R n v
    let α := hd R n u
    let β := hd R n v
    let X := ι R (ins R n x)
    let Y := ι R (ins R n z)
    let H := ι R (first R n)
    have hu : ι R u = X + α • H := by
      dsimp only [X, x, α, H]
      rw [← map_smul, ← map_add, split_vector]
    have hv : ι R v = Y + β • H := by
      dsimp only [Y, z, β, H]
      rw [← map_smul, ← map_add, split_vector]
    have hXH : X * H = -(H * X) := swap _ _
    have hHH : H * H = 0 := ExteriorAlgebra.ι_sq_zero _
    refine ⟨ι R x * ι R z, wedge_mem x z, α • z - β • x, ?_⟩
    calc
      _ = X * Y + H * (α • Y - β • X) := by
        simp only [encode, map_mul, ExteriorAlgebra.map_apply_ι, map_sub, map_smul, X, Y, H]
      _ = (X + α • H) * (Y + β • H) := by
        simp only [mul_sub, add_mul, mul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          hXH, hHH, smul_zero, smul_neg, add_zero]
        abel
      _ = ι R u * ι R v := by rw [← hu, ← hv]
  · rintro b c ⟨a, ha, y, hy⟩ ⟨d, ha', z, hz⟩
    refine ⟨a + d, Submodule.add_mem _ ha ha', y + z, ?_⟩
    rw [← hy, ← hz]
    simp only [encode, map_add, mul_add]
    abel

end

section

variable (K : Type*) [Field K] (n : ℕ)

lemma encode_square (htwo : (2 : K) ≠ 0) {a : ExteriorAlgebra K (Fin n → K)}
    (ha : a ∈ D K (Fin n → K)) (y : Fin n → K) :
    encode K n a y * encode K n a y = 0 ↔ a * a = 0 ∧ ι K y * a = 0 := by
  let X := ExteriorAlgebra.map (ins K n) a
  let W := ι K (first K n) * ι K (ins K n y)
  let B := ExteriorAlgebra.map (ins K n) (ι K y * a)
  have hX : X ∈ D K (Fin (n + 1) → K) := map_mem (ins K n) ha
  have hW : W * W = 0 := wedge_square _ _
  have hc : X * W = W * X := by
    dsimp only [W]
    rw [← mul_assoc, degree_comm hX (first K n), mul_assoc,
      degree_comm hX (ins K n y), ← mul_assoc]
  have hcross : W * X = ι K (first K n) * B := by
    dsimp only [W, X, B]
    rw [mul_assoc, map_mul, ExteriorAlgebra.map_apply_ι]
  have hexpand : encode K n a y * encode K n a y =
      ExteriorAlgebra.map (ins K n) (a * a) + (2 : K) • (ι K (first K n) * B) := by
    rw [map_mul, two_smul]
    change (X + W) * (X + W) = X * X + (ι K (first K n) * B + ι K (first K n) * B)
    simp only [add_mul, mul_add, hc, hW, hcross, add_zero]
    abel
  constructor
  · intro h
    have ha0 : a * a = 0 := by
      have hh := congrArg (ExteriorAlgebra.map (tl K n)) h
      simpa only [map_mul, tl_encode, map_zero] using hh
    rw [hexpand, ha0, map_zero, zero_add] at h
    have hc0 : ι K (first K n) * B = 0 := (smul_eq_zero.mp h).resolve_left htwo
    have hB : ctr (hd K n) B = 0 := by
      dsimp only [B]
      rw [map_mul, ExteriorAlgebra.map_apply_ι, ctr_mul, hd_ins, zero_smul,
        ctr_map (ins K n) (hd K n) (hd_ins K n) ha, mul_zero, sub_zero]
    have hh := congrArg (ctr (hd K n)) hc0
    rw [ctr_mul, hd_first, one_smul, hB, mul_zero, sub_zero, map_zero] at hh
    exact ⟨ha0, by simpa only [B, map_tl_ins, map_zero] using
        (congrArg (ExteriorAlgebra.map (tl K n)) hh)⟩
  · rintro ⟨ha0, hy⟩
    simp only [hexpand, ha0, B, hy, map_zero, mul_zero, smul_zero, add_zero]

noncomputable def splitEquiv (htwo : (2 : K) ≠ 0) :
    (Σ y : Fin n → K, F K y) ≃ S K (Fin (n + 1) → K) := by
  let f : (Σ y : Fin n → K, F K y) → S K (Fin (n + 1) → K) := fun x =>
    ⟨encode K n x.2.1 x.1, encode_mem K n x.2.property.1 x.1,
      (encode_square K n htwo x.2.property.1 x.1).2 x.2.property.2⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨y, a⟩ ⟨z, b⟩ h
    have hh : encode K n a.1 y = encode K n b.1 z := congrArg Subtype.val h
    have hab := congrArg (ExteriorAlgebra.map (tl K n)) hh
    simp only [tl_encode] at hab
    have hyz := congrArg (ctr (hd K n)) hh
    simp only [ctr_encode K n a.property.1, ctr_encode K n b.property.1] at hyz
    have h' : y = z := by
      have hi := (ExteriorAlgebra.ι_inj K _ _).mp hyz
      simpa only [tl_ins] using congrArg (tl K n) hi
    subst z
    congr
    exact Subtype.ext hab
  · intro b
    obtain ⟨a, ha, y, hy⟩ := encode_surj K n b.property.1
    have hs : encode K n a y * encode K n a y = 0 := by rw [hy, b.property.2]
    exact ⟨⟨y, ⟨a, ha, (encode_square K n htwo ha y).mp hs⟩⟩, Subtype.ext hy⟩

end

def kernelEquiv (y : M) (f : M →ₗ[R] R) (hf : f y = 1) :
    M ≃ R × {z : M // f z = 0} where
  toFun x := (f x, ⟨x - f x • y, by
    rw [map_sub, map_smul, hf, smul_eq_mul, mul_one, sub_self]⟩)
  invFun x := x.1 • y + x.2.1
  left_inv x := by
    change f x • y + (x - f x • y) = x
    abel
  right_inv := by
    rintro ⟨r, z⟩
    have h : f (r • y + z.1) = r := by
      rw [map_add, map_smul, hf, z.property, smul_eq_mul, mul_one, add_zero]
    apply Prod.ext
    · exact h
    · apply Subtype.ext
      change r • y + z.1 - f (r • y + z.1) • y = z.1
      rw [h]
      abel

def zeroEquiv : F R (0 : M) ≃ S R M where
  toFun a := ⟨a.1, a.property.1, a.property.2.1⟩
  invFun a := ⟨a.1, a.property.1, a.property.2, by rw [map_zero, zero_mul]⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

instance emptyUnique (K : Type*) [CommRing K] : Unique (S K (Fin 0 → K)) where
  default := ⟨0, Submodule.zero_mem _, mul_zero _⟩
  uniq a := by
    apply Subtype.ext
    change a.1 = 0
    refine ind (P := fun x => x = 0) ?_ ?_ a.property.1
    · intro u v
      have h : u = 0 := Subsingleton.elim _ _
      rw [h, map_zero, zero_mul]
    · intro x y hx hy
      simp [hx, hy]

section

variable {K : Type*} [Field K] {n : ℕ}

lemma functional (y : Fin n → K) (hy : y ≠ 0) :
    ∃ f : (Fin n → K) →ₗ[K] K, f y = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact ⟨(y i)⁻¹ • LinearMap.proj i, by
    simpa [LinearMap.smul_apply, smul_eq_mul] using inv_mul_cancel₀ hi⟩

lemma cardFiber (y : Fin n → K) (hy : y ≠ 0) :
    Nat.card K * Nat.card (F K y) = Nat.card K ^ n := by
  obtain ⟨f, hf⟩ := functional y hy
  rw [← Nat.card_congr (wedgeEquiv y f hf), ← Nat.card_prod,
    ← Nat.card_congr (kernelEquiv y f hf), Nat.card_fun]
  simp

variable [Finite K]

lemma finiteFiber [Finite (S K (Fin n → K))] (y : Fin n → K) : Finite (F K y) := by
  by_cases hy : y = 0
  · subst y
    exact Finite.of_equiv _ zeroEquiv.symm
  · obtain ⟨f, hf⟩ := functional y hy
    exact Finite.of_equiv _ (wedgeEquiv y f hf)

lemma finiteSolutions (htwo : (2 : K) ≠ 0) (n : ℕ) : Finite (S K (Fin n → K)) := by
  classical
  induction n with
  | zero => infer_instance
  | succ n ih =>
    let : ∀ y : Fin n → K, Finite (F K y) := finiteFiber
    exact Finite.of_equiv _ (splitEquiv K n htwo)

lemma recurrence (htwo : (2 : K) ≠ 0) (n : ℕ) :
    (Nat.card K : ℚ) * Nat.card (S K (Fin (n + 1) → K)) =
      (Nat.card K : ℚ) * Nat.card (S K (Fin n → K)) +
      (Nat.card K : ℚ) ^ (2 * n) - (Nat.card K : ℚ) ^ n := by
  classical
  let : Finite (S K (Fin n → K)) := finiteSolutions htwo n
  let : ∀ y : Fin n → K, Finite (F K y) := finiteFiber
  let := Fintype.ofFinite K
  have hc : Nat.card (S K (Fin (n + 1) → K)) = ∑ y : Fin n → K, Nat.card (F K y) := by
    rw [← Nat.card_congr (splitEquiv K n htwo), Nat.card_sigma]
  let q : ℚ := Nat.card K
  change q * Nat.card (S K (Fin (n + 1) → K)) =
      q * Nat.card (S K (Fin n → K)) + q ^ (2 * n) - q ^ n
  rw [hc, Nat.cast_sum, Finset.mul_sum]
  have hterm (y : Fin n → K) :
      q * Nat.card (F K y) =
        (if y = 0 then q * Nat.card (S K (Fin n → K)) - q ^ n else 0) + q ^ n := by
    split_ifs with hy
    · subst y
      rw [Nat.card_congr zeroEquiv]
      ring
    · have h : q * Nat.card (F K y) = q ^ n := by
        dsimp only [q]
        exact_mod_cast cardFiber y hy
      simpa only [zero_add] using h
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
  have hc' : (Nat.card (Fin n → K) : ℚ) = q ^ n := by simp [q]
  rw [hc', mul_comm 2 n, pow_mul, pow_two]
  ring

end

lemma zmod_two {p : ℕ} (hp : p.Prime) (ho : Odd p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
  have he : p = 2 := (Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.ne_one
  subst p
  norm_num at ho

lemma count_eq (p n : ℕ) :
    squareZeroCount p n 2 = Nat.card (S (ZMod p) (Vectors p n)) := by
  unfold squareZeroCount
  rw [← Nat.card_coe_set_eq]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro a
  change (a ∈ D (ZMod p) (Vectors p n) ∧ a ^ 2 = 0) ↔
    (a ∈ D (ZMod p) (Vectors p n) ∧ a * a = 0)
  rw [pow_two]

open Polynomial

noncomputable def countPoly (n : ℕ) : Polynomial ℚ :=
  X + ∑ j ∈ Finset.range n, (X ^ (2 * j) - X ^ j)

lemma eval_countPoly (p n : ℕ) (hp : p.Prime) (ho : Odd p) :
    (countPoly n).eval (p : ℚ) = (p : ℚ) * squareZeroCount p n 2 := by
  let : Fact p.Prime := ⟨hp⟩
  induction n with
  | zero =>
    simp [countPoly, count_eq]
  | succ n ih =>
    have h := recurrence (K := ZMod p) (zmod_two hp ho) n
    have hc : Nat.card (ZMod p) = p := by
      let : NeZero p := ⟨hp.ne_zero⟩
      rw [Nat.card_eq_fintype_card, ZMod.card]
    rw [hc, ← count_eq, ← count_eq] at h
    rw [h, ← ih]
    simp only [countPoly, Finset.sum_range_succ, eval_add, eval_sub, eval_pow, eval_X]
    ring

lemma odd_coeff {n j : ℕ} (hj : j < n) (ho : Odd j) (h1 : j ≠ 1) :
    (countPoly n).coeff j = -1 := by
  have he (i : ℕ) : j ≠ 2 * i := by
    obtain ⟨r, hr⟩ := ho
    omega
  simp only [countPoly, coeff_add, finsetSum_coeff, coeff_sub, coeff_X, coeff_X_pow, he, Ne.symm h1,
    if_false, zero_sub, Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_range, hj, if_true,
    zero_add]

lemma poly_of_prime_roots (P : Polynomial ℚ)
    (h : ∀ p : ℕ, p.Prime → Odd p → P.eval (p : ℚ) = 0) : P = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  let U : Set ℕ := {p | p.Prime} \ {2}
  have hU : U.Infinite := Nat.infinite_setOfPred_prime.sdiff (Set.finite_singleton 2)
  have he : Set.InjOn (fun p : ℕ => (p : ℚ)) U := by
    intro x _ y _ hxy
    change (x : ℚ) = (y : ℚ) at hxy
    exact_mod_cast hxy
  apply (hU.image he).mono
  rintro _ ⟨p, hp, rfl⟩
  exact h p hp.1 (hp.1.odd_of_ne_two hp.2)

lemma exponents_bound {k : ℕ} (e : Fin k → ℤ) :
    ∃ N : ℕ, ∀ i, 0 ≤ (N : ℤ) + 1 + e i := by
  refine ⟨∑ i, (-(e i)).toNat, fun i => ?_⟩
  have h : (-(e i)).toNat ≤ ∑ j, (-(e j)).toNat :=
    Finset.single_le_sum (f := fun j : Fin k => (-(e j)).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h' : (↑((-(e i)).toNat) : ℤ) ≤ ↑(∑ j, (-(e j)).toNat) := by exact_mod_cast h
  omega

lemma finite_support_obstruction {k : ℕ} (a : Fin k → ℚ) (e : Fin k → ℤ)
    (h : ∀ p : ℕ, p.Prime → Odd p →
      (squareZeroCount p (2 * k + 4) 2 : ℚ) =
        ∑ i, a i * (p : ℚ) ^ e i) : False := by
  classical
  let n := 2 * k + 4
  obtain ⟨N, hN⟩ := exponents_bound e
  let d : Fin k → ℕ := fun i => ((N : ℤ) + 1 + e i).toNat
  have hd (i : Fin k) : (d i : ℤ) = (N : ℤ) + 1 + e i :=
    Int.toNat_of_nonneg (hN i)
  let Q : Polynomial ℚ := ∑ i, C (a i) * X ^ d i
  have hQ : X ^ N * countPoly n = Q := by
    apply sub_eq_zero.mp
    apply poly_of_prime_roots
    intro p hp ho
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hh := h p hp ho
    change (squareZeroCount p n 2 : ℚ) = _ at hh
    simp only [Q, eval_sub, eval_mul, eval_pow, eval_X, eval_finsetSum, eval_C,
      eval_countPoly p n hp ho, hh]
    apply sub_eq_zero.mpr
    rw [← mul_assoc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← zpow_natCast (p : ℚ) (d i), hd, zpow_add₀ hp0, zpow_add₀ hp0, zpow_natCast, zpow_one]
    ring
  let T : Finset ℕ := Finset.univ.image d
  have hT : T.card ≤ k := by
    simpa [T] using (Finset.card_image_le (s := Finset.univ) (f := d))
  have hcard : (Finset.range (k + 1)).card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun j : ℕ => 2 * j + 3 + N)
    · intro l hl
      have hl' : l < k + 1 := Finset.mem_range.mp hl
      let j := 2 * l + 3
      have hj : j < n := by
        dsimp [j, n]
        omega
      have ho : Odd j := ⟨l + 1, by
        dsimp [j]
        omega⟩
      have h1 : j ≠ 1 := by
        dsimp [j]
        omega
      have hc : Q.coeff (j + N) = -1 := by
        rw [← hQ, coeff_X_pow_mul, odd_coeff hj ho h1]
      by_contra hn
      have hn' (i : Fin k) : j + N ≠ d i := by
        intro he
        apply hn
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, he.symm⟩
      have hz : Q.coeff (j + N) = 0 := by
        change (∑ i, C (a i) * X ^ d i).coeff (j + N) = 0
        rw [finsetSum_coeff]
        apply Finset.sum_eq_zero
        intro i _
        rw [coeff_C_mul, coeff_X_pow, if_neg (hn' i), mul_zero]
      rw [hz] at hc
      norm_num at hc
    · intro x _ y _ hxy
      dsimp only at hxy
      omega
  simp only [Finset.card_range] at hcard
  omega

end MOSquareZero

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_218830.main) := by
  intro h
  obtain ⟨k, a, e, _, hf⟩ := h 2
  exact MOSquareZero.finite_support_obstruction a (fun i => e i (↑(2 * k + 4 : ℕ) : ℤ))
    (fun p hp ho => hf p (2 * k + 4) hp ho)
