import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3

/-!
Step `KaplanskyUInvariant.u_invariant_values.variants.karpenko.R3.H1`.
Credit: `@walterreade`.

Constructs a countable characteristic-0 field `K = ℚ(t_0, ..., t_{2r-1})` and a
`4^r`-dimensional division `K`-algebra `D` (explicit Clifford algebra over `Finset (Fin (2*r))`)
equipped with `2*r + 1` pairwise anticommuting generators whose squares are nonzero scalars in `K`.
-/

namespace OMA_Kaplansky_R3_H1

-- Section 1: Explicit Clifford algebra on Finset (Fin m) -> K

/-- Inversion count between two subsets of `Fin m`: pairs `(i, j) ∈ S × T` with `j < i`. -/
def invCount {m : ℕ} (S T : Finset (Fin m)) : ℕ :=
  ∑ i ∈ S, (T.filter (· < i)).card

/-- Clifford multiplication sign `(-1)^(invCount S T)`. -/
def cliffSign {m : ℕ} (S T : Finset (Fin m)) : ℤ :=
  (-1) ^ invCount S T

/-- Clifford multiplication weight `(-1)^(invCount S T) * ∏_{i ∈ S ∩ T} c i`. -/
def cliffWeight {K : Type} [CommRing K] {m : ℕ} (c : Fin m → K) (S T : Finset (Fin m)) : K :=
  (cliffSign S T : K) * ∏ i ∈ S ∩ T, c i

lemma invCount_empty_left {m : ℕ} (T : Finset (Fin m)) : invCount ∅ T = 0 := by
  simp [invCount]

lemma invCount_empty_right {m : ℕ} (S : Finset (Fin m)) : invCount S ∅ = 0 := by
  simp [invCount]

lemma cliffWeight_empty_left {K : Type} [CommRing K] {m : ℕ} (c : Fin m → K)
    (T : Finset (Fin m)) : cliffWeight c ∅ T = 1 := by
  simp [cliffWeight, cliffSign, invCount_empty_left]

lemma cliffWeight_empty_right {K : Type} [CommRing K] {m : ℕ} (c : Fin m → K)
    (S : Finset (Fin m)) : cliffWeight c S ∅ = 1 := by
  simp [cliffWeight, cliffSign, invCount_empty_right]

lemma invCount_eq_double_sum {m : ℕ} (S T : Finset (Fin m)) :
    invCount S T =
      ∑ i : Fin m, ∑ j : Fin m, if i ∈ S ∧ j ∈ T ∧ j < i then 1 else 0 := by
  unfold invCount
  have hSf : Finset.univ.filter (· ∈ S) = S := by ext i; simp
  rw [← hSf, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · rw [if_pos hi, Finset.card_eq_sum_ones]
    have hTf : Finset.univ.filter (fun j => j ∈ T ∧ j < i) = T.filter (· < i) := by
      ext j; simp
    rw [← hTf, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hi]
  · rw [if_neg hi]
    symm
    exact Finset.sum_eq_zero fun j _ => by simp [hi]

lemma invCount_mod_two {m : ℕ} (S T : Finset (Fin m)) :
    (invCount S T : ZMod 2) =
      ∑ i : Fin m, ∑ j : Fin m,
        (if i ∈ S then (1 : ZMod 2) else 0) *
        (if j ∈ T then (1 : ZMod 2) else 0) *
        (if j < i then (1 : ZMod 2) else 0) := by
  rw [invCount_eq_double_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ T <;> by_cases hlt : j < i <;>
    simp [hi, hj, hlt]

lemma ind_symmDiff_zmod2 {m : ℕ} (A B : Finset (Fin m)) (i : Fin m) :
    (if i ∈ symmDiff A B then (1 : ZMod 2) else 0) =
      (if i ∈ A then (1 : ZMod 2) else 0) + (if i ∈ B then (1 : ZMod 2) else 0) := by
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;>
    simp [Finset.mem_symmDiff, hA, hB]
  decide

lemma invCount_cocycle_zmod2 {m : ℕ} (S T U : Finset (Fin m)) :
    ((invCount S T + invCount (symmDiff S T) U : ℕ) : ZMod 2) =
      ((invCount T U + invCount S (symmDiff T U) : ℕ) : ZMod 2) := by
  push_cast
  simp only [invCount_mod_two, ind_symmDiff_zmod2]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma neg_one_pow_eq_of_zmod2 {a b : ℕ} (h : (a : ZMod 2) = (b : ZMod 2)) :
    ((-1 : ℤ) ^ a) = (-1 : ℤ) ^ b := by
  have hmod : a % 2 = b % 2 := by
    have h1 : ((a % 2 : ℕ) : ZMod 2) = ((b % 2 : ℕ) : ZMod 2) := by
      simpa [ZMod.natCast_mod] using h
    have ha : a % 2 < 2 := Nat.mod_lt a (by decide)
    have hb : b % 2 < 2 := Nat.mod_lt b (by decide)
    interval_cases (a % 2) <;> interval_cases (b % 2) <;>
      first | rfl | (exfalso; revert h1; decide)
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, hmod]
  simp [pow_add, pow_mul]

lemma neg_one_pow_neg_of_odd_add {a b : ℕ} (h : Odd (a + b)) :
    ((-1 : ℤ) ^ a) = - ((-1 : ℤ) ^ b) := by
  obtain ⟨k, hk⟩ := h
  have h1 : ((-1 : ℤ) ^ a) * ((-1 : ℤ) ^ b) = -1 := by
    rw [← pow_add, hk, pow_add, pow_mul]
    norm_num
  have h2 : ((-1 : ℤ) ^ b) * ((-1 : ℤ) ^ b) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc (-1 : ℤ) ^ a = ((-1 : ℤ) ^ a) * (((-1 : ℤ) ^ b) * ((-1 : ℤ) ^ b)) := by rw [h2, mul_one]
    _ = (((-1 : ℤ) ^ a) * ((-1 : ℤ) ^ b)) * ((-1 : ℤ) ^ b) := by ring
    _ = -((-1 : ℤ) ^ b) := by rw [h1]; ring

lemma cliffWeight_cocycle {K : Type} [CommRing K] {m : ℕ} (c : Fin m → K)
    (S T U : Finset (Fin m)) :
    cliffWeight c S T * cliffWeight c (symmDiff S T) U =
      cliffWeight c T U * cliffWeight c S (symmDiff T U) := by
  unfold cliffWeight cliffSign
  have hsign : ((((-1 : ℤ) ^ invCount S T : ℤ) : K) * (((-1 : ℤ) ^ invCount (symmDiff S T) U : ℤ) : K)) =
      ((((-1 : ℤ) ^ invCount T U : ℤ) : K) * (((-1 : ℤ) ^ invCount S (symmDiff T U) : ℤ) : K)) := by
    have hZ : (-1 : ℤ) ^ (invCount S T + invCount (symmDiff S T) U) =
        (-1 : ℤ) ^ (invCount T U + invCount S (symmDiff T U)) :=
      neg_one_pow_eq_of_zmod2 (invCount_cocycle_zmod2 S T U)
    have hK : (((-1 : ℤ) ^ (invCount S T + invCount (symmDiff S T) U) : ℤ) : K) =
        (((-1 : ℤ) ^ (invCount T U + invCount S (symmDiff T U)) : ℤ) : K) :=
      congrArg Int.cast hZ
    simpa [pow_add] using hK
  have hprod : (∏ i ∈ S ∩ T, c i) * (∏ i ∈ symmDiff S T ∩ U, c i) =
      (∏ i ∈ T ∩ U, c i) * (∏ i ∈ S ∩ symmDiff T U, c i) := by
    have hfilt : ∀ A : Finset (Fin m), ∏ i ∈ A, c i = ∏ i : Fin m, if i ∈ A then c i else 1 := by
      intro A
      rw [← Finset.prod_filter]
      congr 1; ext i; simp
    rw [hfilt, hfilt, hfilt, hfilt, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> by_cases hU : i ∈ U <;>
      simp [Finset.mem_inter, Finset.mem_symmDiff, hS, hT, hU]
  calc ((((-1 : ℤ) ^ invCount S T : ℤ) : K) * ∏ i ∈ S ∩ T, c i) *
        ((((-1 : ℤ) ^ invCount (symmDiff S T) U : ℤ) : K) * ∏ i ∈ symmDiff S T ∩ U, c i)
      = ((((-1 : ℤ) ^ invCount S T : ℤ) : K) * (((-1 : ℤ) ^ invCount (symmDiff S T) U : ℤ) : K)) *
        ((∏ i ∈ S ∩ T, c i) * (∏ i ∈ symmDiff S T ∩ U, c i)) := by ring
    _ = ((((-1 : ℤ) ^ invCount T U : ℤ) : K) * (((-1 : ℤ) ^ invCount S (symmDiff T U) : ℤ) : K)) *
        ((∏ i ∈ T ∩ U, c i) * (∏ i ∈ S ∩ symmDiff T U, c i)) := by rw [hsign, hprod]
    _ = ((((-1 : ℤ) ^ invCount T U : ℤ) : K) * ∏ i ∈ T ∩ U, c i) *
        ((((-1 : ℤ) ^ invCount S (symmDiff T U) : ℤ) : K) * ∏ i ∈ S ∩ symmDiff T U, c i) := by ring

/-- Explicit Clifford algebra over `K` with `m` generators squaring to `c i`. -/
structure CliffordAlg (K : Type) (m : ℕ) (c : Fin m → K) where
  val : Finset (Fin m) → K

namespace CliffordAlg

variable {K : Type} [CommRing K] {m : ℕ} {c : Fin m → K}

omit [CommRing K] in
lemma ext {x y : CliffordAlg K m c} (h : ∀ U, x.val U = y.val U) : x = y := by
  cases x; cases y; congr; funext U; exact h U

instance : Zero (CliffordAlg K m c) := ⟨⟨0⟩⟩
instance : One (CliffordAlg K m c) := ⟨⟨fun U => if U = ∅ then 1 else 0⟩⟩
instance : Add (CliffordAlg K m c) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg (CliffordAlg K m c) := ⟨fun x => ⟨-x.val⟩⟩
instance : Sub (CliffordAlg K m c) := ⟨fun x y => ⟨x.val - y.val⟩⟩
instance : SMul K (CliffordAlg K m c) := ⟨fun a x => ⟨fun U => a * x.val U⟩⟩

instance : Mul (CliffordAlg K m c) :=
  ⟨fun x y => ⟨fun U =>
    ∑ S : Finset (Fin m), cliffWeight c S (symmDiff S U) * x.val S * y.val (symmDiff S U)⟩⟩

@[simp] lemma zero_val (U : Finset (Fin m)) : (0 : CliffordAlg K m c).val U = 0 := rfl
@[simp] lemma one_val (U : Finset (Fin m)) :
    (1 : CliffordAlg K m c).val U = if U = ∅ then 1 else 0 := rfl
@[simp] lemma add_val (x y : CliffordAlg K m c) (U : Finset (Fin m)) :
    (x + y).val U = x.val U + y.val U := rfl
@[simp] lemma neg_val (x : CliffordAlg K m c) (U : Finset (Fin m)) :
    (-x).val U = -x.val U := rfl
@[simp] lemma sub_val (x y : CliffordAlg K m c) (U : Finset (Fin m)) :
    (x - y).val U = x.val U - y.val U := rfl
@[simp] lemma smul_val (a : K) (x : CliffordAlg K m c) (U : Finset (Fin m)) :
    (a • x).val U = a * x.val U := rfl
lemma mul_val (x y : CliffordAlg K m c) (U : Finset (Fin m)) :
    (x * y).val U =
      ∑ S : Finset (Fin m), cliffWeight c S (symmDiff S U) * x.val S * y.val (symmDiff S U) := rfl

lemma symmDiff_cancel_left (S U : Finset (Fin m)) : symmDiff S (symmDiff S U) = U := by
  ext i
  by_cases hS : i ∈ S <;> by_cases hU : i ∈ U <;> simp [hU]

lemma symmDiff_empty_left (U : Finset (Fin m)) : symmDiff (∅ : Finset (Fin m)) U = U := by
  rw [← Finset.bot_eq_empty, bot_symmDiff]

lemma symmDiff_empty_right (S : Finset (Fin m)) : symmDiff S (∅ : Finset (Fin m)) = S := by
  rw [← Finset.bot_eq_empty, symmDiff_bot]

lemma symmDiff_assoc_finset (S T U : Finset (Fin m)) :
    symmDiff (symmDiff S T) U = symmDiff S (symmDiff T U) := by
  ext i
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> by_cases hU : i ∈ U <;>
    simp [Finset.mem_symmDiff, hS, hT, hU]

lemma symmDiff_comm_finset (S T : Finset (Fin m)) : symmDiff S T = symmDiff T S :=
  symmDiff_comm S T

instance : AddCommGroup (CliffordAlg K m c) where
  add_assoc a b d := ext fun U => add_assoc (a.val U) (b.val U) (d.val U)
  zero_add a := ext fun U => zero_add (a.val U)
  add_zero a := ext fun U => add_zero (a.val U)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext fun U => neg_add_cancel (a.val U)
  add_comm a b := ext fun U => add_comm (a.val U) (b.val U)
  sub_eq_add_neg a b := ext fun U => sub_eq_add_neg (a.val U) (b.val U)

instance : Ring (CliffordAlg K m c) where
  left_distrib a b d := ext fun U => by
    simp only [mul_val, add_val, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => by ring
  right_distrib a b d := ext fun U => by
    simp only [mul_val, add_val, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => by ring
  zero_mul a := ext fun U => by simp [mul_val]
  mul_zero a := ext fun U => by simp [mul_val]
  one_mul a := ext fun U => by
    rw [mul_val, Finset.sum_eq_single ∅]
    · simp [cliffWeight_empty_left, symmDiff_empty_left]
    · intro S _ hS; simp [hS]
    · intro h; exact absurd (Finset.mem_univ _) h
  mul_one a := ext fun U => by
    rw [mul_val, Finset.sum_eq_single U]
    · simp [symmDiff_self, cliffWeight_empty_right]
    · intro S _ hSU
      have hne : symmDiff S U ≠ ∅ := by
        intro h
        apply hSU
        have := congrArg (symmDiff S) h
        simpa [symmDiff_cancel_left, symmDiff_empty_right] using this.symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  mul_assoc x y z := ext fun W => by
    simp only [mul_val]
    have hL :
        ∑ A : Finset (Fin m),
          cliffWeight c A (symmDiff A W) *
            (∑ S : Finset (Fin m), cliffWeight c S (symmDiff S A) * x.val S * y.val (symmDiff S A)) *
            z.val (symmDiff A W) =
        ∑ S : Finset (Fin m), ∑ T : Finset (Fin m),
          cliffWeight c (symmDiff S T) (symmDiff (symmDiff S T) W) *
            cliffWeight c S T * x.val S * y.val T * z.val (symmDiff (symmDiff S T) W) := by
      have h1 : ∀ A : Finset (Fin m),
          cliffWeight c A (symmDiff A W) *
            (∑ S : Finset (Fin m), cliffWeight c S (symmDiff S A) * x.val S * y.val (symmDiff S A)) *
            z.val (symmDiff A W) =
          ∑ S : Finset (Fin m),
            cliffWeight c A (symmDiff A W) * cliffWeight c S (symmDiff S A) *
              x.val S * y.val (symmDiff S A) * z.val (symmDiff A W) := by
        intro A
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun S _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      refine Finset.sum_nbij' (fun A => symmDiff S A) (fun T => symmDiff S T)
        (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
        (fun A _ => symmDiff_cancel_left S A) (fun T _ => symmDiff_cancel_left S T) ?_
      intro A _
      rw [symmDiff_cancel_left]
    have hR :
        ∑ S : Finset (Fin m),
          cliffWeight c S (symmDiff S W) * x.val S *
            (∑ T : Finset (Fin m),
              cliffWeight c T (symmDiff T (symmDiff S W)) * y.val T *
                z.val (symmDiff T (symmDiff S W))) =
        ∑ S : Finset (Fin m), ∑ T : Finset (Fin m),
          cliffWeight c S (symmDiff S W) * cliffWeight c T (symmDiff T (symmDiff S W)) *
            x.val S * y.val T * z.val (symmDiff T (symmDiff S W)) := by
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => by ring
    rw [hL, hR]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
    set U := symmDiff (symmDiff S T) W
    have hU1 : symmDiff T (symmDiff S W) = U := by
      dsimp only [U]
      rw [symmDiff_comm_finset S T, symmDiff_assoc_finset]
    have hU2 : symmDiff S W = symmDiff T U := by
      rw [← hU1, symmDiff_cancel_left]
    rw [hU1, hU2]
    have hcoc := cliffWeight_cocycle c S T U
    calc cliffWeight c (symmDiff S T) U * cliffWeight c S T * x.val S * y.val T * z.val U
        = (cliffWeight c S T * cliffWeight c (symmDiff S T) U) * x.val S * y.val T * z.val U := by ring
      _ = (cliffWeight c T U * cliffWeight c S (symmDiff T U)) * x.val S * y.val T * z.val U := by rw [hcoc]
      _ = cliffWeight c S (symmDiff T U) * cliffWeight c T U * x.val S * y.val T * z.val U := by ring

instance : Module K (CliffordAlg K m c) where
  one_smul x := ext fun U => one_mul (x.val U)
  mul_smul a b x := ext fun U => mul_assoc a b (x.val U)
  smul_zero a := ext fun _ => mul_zero a
  smul_add a x y := ext fun U => mul_add a (x.val U) (y.val U)
  add_smul a b x := ext fun U => add_mul a b (x.val U)
  zero_smul x := ext fun U => zero_mul (x.val U)

def algMap (K : Type) [CommRing K] (m : ℕ) (c : Fin m → K) : K →+* CliffordAlg K m c where
  toFun a := ⟨fun U => if U = ∅ then a else 0⟩
  map_one' := rfl
  map_mul' a b := ext fun U => by
    rw [mul_val, Finset.sum_eq_single ∅]
    · simp [cliffWeight_empty_left, symmDiff_empty_left]
    · intro S _ hS; simp [hS]
    · intro h; exact absurd (Finset.mem_univ _) h
  map_zero' := ext fun _ => by simp
  map_add' a b := ext fun U => by
    simp only [add_val]
    split_ifs <;> simp

instance : Algebra K (CliffordAlg K m c) where
  algebraMap := algMap K m c
  commutes' a x := ext fun U => by
    rw [mul_val, mul_val, Finset.sum_eq_single ∅, Finset.sum_eq_single U]
    · simp [algMap, cliffWeight_empty_left, cliffWeight_empty_right, symmDiff_empty_left,
        symmDiff_self, mul_comm]
    · intro S _ hSU
      have hne : symmDiff S U ≠ ∅ := by
        intro h; apply hSU
        have := congrArg (symmDiff S) h
        simpa [symmDiff_cancel_left, symmDiff_empty_right] using this.symm
      simp [algMap, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro S _ hS; simp [algMap, hS]
    · intro h; exact absurd (Finset.mem_univ _) h
  smul_def' a x := ext fun U => by
    rw [smul_val, mul_val, Finset.sum_eq_single ∅]
    · simp [algMap, cliffWeight_empty_left, symmDiff_empty_left]
    · intro S _ hS; simp [algMap, hS]
    · intro h; exact absurd (Finset.mem_univ _) h

instance [Nontrivial K] : Nontrivial (CliffordAlg K m c) :=
  ⟨⟨1, 0, fun h => by
    have := congrArg (fun x : CliffordAlg K m c => x.val ∅) h
    simp at this⟩⟩

def valLinearEquiv (K : Type) [CommRing K] (m : ℕ) (c : Fin m → K) :
    CliffordAlg K m c ≃ₗ[K] (Finset (Fin m) → K) where
  toFun x := x.val
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma finiteDimensional_of_field (F : Type) [Field F] (m : ℕ) (c : Fin m → F) :
    FiniteDimensional F (CliffordAlg F m c) :=
  (valLinearEquiv F m c).symm.finiteDimensional

lemma finrank_eq (F : Type) [Field F] (m : ℕ) (c : Fin m → F) :
    Module.finrank F (CliffordAlg F m c) = 2 ^ m := by
  rw [(valLinearEquiv F m c).finrank_eq, Module.finrank_pi, Fintype.card_finset, Fintype.card_fin]

/-- Basis element `e_S`. -/
def basis (S : Finset (Fin m)) : CliffordAlg K m c :=
  ⟨fun U => if U = S then 1 else 0⟩

lemma basis_mul (S T : Finset (Fin m)) :
    (basis S : CliffordAlg K m c) * basis T = cliffWeight c S T • basis (symmDiff S T) :=
  ext fun U => by
    rw [mul_val, Finset.sum_eq_single S]
    · by_cases hU : U = symmDiff S T
      · subst hU
        simp [basis]
      · have hne : symmDiff S U ≠ T := by
          intro h; apply hU
          have := congrArg (symmDiff S) h
          simpa [symmDiff_cancel_left] using this
        simp [basis, hU, hne]
    · intro A _ hAS; simp [basis, hAS]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma sum_val {ι : Type*} (s : Finset ι) (f : ι → CliffordAlg K m c) (U : Finset (Fin m)) :
    (∑ i ∈ s, f i).val U = ∑ i ∈ s, (f i).val U := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih => rw [Finset.sum_cons, Finset.sum_cons, add_val, ih]

/-- Ring homomorphism induced by a ring homomorphism on scalars. -/
def map {L : Type} [CommRing L] (φ : K →+* L) :
    CliffordAlg K m c →+* CliffordAlg L m (φ ∘ c) where
  toFun x := ⟨fun U => φ (x.val U)⟩
  map_one' := ext fun U => by
    simp only [one_val]
    split_ifs <;> simp
  map_mul' x y := ext fun U => by
    simp only [mul_val, map_sum, map_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    congr 2
    unfold cliffWeight cliffSign
    rw [map_mul, map_intCast, map_prod]
    rfl
  map_zero' := ext fun _ => by simp
  map_add' x y := ext fun U => by simp

lemma map_injective {L : Type} [CommRing L] {φ : K →+* L} (hφ : Function.Injective φ) :
    Function.Injective (map (c := c) φ) := by
  intro x y h
  exact ext fun U => hφ (congrArg (fun z : CliffordAlg L m (φ ∘ c) => z.val U) h)

end CliffordAlg

-- Section 2: Sign-flip involution and twisted-polynomial decomposition

def signFlip {F : Type} [Field F] {m : ℕ} {c : Fin m → F}
    (a : CliffordAlg F m c) : CliffordAlg F m c :=
  ⟨fun S => (-1 : F) ^ S.card * a.val S⟩

@[simp] lemma signFlip_val {F : Type} [Field F] {m : ℕ} {c : Fin m → F}
    (a : CliffordAlg F m c) (S : Finset (Fin m)) :
    (signFlip a).val S = (-1 : F) ^ S.card * a.val S := rfl

lemma sum_even_odd_odd_len {R : Type*} [CommRing R] (d : ℕ) (g : ℕ → R) :
    (∑ a ∈ Finset.range (d + 1), g (2 * a)) + (∑ a ∈ Finset.range d, g (2 * a + 1)) =
      ∑ k ∈ Finset.range (2 * d + 1), g k := by
  induction d with
  | zero => simp
  | succ d' ih =>
    have hL1 : ∑ a ∈ Finset.range (d' + 2), g (2 * a) =
        (∑ a ∈ Finset.range (d' + 1), g (2 * a)) + g (2 * (d' + 1)) :=
      Finset.sum_range_succ (fun a => g (2 * a)) (d' + 1)
    have hL2 : ∑ a ∈ Finset.range (d' + 1), g (2 * a + 1) =
        (∑ a ∈ Finset.range d', g (2 * a + 1)) + g (2 * d' + 1) :=
      Finset.sum_range_succ (fun a => g (2 * a + 1)) d'
    have hR : ∑ k ∈ Finset.range (2 * (d' + 1) + 1), g k =
        (∑ k ∈ Finset.range (2 * d' + 1), g k) + g (2 * d' + 1) + g (2 * (d' + 1)) := by
      rw [show 2 * (d' + 1) + 1 = (2 * d' + 1 + 1) + 1 by omega,
          Finset.sum_range_succ g (2 * d' + 1 + 1),
          Finset.sum_range_succ g (2 * d' + 1),
          show 2 * d' + 1 + 1 = 2 * (d' + 1) by omega]
    rw [hL1, hL2, hR, ← ih]
    ring

lemma sum_even_odd_even_len {R : Type*} [CommRing R] (d : ℕ) (g : ℕ → R) :
    (∑ a ∈ Finset.range (d + 1), g (2 * a)) + (∑ a ∈ Finset.range (d + 1), g (2 * a + 1)) =
      ∑ k ∈ Finset.range (2 * d + 2), g k := by
  induction d with
  | zero => simp [Finset.sum_range_succ]
  | succ d' ih =>
    have hL1 : ∑ a ∈ Finset.range (d' + 2), g (2 * a) =
        (∑ a ∈ Finset.range (d' + 1), g (2 * a)) + g (2 * (d' + 1)) :=
      Finset.sum_range_succ (fun a => g (2 * a)) (d' + 1)
    have hL2 : ∑ a ∈ Finset.range (d' + 2), g (2 * a + 1) =
        (∑ a ∈ Finset.range (d' + 1), g (2 * a + 1)) + g (2 * (d' + 1) + 1) :=
      Finset.sum_range_succ (fun a => g (2 * a + 1)) (d' + 1)
    have hR : ∑ k ∈ Finset.range (2 * (d' + 1) + 2), g k =
        (∑ k ∈ Finset.range (2 * d' + 2), g k) + g (2 * (d' + 1)) + g (2 * (d' + 1) + 1) := by
      rw [show 2 * (d' + 1) + 2 = (2 * d' + 2 + 1) + 1 by omega,
          Finset.sum_range_succ g (2 * d' + 2 + 1),
          Finset.sum_range_succ g (2 * d' + 2),
          show 2 * d' + 2 = 2 * (d' + 1) by omega]
    rw [hL1, hL2, hR, ← ih]
    ring

lemma signFlip_eq_zero_iff {F : Type} [Field F] {m : ℕ} {c : Fin m → F}
    (a : CliffordAlg F m c) : signFlip a = 0 ↔ a = 0 := by
  constructor
  · intro h
    refine CliffordAlg.ext fun S => ?_
    have hS := congrArg (fun z : CliffordAlg F m c => z.val S) h
    simp only [signFlip, CliffordAlg.zero_val] at hS
    have hne : (-1 : F) ^ S.card ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    exact (mul_eq_zero.mp hS).resolve_left hne
  · intro h; subst h; exact CliffordAlg.ext fun S => by simp [signFlip]

lemma invCount_castSucc {m : ℕ} (S T : Finset (Fin m)) :
    invCount (S.map Fin.castSuccEmb) (T.map Fin.castSuccEmb) = invCount S T := by
  unfold invCount
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfilt : (T.map Fin.castSuccEmb).filter (· < Fin.castSuccEmb i) =
      (T.filter (· < i)).map Fin.castSuccEmb := by
    ext x
    rw [Finset.mem_filter, Finset.mem_map, Finset.mem_map]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hlt⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, Fin.castSucc_lt_castSucc_iff.mp hlt⟩, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨hjT, hlt⟩ := Finset.mem_filter.mp hj
      exact ⟨⟨j, hjT, rfl⟩, Fin.castSucc_lt_castSucc_iff.mpr hlt⟩
  rw [hfilt, Finset.card_map]

lemma invCount_castSucc_insert_right {m : ℕ} (S T : Finset (Fin m)) :
    invCount (S.map Fin.castSuccEmb) (insert (Fin.last m) (T.map Fin.castSuccEmb)) =
      invCount S T := by
  rw [← invCount_castSucc S T]
  unfold invCount
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
  have hnotlt : ¬ (Fin.last m < Fin.castSuccEmb i) := not_lt.mpr (Fin.le_last _)
  rw [Finset.filter_insert, if_neg hnotlt]

lemma invCount_castSucc_insert_left {m : ℕ} (S T : Finset (Fin m)) :
    invCount (insert (Fin.last m) (S.map Fin.castSuccEmb)) (T.map Fin.castSuccEmb) =
      T.card + invCount S T := by
  unfold invCount
  have hnotmem : Fin.last m ∉ S.map Fin.castSuccEmb := by
    simp [Fin.castSucc_ne_last]
  rw [Finset.sum_insert hnotmem]
  have hfilt : (T.map Fin.castSuccEmb).filter (· < Fin.last m) = T.map Fin.castSuccEmb := by
    rw [Finset.filter_eq_self]
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
    exact Fin.castSucc_lt_last j
  rw [hfilt, Finset.card_map]
  congr 1
  exact invCount_castSucc S T

lemma invCount_castSucc_insert_both {m : ℕ} (S T : Finset (Fin m)) :
    invCount (insert (Fin.last m) (S.map Fin.castSuccEmb))
      (insert (Fin.last m) (T.map Fin.castSuccEmb)) = T.card + invCount S T := by
  unfold invCount
  have hnotmem : Fin.last m ∉ S.map Fin.castSuccEmb := by
    simp [Fin.castSucc_ne_last]
  rw [Finset.sum_insert hnotmem]
  have hfilt : (insert (Fin.last m) (T.map Fin.castSuccEmb)).filter (· < Fin.last m) =
      T.map Fin.castSuccEmb := by
    rw [Finset.filter_insert, if_neg (lt_irrefl _), Finset.filter_eq_self]
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
    exact Fin.castSucc_lt_last j
  rw [hfilt, Finset.card_map]
  congr 1
  exact invCount_castSucc_insert_right S T

lemma prod_snoc_map {K : Type} [CommRing K] {m : ℕ} (c : Fin m → K) (t : K)
    (A : Finset (Fin m)) :
    (∏ x ∈ A.map Fin.castSuccEmb, Fin.snoc c t x) = ∏ i ∈ A, c i := by
  rw [Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [Fin.snoc_castSucc]

lemma inter_castSucc {m : ℕ} (S T : Finset (Fin m)) :
    S.map Fin.castSuccEmb ∩ T.map Fin.castSuccEmb = (S ∩ T).map Fin.castSuccEmb := by
  ext x; simp only [Finset.mem_inter, Finset.mem_map]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, ⟨j, hj, hij⟩⟩
    have : j = i := Fin.castSuccEmb.injective hij
    subst this; exact ⟨j, ⟨hi, hj⟩, rfl⟩
  · rintro ⟨i, ⟨hiS, hiT⟩, rfl⟩
    exact ⟨⟨i, hiS, rfl⟩, ⟨i, hiT, rfl⟩⟩

lemma inter_castSucc_insert_right {m : ℕ} (S T : Finset (Fin m)) :
    S.map Fin.castSuccEmb ∩ insert (Fin.last m) (T.map Fin.castSuccEmb) =
      (S ∩ T).map Fin.castSuccEmb := by
  rw [← inter_castSucc S T]
  ext x
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_map]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hlast | hT⟩
    · exact absurd hlast (Fin.castSucc_ne_last i)
    · exact ⟨⟨i, hi, rfl⟩, hT⟩
  · rintro ⟨hS, hT⟩
    exact ⟨hS, Or.inr hT⟩

lemma inter_castSucc_insert_left {m : ℕ} (S T : Finset (Fin m)) :
    insert (Fin.last m) (S.map Fin.castSuccEmb) ∩ T.map Fin.castSuccEmb =
      (S ∩ T).map Fin.castSuccEmb := by
  rw [Finset.inter_comm, inter_castSucc_insert_right, Finset.inter_comm]

lemma inter_castSucc_insert_both {m : ℕ} (S T : Finset (Fin m)) :
    insert (Fin.last m) (S.map Fin.castSuccEmb) ∩ insert (Fin.last m) (T.map Fin.castSuccEmb) =
      insert (Fin.last m) ((S ∩ T).map Fin.castSuccEmb) := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_insert]
  rw [← inter_castSucc S T]
  simp only [Finset.mem_inter]
  tauto

lemma symmDiff_castSucc {m : ℕ} (S T : Finset (Fin m)) :
    symmDiff (S.map Fin.castSuccEmb) (T.map Fin.castSuccEmb) =
      (symmDiff S T).map Fin.castSuccEmb := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_map]
  constructor
  · rintro (⟨⟨i, hi, rfl⟩, hT⟩ | ⟨⟨i, hi, rfl⟩, hS⟩)
    · refine ⟨i, Or.inl ⟨hi, fun h => hT ⟨i, h, rfl⟩⟩, rfl⟩
    · refine ⟨i, Or.inr ⟨hi, fun h => hS ⟨i, h, rfl⟩⟩, rfl⟩
  · rintro ⟨i, ⟨hiS, hiT⟩ | ⟨hiT, hiS⟩, rfl⟩
    · left; refine ⟨⟨i, hiS, rfl⟩, ?_⟩
      rintro ⟨j, hj, hji⟩; exact hiT (Fin.castSuccEmb.injective hji ▸ hj)
    · right; refine ⟨⟨i, hiT, rfl⟩, ?_⟩
      rintro ⟨j, hj, hji⟩; exact hiS (Fin.castSuccEmb.injective hji ▸ hj)

lemma symmDiff_castSucc_insert_right {m : ℕ} (S T : Finset (Fin m)) :
    symmDiff (S.map Fin.castSuccEmb) (insert (Fin.last m) (T.map Fin.castSuccEmb)) =
      insert (Fin.last m) ((symmDiff S T).map Fin.castSuccEmb) := by
  rw [← symmDiff_castSucc S T]
  ext x
  have hnotS : Fin.last m ∉ S.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
  by_cases hx : x = Fin.last m
  · subst hx; simp [Finset.mem_symmDiff, hnotS]
  · simp [Finset.mem_symmDiff, hx]

lemma symmDiff_castSucc_insert_left {m : ℕ} (S T : Finset (Fin m)) :
    symmDiff (insert (Fin.last m) (S.map Fin.castSuccEmb)) (T.map Fin.castSuccEmb) =
      insert (Fin.last m) ((symmDiff S T).map Fin.castSuccEmb) := by
  rw [symmDiff_comm, symmDiff_castSucc_insert_right, symmDiff_comm]

lemma symmDiff_castSucc_insert_both {m : ℕ} (S T : Finset (Fin m)) :
    symmDiff (insert (Fin.last m) (S.map Fin.castSuccEmb))
      (insert (Fin.last m) (T.map Fin.castSuccEmb)) = (symmDiff S T).map Fin.castSuccEmb := by
  rw [← symmDiff_castSucc S T]
  ext x
  have hnotS : Fin.last m ∉ S.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
  have hnotT : Fin.last m ∉ T.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
  by_cases hx : x = Fin.last m
  · subst hx; simp [Finset.mem_symmDiff, hnotS, hnotT]
  · simp [Finset.mem_symmDiff, hx]

/-- Sum over `Finset (Fin (m + 1))` splits into subsets without/with `Fin.last m`. -/
lemma sum_finset_succ {M : Type*} [AddCommMonoid M] {m : ℕ} (f : Finset (Fin (m + 1)) → M) :
    ∑ U : Finset (Fin (m + 1)), f U =
      (∑ S : Finset (Fin m), f (S.map Fin.castSuccEmb)) +
      (∑ S : Finset (Fin m), f (insert (Fin.last m) (S.map Fin.castSuccEmb))) := by
  have hpart : (Finset.univ : Finset (Finset (Fin (m + 1)))) =
      (Finset.univ.filter (fun U => Fin.last m ∉ U)) ∪
      (Finset.univ.filter (fun U => Fin.last m ∈ U)) := by
    ext U; simp; tauto
  have hdisj : Disjoint
      (Finset.univ.filter (fun U : Finset (Fin (m + 1)) => Fin.last m ∉ U))
      (Finset.univ.filter (fun U : Finset (Fin (m + 1)) => Fin.last m ∈ U)) := by
    rw [Finset.disjoint_filter]
    intro U _ h1 h2; exact h1 h2
  rw [hpart, Finset.sum_union hdisj]
  congr 1
  · refine (Finset.sum_nbij'
      (fun S : Finset (Fin m) => S.map Fin.castSuccEmb)
      (fun U : Finset (Fin (m + 1)) => Finset.univ.filter (fun i : Fin m => i.castSucc ∈ U))
      ?_ ?_ ?_ ?_ (fun _ _ => rfl)).symm
    · intro S _; simp [Fin.castSucc_ne_last]
    · intro U _; exact Finset.mem_univ _
    · intro S _; ext i; simp
    · intro U hU
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
      ext x
      refine Fin.lastCases ?_ (fun i => ?_) x
      · simp [hU, Fin.castSucc_ne_last]
      · simp
  · refine (Finset.sum_nbij'
      (fun S : Finset (Fin m) => insert (Fin.last m) (S.map Fin.castSuccEmb))
      (fun U : Finset (Fin (m + 1)) => Finset.univ.filter (fun i : Fin m => i.castSucc ∈ U))
      ?_ ?_ ?_ ?_ (fun _ _ => rfl)).symm
    · intro S _; simp
    · intro U _; exact Finset.mem_univ _
    · intro S _; ext i; simp [Fin.castSucc_ne_last]
    · intro U hU
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
      ext x
      refine Fin.lastCases ?_ (fun i => ?_) x
      · simp [hU]
      · simp [Fin.castSucc_ne_last]

/-- Twisted-polynomial degree decomposition of `CliffordAlg (Polynomial F) (m + 1) c_poly`. -/
def comp {F : Type} [Field F] {m : ℕ} {c : Fin m → F}
    (z : CliffordAlg (Polynomial F) (m + 1) (Fin.snoc (Polynomial.C ∘ c) Polynomial.X))
    (n : ℕ) : CliffordAlg F m c :=
  if Even n then
    ⟨fun S => (z.val (S.map Fin.castSuccEmb)).coeff (n / 2)⟩
  else
    ⟨fun S => (z.val (insert (Fin.last m) (S.map Fin.castSuccEmb))).coeff (n / 2)⟩

lemma comp_two_mul {F : Type} [Field F] {m : ℕ} {c : Fin m → F}
    (z : CliffordAlg (Polynomial F) (m + 1) (Fin.snoc (Polynomial.C ∘ c) Polynomial.X))
    (d : ℕ) (S : Finset (Fin m)) :
    (comp z (2 * d)).val S = (z.val (S.map Fin.castSuccEmb)).coeff d := by
  have he : Even (2 * d) := ⟨d, by ring⟩
  simp [comp, he]

lemma comp_two_mul_add_one {F : Type} [Field F] {m : ℕ} {c : Fin m → F}
    (z : CliffordAlg (Polynomial F) (m + 1) (Fin.snoc (Polynomial.C ∘ c) Polynomial.X))
    (d : ℕ) (S : Finset (Fin m)) :
    (comp z (2 * d + 1)).val S =
      (z.val (insert (Fin.last m) (S.map Fin.castSuccEmb))).coeff d := by
  have ho : ¬ Even (2 * d + 1) := by
    rw [Nat.not_even_iff_odd]; exact ⟨d, rfl⟩
  have hdiv : (2 * d + 1) / 2 = d := by omega
  simp [comp, ho, hdiv]

lemma comp_mul {F : Type} [Field F] {m : ℕ} {c : Fin m → F}
    (x y : CliffordAlg (Polynomial F) (m + 1) (Fin.snoc (Polynomial.C ∘ c) Polynomial.X))
    (n : ℕ) :
    comp (x * y) n =
      ∑ k ∈ Finset.range (n + 1),
        comp x k * (if Odd k then signFlip (comp y (n - k)) else comp y (n - k)) := by
  let cP : Fin (m + 1) → Polynomial F := Fin.snoc (Polynomial.C ∘ c) Polynomial.X
  have hw00 : ∀ S T : Finset (Fin m),
      cliffWeight cP (S.map Fin.castSuccEmb) (T.map Fin.castSuccEmb) =
        Polynomial.C (cliffWeight c S T) := by
    intro S T
    unfold cliffWeight cliffSign
    rw [invCount_castSucc, inter_castSucc, prod_snoc_map]
    simp [map_mul, map_prod]
  have hw01 : ∀ S T : Finset (Fin m),
      cliffWeight cP (S.map Fin.castSuccEmb) (insert (Fin.last m) (T.map Fin.castSuccEmb)) =
        Polynomial.C (cliffWeight c S T) := by
    intro S T
    unfold cliffWeight cliffSign
    rw [invCount_castSucc_insert_right, inter_castSucc_insert_right, prod_snoc_map]
    simp [map_mul, map_prod]
  have hw10 : ∀ S T : Finset (Fin m),
      cliffWeight cP (insert (Fin.last m) (S.map Fin.castSuccEmb)) (T.map Fin.castSuccEmb) =
        Polynomial.C (cliffWeight c S T * (-1 : F) ^ T.card) := by
    intro S T
    unfold cliffWeight cliffSign
    rw [invCount_castSucc_insert_left, inter_castSucc_insert_left, prod_snoc_map, pow_add]
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, map_mul, map_pow,
      map_neg, map_one, map_prod, Function.comp_apply]
    ring
  have hw11 : ∀ S T : Finset (Fin m),
      cliffWeight cP (insert (Fin.last m) (S.map Fin.castSuccEmb))
        (insert (Fin.last m) (T.map Fin.castSuccEmb)) =
        Polynomial.X * Polynomial.C (cliffWeight c S T * (-1 : F) ^ T.card) := by
    intro S T
    unfold cliffWeight cliffSign
    rw [invCount_castSucc_insert_both, inter_castSucc_insert_both, pow_add]
    have hnotmem : Fin.last m ∉ (S ∩ T).map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
    rw [Finset.prod_insert hnotmem, prod_snoc_map]
    have hlast : cP (Fin.last m) = Polynomial.X := by simp [cP]
    rw [hlast]
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, map_mul, map_pow,
      map_neg, map_one, map_prod, Function.comp_apply]
    ring
  refine CliffordAlg.ext fun U => ?_
  rw [CliffordAlg.sum_val]
  rcases Nat.even_or_odd n with ⟨d, rfl⟩ | ⟨d, rfl⟩
  · -- Case n = 2 * d (even)
    rw [show d + d = 2 * d by omega, comp_two_mul, CliffordAlg.mul_val, sum_finset_succ,
        Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    have hL1 : ∑ S : Finset (Fin m),
        (cliffWeight cP (S.map Fin.castSuccEmb) (symmDiff (S.map Fin.castSuccEmb) (U.map Fin.castSuccEmb)) *
          x.val (S.map Fin.castSuccEmb) *
          y.val (symmDiff (S.map Fin.castSuccEmb) (U.map Fin.castSuccEmb))).coeff d =
        ∑ a ∈ Finset.range (d + 1), (comp x (2 * a) * comp y (2 * (d - a))).val U := by
      have hterm : ∀ S : Finset (Fin m),
          (cliffWeight cP (S.map Fin.castSuccEmb) (symmDiff (S.map Fin.castSuccEmb) (U.map Fin.castSuccEmb)) *
            x.val (S.map Fin.castSuccEmb) *
            y.val (symmDiff (S.map Fin.castSuccEmb) (U.map Fin.castSuccEmb))).coeff d =
          ∑ a ∈ Finset.range (d + 1),
            cliffWeight c S (symmDiff S U) * (comp x (2 * a)).val S *
              (comp y (2 * (d - a))).val (symmDiff S U) := by
        intro S
        rw [symmDiff_castSucc, hw00, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j => (x.val (S.map Fin.castSuccEmb)).coeff i *
                (y.val ((symmDiff S U).map Fin.castSuccEmb)).coeff j) d,
            Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [comp_two_mul, comp_two_mul]; ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => rfl
    have hL2 : ∑ S : Finset (Fin m),
        (cliffWeight cP (insert (Fin.last m) (S.map Fin.castSuccEmb))
            (symmDiff (insert (Fin.last m) (S.map Fin.castSuccEmb)) (U.map Fin.castSuccEmb)) *
          x.val (insert (Fin.last m) (S.map Fin.castSuccEmb)) *
          y.val (symmDiff (insert (Fin.last m) (S.map Fin.castSuccEmb)) (U.map Fin.castSuccEmb))).coeff d =
        ∑ a ∈ Finset.range d, (comp x (2 * a + 1) * signFlip (comp y (2 * (d - 1 - a) + 1))).val U := by
      cases d with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        refine Finset.sum_eq_zero fun S _ => ?_
        rw [symmDiff_castSucc_insert_left, hw11, mul_assoc, mul_assoc, Polynomial.coeff_X_mul_zero]
      | succ d' =>
        have hterm : ∀ S : Finset (Fin m),
            (cliffWeight cP (insert (Fin.last m) (S.map Fin.castSuccEmb))
                (symmDiff (insert (Fin.last m) (S.map Fin.castSuccEmb)) (U.map Fin.castSuccEmb)) *
              x.val (insert (Fin.last m) (S.map Fin.castSuccEmb)) *
              y.val (symmDiff (insert (Fin.last m) (S.map Fin.castSuccEmb)) (U.map Fin.castSuccEmb))).coeff (d' + 1) =
            ∑ a ∈ Finset.range (d' + 1),
              cliffWeight c S (symmDiff S U) * (comp x (2 * a + 1)).val S *
                (signFlip (comp y (2 * (d' - a) + 1))).val (symmDiff S U) := by
          intro S
          rw [symmDiff_castSucc_insert_left, hw11, mul_assoc, mul_assoc, Polynomial.coeff_X_mul,
              Polynomial.coeff_C_mul, Polynomial.coeff_mul,
              Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                (fun i j => (x.val (insert (Fin.last m) (S.map Fin.castSuccEmb))).coeff i *
                  (y.val (insert (Fin.last m) ((symmDiff S U).map Fin.castSuccEmb))).coeff j) d',
              Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [comp_two_mul_add_one, signFlip_val, comp_two_mul_add_one]
          ring
        simp_rw [hterm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [CliffordAlg.mul_val]
    rw [hL1, hL2]
    rw [← sum_even_odd_odd_len d (fun k => (comp x k * (if Odd k then signFlip (comp y (2 * d - k)) else comp y (2 * d - k))).val U)]
    congr 1
    · refine Finset.sum_congr rfl fun a ha => ?_
      have had : a ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hnotodd : ¬ Odd (2 * a) := Nat.not_odd_iff_even.mpr ⟨a, by ring⟩
      have hsub : 2 * d - 2 * a = 2 * (d - a) := by omega
      simp [hnotodd, hsub]
    · refine Finset.sum_congr rfl fun a ha => ?_
      have had : a < d := Finset.mem_range.mp ha
      have hodd : Odd (2 * a + 1) := ⟨a, rfl⟩
      have hsub : 2 * d - (2 * a + 1) = 2 * (d - 1 - a) + 1 := by omega
      simp [hodd, hsub]
  · -- Case n = 2 * d + 1 (odd)
    rw [comp_two_mul_add_one, CliffordAlg.mul_val, sum_finset_succ,
        Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    have hL1 : ∑ S : Finset (Fin m),
        (cliffWeight cP (S.map Fin.castSuccEmb)
            (symmDiff (S.map Fin.castSuccEmb) (insert (Fin.last m) (U.map Fin.castSuccEmb))) *
          x.val (S.map Fin.castSuccEmb) *
          y.val (symmDiff (S.map Fin.castSuccEmb) (insert (Fin.last m) (U.map Fin.castSuccEmb)))).coeff d =
        ∑ a ∈ Finset.range (d + 1), (comp x (2 * a) * comp y (2 * (d - a) + 1)).val U := by
      have hterm : ∀ S : Finset (Fin m),
          (cliffWeight cP (S.map Fin.castSuccEmb)
              (symmDiff (S.map Fin.castSuccEmb) (insert (Fin.last m) (U.map Fin.castSuccEmb))) *
            x.val (S.map Fin.castSuccEmb) *
            y.val (symmDiff (S.map Fin.castSuccEmb) (insert (Fin.last m) (U.map Fin.castSuccEmb)))).coeff d =
          ∑ a ∈ Finset.range (d + 1),
            cliffWeight c S (symmDiff S U) * (comp x (2 * a)).val S *
              (comp y (2 * (d - a) + 1)).val (symmDiff S U) := by
        intro S
        rw [symmDiff_castSucc_insert_right, hw01, mul_assoc, Polynomial.coeff_C_mul,
            Polynomial.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j => (x.val (S.map Fin.castSuccEmb)).coeff i *
                (y.val (insert (Fin.last m) ((symmDiff S U).map Fin.castSuccEmb))).coeff j) d,
            Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [comp_two_mul, comp_two_mul_add_one]; ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => rfl
    have hL2 : ∑ S : Finset (Fin m),
        (cliffWeight cP (insert (Fin.last m) (S.map Fin.castSuccEmb))
            (symmDiff (insert (Fin.last m) (S.map Fin.castSuccEmb))
              (insert (Fin.last m) (U.map Fin.castSuccEmb))) *
          x.val (insert (Fin.last m) (S.map Fin.castSuccEmb)) *
          y.val (symmDiff (insert (Fin.last m) (S.map Fin.castSuccEmb))
            (insert (Fin.last m) (U.map Fin.castSuccEmb)))).coeff d =
        ∑ a ∈ Finset.range (d + 1), (comp x (2 * a + 1) * signFlip (comp y (2 * (d - a)))).val U := by
      have hterm : ∀ S : Finset (Fin m),
          (cliffWeight cP (insert (Fin.last m) (S.map Fin.castSuccEmb))
              (symmDiff (insert (Fin.last m) (S.map Fin.castSuccEmb))
                (insert (Fin.last m) (U.map Fin.castSuccEmb))) *
            x.val (insert (Fin.last m) (S.map Fin.castSuccEmb)) *
            y.val (symmDiff (insert (Fin.last m) (S.map Fin.castSuccEmb))
              (insert (Fin.last m) (U.map Fin.castSuccEmb)))).coeff d =
          ∑ a ∈ Finset.range (d + 1),
            cliffWeight c S (symmDiff S U) * (comp x (2 * a + 1)).val S *
              (signFlip (comp y (2 * (d - a)))).val (symmDiff S U) := by
        intro S
        rw [symmDiff_castSucc_insert_both, hw10, mul_assoc, Polynomial.coeff_C_mul,
            Polynomial.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j => (x.val (insert (Fin.last m) (S.map Fin.castSuccEmb))).coeff i *
                (y.val ((symmDiff S U).map Fin.castSuccEmb)).coeff j) d,
            Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [comp_two_mul_add_one, signFlip_val, comp_two_mul]
        ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => rfl
    rw [hL1, hL2]
    rw [← sum_even_odd_even_len d (fun k => (comp x k * (if Odd k then signFlip (comp y (2 * d + 1 - k)) else comp y (2 * d + 1 - k))).val U)]
    congr 1
    · refine Finset.sum_congr rfl fun a ha => ?_
      have had : a ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hnotodd : ¬ Odd (2 * a) := Nat.not_odd_iff_even.mpr ⟨a, by ring⟩
      have hsub : 2 * d + 1 - 2 * a = 2 * (d - a) + 1 := by omega
      simp [hnotodd, hsub]
    · refine Finset.sum_congr rfl fun a ha => ?_
      have had : a ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hodd : Odd (2 * a + 1) := ⟨a, rfl⟩
      have hsub : 2 * d + 1 - (2 * a + 1) = 2 * (d - a) := by omega
      simp [hodd, hsub]

lemma exists_max_comp {F : Type} [Field F] {m : ℕ} {c : Fin m → F}
    (z : CliffordAlg (Polynomial F) (m + 1) (Fin.snoc (Polynomial.C ∘ c) Polynomial.X))
    (hz : z ≠ 0) :
    ∃ d : ℕ, comp z d ≠ 0 ∧ ∀ k : ℕ, d < k → comp z k = 0 := by
  let B : ℕ := Finset.univ.sup (fun U => (z.val U).natDegree)
  have hvanish : ∀ k : ℕ, 2 * B + 1 < k → comp z k = 0 := by
    intro k hk
    have hgt : B < k / 2 := by omega
    unfold comp
    split_ifs <;>
    · refine CliffordAlg.ext fun S => ?_
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      exact lt_of_le_of_lt (Finset.le_sup (f := fun U => (z.val U).natDegree) (Finset.mem_univ _)) hgt
  have hne : ∃ k ∈ Finset.range (2 * B + 2), comp z k ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hz
    refine CliffordAlg.ext fun U => ?_
    have hU : ∀ d : ℕ, (z.val U).coeff d = 0 := by
      intro d
      by_cases hlast : Fin.last m ∈ U
      · let S := Finset.univ.filter (fun i : Fin m => i.castSucc ∈ U)
        have hUeq : U = insert (Fin.last m) (S.map Fin.castSuccEmb) := by
          ext x
          refine Fin.lastCases ?_ (fun i => ?_) x
          · simp [hlast]
          · simp [S, Fin.castSucc_ne_last]
        rw [hUeq, ← comp_two_mul_add_one]
        by_cases hle : 2 * d + 1 < 2 * B + 2
        · rw [hall (2 * d + 1) (Finset.mem_range.mpr hle)]; rfl
        · rw [hvanish (2 * d + 1) (by omega)]; rfl
      · let S := Finset.univ.filter (fun i : Fin m => i.castSucc ∈ U)
        have hUeq : U = S.map Fin.castSuccEmb := by
          ext x
          refine Fin.lastCases ?_ (fun i => ?_) x
          · simp [hlast, Fin.castSucc_ne_last]
          · simp [S]
        rw [hUeq, ← comp_two_mul]
        by_cases hle : 2 * d < 2 * B + 2
        · rw [hall (2 * d) (Finset.mem_range.mpr hle)]; rfl
        · rw [hvanish (2 * d) (by omega)]; rfl
    exact Polynomial.ext fun d => by simp [hU d]
  classical
  let S := (Finset.range (2 * B + 2)).filter (fun k => comp z k ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨k, hk1, hk2⟩ := hne
    exact ⟨k, Finset.mem_filter.mpr ⟨hk1, hk2⟩⟩
  refine ⟨S.max' hS, (Finset.mem_filter.mp (Finset.max'_mem S hS)).2, ?_⟩
  intro k hk
  by_contra hkz
  by_cases hlt : k < 2 * B + 2
  · have hmem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hkz⟩
    exact absurd (Finset.le_max' S k hmem) (not_le.mpr hk)
  · exact hkz (hvanish k (by omega))

lemma noZeroDivisors_poly_step (F : Type) [Field F] (m : ℕ) (c : Fin m → F)
    [NoZeroDivisors (CliffordAlg F m c)] :
    NoZeroDivisors (CliffordAlg (Polynomial F) (m + 1) (Fin.snoc (Polynomial.C ∘ c) Polynomial.X)) := by
  constructor
  intro x y hxy
  by_contra hboth
  push Not at hboth
  obtain ⟨hx, hy⟩ := hboth
  obtain ⟨dx, hdx_ne, hdx_max⟩ := exists_max_comp x hx
  obtain ⟨dy, hdy_ne, hdy_max⟩ := exists_max_comp y hy
  have h0 : comp (x * y) (dx + dy) = 0 := by
    rw [hxy]
    unfold comp; split_ifs <;> (exact CliffordAlg.ext fun S => by simp)
  rw [comp_mul] at h0
  rw [Finset.sum_eq_single dx] at h0
  · rw [Nat.add_sub_cancel_left] at h0
    have hfac_ne : (if Odd dx then signFlip (comp y dy) else comp y dy) ≠ 0 := by
      split_ifs
      · exact (signFlip_eq_zero_iff _).not.mpr hdy_ne
      · exact hdy_ne
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact hdx_ne h1
    · exact hfac_ne h2
  · intro k hk hne
    have hle : k ≤ dx + dy := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hgt' : dy < dx + dy - k := by omega
      rw [hdy_max _ hgt']
      split_ifs
      · rw [(signFlip_eq_zero_iff 0).mpr rfl, mul_zero]
      · rw [mul_zero]
    · rw [hdx_max _ hgt, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

lemma noZeroDivisors_ratFunc_step (F : Type) [Field F] (m : ℕ) (c : Fin m → F)
    [NoZeroDivisors (CliffordAlg F m c)] :
    NoZeroDivisors (CliffordAlg (RatFunc F) (m + 1) (Fin.snoc (RatFunc.C ∘ c) RatFunc.X)) := by
  have : NoZeroDivisors
      (CliffordAlg (Polynomial F) (m + 1) (Fin.snoc (Polynomial.C ∘ c) Polynomial.X)) :=
    noZeroDivisors_poly_step F m c
  set φ : Polynomial F →+* RatFunc F := algebraMap (Polynomial F) (RatFunc F)
  have hφ_inj : Function.Injective φ := IsFractionRing.injective (Polynomial F) (RatFunc F)
  have hc_eq : φ ∘ Fin.snoc (Polynomial.C ∘ c) Polynomial.X =
      Fin.snoc (RatFunc.C ∘ c) RatFunc.X := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [φ, RatFunc.algebraMap_X]
    · simp [φ, RatFunc.algebraMap_C]
  constructor
  intro x y hxy
  have hclear : ∀ z : CliffordAlg (RatFunc F) (m + 1) (Fin.snoc (RatFunc.C ∘ c) RatFunc.X),
      ∃ (q : Polynomial F) (z' : CliffordAlg (Polynomial F) (m + 1) (Fin.snoc (Polynomial.C ∘ c) Polynomial.X)),
        q ≠ 0 ∧ ∀ U, φ (z'.val U) = φ q * z.val U := by
    intro z
    let q : Polynomial F := ∏ U : Finset (Fin (m + 1)), (z.val U).denom
    have hq_ne : q ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun U _ => RatFunc.denom_ne_zero (z.val U)
    refine ⟨q, ⟨fun U => (∏ V ∈ Finset.univ.erase U, (z.val V).denom) * (z.val U).num⟩, hq_ne, ?_⟩
    intro U
    have hq_split : q = (∏ V ∈ Finset.univ.erase U, (z.val V).denom) * (z.val U).denom := by
      dsimp only [q]
      rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun V => (z.val V).denom) (Finset.mem_univ U)]
    have hden_ne : φ (z.val U).denom ≠ 0 := by
      intro h0
      exact RatFunc.denom_ne_zero (z.val U) (hφ_inj (h0.trans (map_zero φ).symm))
    have hnum_div : φ (z.val U).num = φ (z.val U).denom * z.val U := by
      have hnd : z.val U = φ (z.val U).num / φ (z.val U).denom := (RatFunc.num_div_denom (z.val U)).symm
      have hmul := (eq_div_iff hden_ne).mp hnd
      rw [mul_comm] at hmul
      exact hmul.symm
    rw [hq_split, map_mul, map_mul, hnum_div]
    ring
  obtain ⟨qx, x', hqx, hx'⟩ := hclear x
  obtain ⟨qy, y', hqy, hy'⟩ := hclear y
  have hmul_zero : x' * y' = 0 := by
    have hmap : CliffordAlg.map φ (x' * y') = 0 := by
      rw [map_mul]
      refine CliffordAlg.ext fun U => ?_
      have hx_eq : ∀ V, (CliffordAlg.map φ x').val V = φ qx * x.val V := hx'
      have hy_eq : ∀ V, (CliffordAlg.map φ y').val V = φ qy * y.val V := hy'
      rw [CliffordAlg.mul_val, CliffordAlg.zero_val]
      have hcw : ∀ S : Finset (Fin (m + 1)),
          cliffWeight (φ ∘ Fin.snoc (Polynomial.C ∘ c) Polynomial.X) S (symmDiff S U) =
          cliffWeight (Fin.snoc (RatFunc.C ∘ c) RatFunc.X) S (symmDiff S U) := by
        intro S; rw [hc_eq]
      have hLHS :
          ∑ S : Finset (Fin (m + 1)),
            cliffWeight (φ ∘ Fin.snoc (Polynomial.C ∘ c) Polynomial.X) S (symmDiff S U) *
              (CliffordAlg.map φ x').val S * (CliffordAlg.map φ y').val (symmDiff S U) =
          φ qx * φ qy * (x * y).val U := by
        rw [CliffordAlg.mul_val, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [hcw S, hx_eq, hy_eq]; ring
      rw [hLHS, hxy, CliffordAlg.zero_val, mul_zero]
    exact CliffordAlg.map_injective hφ_inj (hmap.trans (map_zero _).symm)
  rcases mul_eq_zero.mp hmul_zero with hx0 | hy0
  · left
    refine CliffordAlg.ext fun U => ?_
    have h1 := hx' U
    rw [hx0, CliffordAlg.zero_val, map_zero] at h1
    have hqx' : φ qx ≠ 0 := fun h0 => hqx (hφ_inj (h0.trans (map_zero φ).symm))
    exact (mul_eq_zero.mp h1.symm).resolve_left hqx'
  · right
    refine CliffordAlg.ext fun U => ?_
    have h1 := hy' U
    rw [hy0, CliffordAlg.zero_val, map_zero] at h1
    have hqy' : φ qy ≠ 0 := fun h0 => hqy (hφ_inj (h0.trans (map_zero φ).symm))
    exact (mul_eq_zero.mp h1.symm).resolve_left hqy'

-- Section 3: Countable field tower Q(t_0, ..., t_{m-1})

lemma countable_polynomial (F : Type) [CommSemiring F] [Countable F] : Countable (Polynomial F) := by
  let enc : Polynomial F → List F := fun p => List.ofFn fun i : Fin (p.natDegree + 1) => p.coeff i.val
  have henc : Function.Injective enc := by
    intro p q h
    have hlen : p.natDegree + 1 = q.natDegree + 1 := by
      have := congrArg List.length h
      simpa [enc] using this
    have hdeg : p.natDegree = q.natDegree := by omega
    refine Polynomial.ext fun d => ?_
    by_cases hd : d < p.natDegree + 1
    · have hget := congrArg (fun l : List F => l[d]?) h
      have hdp : d < (enc p).length := by simpa [enc] using hd
      have hdq : d < (enc q).length := by simpa [enc, ← hdeg] using hd
      simp only [List.getElem?_eq_getElem hdp, List.getElem?_eq_getElem hdq, Option.some.injEq,
        enc, List.getElem_ofFn] at hget
      exact hget
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  exact henc.countable

lemma countable_ratFunc (F : Type) [Field F] [Countable F] : Countable (RatFunc F) := by
  have : Countable (Polynomial F) := countable_polynomial F
  have hsurj : Function.Surjective
      (fun p : Polynomial F × Polynomial F =>
        algebraMap (Polynomial F) (RatFunc F) p.1 / algebraMap (Polynomial F) (RatFunc F) p.2) := by
    intro q
    exact ⟨(q.num, q.denom), RatFunc.num_div_denom q⟩
  exact hsurj.countable

/-- Inductive bundle `(K, Field K, CharZero K, Countable K, c, NoZeroDivisors (CliffordAlg K m c))`. -/
structure TowerStage (m : ℕ) where
  K : Type
  instField : Field K
  instCharZero : CharZero K
  instCountable : Countable K
  c : Fin m → K
  hc_ne : ∀ i : Fin m, c i ≠ 0
  instNZD : @NoZeroDivisors (CliffordAlg K m c) (by
    letI := instField; infer_instance) (by
    letI := instField; infer_instance)

noncomputable def buildTower : ∀ m : ℕ, TowerStage m
  | 0 =>
    { K := ℚ
      instField := inferInstance
      instCharZero := inferInstance
      instCountable := inferInstance
      c := Fin.elim0
      hc_ne := fun i => i.elim0
      instNZD := by
        constructor
        intro x y hxy
        by_contra hboth
        push Not at hboth
        obtain ⟨hx, hy⟩ := hboth
        have hx0 : x.val ∅ ≠ 0 := fun h => hx (CliffordAlg.ext fun U => by
          have hU : U = ∅ := by ext i; exact i.elim0
          subst hU; exact h)
        have hy0 : y.val ∅ ≠ 0 := fun h => hy (CliffordAlg.ext fun U => by
          have hU : U = ∅ := by ext i; exact i.elim0
          subst hU; exact h)
        have h0 := congrArg (fun z : CliffordAlg ℚ 0 Fin.elim0 => z.val ∅) hxy
        rw [CliffordAlg.mul_val, Finset.sum_eq_single ∅] at h0
        · simp only [symmDiff_self, Finset.bot_eq_empty, cliffWeight_empty_left, one_mul,
            CliffordAlg.zero_val] at h0
          exact mul_ne_zero hx0 hy0 h0
        · intro S _ hS; exfalso; apply hS; ext i; exact i.elim0
        · intro h; exact absurd (Finset.mem_univ _) h }
  | m + 1 =>
    let prev := buildTower m
    letI : Field prev.K := prev.instField
    letI : CharZero prev.K := prev.instCharZero
    letI : Countable prev.K := prev.instCountable
    letI : NoZeroDivisors (CliffordAlg prev.K m prev.c) := prev.instNZD
    { K := RatFunc prev.K
      instField := inferInstance
      instCharZero := inferInstance
      instCountable := countable_ratFunc prev.K
      c := Fin.snoc (RatFunc.C ∘ prev.c) RatFunc.X
      hc_ne := fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [RatFunc.X_ne_zero]
        · simp only [Fin.snoc_castSucc, Function.comp_apply]
          exact (map_ne_zero (RatFunc.C : prev.K →+* RatFunc prev.K)).mpr (prev.hc_ne j)
      instNZD := noZeroDivisors_ratFunc_step prev.K m prev.c }

-- Section 4: 2*r + 1 pairwise anticommuting generators in CliffordAlg K (2 * r) c

lemma invCount_singleton_self {m : ℕ} (i : Fin m) : invCount ({i} : Finset (Fin m)) {i} = 0 := by
  simp [invCount]

lemma invCount_singleton_pair {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    invCount ({i} : Finset (Fin m)) {j} + invCount ({j} : Finset (Fin m)) {i} = 1 := by
  unfold invCount
  simp only [Finset.sum_singleton]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h1 : ({j} : Finset (Fin m)).filter (· < i) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, h⟩; exact not_lt.mpr hlt.le h
    have h2 : ({i} : Finset (Fin m)).filter (· < j) = {i} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hlt⟩⟩
    rw [h1, h2]; simp
  · have h1 : ({j} : Finset (Fin m)).filter (· < i) = {j} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hgt⟩⟩
    have h2 : ({i} : Finset (Fin m)).filter (· < j) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, h⟩; exact not_lt.mpr hgt.le h
    rw [h1, h2]; simp

lemma invCount_singleton_univ {m : ℕ} (i : Fin m) :
    invCount ({i} : Finset (Fin m)) Finset.univ + invCount Finset.univ ({i} : Finset (Fin m)) = m - 1 := by
  unfold invCount
  rw [Finset.sum_singleton]
  have h2 : ∑ j : Fin m, (({i} : Finset (Fin m)).filter (· < j)).card =
      (Finset.univ.filter (fun j : Fin m => i < j)).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j
    · have hf : ({i} : Finset (Fin m)).filter (· < j) = {i} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun hx => hx.1, fun hx => ⟨hx, hx ▸ h⟩⟩
      rw [hf]; simp [h]
    · have hf : ({i} : Finset (Fin m)).filter (· < j) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hlt⟩; exact h hlt
      rw [hf]; simp [h]
  rw [h2]
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin m => j < i))
      (Finset.univ.filter (fun j : Fin m => i < j)) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2; exact lt_asymm h1 h2
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion : (Finset.univ.filter (fun j : Fin m => j < i)) ∪
      (Finset.univ.filter (fun j : Fin m => i < j)) = Finset.univ.erase i := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      and_true]
    exact (@ne_iff_lt_or_gt (Fin m) _ j i).symm
  rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]

lemma main_proof : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3.H1 := by
  intro r hr
  let st := buildTower (2 * r)
  let : Field st.K := st.instField
  have : CharZero st.K := st.instCharZero
  have : Countable st.K := st.instCountable
  have : NeZero (2 : st.K) := ⟨by norm_num⟩
  have : NoZeroDivisors (CliffordAlg st.K (2 * r) st.c) := st.instNZD
  have : FiniteDimensional st.K (CliffordAlg st.K (2 * r) st.c) :=
    CliffordAlg.finiteDimensional_of_field st.K (2 * r) st.c
  let cFull : Fin (2 * r + 1) → st.K :=
    Fin.snoc st.c
      ((cliffSign (Finset.univ : Finset (Fin (2 * r))) Finset.univ : st.K) *
        ∏ k : Fin (2 * r), st.c k)
  let gFull : Fin (2 * r + 1) → CliffordAlg st.K (2 * r) st.c :=
    Fin.snoc (fun i : Fin (2 * r) => CliffordAlg.basis {i}) (CliffordAlg.basis Finset.univ)
  refine ⟨st.K, inferInstance, inferInstance, inferInstance,
    CliffordAlg st.K (2 * r) st.c, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, cFull, gFull, ?_, ?_, ?_, ?_⟩
  · -- Module.finrank K D = 4 ^ r
    rw [CliffordAlg.finrank_eq, pow_mul]
    norm_num
  · -- ∀ i, cFull i ≠ 0
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · dsimp only [cFull]
      rw [Fin.snoc_last]
      refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun k _ => st.hc_ne k)
      unfold cliffSign
      rw [Int.cast_pow, Int.cast_neg, Int.cast_one]
      exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    · dsimp only [cFull]
      rw [Fin.snoc_castSucc]
      exact st.hc_ne j
  · -- ∀ i, gFull i ^ 2 = algebraMap K D (cFull i)
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · dsimp only [gFull, cFull]
      rw [Fin.snoc_last, Fin.snoc_last, sq, CliffordAlg.basis_mul, symmDiff_self]
      have h1 : (CliffordAlg.basis (⊥ : Finset (Fin (2 * r))) : CliffordAlg st.K (2 * r) st.c) = 1 := rfl
      rw [h1, Algebra.smul_def, mul_one]
      congr 1
      simp [cliffWeight]
    · dsimp only [gFull, cFull]
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc, sq, CliffordAlg.basis_mul, symmDiff_self]
      have h1 : (CliffordAlg.basis (⊥ : Finset (Fin (2 * r))) : CliffordAlg st.K (2 * r) st.c) = 1 := rfl
      rw [h1, Algebra.smul_def, mul_one]
      congr 1
      simp [cliffWeight, cliffSign, invCount_singleton_self]
  · -- ∀ i j, i ≠ j → gFull i * gFull j = -(gFull j * gFull i)
    have hanti_basis : ∀ (S T : Finset (Fin (2 * r))),
        Odd (invCount S T + invCount T S) →
        (CliffordAlg.basis S : CliffordAlg st.K (2 * r) st.c) * CliffordAlg.basis T =
          -(CliffordAlg.basis T * CliffordAlg.basis S) := by
      intro S T hodd
      rw [CliffordAlg.basis_mul, CliffordAlg.basis_mul, symmDiff_comm S T, ← neg_smul]
      congr 1
      unfold cliffWeight cliffSign
      rw [Finset.inter_comm T S, neg_one_pow_neg_of_odd_add hodd]
      push_cast
      ring
    intro i j
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;> intro hij
    · exact (hij rfl).elim
    · dsimp only [gFull]
      rw [Fin.snoc_last, Fin.snoc_castSucc]
      apply hanti_basis
      rw [add_comm, invCount_singleton_univ]
      exact ⟨r - 1, by omega⟩
    · dsimp only [gFull]
      rw [Fin.snoc_castSucc, Fin.snoc_last]
      apply hanti_basis
      rw [invCount_singleton_univ]
      exact ⟨r - 1, by omega⟩
    · dsimp only [gFull]
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      apply hanti_basis
      have hne : i' ≠ j' := fun h => hij (congrArg Fin.castSucc h)
      rw [invCount_singleton_pair hne]
      exact ⟨0, rfl⟩

end OMA_Kaplansky_R3_H1

theorem OMA.solution : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3.H1 :=
  OMA_Kaplansky_R3_H1.main_proof
