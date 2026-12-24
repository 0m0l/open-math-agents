import OMAStatements.S_mo_312272
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_312272

namespace OMA.X312

theorem K_mul_zero (K : FieldChar0) (a : K.Carrier) : K.mul a K.zero = K.zero := by
  have h : K.mul a K.zero = K.add (K.mul a K.zero) (K.mul a K.zero) := by
    rw [← K.left_distrib, K.zero_add]
  have h2 := congrArg (K.add (K.neg (K.mul a K.zero))) h
  rw [K.add_left_neg, ← K.add_assoc, K.add_left_neg, K.zero_add] at h2
  exact h2.symm

def nc (K : FieldChar0) (n : Nat) : K.Carrier := natCast K.zero K.one K.add n

def ic (K : FieldChar0) : Int → K.Carrier
  | Int.ofNat n => nc K n
  | Int.negSucc n => K.neg (nc K (n + 1))

instance toCRing (K : FieldChar0) : CommRing K.Carrier where
  add := K.add
  zero := K.zero
  neg := K.neg
  mul := K.mul
  one := K.one
  sub := fun a b => K.add a (K.neg b)
  sub_eq_add_neg := fun _ _ => rfl
  add_assoc := K.add_assoc
  zero_add := K.zero_add
  add_zero := fun a => by show K.add a K.zero = a; rw [K.add_comm]; exact K.zero_add a
  add_comm := K.add_comm
  neg_add_cancel := K.add_left_neg
  nsmul := @nsmulRec _ ⟨K.zero⟩ ⟨K.add⟩
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := @zsmulRec _ ⟨K.zero⟩ ⟨K.add⟩ ⟨K.neg⟩ (@nsmulRec _ ⟨K.zero⟩ ⟨K.add⟩)
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  npow := @npowRec _ ⟨K.one⟩ ⟨K.mul⟩
  npow_zero := fun _ => rfl
  npow_succ := fun _ _ => rfl
  mul_assoc := K.mul_assoc
  one_mul := K.one_mul
  mul_one := fun a => by show K.mul a K.one = a; rw [K.mul_comm]; exact K.one_mul a
  mul_comm := K.mul_comm
  left_distrib := K.left_distrib
  right_distrib := fun a b c => by
    show K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c)
    rw [K.mul_comm (K.add a b), K.left_distrib, K.mul_comm c, K.mul_comm c]
  zero_mul := fun a => by show K.mul K.zero a = K.zero; rw [K.mul_comm]; exact K_mul_zero K a
  mul_zero := K_mul_zero K
  natCast := nc K
  natCast_zero := rfl
  natCast_succ := fun _ => rfl
  intCast := ic K
  intCast_ofNat := fun _ => rfl
  intCast_negSucc := fun _ => rfl

theorem isField (K : FieldChar0) : IsField K.Carrier :=
  { exists_pair_ne := ⟨K.one, K.zero, K.one_ne_zero⟩
    mul_comm := K.mul_comm
    mul_inv_cancel := fun {a} ha => ⟨K.inv a, K.mul_inv_cancel a ha⟩ }

noncomputable instance toField (K : FieldChar0) : Field K.Carrier := (isField K).toField

theorem nc_eq (K : FieldChar0) (n : Nat) : ((n : K.Carrier)) = natCast K.zero K.one K.add n := rfl

theorem two_ne (K : FieldChar0) : (2 : K.Carrier) ≠ 0 := by
  have h := K.char_zero 2 (by decide)
  intro h2; apply h
  have : ((2 : Nat) : K.Carrier) = 2 := by norm_num
  rw [← nc_eq, this, h2]; rfl

theorem finSum_eq (K : FieldChar0) : ∀ (n : Nat) (f : Fin n → K.Carrier), finSum K n f = ∑ i, f i
  | 0, f => by simp [finSum]; rfl
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc, finSum, finSum_eq K n]; rfl

theorem ratNat : ∀ n : Nat, natCast (0 : ℚ) 1 (· + ·) n = (n : ℚ)
  | 0 => rfl
  | n + 1 => by rw [natCast, ratNat n]; push_cast; rfl

def ratK : FieldChar0 where
  Carrier := ℚ
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  inv := Inv.inv
  decEq := inferInstance
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add
  one_ne_zero := one_ne_zero
  mul_inv_cancel := fun a ha => mul_inv_cancel₀ ha
  char_zero := fun n hn => by rw [ratNat]; exact_mod_cast hn

theorem oddsq (K : FieldChar0) (dim : Nat → Nat) (A : GradedCommAlg K dim) (i : Nat)
    (hi : i % 2 = 1) (x : Fin (dim i) → K.Carrier) : A.mul i i x x = vZero K (dim (i + i)) := by
  have h := A.mul_graded_comm i i x x
  funext j
  have hj := congrFun h j
  have hs : ¬ (i * i) % 2 = 0 := by rw [Nat.mul_mod, hi]; decide
  simp only [castVec, vSmul, signK, hs, if_false, Fin.cast_eq_self] at hj
  show A.mul i i x x j = (0 : K.Carrier)
  have e : A.mul i i x x j = (-1) * A.mul i i x x j := hj
  have h2 : (2 : K.Carrier) * A.mul i i x x j = 0 := by linear_combination e
  exact (mul_eq_zero.mp h2).resolve_left (two_ne K)

theorem skew (K : FieldChar0) (n : Nat) (S : Fin n → Fin n → K.Carrier)
    (hS : ∀ i j, S j i = K.neg (S i j)) (hinj : IsInjectiveMat K S) : n % 2 = 0 := by
  let M : Matrix (Fin n) (Fin n) K.Carrier := Matrix.of S
  have hdet : M.det ≠ 0 := by
    intro hd
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    apply hv0
    have := hinj v (by
      funext i
      have := congrFun hv i
      rw [matVec, finSum_eq]
      exact this)
    exact this
  have hT : M.transpose = -M := by
    ext i j; exact hS i j
  have h1 : M.det = (-1) ^ n * M.det := by
    calc M.det = M.transpose.det := (Matrix.det_transpose M).symm
      _ = (-M).det := by rw [hT]
      _ = (-1) ^ n * M.det := by rw [Matrix.det_neg]; simp
  by_contra hn
  have hodd : (-1 : K.Carrier) ^ n = -1 := by
    rw [neg_one_pow_eq_ite]; simp [Nat.even_iff]; omega
  rw [hodd] at h1
  have h2 : (2 : K.Carrier) * M.det = 0 := by linear_combination h1
  exact hdet ((mul_eq_zero.mp h2).resolve_left (two_ne K))

theorem intforms :
    (∀ m : Nat,
        ∃ a b c d : Int, a * d - b * c = 1 ∧
          ∀ x y : Int, hirzIntForm (2 * m) (a * x + b * y) (c * x + d * y) = hirzIntForm 0 x y) ∧
     (∀ m : Nat,
        ¬ ∃ a b c d : Int,
          ∀ x y : Int, hirzIntForm 0 (a * x + b * y) (c * x + d * y) = hirzIntForm (2 * m + 1) x y) := by
  refine ⟨fun m => ⟨1, m, 0, 1, by ring, fun x y => ?_⟩, fun m => ?_⟩
  · simp only [hirzIntForm]; push_cast; ring
  · rintro ⟨a, b, c, d, h⟩
    have h1 := h 0 1
    simp only [hirzIntForm] at h1
    push_cast at h1
    have : 2 * (b * d) = -(2 * (m : Int) + 1) := by linear_combination h1
    omega


@[simp] theorem Kmul (K : FieldChar0) (a b : K.Carrier) : K.mul a b = a * b := rfl
@[simp] theorem Kadd (K : FieldChar0) (a b : K.Carrier) : K.add a b = a + b := rfl
@[simp] theorem Kneg (K : FieldChar0) (a : K.Carrier) : K.neg a = -a := rfl
@[simp] theorem Kzero (K : FieldChar0) : K.zero = 0 := rfl
@[simp] theorem Kone (K : FieldChar0) : K.one = 1 := rfl
@[simp] theorem Knat' (K : FieldChar0) (n : Nat) : natCast (0 : K.Carrier) 1 K.add n = (n : K.Carrier) := rfl
@[simp] theorem Knat (K : FieldChar0) (n : Nat) : natCast K.zero K.one K.add n = (n : K.Carrier) := rfl

theorem matVec_eq (K : FieldChar0) {m n : Nat} (M : Fin m → Fin n → K.Carrier) (v : Fin n → K.Carrier) :
    matVec K M v = (Matrix.of M).mulVec v := by
  funext i; rw [matVec, finSum_eq]; rfl

theorem matMul_eq (K : FieldChar0) {m k n : Nat} (M : Fin m → Fin k → K.Carrier) (N : Fin k → Fin n → K.Carrier) :
    Matrix.of (matMul K M N) = Matrix.of M * Matrix.of N := by
  ext i j; simp only [Matrix.of_apply, matMul, finSum_eq, Matrix.mul_apply]; rfl

theorem matId_eq (K : FieldChar0) (n : Nat) : Matrix.of (matId K n) = (1 : Matrix (Fin n) (Fin n) K.Carrier) := by
  ext i j; simp only [Matrix.of_apply, matId, Matrix.one_apply]; rfl

theorem inv_vec (K : FieldChar0) {m n : Nat} (M : Fin m → Fin n → K.Carrier) (h : IsInvertible K M) :
    ∃ N : Fin n → Fin m → K.Carrier, (∀ v, matVec K N (matVec K M v) = v) ∧ (∀ w, matVec K M (matVec K N w) = w) := by
  obtain ⟨N, h1, h2⟩ := h
  refine ⟨N, fun v => ?_, fun w => ?_⟩
  · rw [matVec_eq, matVec_eq, Matrix.mulVec_mulVec, ← matMul_eq, h2, matId_eq, Matrix.one_mulVec]
  · rw [matVec_eq, matVec_eq, Matrix.mulVec_mulVec, ← matMul_eq, h1, matId_eq, Matrix.one_mulVec]

theorem inv_dim (K : FieldChar0) {m n : Nat} (M : Fin m → Fin n → K.Carrier) (h : IsInvertible K M) : m = n := by
  obtain ⟨N, h1, h2⟩ := inv_vec K M h
  let e : (Fin n → K.Carrier) ≃ₗ[K.Carrier] (Fin m → K.Carrier) :=
    { toFun := matVec K M
      invFun := matVec K N
      map_add' := fun u v => by simp only [matVec_eq, Matrix.mulVec_add]
      map_smul' := fun c v => by simp only [matVec_eq, Matrix.mulVec_smul]; rfl
      left_inv := h1
      right_inv := h2 }
  have := e.finrank_eq
  simpa using this.symm

theorem inj_le (K : FieldChar0) {m n : Nat} (f : (Fin n → K.Carrier) →ₗ[K.Carrier] (Fin m → K.Carrier))
    (hf : Function.Injective f) : n ≤ m := by
  have := LinearMap.finrank_le_finrank_of_injective hf
  simpa using this

theorem stdBasis_eq (K : FieldChar0) {n : Nat} (c : Fin n) : stdBasis K c = Pi.single c (1 : K.Carrier) := by
  funext j; simp only [stdBasis, Pi.single_apply]
  by_cases h : c = j
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h)]; rfl

/-- linear expansion -/
theorem lin_expand (K : FieldChar0) {m n : Nat} (φ : (Fin n → K.Carrier) → (Fin m → K.Carrier))
    (hadd : ∀ u v, φ (u + v) = φ u + φ v) (hsmul : ∀ (c : K.Carrier) v, φ (c • v) = c • φ v)
    (v : Fin n → K.Carrier) (r : Fin m) : φ v r = ∑ c, φ (stdBasis K c) r * v c := by
  let f : (Fin n → K.Carrier) →ₗ[K.Carrier] (Fin m → K.Carrier) :=
    { toFun := φ, map_add' := hadd, map_smul' := hsmul }
  have h1 := LinearMap.congr_fun (Matrix.toLin'_toMatrix' f).symm v
  have h2 := congrFun h1 r
  change φ v r = _ at h2
  rw [h2, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [LinearMap.toMatrix'_apply, stdBasis_eq]; rfl


theorem castVec_heq {K : FieldChar0} {m n : Nat} (h : m = n) (v : Fin m → K.Carrier) :
    HEq (castVec h v) v := by subst h; rfl

theorem castVec_inj {K : FieldChar0} {m n : Nat} (h : m = n) (v w : Fin m → K.Carrier)
    (e : castVec h v = castVec h w) : v = w := by subst h; exact e

theorem heq_eq_vz {K : FieldChar0} {n n' : Nat} (h : n = n') (v : Fin n → K.Carrier)
    (hv : HEq v (vZero K n')) : v = vZero K n := by subst h; exact eq_of_heq hv

theorem smulH {K : FieldChar0} {n n' : Nat} (h : n = n') (c : K.Carrier) (v : Fin n → K.Carrier)
    (w : Fin n' → K.Carrier) (hv : HEq v w) : HEq (vSmul K c v) (vSmul K c w) := by
  subst h; cases hv; rfl

theorem vSmul_one (K : FieldChar0) {n : Nat} (v : Fin n → K.Carrier) : vSmul K K.one v = v := by
  funext i; simp [vSmul]

theorem vSmul_vSmul (K : FieldChar0) {n : Nat} (a b : K.Carrier) (v : Fin n → K.Carrier) :
    vSmul K a (vSmul K b v) = vSmul K (a * b) v := by
  funext i; simp [vSmul, mul_assoc]

theorem signK_even (K : FieldChar0) (n : Nat) (h : n % 2 = 0) : signK K n = K.one := by
  simp [signK, h]

theorem signK_odd (K : FieldChar0) (n : Nat) (h : n % 2 = 1) : signK K n = -1 := by
  simp [signK, h]

section alg
variable {K : FieldChar0} {dim : Nat → Nat} (A : GradedCommAlg K dim)

theorem mul_congrH {i i' j j' : Nat} (hi : i = i') (hj : j = j') {x : Fin (dim i) → K.Carrier}
    {x' : Fin (dim i') → K.Carrier} {y : Fin (dim j) → K.Carrier} {y' : Fin (dim j') → K.Carrier}
    (hx : HEq x x') (hy : HEq y y') : HEq (A.mul i j x y) (A.mul i' j' x' y') := by
  subst hi; subst hj; cases hx; cases hy; rfl

theorem assocH (i j k : Nat) (x : Fin (dim i) → K.Carrier) (y : Fin (dim j) → K.Carrier)
    (z : Fin (dim k) → K.Carrier) :
    HEq (A.mul (i + j) k (A.mul i j x y) z) (A.mul i (j + k) x (A.mul j k y z)) :=
  (castVec_heq _ _).symm.trans (heq_of_eq (A.mul_assoc i j k x y z))

theorem commH (i j : Nat) (x : Fin (dim i) → K.Carrier) (y : Fin (dim j) → K.Carrier) :
    HEq (A.mul i j x y) (vSmul K (signK K (i * j)) (A.mul j i y x)) :=
  (castVec_heq _ _).symm.trans (heq_of_eq (A.mul_graded_comm i j x y))

theorem mul_zero_left (i j : Nat) (y : Fin (dim j) → K.Carrier) :
    A.mul i j (vZero K (dim i)) y = vZero K (dim (i + j)) := by
  have h := A.mul_smul_left i j K.zero (vZero K (dim i)) y
  have e : vSmul K K.zero (vZero K (dim i)) = vZero K (dim i) := by funext r; simp [vSmul, vZero]
  rw [e] at h; rw [h]; funext r; simp [vSmul, vZero]

theorem mul_zero_right (i j : Nat) (x : Fin (dim i) → K.Carrier) :
    A.mul i j x (vZero K (dim j)) = vZero K (dim (i + j)) := by
  have h := A.mul_smul_right i j K.zero x (vZero K (dim j))
  have e : vSmul K K.zero (vZero K (dim j)) = vZero K (dim j) := by funext r; simp [vSmul, vZero]
  rw [e] at h; rw [h]; funext r; simp [vSmul, vZero]

theorem expand_right (i j : Nat) (x : Fin (dim i) → K.Carrier) {m : Nat} (h : dim (i + j) = m)
    (v : Fin (dim j) → K.Carrier) (r : Fin m) :
    castVec h (A.mul i j x v) r = ∑ c, castVec h (A.mul i j x (stdBasis K c)) r * v c :=
  lin_expand K (fun v => castVec h (A.mul i j x v))
    (fun u w => by
      have := A.mul_add_right i j x u w
      show castVec h (A.mul i j x (vAdd K u w)) = _
      rw [this]; rfl)
    (fun c w => by
      have := A.mul_smul_right i j c x w
      show castVec h (A.mul i j x (vSmul K c w)) = _
      rw [this]; rfl) v r

theorem expand_left (i j : Nat) (y : Fin (dim j) → K.Carrier) {m : Nat} (h : dim (i + j) = m)
    (v : Fin (dim i) → K.Carrier) (r : Fin m) :
    castVec h (A.mul i j v y) r = ∑ c, castVec h (A.mul i j (stdBasis K c) y) r * v c :=
  lin_expand K (fun v => castVec h (A.mul i j v y))
    (fun u w => by
      have := A.mul_add_left i j u w y
      show castVec h (A.mul i j (vAdd K u w) y) = _
      rw [this]; rfl)
    (fun c w => by
      have := A.mul_smul_left i j c w y
      show castVec h (A.mul i j (vSmul K c w) y) = _
      rw [this]; rfl) v r

end alg


section pdhl
variable {K : FieldChar0} {dim : Nat → Nat} (A : GradedCommAlg K dim)

theorem vec1_zero {n : Nat} (h : n = 1) (w : Fin n → K.Carrier)
    (h0 : castVec h w ⟨0, Nat.zero_lt_one⟩ = 0) : w = vZero K n := by
  funext r
  have : r = Fin.cast h.symm ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := r.2; simp; omega)
  rw [this]; exact h0

theorem pd_inj (d : Nat) (hpd : PoincareDuality K A d) (j m : Nat) (hj : j ≤ 2 * d)
    (hm : m = 2 * d - j) (v : Fin (dim m) → K.Carrier)
    (h : ∀ w, A.mul j m w v = vZero K _) : v = vZero K _ := by
  subst hm
  obtain ⟨-, htop, -, hinv⟩ := hpd
  obtain ⟨N, h1, -⟩ := inv_vec K _ (hinv j hj)
  have hM : matVec K (pdMatrix K A d htop j hj) v = vZero K _ := by
    funext a
    rw [matVec, finSum_eq]
    have hdeg : dim (j + (2 * d - j)) = 1 :=
      Eq.trans (congrArg dim (Nat.add_sub_of_le hj)) htop
    have := expand_right A j (2 * d - j) (stdBasis K a) hdeg v ⟨0, Nat.zero_lt_one⟩
    rw [h] at this
    have e : castVec hdeg (vZero K (dim (j + (2 * d - j)))) ⟨0, Nat.zero_lt_one⟩ = 0 := rfl
    exact this.symm.trans e
  rw [← h1 v, hM]
  funext r; rw [matVec, finSum_eq]; simp [vZero]

theorem lef_vec (d : Nat) (L : Fin (dim 2) → K.Carrier) (i : Nat) (hi : i ≤ d)
    (h : dim (i + 2 * (d - i)) = dim (2 * d - i)) (u : Fin (dim i) → K.Carrier) :
    matVec K (lefschetzMatrix K A d L i hi) u = castVec h (A.mul i (2 * (d - i)) u (powL K A L (d - i))) := by
  funext r
  rw [matVec, finSum_eq, expand_left A i (2 * (d - i)) (powL K A L (d - i)) h u r]
  rfl

theorem lef_inj (d : Nat) (L : Fin (dim 2) → K.Carrier) (i : Nat) (hi : i ≤ d)
    (hL : IsInvertible K (lefschetzMatrix K A d L i hi)) (u : Fin (dim i) → K.Carrier)
    (hu : A.mul i (2 * (d - i)) u (powL K A L (d - i)) = vZero K _) : u = vZero K _ := by
  have h : dim (i + 2 * (d - i)) = dim (2 * d - i) := congrArg dim (by omega)
  obtain ⟨N, h1, -⟩ := inv_vec K _ hL
  rw [← h1 u, lef_vec A d L i hi h, hu]
  funext r; rw [matVec, finSum_eq]; simp [vZero, castVec]

theorem lef_surj (d : Nat) (L : Fin (dim 2) → K.Carrier) (i : Nat) (hi : i ≤ d)
    (hL : IsInvertible K (lefschetzMatrix K A d L i hi)) (w : Fin (dim (i + 2 * (d - i))) → K.Carrier) :
    ∃ u, A.mul i (2 * (d - i)) u (powL K A L (d - i)) = w := by
  have h : dim (i + 2 * (d - i)) = dim (2 * d - i) := congrArg dim (by omega)
  obtain ⟨N, -, h2⟩ := inv_vec K _ hL
  refine ⟨matVec K N (castVec h w), ?_⟩
  apply castVec_inj h
  rw [← lef_vec A d L i hi h, h2]

theorem pow_step (L : Fin (dim 2) → K.Carrier) (i k : Nat) (x : Fin (dim i) → K.Carrier)
    (hx : A.mul i 2 x L = vZero K _) :
    A.mul i (2 * (k + 1)) x (powL K A L (k + 1)) = vZero K _ := by
  apply heq_eq_vz (congrArg dim (show i + 2 * (k + 1) = i + 2 + 2 * k by omega))
  have e1 : HEq (powL K A L (k + 1)) (A.mul 2 (2 * k) L (powL K A L k)) := by
    have := commH A (2 * k) 2 (powL K A L k) L
    rw [signK_even K _ (by omega), vSmul_one] at this
    exact this
  refine (mul_congrH A rfl (by omega) HEq.rfl e1).trans ?_
  refine (assocH A i 2 (2 * k) x L (powL K A L k)).symm.trans ?_
  rw [hx, mul_zero_left]

theorem pdhl_sym (d : Nat) (hpd : PoincareDuality K A d) (i : Nat) (hi : i ≤ 2 * d) :
    dim i = dim (2 * d - i) := by
  obtain ⟨-, htop, -, hinv⟩ := hpd
  exact inv_dim K _ (hinv i hi)

theorem pdhl_mono (d : Nat) (hhl : HardLefschetz K A d) (i : Nat) (hi : i + 1 ≤ d) :
    dim i ≤ dim (i + 2) := by
  obtain ⟨L, hL⟩ := hhl
  let f : (Fin (dim i) → K.Carrier) →ₗ[K.Carrier] (Fin (dim (i + 2)) → K.Carrier) :=
    { toFun := fun x => A.mul i 2 x L
      map_add' := fun u v => A.mul_add_left i 2 u v L
      map_smul' := fun c v => A.mul_smul_left i 2 c v L }
  apply inj_le K f
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hk : d - i = (d - i - 1) + 1 := by omega
  apply lef_inj A d L i (by omega) (hL i (by omega)) x
  have := pow_step A L i (d - i - 1) x hx
  rw [← hk] at this
  exact this

end pdhl


section odd
variable {K : FieldChar0} {dim : Nat → Nat} (A : GradedCommAlg K dim)

theorem skewH (i k : Nat) (hi : i % 2 = 1) (P : Fin (dim (2 * k)) → K.Carrier)
    (x y : Fin (dim i) → K.Carrier) :
    A.mul (i + 2 * k) i (A.mul i (2 * k) x P) y =
      vSmul K (-1) (A.mul (i + 2 * k) i (A.mul i (2 * k) y P) x) := by
  have s1 : signK K ((i + 2 * k) * i) = -1 := signK_odd K _ (by
    rw [Nat.mul_mod, Nat.add_mod, hi, Nat.mul_mod_right])
  have s2 : signK K (i * i) = -1 := signK_odd K _ (by rw [Nat.mul_mod, hi])
  have s3 : signK K (i * (i + 2 * k)) = -1 := signK_odd K _ (by
    rw [Nat.mul_mod, Nat.add_mod, hi, Nat.mul_mod_right])
  -- (xP)y ≅ -(y(xP))
  have c1 := commH A (i + 2 * k) i (A.mul i (2 * k) x P) y
  rw [s1] at c1
  -- y(xP) ≅ (yx)P
  have c2 := (assocH A i i (2 * k) y x P).symm
  -- yx = -(xy)
  have c3 : A.mul i i y x = vSmul K (-1) (A.mul i i x y) := by
    have := commH A i i y x; rw [s2] at this; exact eq_of_heq this
  rw [c3, A.mul_smul_left] at c2
  have c4 := assocH A i i (2 * k) x y P
  have c5 := commH A i (i + 2 * k) x (A.mul i (2 * k) y P)
  rw [s3] at c5
  have hd1 : dim (i + (i + 2 * k)) = dim (i + 2 * k + i) := congrArg dim (by omega)
  have hd2 : dim (i + i + 2 * k) = dim (i + 2 * k + i) := congrArg dim (by omega)
  have t := c1.trans (smulH hd1 _ _ _ (c2.trans (smulH hd2 _ _ _ (c4.trans c5))))
  rw [vSmul_vSmul, vSmul_vSmul] at t
  have := eq_of_heq t
  rw [this]; congr 1; simp

theorem odd_le (d : Nat) (hpd : PoincareDuality K A d) (hhl : HardLefschetz K A d) (i : Nat)
    (hi : i % 2 = 1) (hid : i ≤ d) : dim i % 2 = 0 := by
  obtain ⟨L, hL⟩ := hhl
  have htop := hpd.2.1
  have hS1 : dim (i + 2 * (d - i) + i) = 1 := by
    have : i + 2 * (d - i) + i = 2 * d := by omega
    rw [this]; exact htop
  let P := powL K A L (d - i)
  let S : Fin (dim i) → Fin (dim i) → K.Carrier := fun a b =>
    castVec hS1 (A.mul (i + 2 * (d - i)) i (A.mul i (2 * (d - i)) (stdBasis K a) P) (stdBasis K b))
      ⟨0, Nat.zero_lt_one⟩
  apply skew K (dim i) S
  · intro a b
    show _ = -_
    simp only [S]
    rw [skewH A i (d - i) hi P (stdBasis K b) (stdBasis K a)]
    simp [castVec, vSmul]
  · intro v hv
    have h1 : ∀ a, A.mul (i + 2 * (d - i)) i (A.mul i (2 * (d - i)) (stdBasis K a) P) v = vZero K _ := by
      intro a
      apply vec1_zero hS1
      have e := congrFun hv a
      rw [matVec, finSum_eq] at e
      rw [expand_right A _ _ _ hS1 v]
      exact e
    have h2 : ∀ u, A.mul (i + 2 * (d - i)) i (A.mul i (2 * (d - i)) u P) v = vZero K _ := by
      intro u
      apply vec1_zero hS1
      have := lin_expand K (fun u => castVec hS1 (A.mul (i + 2 * (d - i)) i (A.mul i (2 * (d - i)) u P) v))
        (fun u w => by
          show castVec hS1 (A.mul _ i (A.mul i _ (vAdd K u w) P) v) = _
          rw [A.mul_add_left, A.mul_add_left]; rfl)
        (fun c w => by
          show castVec hS1 (A.mul _ i (A.mul i _ (vSmul K c w) P) v) = _
          rw [A.mul_smul_left, A.mul_smul_left]; rfl) u ⟨0, Nat.zero_lt_one⟩
      rw [this]
      refine Finset.sum_eq_zero fun c _ => ?_
      show castVec hS1 (A.mul _ i (A.mul i _ (stdBasis K c) P) v) _ * _ = 0
      rw [h1 c]; simp [castVec, vZero]
    have h3 : ∀ w, A.mul (i + 2 * (d - i)) i w v = vZero K _ := by
      intro w
      obtain ⟨u, rfl⟩ := lef_surj A d L i hid (hL i hid) w
      exact h2 u
    exact pd_inj A d hpd (i + 2 * (d - i)) i (by omega) (by omega) v h3

theorem pdhl_odd (d : Nat) (hpd : PoincareDuality K A d) (hhl : HardLefschetz K A d) (i : Nat)
    (hi : i % 2 = 1) : dim i % 2 = 0 := by
  by_cases h1 : 2 * d < i
  · rw [hpd.2.2.1 i h1]
  by_cases h2 : i ≤ d
  · exact odd_le A d hpd hhl i hi h2
  · rw [pdhl_sym A d hpd i (by omega)]
    exact odd_le A d hpd hhl (2 * d - i) (by omega) (by omega)

end odd


theorem fin0 {K : FieldChar0} {n : Nat} (h : n = 0) (f g : Fin n → K.Carrier) : f = g := by
  funext r; have := r.2; omega

theorem hopfDim_big (n : Nat) (h : 4 < n) : hopfDim n = 0 := by
  match n, h with
  | n + 5, _ => rfl

theorem nlDim_big (n : Nat) (h : 4 < n) : nlDim n = 0 := by
  match n, h with
  | n + 5, _ => rfl

theorem hirzDim_big (n : Nat) (h : 4 < n) : hirzDim n = 0 := by
  match n, h with
  | n + 5, _ => rfl

set_option maxHeartbeats 4000000 in
theorem hopf_add_left (K : FieldChar0) : ∀ i j x₁ x₂ y,
    hopfMul K i j (vAdd K x₁ x₂) y = vAdd K (hopfMul K i j x₁ y) (hopfMul K i j x₂ y) := by
  intro i j x₁ x₂ y
  by_cases h : i + j ≤ 4
  · have hi : i ≤ 4 := by omega
    have hj : j ≤ 4 := by omega
    interval_cases i <;> interval_cases j <;> (funext idx; fin_cases idx <;> simp [hopfMul, vAdd] <;> ring)
  · exact fin0 (hopfDim_big _ (by omega)) _ _

set_option maxHeartbeats 4000000 in
theorem hopf_add_right (K : FieldChar0) : ∀ i j x y₁ y₂,
    hopfMul K i j x (vAdd K y₁ y₂) = vAdd K (hopfMul K i j x y₁) (hopfMul K i j x y₂) := by
  intro i j x y₁ y₂
  by_cases h : i + j ≤ 4
  · have hi : i ≤ 4 := by omega
    have hj : j ≤ 4 := by omega
    interval_cases i <;> interval_cases j <;> (funext idx; fin_cases idx <;> simp [hopfMul, vAdd] <;> ring)
  · exact fin0 (hopfDim_big _ (by omega)) _ _

set_option maxHeartbeats 4000000 in
theorem hopf_smul_left (K : FieldChar0) : ∀ i j c x y,
    hopfMul K i j (vSmul K c x) y = vSmul K c (hopfMul K i j x y) := by
  intro i j c x y
  by_cases h : i + j ≤ 4
  · have hi : i ≤ 4 := by omega
    have hj : j ≤ 4 := by omega
    interval_cases i <;> interval_cases j <;> (funext idx; fin_cases idx <;> simp [hopfMul, vSmul] <;> ring)
  · exact fin0 (hopfDim_big _ (by omega)) _ _

set_option maxHeartbeats 4000000 in
theorem hopf_smul_right (K : FieldChar0) : ∀ i j c x y,
    hopfMul K i j x (vSmul K c y) = vSmul K c (hopfMul K i j x y) := by
  intro i j c x y
  by_cases h : i + j ≤ 4
  · have hi : i ≤ 4 := by omega
    have hj : j ≤ 4 := by omega
    interval_cases i <;> interval_cases j <;> (funext idx; fin_cases idx <;> simp [hopfMul, vSmul] <;> ring)
  · exact fin0 (hopfDim_big _ (by omega)) _ _

set_option maxHeartbeats 8000000 in
theorem hopf_assoc (K : FieldChar0) : ∀ i j k x y z,
    castVec (congrArg hopfDim (Nat.add_assoc i j k)) (hopfMul K (i + j) k (hopfMul K i j x y) z) =
      hopfMul K i (j + k) x (hopfMul K j k y z) := by
  intro i j k x y z
  by_cases h : i + j + k ≤ 4
  · have hi : i ≤ 4 := by omega
    have hj : j ≤ 4 := by omega
    have hk : k ≤ 4 := by omega
    interval_cases i <;> interval_cases j <;> interval_cases k <;>
      (funext idx; fin_cases idx <;> simp [hopfMul, castVec] <;> ring)
  · exact fin0 (hopfDim_big _ (by omega)) _ _

set_option maxHeartbeats 4000000 in
theorem hopf_comm (K : FieldChar0) : ∀ i j x y,
    castVec (congrArg hopfDim (Nat.add_comm i j)) (hopfMul K i j x y) =
      vSmul K (signK K (i * j)) (hopfMul K j i y x) := by
  intro i j x y
  by_cases h : i + j ≤ 4
  · have hi : i ≤ 4 := by omega
    have hj : j ≤ 4 := by omega
    interval_cases i <;> interval_cases j <;> (funext idx; fin_cases idx <;> simp [hopfMul, castVec, vSmul, signK] <;> ring)
  · exact fin0 (hopfDim_big _ (by omega)) _ _

theorem hopf_one_left (K : FieldChar0) : ∀ j y,
    castVec (congrArg hopfDim (Nat.zero_add j)) (hopfMul K 0 j (fun _ => K.one) y) = y := by
  intro j y
  funext idx; simp [hopfMul, castVec]

set_option maxHeartbeats 4000000 in
theorem hopf_one_right (K : FieldChar0) : ∀ i x,
    castVec (congrArg hopfDim (Nat.add_zero i)) (hopfMul K i 0 x (fun _ => K.one)) = x := by
  intro i x
  by_cases h : i ≤ 4
  · interval_cases i <;> (funext idx; fin_cases idx <;> simp [hopfMul, castVec])
  · exact fin0 (hopfDim_big _ (by omega)) _ _

def hopfAlg (K : FieldChar0) : GradedCommAlg K hopfDim where
  unit := fun _ => K.one
  mul := hopfMul K
  mul_add_left := hopf_add_left K
  mul_smul_left := hopf_smul_left K
  mul_add_right := hopf_add_right K
  mul_smul_right := hopf_smul_right K
  mul_assoc := hopf_assoc K
  mul_graded_comm := hopf_comm K
  mul_one_left := hopf_one_left K
  mul_one_right := hopf_one_right K

set_option maxHeartbeats 4000000 in
theorem nl_add_left (K : FieldChar0)  : ∀ i j x₁ x₂ y,
    nlMul K i j (vAdd K x₁ x₂) y = vAdd K (nlMul K i j x₁ y) (nlMul K i j x₂ y) := by
  intro i j x₁ x₂ y
  by_cases h : i + j ≤ 4
  · have hi : i ≤ 4 := by omega
    have hj : j ≤ 4 := by omega
    interval_cases i <;> interval_cases j <;> (funext idx; fin_cases idx <;> simp [nlMul, vAdd] <;> ring)
  · exact fin0 (nlDim_big _ (by omega)) _ _

set_option maxHeartbeats 4000000 in
theorem nl_add_right (K : FieldChar0)  : ∀ i j x y₁ y₂,
    nlMul K i j x (vAdd K y₁ y₂) = vAdd K (nlMul K i j x y₁) (nlMul K i j x y₂) := by
  intro i j x y₁ y₂
  by_cases h : i + j ≤ 4
  · have hi : i ≤ 4 := by omega
    have hj : j ≤ 4 := by omega
    interval_cases i <;> interval_cases j <;> (funext idx; fin_cases idx <;> simp [nlMul, vAdd] <;> ring)
  · exact fin0 (nlDim_big _ (by omega)) _ _

set_option maxHeartbeats 4000000 in
theorem nl_smul_left (K : FieldChar0)  : ∀ i j c x y,
    nlMul K i j (vSmul K c x) y = vSmul K c (nlMul K i j x y) := by
  intro i j c x y
  by_cases h : i + j ≤ 4
  · have hi : i ≤ 4 := by omega
    have hj : j ≤ 4 := by omega
    interval_cases i <;> interval_cases j <;> (funext idx; fin_cases idx <;> simp [nlMul, vSmul] <;> ring)
  · exact fin0 (nlDim_big _ (by omega)) _ _

set_option maxHeartbeats 4000000 in
theorem nl_smul_right (K : FieldChar0)  : ∀ i j c x y,
    nlMul K i j x (vSmul K c y) = vSmul K c (nlMul K i j x y) := by
  intro i j c x y
  by_cases h : i + j ≤ 4
  · have hi : i ≤ 4 := by omega
    have hj : j ≤ 4 := by omega
    interval_cases i <;> interval_cases j <;> (funext idx; fin_cases idx <;> simp [nlMul, vSmul] <;> ring)
  · exact fin0 (nlDim_big _ (by omega)) _ _

set_option maxHeartbeats 8000000 in
theorem nl_assoc (K : FieldChar0)  : ∀ i j k x y z,
    castVec (congrArg nlDim (Nat.add_assoc i j k)) (nlMul K (i + j) k (nlMul K i j x y) z) =
      nlMul K i (j + k) x (nlMul K j k y z) := by
  intro i j k x y z
  by_cases h : i + j + k ≤ 4
  · have hi : i ≤ 4 := by omega
    have hj : j ≤ 4 := by omega
    have hk : k ≤ 4 := by omega
    interval_cases i <;> interval_cases j <;> interval_cases k <;>
      (funext idx; fin_cases idx <;> simp [nlMul, castVec] <;> ring)
  · exact fin0 (nlDim_big _ (by omega)) _ _

set_option maxHeartbeats 4000000 in
theorem nl_comm (K : FieldChar0)  : ∀ i j x y,
    castVec (congrArg nlDim (Nat.add_comm i j)) (nlMul K i j x y) =
      vSmul K (signK K (i * j)) (nlMul K j i y x) := by
  intro i j x y
  by_cases h : i + j ≤ 4
  · have hi : i ≤ 4 := by omega
    have hj : j ≤ 4 := by omega
    interval_cases i <;> interval_cases j <;> (funext idx; fin_cases idx <;> simp [nlMul, castVec, vSmul, signK] <;> ring)
  · exact fin0 (nlDim_big _ (by omega)) _ _

theorem nl_one_left (K : FieldChar0)  : ∀ j y,
    castVec (congrArg nlDim (Nat.zero_add j)) (nlMul K 0 j (fun _ => K.one) y) = y := by
  intro j y
  funext idx; simp [nlMul, castVec]

set_option maxHeartbeats 4000000 in
theorem nl_one_right (K : FieldChar0)  : ∀ i x,
    castVec (congrArg nlDim (Nat.add_zero i)) (nlMul K i 0 x (fun _ => K.one)) = x := by
  intro i x
  by_cases h : i ≤ 4
  · interval_cases i <;> (funext idx; fin_cases idx <;> simp [nlMul, castVec])
  · exact fin0 (nlDim_big _ (by omega)) _ _

def nlAlg (K : FieldChar0)  : GradedCommAlg K nlDim where
  unit := fun _ => K.one
  mul := nlMul K
  mul_add_left := nl_add_left K 
  mul_smul_left := nl_smul_left K 
  mul_add_right := nl_add_right K 
  mul_smul_right := nl_smul_right K 
  mul_assoc := nl_assoc K 
  mul_graded_comm := nl_comm K 
  mul_one_left := nl_one_left K 
  mul_one_right := nl_one_right K 

set_option maxHeartbeats 4000000 in
theorem hirz_add_left (K : FieldChar0) (n : Nat) : ∀ i j x₁ x₂ y,
    hirzMul K n i j (vAdd K x₁ x₂) y = vAdd K (hirzMul K n i j x₁ y) (hirzMul K n i j x₂ y) := by
  intro i j x₁ x₂ y
  by_cases h : i + j ≤ 4
  · have hi : i ≤ 4 := by omega
    have hj : j ≤ 4 := by omega
    interval_cases i <;> interval_cases j <;> (funext idx; fin_cases idx <;> simp [hirzMul, vAdd] <;> ring)
  · exact fin0 (hirzDim_big _ (by omega)) _ _

set_option maxHeartbeats 4000000 in
theorem hirz_add_right (K : FieldChar0) (n : Nat) : ∀ i j x y₁ y₂,
    hirzMul K n i j x (vAdd K y₁ y₂) = vAdd K (hirzMul K n i j x y₁) (hirzMul K n i j x y₂) := by
  intro i j x y₁ y₂
  by_cases h : i + j ≤ 4
  · have hi : i ≤ 4 := by omega
    have hj : j ≤ 4 := by omega
    interval_cases i <;> interval_cases j <;> (funext idx; fin_cases idx <;> simp [hirzMul, vAdd] <;> ring)
  · exact fin0 (hirzDim_big _ (by omega)) _ _

set_option maxHeartbeats 4000000 in
theorem hirz_smul_left (K : FieldChar0) (n : Nat) : ∀ i j c x y,
    hirzMul K n i j (vSmul K c x) y = vSmul K c (hirzMul K n i j x y) := by
  intro i j c x y
  by_cases h : i + j ≤ 4
  · have hi : i ≤ 4 := by omega
    have hj : j ≤ 4 := by omega
    interval_cases i <;> interval_cases j <;> (funext idx; fin_cases idx <;> simp [hirzMul, vSmul] <;> ring)
  · exact fin0 (hirzDim_big _ (by omega)) _ _

set_option maxHeartbeats 4000000 in
theorem hirz_smul_right (K : FieldChar0) (n : Nat) : ∀ i j c x y,
    hirzMul K n i j x (vSmul K c y) = vSmul K c (hirzMul K n i j x y) := by
  intro i j c x y
  by_cases h : i + j ≤ 4
  · have hi : i ≤ 4 := by omega
    have hj : j ≤ 4 := by omega
    interval_cases i <;> interval_cases j <;> (funext idx; fin_cases idx <;> simp [hirzMul, vSmul] <;> ring)
  · exact fin0 (hirzDim_big _ (by omega)) _ _

set_option maxHeartbeats 8000000 in
theorem hirz_assoc (K : FieldChar0) (n : Nat) : ∀ i j k x y z,
    castVec (congrArg hirzDim (Nat.add_assoc i j k)) (hirzMul K n (i + j) k (hirzMul K n i j x y) z) =
      hirzMul K n i (j + k) x (hirzMul K n j k y z) := by
  intro i j k x y z
  by_cases h : i + j + k ≤ 4
  · have hi : i ≤ 4 := by omega
    have hj : j ≤ 4 := by omega
    have hk : k ≤ 4 := by omega
    interval_cases i <;> interval_cases j <;> interval_cases k <;>
      (funext idx; fin_cases idx <;> simp [hirzMul, castVec] <;> ring)
  · exact fin0 (hirzDim_big _ (by omega)) _ _

set_option maxHeartbeats 4000000 in
theorem hirz_comm (K : FieldChar0) (n : Nat) : ∀ i j x y,
    castVec (congrArg hirzDim (Nat.add_comm i j)) (hirzMul K n i j x y) =
      vSmul K (signK K (i * j)) (hirzMul K n j i y x) := by
  intro i j x y
  by_cases h : i + j ≤ 4
  · have hi : i ≤ 4 := by omega
    have hj : j ≤ 4 := by omega
    interval_cases i <;> interval_cases j <;> (funext idx; fin_cases idx <;> simp [hirzMul, castVec, vSmul, signK] <;> ring)
  · exact fin0 (hirzDim_big _ (by omega)) _ _

theorem hirz_one_left (K : FieldChar0) (n : Nat) : ∀ j y,
    castVec (congrArg hirzDim (Nat.zero_add j)) (hirzMul K n 0 j (fun _ => K.one) y) = y := by
  intro j y
  funext idx; simp [hirzMul, castVec]

set_option maxHeartbeats 4000000 in
theorem hirz_one_right (K : FieldChar0) (n : Nat) : ∀ i x,
    castVec (congrArg hirzDim (Nat.add_zero i)) (hirzMul K n i 0 x (fun _ => K.one)) = x := by
  intro i x
  by_cases h : i ≤ 4
  · interval_cases i <;> (funext idx; fin_cases idx <;> simp [hirzMul, castVec])
  · exact fin0 (hirzDim_big _ (by omega)) _ _

def hirzAlg (K : FieldChar0) (n : Nat) : GradedCommAlg K hirzDim where
  unit := fun _ => K.one
  mul := hirzMul K n
  mul_add_left := hirz_add_left K n
  mul_smul_left := hirz_smul_left K n
  mul_add_right := hirz_add_right K n
  mul_smul_right := hirz_smul_right K n
  mul_assoc := hirz_assoc K n
  mul_graded_comm := hirz_comm K n
  mul_one_left := hirz_one_left K n
  mul_one_right := hirz_one_right K n

theorem charZ (K : FieldChar0) : CharZero K.Carrier :=
  charZero_of_inj_zero (fun n hn => by
    by_contra h
    exact K.char_zero n h hn)

theorem finSum0 (K : FieldChar0) (n : Nat) (h : n = 0) (f : Fin n → K.Carrier) : finSum K n f = 0 := by
  subst h; rfl

theorem finSum1 (K : FieldChar0) (n : Nat) (h : n = 1) (f : Fin n → K.Carrier) :
    finSum K n f = f ⟨0, by omega⟩ := by
  subst h; simp only [finSum, Kadd, Kzero, zero_add]; rfl

theorem finSum2 (K : FieldChar0) (n : Nat) (h : n = 2) (f : Fin n → K.Carrier) :
    finSum K n f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst h; simp only [finSum, Kadd, Kzero, zero_add]; rfl

set_option maxHeartbeats 4000000 in
theorem hopf_pd (K : FieldChar0) : PoincareDuality K (hopfAlg K) 2 := by
  refine ⟨rfl, rfl, fun i hi => hopfDim_big i hi, fun i hi => ?_⟩
  interval_cases i <;> refine ⟨fun a b => pdMatrix K (hopfAlg K) 2 rfl _ hi b a, ?_, ?_⟩ <;> funext a b <;>
    fin_cases a <;> fin_cases b <;>
    simp (disch := decide) [Fin.ext_iff, matMul, finSum0, finSum1, finSum2, pdMatrix, stdBasis, hopfAlg, hopfMul, castVec, matId]

theorem hopf22 (K : FieldChar0) (x y : Fin (hopfDim 2) → K.Carrier) : hopfMul K 2 2 x y = fun _ => 0 := rfl

theorem hopf_nhl (K : FieldChar0) : ¬ HardLefschetz K (hopfAlg K) 2 := by
  rintro ⟨L, hL⟩
  obtain ⟨B, h1, -⟩ := hL 0 (by norm_num)
  have := congrFun (congrFun h1 ⟨0, by decide⟩) ⟨0, by decide⟩
  simp (disch := decide) [matMul, finSum0, finSum1, finSum2, lefschetzMatrix, powL, hopfAlg, hopf22, matId, castVec] at this
  simp [hopfMul] at this

set_option maxHeartbeats 4000000 in
theorem nl_pd (K : FieldChar0) : PoincareDuality K (nlAlg K) 2 := by
  refine ⟨rfl, rfl, fun i hi => nlDim_big i hi, fun i hi => ?_⟩
  interval_cases i <;> refine ⟨fun a b => pdMatrix K (nlAlg K) 2 rfl _ hi b a, ?_, ?_⟩ <;> funext a b <;>
    fin_cases a <;> fin_cases b <;>
    simp (disch := decide) [Fin.ext_iff, matMul, finSum0, finSum1, finSum2, pdMatrix, stdBasis, nlAlg, nlMul, castVec, matId]

theorem nl12 (K : FieldChar0) (x : Fin (nlDim 1) → K.Carrier) (y : Fin (nlDim 2) → K.Carrier) :
    nlMul K 1 2 x y = fun _ => 0 := rfl

theorem nl_nhl (K : FieldChar0) : ¬ HardLefschetz K (nlAlg K) 2 := by
  rintro ⟨L, hL⟩
  obtain ⟨B, h1, -⟩ := hL 1 (by norm_num)
  have := congrFun (congrFun h1 ⟨0, by decide⟩) ⟨0, by decide⟩
  simp (disch := decide) [matMul, finSum0, finSum1, finSum2, lefschetzMatrix, powL, nlAlg, nl12, matId, castVec] at this

theorem nl_odd : ∀ i, i % 2 = 1 → nlDim i % 2 = 0 := by
  intro i hi
  by_cases h : i ≤ 4
  · interval_cases i <;> simp_all [nlDim]
  · rw [nlDim_big i (by omega)]

theorem nl_mono : ∀ i, i + 1 ≤ 2 → nlDim i ≤ nlDim (i + 2) := by
  intro i hi
  have : i ≤ 1 := by omega
  interval_cases i <;> decide

set_option maxHeartbeats 4000000 in
theorem hirz_pd (K : FieldChar0) (n : Nat) : PoincareDuality K (hirzAlg K n) 2 := by
  refine ⟨rfl, rfl, fun i hi => hirzDim_big i hi, fun i hi => ?_⟩
  interval_cases i
  · refine ⟨fun a b => pdMatrix K (hirzAlg K n) 2 rfl _ hi b a, ?_, ?_⟩ <;> funext a b <;>
      fin_cases a <;> fin_cases b <;>
      simp (disch := decide) [Fin.ext_iff, matMul, finSum0, finSum1, finSum2, pdMatrix, stdBasis, hirzAlg, hirzMul, castVec, matId]
  · refine ⟨fun a b => pdMatrix K (hirzAlg K n) 2 rfl _ hi b a, ?_, ?_⟩ <;> funext a b <;>
      fin_cases a <;> fin_cases b <;>
      simp (disch := decide) [Fin.ext_iff, matMul, finSum0, finSum1, finSum2, pdMatrix, stdBasis, hirzAlg, hirzMul, castVec, matId]
  · refine ⟨fun a b => if a.val = 0 ∧ b.val = 0 then (n : K.Carrier) else if a.val = 1 ∧ b.val = 1 then 0 else 1, ?_, ?_⟩ <;> funext a b <;>
      fin_cases a <;> fin_cases b <;>
      simp (disch := decide) [Fin.ext_iff, matMul, finSum0, finSum1, finSum2, pdMatrix, stdBasis, hirzAlg, hirzMul, castVec, matId]
  · refine ⟨fun a b => pdMatrix K (hirzAlg K n) 2 rfl _ hi b a, ?_, ?_⟩ <;> funext a b <;>
      fin_cases a <;> fin_cases b <;>
      simp (disch := decide) [Fin.ext_iff, matMul, finSum0, finSum1, finSum2, pdMatrix, stdBasis, hirzAlg, hirzMul, castVec, matId]
  · refine ⟨fun a b => pdMatrix K (hirzAlg K n) 2 rfl _ hi b a, ?_, ?_⟩ <;> funext a b <;>
      fin_cases a <;> fin_cases b <;>
      simp (disch := decide) [Fin.ext_iff, matMul, finSum0, finSum1, finSum2, pdMatrix, stdBasis, hirzAlg, hirzMul, castVec, matId]

set_option maxHeartbeats 4000000 in
theorem hirz_hl (K : FieldChar0) (n : Nat) : HardLefschetz K (hirzAlg K n) 2 := by
  haveI := charZ K
  have h2 : ((n : K.Carrier) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  refine ⟨fun a => if a.val = 0 then (n : K.Carrier) + 1 else 1, fun i hi => ?_⟩
  interval_cases i
  · refine ⟨fun _ _ => ((n : K.Carrier) + 2)⁻¹, ?_, ?_⟩ <;> funext a b <;>
      fin_cases a <;> fin_cases b <;> simp (disch := decide) [Fin.ext_iff, matMul, finSum0, finSum1, finSum2, lefschetzMatrix, powL, stdBasis, hirzAlg, hirzMul, castVec, matId] <;> field_simp <;> ring
  · refine ⟨fun _ _ => 0, ?_, ?_⟩ <;> funext a b <;> fin_cases a <;> fin_cases b
  · refine ⟨fun a b => lefschetzMatrix K (hirzAlg K n) 2 (fun a => if a.val = 0 then (n : K.Carrier) + 1 else 1) 2 hi b a, ?_, ?_⟩ <;> funext a b <;>
      fin_cases a <;> fin_cases b <;> simp (disch := decide) [Fin.ext_iff, matMul, finSum0, finSum1, finSum2, lefschetzMatrix, powL, stdBasis, hirzAlg, hirzMul, castVec, matId]

noncomputable def hirzF (K : FieldChar0) (n : Nat) : (i : Nat) → Fin (hirzDim i) → Fin (hirzDim i) → K.Carrier
  | 2 => fun a b => if a = b then 1 else if a.val = 0 ∧ b.val = 1 then -((n : K.Carrier) * 2⁻¹) else 0
  | i => matId K (hirzDim i)

theorem hirzF_ne (K : FieldChar0) (n i : Nat) (h : i ≠ 2) : hirzF K n i = matId K (hirzDim i) := by
  unfold hirzF; split
  · exact absurd rfl h
  · rfl

theorem matId_inv (K : FieldChar0) (m : Nat) : IsInvertible K (matId K m) := by
  refine ⟨matId K m, ?_, ?_⟩ <;>
  · apply Matrix.of.injective
    rw [matMul_eq, matId_eq, one_mul]

theorem matVec_id (K : FieldChar0) (m : Nat) (v : Fin m → K.Carrier) : matVec K (matId K m) v = v := by
  have h := matVec_eq K (matId K m) v
  rw [h]; show Matrix.mulVec (Matrix.of (matId K m)) v = v
  rw [matId_eq, Matrix.one_mulVec]

theorem hirzAlg_mul (K : FieldChar0) (n : Nat) : (hirzAlg K n).mul = hirzMul K n := rfl
theorem hirz11 (K : FieldChar0) (n : Nat) x y : hirzMul K n 1 1 x y = fun _ => 0 := rfl
theorem hirz13 (K : FieldChar0) (n : Nat) x y : hirzMul K n 1 3 x y = fun _ => 0 := rfl
theorem hirz31 (K : FieldChar0) (n : Nat) x y : hirzMul K n 3 1 x y = fun _ => 0 := rfl

set_option maxHeartbeats 8000000 in
theorem hirz_iso (K : FieldChar0) (n : Nat) : GradedAlgIso K (hirzAlg K n) (hirzAlg K 0) := by
  haveI := charZ K
  refine ⟨hirzF K n, fun i => ?_, ?_, fun i j x y => ?_⟩
  · by_cases h : i = 2
    · subst h
      refine ⟨fun a b => if a = b then 1 else if a.val = 0 ∧ b.val = 1 then ((n : K.Carrier) * 2⁻¹) else 0, ?_, ?_⟩ <;>
        funext a b <;> fin_cases a <;> fin_cases b <;>
        simp (disch := decide) [Fin.ext_iff, matMul, finSum2, hirzF, matId]
    · rw [hirzF_ne K n i h]; exact matId_inv K _
  · rw [hirzF_ne K n 0 (by decide), matVec_id]; rfl
  · by_cases h : i + j ≤ 4
    · have hi : i ≤ 4 := by omega
      have hj : j ≤ 4 := by omega
      interval_cases i <;> interval_cases j <;> (funext idx; fin_cases idx <;> try simp only [hirzAlg_mul, hirz11, hirz13, hirz31]) <;>
        (simp (disch := decide) [Fin.ext_iff, matVec, finSum0, finSum1, finSum2, hirzF, matId, hirzAlg, hirzMul] <;> ring)
    · exact fin0 (hirzDim_big _ (by omega)) _ _

section proj
variable (K : FieldChar0) (d : Nat)

theorem projDim_one {i : Nat} (h : i % 2 = 0 ∧ i ≤ 2 * d) : projDim d i = 1 := by simp [projDim, h]
theorem projDim_zero {i : Nat} (h : ¬ (i % 2 = 0 ∧ i ≤ 2 * d)) : projDim d i = 0 := by
  simp only [projDim]; rw [if_neg h]

theorem proj_idx {i : Nat} (idx : Fin (projDim d i)) : idx.val = 0 ∧ (i % 2 = 0 ∧ i ≤ 2 * d) := by
  obtain ⟨v, hv⟩ := idx
  by_cases h : i % 2 = 0 ∧ i ≤ 2 * d
  · rw [projDim_one d h] at hv; exact ⟨by simp; omega, h⟩
  · rw [projDim_zero d h] at hv; omega

theorem projMul_apply (i j : Nat) x y idx :
    projMul K d i j x y idx = if h : (i % 2 = 0 ∧ i ≤ 2 * d) ∧ (j % 2 = 0 ∧ j ≤ 2 * d) then
      x ⟨0, by rw [projDim_one d h.1]; omega⟩ * y ⟨0, by rw [projDim_one d h.2]; omega⟩ else 0 := by
  simp only [projMul]
  by_cases h1 : i % 2 = 0 ∧ i ≤ 2 * d
  · by_cases h2 : j % 2 = 0 ∧ j ≤ 2 * d
    · rw [dif_pos h1, dif_pos h2, dif_pos ⟨h1, h2⟩]; rfl
    · rw [dif_pos h1, dif_neg h2, dif_neg (fun h => h2 h.2)]; rfl
  · rw [dif_neg h1, dif_neg (fun h => h1 h.1)]; rfl

theorem proj_add_left : ∀ i j x₁ x₂ y,
    projMul K d i j (vAdd K x₁ x₂) y = vAdd K (projMul K d i j x₁ y) (projMul K d i j x₂ y) := by
  intro i j x₁ x₂ y; funext idx
  simp only [projMul_apply, vAdd]; split_ifs <;> simp [add_mul]

theorem proj_add_right : ∀ i j x y₁ y₂,
    projMul K d i j x (vAdd K y₁ y₂) = vAdd K (projMul K d i j x y₁) (projMul K d i j x y₂) := by
  intro i j x y₁ y₂; funext idx
  simp only [projMul_apply, vAdd]; split_ifs <;> simp [mul_add]

theorem proj_smul_left : ∀ i j c x y,
    projMul K d i j (vSmul K c x) y = vSmul K c (projMul K d i j x y) := by
  intro i j c x y; funext idx
  simp only [projMul_apply, vSmul]; split_ifs <;> simp [mul_assoc]

theorem proj_smul_right : ∀ i j c x y,
    projMul K d i j x (vSmul K c y) = vSmul K c (projMul K d i j x y) := by
  intro i j c x y; funext idx
  simp only [projMul_apply, vSmul]; split_ifs <;> simp; ring

theorem proj_assoc : ∀ i j k x y z,
    castVec (congrArg (projDim d) (Nat.add_assoc i j k)) (projMul K d (i + j) k (projMul K d i j x y) z) =
      projMul K d i (j + k) x (projMul K d j k y z) := by
  intro i j k x y z; funext idx
  have hidx := proj_idx d idx
  simp only [castVec, projMul_apply]
  split_ifs <;> first | ring1 | (exfalso; omega)

theorem proj_comm : ∀ i j x y,
    castVec (congrArg (projDim d) (Nat.add_comm i j)) (projMul K d i j x y) =
      vSmul K (signK K (i * j)) (projMul K d j i y x) := by
  intro i j x y; funext idx
  simp only [castVec, projMul_apply, vSmul]
  split_ifs with h1 h2 h3
  · rw [signK_even K _ (by simp [Nat.mul_mod, h1.1.1])]; simp [mul_comm]
  · exact absurd ⟨h1.2, h1.1⟩ h2
  · exact absurd ⟨h3.2, h3.1⟩ h1
  · simp

theorem proj_one_left : ∀ j y,
    castVec (congrArg (projDim d) (Nat.zero_add j)) (projMul K d 0 j (fun _ => K.one) y) = y := by
  intro j y; funext idx
  have hidx := proj_idx d idx
  simp only [castVec, projMul_apply]
  rw [dif_pos (by simp [hidx.2])]
  simp only [Kone, one_mul]; congr 1; ext; simp [hidx.1]

theorem proj_one_right : ∀ i x,
    castVec (congrArg (projDim d) (Nat.add_zero i)) (projMul K d i 0 x (fun _ => K.one)) = x := by
  intro i x; funext idx
  have hidx := proj_idx d idx
  simp only [castVec, projMul_apply]
  rw [dif_pos (by simp [hidx.2])]
  simp only [Kone, mul_one]; congr 1; ext; simp [hidx.1]

def projAlg : GradedCommAlg K (projDim d) where
  unit := fun _ => K.one
  mul := projMul K d
  mul_add_left := proj_add_left K d
  mul_smul_left := proj_smul_left K d
  mul_add_right := proj_add_right K d
  mul_smul_right := proj_smul_right K d
  mul_assoc := proj_assoc K d
  mul_graded_comm := proj_comm K d
  mul_one_left := proj_one_left K d
  mul_one_right := proj_one_right K d

theorem projAlg_mul : (projAlg K d).mul = projMul K d := rfl

theorem inv11 {m n : Nat} (hm : m = 1) (hn : n = 1) (M : Fin m → Fin n → K.Carrier)
    (hM : ∀ a b, M a b = 1) : IsInvertible K M := by
  subst hm; subst hn
  refine ⟨fun _ _ => 1, ?_, ?_⟩ <;> funext a b <;> fin_cases a <;> fin_cases b <;>
    simp [matMul, finSum, matId, hM]

theorem inv00 {m n : Nat} (hm : m = 0) (hn : n = 0) (M : Fin m → Fin n → K.Carrier) : IsInvertible K M := by
  subst hm; subst hn
  exact ⟨fun _ _ => 0, funext fun a => a.elim0, funext fun a => a.elim0⟩

theorem stdBasis1 {i : Nat} (a b : Fin (projDim d i)) : stdBasis K a b = 1 := by
  have ha := proj_idx d a
  have hb := proj_idx d b
  have : a = b := Fin.ext (by omega)
  simp [stdBasis, this]

theorem proj_pd : PoincareDuality K (projAlg K d) d := by
  refine ⟨by simp [projDim], projDim_one d (by simp), fun i hi => projDim_zero d (by omega), fun i hi => ?_⟩
  by_cases h : i % 2 = 0
  · apply inv11 K (projDim_one d ⟨h, hi⟩) (projDim_one d ⟨by omega, by omega⟩)
    intro a b
    simp only [pdMatrix, castVec]
    rw [projAlg_mul, projMul_apply, dif_pos ⟨⟨h, hi⟩, ⟨by omega, by omega⟩⟩, stdBasis1, stdBasis1, mul_one]
  · exact inv00 K (projDim_zero d (by omega)) (projDim_zero d (by omega)) _

theorem proj_pow (L : Fin (projDim d 2) → K.Carrier) (hL : ∀ a, L a = 1) :
    ∀ k, k ≤ d → ∀ idx, powL K (projAlg K d) L k idx = 1
  | 0, _, idx => rfl
  | k + 1, hk, idx => by
    show projMul K d (2 * k) 2 _ L idx = 1
    rw [projMul_apply, dif_pos ⟨⟨by omega, by omega⟩, ⟨rfl, by omega⟩⟩, proj_pow L hL k (by omega), hL, mul_one]

theorem proj_hl : HardLefschetz K (projAlg K d) d := by
  refine ⟨fun _ => 1, fun i hi => ?_⟩
  by_cases h : i % 2 = 0
  · apply inv11 K (projDim_one d ⟨by omega, by omega⟩) (projDim_one d ⟨h, by omega⟩)
    intro a b
    simp only [lefschetzMatrix, castVec]
    rw [projAlg_mul, projMul_apply, dif_pos ⟨⟨h, by omega⟩, ⟨by omega, by omega⟩⟩, stdBasis1,
      proj_pow K d _ (fun _ => rfl) _ (by omega), mul_one]
  · exact inv00 K (projDim_zero d (by omega)) (projDim_zero d (by omega)) _

end proj

theorem finSum_congr (K : FieldChar0) (n : Nat) (f h : Fin n → K.Carrier) (e : ∀ r, f r = h r) :
    finSum K n f = finSum K n h := by
  rw [finSum_eq, finSum_eq]; exact Finset.sum_congr rfl fun r _ => e r

theorem finSum_mul_eq (K : FieldChar0) (n : Nat) (c : K.Carrier) (f h : Fin n → K.Carrier) (e : ∀ r, f r = c * h r) :
    finSum K n f = c * finSum K n h := by
  rw [finSum_eq, finSum_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => e r

theorem finSum_add_eq (K : FieldChar0) (n : Nat) (f h1 h2 : Fin n → K.Carrier) (e : ∀ r, f r = h1 r + h2 r) :
    finSum K n f = finSum K n h1 + finSum K n h2 := by
  rw [finSum_eq, finSum_eq, finSum_eq, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ => e r

theorem finSum_neg_eq (K : FieldChar0) (n : Nat) (f h : Fin n → K.Carrier) (e : ∀ r, f r = - h r) :
    finSum K n f = - finSum K n h := by
  rw [finSum_eq, finSum_eq, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun r _ => e r

theorem finSum_mulr_eq (K : FieldChar0) (n : Nat) (c : K.Carrier) (f h : Fin n → K.Carrier) (e : ∀ r, f r * c = h r) :
    finSum K n f * c = finSum K n h := by
  rw [finSum_eq, finSum_eq, Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ => e r

theorem finSum_mull_eq (K : FieldChar0) (n : Nat) (c : K.Carrier) (f h : Fin n → K.Carrier) (e : ∀ r, c * f r = h r) :
    c * finSum K n f = finSum K n h := by
  rw [finSum_eq, finSum_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => e r

theorem curveDim_big (g n : Nat) (h : 2 < n) : curveDim g n = 0 := by
  match n, h with
  | n + 3, _ => rfl

set_option maxHeartbeats 4000000 in
theorem curve_add_left (K : FieldChar0) (g : Nat) : ∀ i j x₁ x₂ y,
    curveMul K g i j (vAdd K x₁ x₂) y = vAdd K (curveMul K g i j x₁ y) (curveMul K g i j x₂ y) := by
  intro i j x₁ x₂ y
  by_cases h : i + j ≤ 2
  · have hi : i ≤ 2 := by omega
    have hj : j ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;> (funext idx; (try fin_cases idx) <;> simp [curveMul, vAdd] <;> first | ring1 | (apply finSum_congr; intro r; ring1) | (apply finSum_mul_eq; intro r; ring1) | (apply finSum_add_eq; intro r; ring1) | (apply finSum_neg_eq; intro r; ring1) | (apply finSum_mulr_eq; intro r; ring1) | (apply finSum_mull_eq; intro r; ring1))
  · exact fin0 (curveDim_big g _ (by omega)) _ _

set_option maxHeartbeats 4000000 in
theorem curve_add_right (K : FieldChar0) (g : Nat) : ∀ i j x y₁ y₂,
    curveMul K g i j x (vAdd K y₁ y₂) = vAdd K (curveMul K g i j x y₁) (curveMul K g i j x y₂) := by
  intro i j x y₁ y₂
  by_cases h : i + j ≤ 2
  · have hi : i ≤ 2 := by omega
    have hj : j ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;> (funext idx; (try fin_cases idx) <;> simp [curveMul, vAdd] <;> first | ring1 | (apply finSum_congr; intro r; ring1) | (apply finSum_mul_eq; intro r; ring1) | (apply finSum_add_eq; intro r; ring1) | (apply finSum_neg_eq; intro r; ring1) | (apply finSum_mulr_eq; intro r; ring1) | (apply finSum_mull_eq; intro r; ring1))
  · exact fin0 (curveDim_big g _ (by omega)) _ _

set_option maxHeartbeats 4000000 in
theorem curve_smul_left (K : FieldChar0) (g : Nat) : ∀ i j c x y,
    curveMul K g i j (vSmul K c x) y = vSmul K c (curveMul K g i j x y) := by
  intro i j c x y
  by_cases h : i + j ≤ 2
  · have hi : i ≤ 2 := by omega
    have hj : j ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;> (funext idx; (try fin_cases idx) <;> simp [curveMul, vSmul] <;> first | ring1 | (apply finSum_congr; intro r; ring1) | (apply finSum_mul_eq; intro r; ring1) | (apply finSum_add_eq; intro r; ring1) | (apply finSum_neg_eq; intro r; ring1) | (apply finSum_mulr_eq; intro r; ring1) | (apply finSum_mull_eq; intro r; ring1))
  · exact fin0 (curveDim_big g _ (by omega)) _ _

set_option maxHeartbeats 4000000 in
theorem curve_smul_right (K : FieldChar0) (g : Nat) : ∀ i j c x y,
    curveMul K g i j x (vSmul K c y) = vSmul K c (curveMul K g i j x y) := by
  intro i j c x y
  by_cases h : i + j ≤ 2
  · have hi : i ≤ 2 := by omega
    have hj : j ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;> (funext idx; (try fin_cases idx) <;> simp [curveMul, vSmul] <;> first | ring1 | (apply finSum_congr; intro r; ring1) | (apply finSum_mul_eq; intro r; ring1) | (apply finSum_add_eq; intro r; ring1) | (apply finSum_neg_eq; intro r; ring1) | (apply finSum_mulr_eq; intro r; ring1) | (apply finSum_mull_eq; intro r; ring1))
  · exact fin0 (curveDim_big g _ (by omega)) _ _

set_option maxHeartbeats 8000000 in
theorem curve_assoc (K : FieldChar0) (g : Nat) : ∀ i j k x y z,
    castVec (congrArg (curveDim g) (Nat.add_assoc i j k)) (curveMul K g (i + j) k (curveMul K g i j x y) z) =
      curveMul K g i (j + k) x (curveMul K g j k y z) := by
  intro i j k x y z
  by_cases h : i + j + k ≤ 2
  · have hi : i ≤ 2 := by omega
    have hj : j ≤ 2 := by omega
    have hk : k ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;> interval_cases k <;>
      (funext idx; (try fin_cases idx) <;> simp [curveMul, castVec] <;> first | ring1 | (apply finSum_congr; intro r; ring1) | (apply finSum_mul_eq; intro r; ring1) | (apply finSum_add_eq; intro r; ring1) | (apply finSum_neg_eq; intro r; ring1) | (apply finSum_mulr_eq; intro r; ring1) | (apply finSum_mull_eq; intro r; ring1))
  · exact fin0 (curveDim_big g _ (by omega)) _ _

set_option maxHeartbeats 4000000 in
theorem curve_comm (K : FieldChar0) (g : Nat) : ∀ i j x y,
    castVec (congrArg (curveDim g) (Nat.add_comm i j)) (curveMul K g i j x y) =
      vSmul K (signK K (i * j)) (curveMul K g j i y x) := by
  intro i j x y
  by_cases h : i + j ≤ 2
  · have hi : i ≤ 2 := by omega
    have hj : j ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;> (funext idx; (try fin_cases idx) <;> simp [curveMul, castVec, vSmul, signK] <;> first | ring1 | (apply finSum_congr; intro r; ring1) | (apply finSum_mul_eq; intro r; ring1) | (apply finSum_add_eq; intro r; ring1) | (apply finSum_neg_eq; intro r; ring1) | (apply finSum_mulr_eq; intro r; ring1) | (apply finSum_mull_eq; intro r; ring1))
  · exact fin0 (curveDim_big g _ (by omega)) _ _

theorem curve_one_left (K : FieldChar0) (g : Nat) : ∀ j y,
    castVec (congrArg (curveDim g) (Nat.zero_add j)) (curveMul K g 0 j (fun _ => K.one) y) = y := by
  intro j y
  funext idx; simp [curveMul, castVec]

set_option maxHeartbeats 4000000 in
theorem curve_one_right (K : FieldChar0) (g : Nat) : ∀ i x,
    castVec (congrArg (curveDim g) (Nat.add_zero i)) (curveMul K g i 0 x (fun _ => K.one)) = x := by
  intro i x
  by_cases h : i ≤ 2
  · interval_cases i <;> (funext idx; (try fin_cases idx) <;> simp [curveMul, castVec])
  · exact fin0 (curveDim_big g _ (by omega)) _ _

def curveAlg (K : FieldChar0) (g : Nat) : GradedCommAlg K (curveDim g) where
  unit := fun _ => K.one
  mul := curveMul K g
  mul_add_left := curve_add_left K g
  mul_smul_left := curve_smul_left K g
  mul_add_right := curve_add_right K g
  mul_smul_right := curve_smul_right K g
  mul_assoc := curve_assoc K g
  mul_graded_comm := curve_comm K g
  mul_one_left := curve_one_left K g
  mul_one_right := curve_one_right K g

theorem inj_inv (K : FieldChar0) {m n : Nat} (hmn : m = n) (M : Fin m → Fin n → K.Carrier)
    (h : ∀ v, matVec K M v = vZero K m → v = vZero K n) : IsInvertible K M := by
  subst hmn
  have hinj : Function.Injective (Matrix.of M).mulVec := by
    intro u w huw
    have := h (u - w) (by rw [matVec_eq, Matrix.mulVec_sub, huw, sub_self]; rfl)
    exact sub_eq_zero.mp this
  have hu := Matrix.mulVec_injective_iff_isUnit.mp hinj
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hu
  refine ⟨fun i j => (Matrix.of M)⁻¹ i j, ?_, ?_⟩
  · apply Matrix.of.injective
    rw [matMul_eq, matId_eq]
    exact Matrix.mul_nonsing_inv _ hdet
  · apply Matrix.of.injective
    rw [matMul_eq, matId_eq]
    exact Matrix.nonsing_inv_mul _ hdet

theorem finSumC0 (K : FieldChar0) (g : Nat) (f : Fin (curveDim g 0) → K.Carrier) :
    finSum K (curveDim g 0) f = f ⟨0, Nat.zero_lt_one⟩ := finSum1 K 1 rfl f

theorem finSumC2 (K : FieldChar0) (g : Nat) (f : Fin (curveDim g 2) → K.Carrier) :
    finSum K (curveDim g 2) f = f ⟨0, Nat.zero_lt_one⟩ := finSum1 K 1 rfl f

theorem curveAlg_mul (K : FieldChar0) (g : Nat) : (curveAlg K g).mul = curveMul K g := rfl

theorem curve_om1 (K : FieldChar0) (g : Nat) (a : Fin (curveDim g 1)) (v : Fin (curveDim g 1) → K.Carrier)
    (s : Nat) (hs : s < g) (ha : a.val = 2 * s + 1) :
    curveMul K g 1 1 (stdBasis K a) v ⟨0, Nat.zero_lt_one⟩ = - v ⟨2 * s, by change _ < 2 * g; omega⟩ := by
  simp only [curveMul]
  rw [finSum_eq, Finset.sum_eq_single ⟨s, hs⟩]
  · simp [stdBasis, Fin.ext_iff, ha]
  · intro r _ hr
    have : r.val ≠ s := fun h => hr (Fin.ext h)
    simp only [stdBasis, Fin.ext_iff, ha]
    rw [if_neg (by omega), if_neg (by omega)]; simp
  · simp

theorem curve_om0 (K : FieldChar0) (g : Nat) (a : Fin (curveDim g 1)) (v : Fin (curveDim g 1) → K.Carrier)
    (s : Nat) (hs : s < g) (ha : a.val = 2 * s) :
    curveMul K g 1 1 (stdBasis K a) v ⟨0, Nat.zero_lt_one⟩ = v ⟨2 * s + 1, by change _ < 2 * g; omega⟩ := by
  simp only [curveMul]
  rw [finSum_eq, Finset.sum_eq_single ⟨s, hs⟩]
  · simp [stdBasis, Fin.ext_iff, ha]
  · intro r _ hr
    have : r.val ≠ s := fun h => hr (Fin.ext h)
    simp only [stdBasis, Fin.ext_iff, ha]
    rw [if_neg (by omega), if_neg (by omega)]; simp
  · simp

set_option maxHeartbeats 2000000 in
theorem curve_pd (K : FieldChar0) (g : Nat) : PoincareDuality K (curveAlg K g) 1 := by
  refine ⟨rfl, rfl, fun i hi => curveDim_big g i hi, fun i hi => ?_⟩
  interval_cases i
  · refine ⟨fun _ _ => 1, ?_, ?_⟩ <;> funext a b <;> fin_cases a <;> fin_cases b <;>
      simp (disch := first | rfl | decide) [Fin.ext_iff, matMul, finSumC0, finSumC2, pdMatrix, stdBasis, curveAlg, curveMul, castVec, matId]
  · apply inj_inv K rfl
    intro v hv
    have key : ∀ a, curveMul K g 1 1 (stdBasis K a) v ⟨0, Nat.zero_lt_one⟩ = 0 := by
      intro a
      have e := congrFun hv a
      rw [matVec, finSum_eq] at e
      have := expand_right (curveAlg K g) 1 1 (stdBasis K a) (m := 1) rfl v ⟨0, Nat.zero_lt_one⟩
      exact this.trans e
    funext c
    have hc : c.val < 2 * g := c.2
    show v c = 0
    by_cases hp : c.val % 2 = 0
    · have := curve_om1 K g ⟨2 * (c.val / 2) + 1, by change _ < 2 * g; omega⟩ v (c.val / 2) (by omega) rfl
      rw [key] at this
      have hc' : c = ⟨2 * (c.val / 2), by change _ < 2 * g; omega⟩ := Fin.ext (by simp; omega)
      rw [hc']; linear_combination this
    · have := curve_om0 K g ⟨2 * (c.val / 2), by change _ < 2 * g; omega⟩ v (c.val / 2) (by omega) rfl
      rw [key] at this
      have hc' : c = ⟨2 * (c.val / 2) + 1, by change _ < 2 * g; omega⟩ := Fin.ext (by simp; omega)
      rw [hc']; linear_combination -this
  · refine ⟨fun _ _ => 1, ?_, ?_⟩ <;> funext a b <;> fin_cases a <;> fin_cases b <;>
      simp (disch := first | rfl | decide) [Fin.ext_iff, matMul, finSumC0, finSumC2, pdMatrix, stdBasis, curveAlg, curveMul, castVec, matId]

set_option maxHeartbeats 2000000 in
theorem curve_hl (K : FieldChar0) (g : Nat) : HardLefschetz K (curveAlg K g) 1 := by
  refine ⟨fun _ => 1, fun i hi => ?_⟩
  interval_cases i
  · refine ⟨fun _ _ => 1, ?_, ?_⟩ <;> funext a b <;> fin_cases a <;> fin_cases b <;>
      simp (disch := first | rfl | decide) [Fin.ext_iff, matMul, finSumC0, finSumC2, lefschetzMatrix, powL, stdBasis, curveAlg, curveMul, castVec, matId]
  · have hM : lefschetzMatrix K (curveAlg K g) 1 (fun _ => 1) 1 hi = matId K (curveDim g 1) := by
      funext r c
      simp [lefschetzMatrix, powL, curveAlg, curveMul, castVec, stdBasis, matId, eq_comm]
    rw [hM]; exact matId_inv K _

theorem sol312272 : type_of% @OMA.S_mo_312272.main := by
  refine ⟨⟨⟨ratK⟩, fun K dim A i hi x => oddsq K dim A i hi x, fun K n S hS hinj => skew K n S hS hinj,
    fun K d dim A hpd hhl => ⟨fun i hi => pdhl_sym A d hpd i hi, fun i hi => pdhl_mono A d hhl i hi,
      fun i hi => pdhl_odd A d hpd hhl i hi⟩⟩, ⟨fun K => ⟨hopfAlg K, rfl, hopf_pd K, hopf_nhl K⟩,
    fun K => ⟨nlAlg K, rfl, nl_pd K, nl_odd, nl_mono, nl_nhl K⟩⟩,
    ⟨fun K d => ⟨projAlg K d, rfl, proj_pd K d, proj_hl K d⟩,
     fun K g => ⟨curveAlg K g, rfl, curve_pd K g, curve_hl K g⟩⟩,
    ⟨fun K => ⟨hirzAlg K, fun n => ⟨rfl, hirz_pd K n, hirz_hl K n, hirz_iso K n⟩⟩, intforms.1, intforms.2⟩⟩

end OMA.X312

theorem OMA.solution : type_of% @OMA.S_mo_312272.main := OMA.X312.sol312272

