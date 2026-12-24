import OMAStatements.S_mo_366928
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.BigOperators.Fin

open OMA.S_mo_366928

namespace OMA.P_mo_366928

/-! ## Section 1: Koszul sign, GradedVect, DGAlg, DGMod, and transport helpers -/

section SignAndAlgebra

lemma sign_zero {k : Type} [Field k] : sign (k := k) 0 = 1 := by
  simp [sign]

lemma sign_add {k : Type} [Field k] (p q : Int) :
    sign (k := k) (p + q) = sign p * sign q := by
  simp only [sign]
  rcases Int.emod_two_eq_zero_or_one p with hp | hp <;>
    rcases Int.emod_two_eq_zero_or_one q with hq | hq
  · have hpq : (p + q) % 2 = 0 := by omega
    simp [hp, hq, hpq]
  · have hpq : (p + q) % 2 = 1 := by omega
    simp [hp, hq, hpq]
  · have hpq : (p + q) % 2 = 1 := by omega
    simp [hp, hq, hpq]
  · have hpq : (p + q) % 2 = 0 := by omega
    simp [hp, hq, hpq]

lemma sign_sq {k : Type} [Field k] (p : Int) :
    sign (k := k) p * sign p = 1 := by
  simp only [sign]
  split_ifs <;> ring

lemma sign_add_one {k : Type} [Field k] (p : Int) :
    sign (k := k) (p + 1) = - sign p := by
  rw [sign_add]
  have h1 : sign (k := k) 1 = -1 := by simp [sign]
  rw [h1]
  ring

lemma gv_add_zero {k : Type} [Field k] (W : GradedVect k) {p : Int} (x : W.V p) :
    W.add x W.zero = x := by
  rw [W.add_comm, W.zero_add]

lemma gv_neg_add_cancel {k : Type} [Field k] (W : GradedVect k) {p : Int} (x : W.V p) :
    W.add (W.neg x) x = W.zero := by
  rw [W.add_comm, W.add_neg_cancel]

lemma gv_add_left_cancel {k : Type} [Field k] (W : GradedVect k) {p : Int}
    {x y z : W.V p} (h : W.add x y = W.add x z) : y = z := by
  have h1 := congrArg (W.add (W.neg x)) h
  rw [← W.add_assoc, ← W.add_assoc, gv_neg_add_cancel, W.zero_add, W.zero_add] at h1
  exact h1

lemma gv_zero_smul {k : Type} [Field k] (W : GradedVect k) {p : Int} (x : W.V p) :
    W.smul 0 x = W.zero := by
  have h : W.add (W.smul 0 x) W.zero = W.add (W.smul 0 x) (W.smul 0 x) := by
    rw [gv_add_zero, ← W.add_smul, zero_add]
  exact (gv_add_left_cancel W h).symm

lemma gv_smul_zero {k : Type} [Field k] (W : GradedVect k) {p : Int} (c : k) :
    W.smul c (W.zero (p := p)) = W.zero := by
  have h : W.add (W.smul c (W.zero (p := p))) W.zero =
      W.add (W.smul c (W.zero (p := p))) (W.smul c (W.zero (p := p))) := by
    rw [gv_add_zero, ← W.smul_add, W.zero_add]
  exact (gv_add_left_cancel W h).symm

lemma gv_neg_one_smul {k : Type} [Field k] (W : GradedVect k) {p : Int} (x : W.V p) :
    W.smul (-1) x = W.neg x := by
  have h : W.add x (W.smul (-1) x) = W.add x (W.neg x) := by
    rw [W.add_neg_cancel]
    calc W.add x (W.smul (-1) x)
        = W.add (W.smul 1 x) (W.smul (-1) x) := by rw [W.one_smul]
      _ = W.smul (1 + (-1)) x := (W.add_smul 1 (-1) x).symm
      _ = W.smul 0 x := by rw [add_neg_cancel]
      _ = W.zero := gv_zero_smul W x
  exact gv_add_left_cancel W h

lemma gv_smul_neg {k : Type} [Field k] (W : GradedVect k) {p : Int} (c : k) (x : W.V p) :
    W.smul c (W.neg x) = W.neg (W.smul c x) := by
  have h : W.add (W.smul c x) (W.smul c (W.neg x)) = W.add (W.smul c x) (W.neg (W.smul c x)) := by
    rw [← W.smul_add, W.add_neg_cancel, gv_smul_zero, W.add_neg_cancel]
  exact gv_add_left_cancel W h

lemma gv_neg_smul {k : Type} [Field k] (W : GradedVect k) {p : Int} (c : k) (x : W.V p) :
    W.smul (-c) x = W.neg (W.smul c x) := by
  have h : -c = c * (-1) := by ring
  rw [h, W.smul_smul, gv_neg_one_smul, gv_smul_neg]

lemma gv_neg_zero {k : Type} [Field k] (W : GradedVect k) {p : Int} :
    W.neg (W.zero (p := p)) = W.zero := by
  rw [← gv_neg_one_smul, gv_smul_zero]

lemma gv_neg_neg {k : Type} [Field k] (W : GradedVect k) {p : Int} (x : W.V p) :
    W.neg (W.neg x) = x := by
  rw [← gv_neg_one_smul, ← gv_neg_one_smul, ← W.smul_smul]
  norm_num
  exact W.one_smul x

lemma gv_neg_add {k : Type} [Field k] (W : GradedVect k) {p : Int} (x y : W.V p) :
    W.neg (W.add x y) = W.add (W.neg x) (W.neg y) := by
  rw [← gv_neg_one_smul, W.smul_add, gv_neg_one_smul, gv_neg_one_smul]

lemma gv_sub_eq_neg {k : Type} [Field k] (W : GradedVect k) {p : Int}
    {x y : W.V p} (h : W.add x y = W.zero) : x = W.neg y := by
  have h1 := congrArg (fun z => W.add z (W.neg y)) h
  rw [W.add_assoc, W.add_neg_cancel, gv_add_zero, W.zero_add] at h1
  exact h1

lemma gv_sub_self_cancel {k : Type} [Field k] (W : GradedVect k) {p : Int}
    (x y : W.V p) : W.add x (W.neg (W.add x (W.neg y))) = y := by
  rw [gv_neg_add, gv_neg_neg, ← W.add_assoc, W.add_neg_cancel, W.zero_add]

lemma gv_cast_zero {k : Type} [Field k] (W : GradedVect k) {p q : Int} (e : p = q) :
    e ▸ (W.zero (p := p)) = W.zero := by
  cases e; rfl

lemma gv_cast_add {k : Type} [Field k] (W : GradedVect k) {p q : Int} (e : p = q)
    (x y : W.V p) : e ▸ W.add x y = W.add (e ▸ x) (e ▸ y) := by
  cases e; rfl

lemma gv_cast_neg {k : Type} [Field k] (W : GradedVect k) {p q : Int} (e : p = q)
    (x : W.V p) : e ▸ W.neg x = W.neg (e ▸ x) := by
  cases e; rfl

lemma gv_cast_smul {k : Type} [Field k] (W : GradedVect k) {p q : Int} (e : p = q)
    (c : k) (x : W.V p) : e ▸ W.smul c x = W.smul c (e ▸ x) := by
  cases e; rfl

lemma gv_cast_trans {k : Type} [Field k] (W : GradedVect k) {p q r : Int}
    (e₁ : p = q) (e₂ : q = r) (x : W.V p) :
    e₂ ▸ (e₁ ▸ x) = (e₁.trans e₂) ▸ x := by
  cases e₁; cases e₂; rfl

lemma alg_mul_zero_left {k : Type} [Field k] (A : DGAlg k) {p q : Int} (b : A.V q) :
    A.mul (A.zero (p := p)) b = A.zero := by
  rw [← gv_zero_smul A.toGradedVect A.zero, A.mul_smul_left, gv_zero_smul]

lemma alg_mul_zero_right {k : Type} [Field k] (A : DGAlg k) {p q : Int} (a : A.V p) :
    A.mul a (A.zero (p := q)) = A.zero := by
  rw [← gv_zero_smul A.toGradedVect A.zero, A.mul_smul_right, gv_zero_smul]

lemma alg_d_zero {k : Type} [Field k] (A : DGAlg k) {p : Int} :
    A.d (A.zero (p := p)) = A.zero := by
  rw [← gv_zero_smul A.toGradedVect A.zero, A.d_smul, gv_zero_smul]

lemma mod_act_zero_left {k : Type} [Field k] {A : DGAlg k} (M : DGMod A)
    {p q : Int} (m : M.V q) : M.act (A.zero (p := p)) m = M.zero := by
  rw [← gv_zero_smul A.toGradedVect A.zero, M.act_smul_left, gv_zero_smul]

lemma mod_act_zero_right {k : Type} [Field k] {A : DGAlg k} (M : DGMod A)
    {p q : Int} (a : A.V p) : M.act a (M.zero (p := q)) = M.zero := by
  rw [← gv_zero_smul M.toGradedVect M.zero, M.act_smul_right, gv_zero_smul]

lemma mod_act_neg_left {k : Type} [Field k] {A : DGAlg k} (M : DGMod A)
    {p q : Int} (a : A.V p) (m : M.V q) :
    M.act (A.neg a) m = M.neg (M.act a m) := by
  rw [← gv_neg_one_smul A.toGradedVect, M.act_smul_left, gv_neg_one_smul]

lemma mod_act_neg_right {k : Type} [Field k] {A : DGAlg k} (M : DGMod A)
    {p q : Int} (a : A.V p) (m : M.V q) :
    M.act a (M.neg m) = M.neg (M.act a m) := by
  rw [← gv_neg_one_smul M.toGradedVect, M.act_smul_right, gv_neg_one_smul]

lemma mod_d_zero {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) {p : Int} :
    M.d (M.zero (p := p)) = M.zero := by
  rw [← gv_zero_smul M.toGradedVect M.zero, M.d_smul, gv_zero_smul]

lemma mod_d_neg {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) {p : Int} (m : M.V p) :
    M.d (M.neg m) = M.neg (M.d m) := by
  rw [← gv_neg_one_smul M.toGradedVect, M.d_smul, gv_neg_one_smul]

lemma hom_map_zero {k : Type} [Field k] {A : DGAlg k} {M N : DGMod A}
    (h : DGModHom M N) {p : Int} : h.f (M.zero (p := p)) = N.zero := by
  rw [← gv_zero_smul M.toGradedVect M.zero, h.map_smul, gv_zero_smul]

lemma hom_map_neg {k : Type} [Field k] {A : DGAlg k} {M N : DGMod A}
    (h : DGModHom M N) {p : Int} (x : M.V p) : h.f (M.neg x) = N.neg (h.f x) := by
  rw [← gv_neg_one_smul M.toGradedVect, h.map_smul, gv_neg_one_smul]

lemma hom_map_cast {k : Type} [Field k] {A : DGAlg k} {M N : DGMod A}
    (h : DGModHom M N) {p q : Int} (e : p = q) (x : M.V p) :
    h.f (e ▸ x) = e ▸ h.f x := by
  cases e; rfl

lemma mod_cast_act_left {k : Type} [Field k] {A : DGAlg k} (M : DGMod A)
    {p p' q : Int} (ep : p = p') (a : A.V p) (m : M.V q) :
    M.act (ep ▸ a) m = (by omega : p + q = p' + q) ▸ M.act a m := by
  cases ep; rfl

lemma mod_cast_act_right {k : Type} [Field k] {A : DGAlg k} (M : DGMod A)
    {p q q' : Int} (eq : q = q') (a : A.V p) (m : M.V q) :
    M.act a (eq ▸ m) = (by omega : p + q = p + q') ▸ M.act a m := by
  cases eq; rfl

lemma mod_cast_d {k : Type} [Field k] {A : DGAlg k} (M : DGMod A)
    {p q : Int} (e : p = q) (m : M.V p) :
    M.d (e ▸ m) = (by omega : p + 1 = q + 1) ▸ M.d m := by
  cases e; rfl

end SignAndAlgebra

/-! ## Section 2: GVPiece, tensorGV, and IsTensorFree infrastructure -/

section TensorMod

structure GVPiece {k : Type} [Field k] (W : GradedVect k) (p : Int) where
  val : W.V p

lemma GVPiece.ext {k : Type} [Field k] {W : GradedVect k} {p : Int}
    {x y : GVPiece W p} (h : x.val = y.val) : x = y := by
  cases x; cases y; subst h; rfl

instance {k : Type} [Field k] (W : GradedVect k) (p : Int) :
    AddCommGroup (GVPiece W p) where
  zero := ⟨W.zero⟩
  add x y := ⟨W.add x.val y.val⟩
  neg x := ⟨W.neg x.val⟩
  nsmul n x := ⟨W.smul (n : k) x.val⟩
  nsmul_zero _ := GVPiece.ext (by
    change W.smul ((0 : Nat) : k) _ = W.zero
    rw [Nat.cast_zero, gv_zero_smul])
  nsmul_succ n x := GVPiece.ext (by
    change W.smul ((n + 1 : Nat) : k) x.val = W.add (W.smul (n : k) x.val) x.val
    rw [Nat.cast_add, Nat.cast_one, W.add_smul, W.one_smul])
  zsmul n x := ⟨W.smul (n : k) x.val⟩
  zsmul_zero' _ := GVPiece.ext (by
    change W.smul ((0 : Int) : k) _ = W.zero
    rw [Int.cast_zero, gv_zero_smul])
  zsmul_succ' n x := GVPiece.ext (by
    change W.smul ((Int.ofNat n.succ : Int) : k) x.val =
      W.add (W.smul ((Int.ofNat n : Int) : k) x.val) x.val
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_natCast,
      Nat.cast_succ, W.add_smul, W.one_smul])
  zsmul_neg' n x := GVPiece.ext (by
    change W.smul ((Int.negSucc n : Int) : k) x.val =
      W.neg (W.smul ((Int.ofNat n.succ : Int) : k) x.val)
    rw [Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_negSucc, Nat.cast_succ, gv_neg_smul])
  add_assoc _ _ _ := GVPiece.ext (W.add_assoc _ _ _)
  zero_add _ := GVPiece.ext (W.zero_add _)
  add_zero _ := GVPiece.ext (gv_add_zero W _)
  neg_add_cancel _ := GVPiece.ext (gv_neg_add_cancel W _)
  add_comm _ _ := GVPiece.ext (W.add_comm _ _)

instance {k : Type} [Field k] (W : GradedVect k) (p : Int) :
    Module k (GVPiece W p) where
  smul c x := ⟨W.smul c x.val⟩
  one_smul _ := GVPiece.ext (W.one_smul _)
  mul_smul _ _ _ := GVPiece.ext (W.smul_smul _ _ _)
  smul_zero _ := GVPiece.ext (gv_smul_zero W _)
  smul_add _ _ _ := GVPiece.ext (W.smul_add _ _ _)
  add_smul _ _ _ := GVPiece.ext (W.add_smul _ _ _)
  zero_smul _ := GVPiece.ext (gv_zero_smul W _)

@[simp] lemma GVPiece.val_zero {k : Type} [Field k] (W : GradedVect k) (p : Int) :
    (0 : GVPiece W p).val = W.zero := rfl

@[simp] lemma GVPiece.val_add {k : Type} [Field k] (W : GradedVect k) (p : Int)
    (x y : GVPiece W p) : (x + y).val = W.add x.val y.val := rfl

@[simp] lemma GVPiece.val_neg {k : Type} [Field k] (W : GradedVect k) (p : Int)
    (x : GVPiece W p) : (-x).val = W.neg x.val := rfl

@[simp] lemma GVPiece.val_smul {k : Type} [Field k] (W : GradedVect k) (p : Int)
    (c : k) (x : GVPiece W p) : (c • x).val = W.smul c x.val := rfl

lemma GVPiece.mk_zero {k : Type} [Field k] (W : GradedVect k) (p : Int) :
    (⟨W.zero⟩ : GVPiece W p) = 0 := rfl

lemma GVPiece.mk_add {k : Type} [Field k] (W : GradedVect k) (p : Int) (x y : W.V p) :
    (⟨W.add x y⟩ : GVPiece W p) = ⟨x⟩ + ⟨y⟩ := rfl

lemma GVPiece.mk_neg {k : Type} [Field k] (W : GradedVect k) (p : Int) (x : W.V p) :
    (⟨W.neg x⟩ : GVPiece W p) = -⟨x⟩ := rfl

lemma GVPiece.mk_smul {k : Type} [Field k] (W : GradedVect k) (p : Int) (c : k) (x : W.V p) :
    (⟨W.smul c x⟩ : GVPiece W p) = c • ⟨x⟩ := rfl

lemma GVPiece.mk_sub {k : Type} [Field k] (W : GradedVect k) (p : Int) (x y : W.V p) :
    (⟨W.add x (W.neg y)⟩ : GVPiece W p) = ⟨x⟩ - ⟨y⟩ :=
  (sub_eq_add_neg (⟨x⟩ : GVPiece W p) ⟨y⟩).symm

lemma finSum_eq_sum {k : Type} [Field k] (W : GradedVect k) {d : Int} :
    ∀ {r : Nat} (f : Fin r → W.V d),
      (⟨finSum W f⟩ : GVPiece W d) = ∑ j : Fin r, (⟨f j⟩ : GVPiece W d)
  | 0, _ => rfl
  | r + 1, f => by
    rw [Fin.sum_univ_succ]
    change (⟨W.add (f ⟨0, Nat.zero_lt_succ r⟩) (finSum W fun j => f j.succ)⟩ : GVPiece W d) =
      (⟨f 0⟩ : GVPiece W d) + ∑ j : Fin r, ⟨f j.succ⟩
    rw [← finSum_eq_sum W (fun j => f j.succ)]
    rfl

lemma sum_eq_finSum {k : Type} [Field k] (W : GradedVect k) {d : Int} {r : Nat}
    (f : Fin r → W.V d) :
    finSum W f = (∑ j : Fin r, (⟨f j⟩ : GVPiece W d)).val := by
  rw [← finSum_eq_sum W f]

abbrev shiftGV {k : Type} [Field k] (W : GradedVect k) : GradedVect k where
  V d := W.V (d + 1)
  zero := W.zero
  add := W.add
  neg := W.neg
  smul := W.smul
  add_assoc := W.add_assoc
  add_comm := W.add_comm
  zero_add := W.zero_add
  add_neg_cancel := W.add_neg_cancel
  smul_add := W.smul_add
  add_smul := W.add_smul
  smul_smul := W.smul_smul
  one_smul := W.one_smul

abbrev shiftByGV {k : Type} [Field k] (n : Int) (W : GradedVect k) : GradedVect k where
  V d := W.V (n + d)
  zero := W.zero
  add := W.add
  neg := W.neg
  smul := W.smul
  add_assoc := W.add_assoc
  add_comm := W.add_comm
  zero_add := W.zero_add
  add_neg_cancel := W.add_neg_cancel
  smul_add := W.smul_add
  add_smul := W.add_smul
  smul_smul := W.smul_smul
  one_smul := W.one_smul

structure TPPiece {k : Type} [Field k] (A : DGAlg k) (V : GradedVect k) (d p : Int) where
  val : TensorProduct k (GVPiece A.toGradedVect p) (GVPiece V (d - p))

lemma TPPiece.ext {k : Type} [Field k] {A : DGAlg k} {V : GradedVect k} {d p : Int}
    {x y : TPPiece A V d p} (h : x.val = y.val) : x = y := by
  cases x; cases y; subst h; rfl

noncomputable instance {k : Type} [Field k] (A : DGAlg k) (V : GradedVect k) (d p : Int) :
    AddCommGroup (TPPiece A V d p) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero _ := TPPiece.ext (AddMonoid.nsmul_zero _)
  nsmul_succ _ _ := TPPiece.ext (AddMonoid.nsmul_succ _ _)
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' _ := TPPiece.ext (SubNegMonoid.zsmul_zero' _)
  zsmul_succ' _ _ := TPPiece.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := TPPiece.ext (SubNegMonoid.zsmul_neg' _ _)
  add_assoc _ _ _ := TPPiece.ext (add_assoc _ _ _)
  zero_add _ := TPPiece.ext (zero_add _)
  add_zero _ := TPPiece.ext (add_zero _)
  neg_add_cancel _ := TPPiece.ext (neg_add_cancel _)
  add_comm _ _ := TPPiece.ext (add_comm _ _)

noncomputable instance {k : Type} [Field k] (A : DGAlg k) (V : GradedVect k) (d p : Int) :
    Module k (TPPiece A V d p) where
  smul c x := ⟨c • x.val⟩
  one_smul _ := TPPiece.ext (one_smul k _)
  mul_smul a b _ := TPPiece.ext (mul_smul a b _)
  smul_zero c := TPPiece.ext (smul_zero c)
  smul_add c _ _ := TPPiece.ext (smul_add c _ _)
  add_smul a b _ := TPPiece.ext (add_smul a b _)
  zero_smul _ := TPPiece.ext (zero_smul k _)

noncomputable abbrev tensorGV {k : Type} [Field k] (A : DGAlg k) (V : GradedVect k) :
    GradedVect k where
  V d := Π₀ p : Int, TPPiece A V d p
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· • ·)
  add_assoc := _root_.add_assoc
  add_comm := _root_.add_comm
  zero_add := _root_.zero_add
  add_neg_cancel := _root_.add_neg_cancel
  smul_add := _root_.smul_add
  add_smul := _root_.add_smul
  smul_smul := fun a b x => mul_smul a b x
  one_smul := fun x => one_smul k x

noncomputable def tensorSingle {k : Type} [Field k] (A : DGAlg k) (V : GradedVect k)
    (d p : Int) (z : TensorProduct k (GVPiece A.toGradedVect p) (GVPiece V (d - p))) :
    (tensorGV A V).V d :=
  DFinsupp.single p ⟨z⟩

lemma tensorSingle_add {k : Type} [Field k] (A : DGAlg k) (V : GradedVect k)
    (d p : Int) (z₁ z₂ : TensorProduct k (GVPiece A.toGradedVect p) (GVPiece V (d - p))) :
    tensorSingle A V d p (z₁ + z₂) =
      (tensorGV A V).add (tensorSingle A V d p z₁) (tensorSingle A V d p z₂) := by
  unfold tensorSingle
  change DFinsupp.single p ((⟨z₁⟩ : TPPiece A V d p) + ⟨z₂⟩) =
    DFinsupp.single p ⟨z₁⟩ + DFinsupp.single p ⟨z₂⟩
  rw [DFinsupp.single_add]

lemma tensorSingle_smul {k : Type} [Field k] (A : DGAlg k) (V : GradedVect k)
    (d p : Int) (c : k) (z : TensorProduct k (GVPiece A.toGradedVect p) (GVPiece V (d - p))) :
    tensorSingle A V d p (c • z) =
      (tensorGV A V).smul c (tensorSingle A V d p z) := by
  unfold tensorSingle
  change DFinsupp.single p (c • (⟨z⟩ : TPPiece A V d p)) =
    c • DFinsupp.single p ⟨z⟩
  rw [DFinsupp.single_smul]

lemma tensorGV_ind {k : Type} [Field k] (A : DGAlg k) (V : GradedVect k) (d : Int)
    (P : (tensorGV A V).V d → Prop)
    (h0 : P (tensorGV A V).zero)
    (hstep : ∀ (p : Int) (z : TensorProduct k (GVPiece A.toGradedVect p) (GVPiece V (d - p)))
      (f : (tensorGV A V).V d), P f → P ((tensorGV A V).add (tensorSingle A V d p z) f))
    (x : (tensorGV A V).V d) : P x :=
  DFinsupp.induction x h0 fun p z f _ _ ih => hstep p z.val f ih

noncomputable def tensorT {k : Type} [Field k] (A : DGAlg k) (V : GradedVect k)
    {p q : Int} (a : A.V p) (v : V.V q) : (tensorGV A V).V (p + q) :=
  tensorSingle A V (p + q) p (⟨a⟩ ⊗ₜ[k] ⟨(by omega : q = (p + q) - p) ▸ v⟩)

lemma tensorT_add_left {k : Type} [Field k] (A : DGAlg k) (V : GradedVect k)
    {p q : Int} (a₁ a₂ : A.V p) (v : V.V q) :
    tensorT A V (A.add a₁ a₂) v = (tensorGV A V).add (tensorT A V a₁ v) (tensorT A V a₂ v) := by
  unfold tensorT
  rw [← tensorSingle_add, ← TensorProduct.add_tmul]
  rfl

lemma tensorT_add_right {k : Type} [Field k] (A : DGAlg k) (V : GradedVect k)
    {p q : Int} (a : A.V p) (v₁ v₂ : V.V q) :
    tensorT A V a (V.add v₁ v₂) = (tensorGV A V).add (tensorT A V a v₁) (tensorT A V a v₂) := by
  unfold tensorT
  rw [← tensorSingle_add, ← TensorProduct.tmul_add]
  congr 1; congr 1
  exact GVPiece.ext (gv_cast_add V _ v₁ v₂)

lemma tensorT_smul_left {k : Type} [Field k] (A : DGAlg k) (V : GradedVect k)
    {p q : Int} (c : k) (a : A.V p) (v : V.V q) :
    tensorT A V (A.smul c a) v = (tensorGV A V).smul c (tensorT A V a v) := by
  unfold tensorT
  rw [← tensorSingle_smul]
  change tensorSingle A V (p + q) p ((c • (⟨a⟩ : GVPiece A.toGradedVect p)) ⊗ₜ[k] _) = _
  rw [TensorProduct.smul_tmul']

lemma tensorT_smul_right {k : Type} [Field k] (A : DGAlg k) (V : GradedVect k)
    {p q : Int} (c : k) (a : A.V p) (v : V.V q) :
    tensorT A V a (V.smul c v) = (tensorGV A V).smul c (tensorT A V a v) := by
  unfold tensorT
  rw [← tensorSingle_smul, ← TensorProduct.tmul_smul]
  congr 1; congr 1
  exact GVPiece.ext (gv_cast_smul V _ c v)

lemma tensorT_zero_left {k : Type} [Field k] (A : DGAlg k) (V : GradedVect k)
    {p q : Int} (v : V.V q) :
    tensorT A V (A.zero (p := p)) v = (tensorGV A V).zero := by
  rw [← gv_zero_smul A.toGradedVect A.zero, tensorT_smul_left, gv_zero_smul]

lemma tensorT_zero_right {k : Type} [Field k] (A : DGAlg k) (V : GradedVect k)
    {p q : Int} (a : A.V p) :
    tensorT A V a (V.zero (p := q)) = (tensorGV A V).zero := by
  rw [← gv_zero_smul V V.zero, tensorT_smul_right, gv_zero_smul]

lemma tensorT_cast_left {k : Type} [Field k] (A : DGAlg k) (V : GradedVect k)
    {p p' q : Int} (ep : p = p') (a : A.V p) (v : V.V q) :
    tensorT A V (ep ▸ a) v = (by omega : p + q = p' + q) ▸ tensorT A V a v := by
  cases ep; rfl

lemma tensorT_cast_right {k : Type} [Field k] (A : DGAlg k) (V : GradedVect k)
    {p q q' : Int} (eq : q = q') (a : A.V p) (v : V.V q) :
    tensorT A V a (eq ▸ v) = (by omega : p + q = p + q') ▸ tensorT A V a v := by
  cases eq; rfl

noncomputable def tensorLiftLinear {k : Type} [Field k] (A : DGAlg k) (V W : GradedVect k)
    (φ : ∀ {p q : Int}, A.V p → V.V q → W.V (p + q))
    (h₁ : ∀ {p q : Int} (a₁ a₂ : A.V p) (v : V.V q), φ (A.add a₁ a₂) v = W.add (φ a₁ v) (φ a₂ v))
    (h₂ : ∀ {p q : Int} (a : A.V p) (v₁ v₂ : V.V q), φ a (V.add v₁ v₂) = W.add (φ a v₁) (φ a v₂))
    (h₃ : ∀ {p q : Int} (c : k) (a : A.V p) (v : V.V q), φ (A.smul c a) v = W.smul c (φ a v))
    (h₄ : ∀ {p q : Int} (c : k) (a : A.V p) (v : V.V q), φ a (V.smul c v) = W.smul c (φ a v))
    (d : Int) :
    (tensorGV A V).V d →ₗ[k] GVPiece W d :=
  DFinsupp.lsum k fun p =>
    let liftp := TensorProduct.lift (R := k)
      ({ toFun := fun (a : GVPiece A.toGradedVect p) =>
          ({ toFun := fun (v : GVPiece V (d - p)) => ⟨(by omega : p + (d - p) = d) ▸ φ a.val v.val⟩
             map_add' := fun v₁ v₂ => GVPiece.ext (by
               dsimp only
               rw [GVPiece.val_add, h₂, gv_cast_add]
               rfl)
             map_smul' := fun (c : k) v => GVPiece.ext (by
               dsimp only
               rw [GVPiece.val_smul, h₄, gv_cast_smul]
               rfl) } : GVPiece V (d - p) →ₗ[k] GVPiece W d)
         map_add' := fun a₁ a₂ => LinearMap.ext fun v => GVPiece.ext (by
           dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
           rw [GVPiece.val_add, h₁, gv_cast_add]
           rfl)
         map_smul' := fun (c : k) a => LinearMap.ext fun v => GVPiece.ext (by
           dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
           rw [GVPiece.val_smul, h₃, gv_cast_smul]
           rfl) } : GVPiece A.toGradedVect p →ₗ[k] GVPiece V (d - p) →ₗ[k] GVPiece W d)
    ({ toFun := fun (z : TPPiece A V d p) => liftp z.val
       map_add' := fun z₁ z₂ => liftp.map_add z₁.val z₂.val
       map_smul' := fun c z => liftp.map_smul c z.val } : TPPiece A V d p →ₗ[k] GVPiece W d)

noncomputable def tensorLift {k : Type} [Field k] (A : DGAlg k) (V W : GradedVect k)
    (φ : ∀ {p q : Int}, A.V p → V.V q → W.V (p + q))
    (h₁ : ∀ {p q : Int} (a₁ a₂ : A.V p) (v : V.V q), φ (A.add a₁ a₂) v = W.add (φ a₁ v) (φ a₂ v))
    (h₂ : ∀ {p q : Int} (a : A.V p) (v₁ v₂ : V.V q), φ a (V.add v₁ v₂) = W.add (φ a v₁) (φ a v₂))
    (h₃ : ∀ {p q : Int} (c : k) (a : A.V p) (v : V.V q), φ (A.smul c a) v = W.smul c (φ a v))
    (h₄ : ∀ {p q : Int} (c : k) (a : A.V p) (v : V.V q), φ a (V.smul c v) = W.smul c (φ a v))
    {d : Int} (x : (tensorGV A V).V d) : W.V d :=
  (tensorLiftLinear A V W φ h₁ h₂ h₃ h₄ d x).val

lemma tensorLift_add {k : Type} [Field k] (A : DGAlg k) (V W : GradedVect k)
    (φ : ∀ {p q : Int}, A.V p → V.V q → W.V (p + q))
    h₁ h₂ h₃ h₄ {d : Int} (x y : (tensorGV A V).V d) :
    tensorLift A V W φ h₁ h₂ h₃ h₄ ((tensorGV A V).add x y) =
      W.add (tensorLift A V W φ h₁ h₂ h₃ h₄ x) (tensorLift A V W φ h₁ h₂ h₃ h₄ y) :=
  congrArg GVPiece.val ((tensorLiftLinear A V W φ h₁ h₂ h₃ h₄ d).map_add x y)

lemma tensorLift_smul {k : Type} [Field k] (A : DGAlg k) (V W : GradedVect k)
    (φ : ∀ {p q : Int}, A.V p → V.V q → W.V (p + q))
    h₁ h₂ h₃ h₄ {d : Int} (c : k) (x : (tensorGV A V).V d) :
    tensorLift A V W φ h₁ h₂ h₃ h₄ ((tensorGV A V).smul c x) =
      W.smul c (tensorLift A V W φ h₁ h₂ h₃ h₄ x) :=
  congrArg GVPiece.val ((tensorLiftLinear A V W φ h₁ h₂ h₃ h₄ d).map_smul c x)

lemma tensorLift_t {k : Type} [Field k] (A : DGAlg k) (V W : GradedVect k)
    (φ : ∀ {p q : Int}, A.V p → V.V q → W.V (p + q))
    h₁ h₂ h₃ h₄ {p q : Int} (a : A.V p) (v : V.V q) :
    tensorLift A V W φ h₁ h₂ h₃ h₄ (tensorT A V a v) = φ a v := by
  unfold tensorLift tensorLiftLinear tensorT tensorSingle
  rw [DFinsupp.lsum_single]
  dsimp only [TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
  have hcast : ∀ {q' : Int} (hq : q = q') (hd : p + q' = p + q),
      hd ▸ φ a (hq ▸ v) = φ a v := by
    intro q' hq hd; subst hq; rfl
  exact hcast (by omega) (by omega)

lemma tensor_single_eq_cast_t {k : Type} [Field k] (A : DGAlg k) (V : GradedVect k)
    {d p : Int} (a : A.V p) (v : V.V (d - p)) :
    tensorSingle A V d p ((⟨a⟩ : GVPiece A.toGradedVect p) ⊗ₜ[k] (⟨v⟩ : GVPiece V (d - p))) =
      (by omega : p + (d - p) = d) ▸ tensorT A V a v := by
  have h1 : ∀ {d' : Int} (e : d' = d) (hq : d - p = d' - p),
      tensorSingle A V d p ((⟨a⟩ : GVPiece A.toGradedVect p) ⊗ₜ[k] (⟨v⟩ : GVPiece V (d - p))) =
        e ▸ tensorSingle A V d' p ((⟨a⟩ : GVPiece A.toGradedVect p) ⊗ₜ[k] (⟨hq ▸ v⟩ : GVPiece V (d' - p))) := by
    intro d' e hq; cases e; rfl
  have h2 := h1 (d' := p + (d - p)) (by omega) (by omega)
  exact h2

lemma tensorLift_uniq {k : Type} [Field k] (A : DGAlg k) (V W : GradedVect k)
    (g₁ g₂ : ∀ {d : Int}, (tensorGV A V).V d → W.V d)
    (hg₁_add : ∀ {d : Int} (x y : (tensorGV A V).V d), g₁ ((tensorGV A V).add x y) = W.add (g₁ x) (g₁ y))
    (hg₁_smul : ∀ {d : Int} (c : k) (x : (tensorGV A V).V d), g₁ ((tensorGV A V).smul c x) = W.smul c (g₁ x))
    (hg₂_add : ∀ {d : Int} (x y : (tensorGV A V).V d), g₂ ((tensorGV A V).add x y) = W.add (g₂ x) (g₂ y))
    (hg₂_smul : ∀ {d : Int} (c : k) (x : (tensorGV A V).V d), g₂ ((tensorGV A V).smul c x) = W.smul c (g₂ x))
    (ht : ∀ {p q : Int} (a : A.V p) (v : V.V q), g₁ (tensorT A V a v) = g₂ (tensorT A V a v))
    {d : Int} (x : (tensorGV A V).V d) : g₁ x = g₂ x := by
  have hsingle : ∀ (p : Int) (z : TensorProduct k (GVPiece A.toGradedVect p) (GVPiece V (d - p))),
      g₁ (tensorSingle A V d p z) = g₂ (tensorSingle A V d p z) := by
    intro p z
    let F₁ : TensorProduct k (GVPiece A.toGradedVect p) (GVPiece V (d - p)) →ₗ[k] GVPiece W d :=
      { toFun := fun u => ⟨g₁ (tensorSingle A V d p u)⟩
        map_add' := fun u₁ u₂ => GVPiece.ext (by
          rw [tensorSingle_add]
          exact hg₁_add _ _)
        map_smul' := fun c u => GVPiece.ext (by
          rw [tensorSingle_smul]
          exact hg₁_smul c _) }
    let F₂ : TensorProduct k (GVPiece A.toGradedVect p) (GVPiece V (d - p)) →ₗ[k] GVPiece W d :=
      { toFun := fun u => ⟨g₂ (tensorSingle A V d p u)⟩
        map_add' := fun u₁ u₂ => GVPiece.ext (by
          rw [tensorSingle_add]
          exact hg₂_add _ _)
        map_smul' := fun c u => GVPiece.ext (by
          rw [tensorSingle_smul]
          exact hg₂_smul c _) }
    have hF : F₁ = F₂ := TensorProduct.ext' fun a v => GVPiece.ext (by
      dsimp only [F₁, F₂, LinearMap.coe_mk, AddHom.coe_mk]
      rw [tensor_single_eq_cast_t A V (d := d) a.val v.val]
      have hcast₁ : ∀ {d₁ d₂ : Int} (e : d₁ = d₂) (u : (tensorGV A V).V d₁),
          g₁ (e ▸ u) = e ▸ g₁ u := fun e u => by cases e; rfl
      have hcast₂ : ∀ {d₁ d₂ : Int} (e : d₁ = d₂) (u : (tensorGV A V).V d₁),
          g₂ (e ▸ u) = e ▸ g₂ u := fun e u => by cases e; rfl
      rw [hcast₁, hcast₂, ht])
    exact congrArg GVPiece.val (LinearMap.congr_fun hF z)
  have hzero : g₁ ((tensorGV A V).zero (p := d)) = g₂ ((tensorGV A V).zero (p := d)) := by
    have h1 := hg₁_smul 0 ((tensorGV A V).zero (p := d))
    have h2 := hg₂_smul 0 ((tensorGV A V).zero (p := d))
    rw [gv_zero_smul (tensorGV A V), gv_zero_smul] at h1 h2
    exact h1.trans h2.symm
  exact tensorGV_ind A V d (fun y => g₁ y = g₂ y) hzero (fun p z f ih => by
    rw [hg₁_add, hg₂_add, hsingle p z, ih]) x

noncomputable def tensorAct {k : Type} [Field k] (A : DGAlg k) (V : GradedVect k)
    {p q : Int} (a : A.V p) (x : (tensorGV A V).V q) : (tensorGV A V).V (p + q) :=
  tensorLift A V (shiftByGV p (tensorGV A V))
    (fun {r s} b v => ((Int.add_assoc p r s) ▸ tensorT A V (A.mul a b) v : (tensorGV A V).V (p + (r + s))))
    (fun b₁ b₂ v => by
      dsimp only [shiftByGV]
      rw [A.mul_add_right, tensorT_add_left, gv_cast_add])
    (fun b v₁ v₂ => by
      dsimp only [shiftByGV]
      rw [tensorT_add_right, gv_cast_add])
    (fun c b v => by
      dsimp only [shiftByGV]
      rw [A.mul_smul_right, tensorT_smul_left, gv_cast_smul])
    (fun c b v => by
      dsimp only [shiftByGV]
      rw [tensorT_smul_right, gv_cast_smul])
    x

lemma tensorAct_t {k : Type} [Field k] (A : DGAlg k) (V : GradedVect k)
    {p r s : Int} (a : A.V p) (b : A.V r) (v : V.V s) :
    tensorAct A V a (tensorT A V b v) = (Int.add_assoc p r s) ▸ tensorT A V (A.mul a b) v := by
  unfold tensorAct
  exact tensorLift_t A V (shiftByGV p (tensorGV A V)) _ _ _ _ _ b v

lemma tensorAct_add_right {k : Type} [Field k] (A : DGAlg k) (V : GradedVect k)
    {p q : Int} (a : A.V p) (x y : (tensorGV A V).V q) :
    tensorAct A V a ((tensorGV A V).add x y) =
      (tensorGV A V).add (tensorAct A V a x) (tensorAct A V a y) :=
  tensorLift_add _ _ _ _ _ _ _ _ x y

lemma tensorAct_smul_right {k : Type} [Field k] (A : DGAlg k) (V : GradedVect k)
    {p q : Int} (c : k) (a : A.V p) (x : (tensorGV A V).V q) :
    tensorAct A V a ((tensorGV A V).smul c x) =
      (tensorGV A V).smul c (tensorAct A V a x) :=
  tensorLift_smul _ _ _ _ _ _ _ _ c x

lemma tensorAct_add_left {k : Type} [Field k] (A : DGAlg k) (V : GradedVect k)
    {p q : Int} (a b : A.V p) (x : (tensorGV A V).V q) :
    tensorAct A V (A.add a b) x =
      (tensorGV A V).add (tensorAct A V a x) (tensorAct A V b x) := by
  refine tensorLift_uniq A V (shiftByGV p (tensorGV A V))
    (fun {q'} y => tensorAct A V (A.add a b) y)
    (fun {q'} y => (tensorGV A V).add (tensorAct A V a y) (tensorAct A V b y))
    (fun y₁ y₂ => tensorAct_add_right A V (A.add a b) y₁ y₂)
    (fun c y => tensorAct_smul_right A V c (A.add a b) y)
    (fun y₁ y₂ => by
      dsimp only [shiftByGV]
      rw [tensorAct_add_right, tensorAct_add_right]
      let G := tensorGV A V
      have h1 := G.add_assoc (tensorAct A V a y₁) (tensorAct A V a y₂)
        (G.add (tensorAct A V b y₁) (tensorAct A V b y₂))
      have h2 := G.add_assoc (tensorAct A V a y₁) (tensorAct A V b y₁)
        (G.add (tensorAct A V a y₂) (tensorAct A V b y₂))
      have h3 := G.add_assoc (tensorAct A V a y₂) (tensorAct A V b y₁) (tensorAct A V b y₂)
      have h4 := G.add_assoc (tensorAct A V b y₁) (tensorAct A V a y₂) (tensorAct A V b y₂)
      have h5 := G.add_comm (tensorAct A V a y₂) (tensorAct A V b y₁)
      exact h1.trans ((congrArg (G.add _)
        (h3.symm.trans ((congrArg (fun u => G.add u _) h5).trans h4))).trans h2.symm))
    (fun c y => by
      dsimp only [shiftByGV]
      rw [tensorAct_smul_right, tensorAct_smul_right]
      dsimp only [tensorGV]
      rw [smul_add])
    (fun {r s} c v => by
      dsimp only [shiftByGV]
      rw [tensorAct_t, tensorAct_t, tensorAct_t, A.mul_add_left, tensorT_add_left, gv_cast_add])
    x

lemma tensorAct_smul_left {k : Type} [Field k] (A : DGAlg k) (V : GradedVect k)
    {p q : Int} (c : k) (a : A.V p) (x : (tensorGV A V).V q) :
    tensorAct A V (A.smul c a) x =
      (tensorGV A V).smul c (tensorAct A V a x) := by
  refine tensorLift_uniq A V (shiftByGV p (tensorGV A V))
    (fun {q'} y => tensorAct A V (A.smul c a) y)
    (fun {q'} y => (tensorGV A V).smul c (tensorAct A V a y))
    (fun y₁ y₂ => tensorAct_add_right A V (A.smul c a) y₁ y₂)
    (fun c' y => tensorAct_smul_right A V c' (A.smul c a) y)
    (fun y₁ y₂ => by
      dsimp only [shiftByGV]
      rw [tensorAct_add_right]
      dsimp only [tensorGV]
      rw [smul_add])
    (fun c' y => by
      dsimp only [shiftByGV]
      rw [tensorAct_smul_right]
      dsimp only [tensorGV]
      rw [← mul_smul, ← mul_smul, mul_comm c c'])
    (fun {r s} b v => by
      dsimp only [shiftByGV]
      rw [tensorAct_t, tensorAct_t, A.mul_smul_left, tensorT_smul_left, gv_cast_smul])
    x

lemma tensorAct_zero_left {k : Type} [Field k] (A : DGAlg k) (V : GradedVect k)
    {p q : Int} (x : (tensorGV A V).V q) :
    tensorAct A V (A.zero (p := p)) x = (tensorGV A V).zero := by
  rw [← gv_zero_smul A.toGradedVect A.zero, tensorAct_smul_left, gv_zero_smul]

lemma tensorAct_zero_right {k : Type} [Field k] (A : DGAlg k) (V : GradedVect k)
    {p q : Int} (a : A.V p) :
    tensorAct A V a ((tensorGV A V).zero (p := q)) = (tensorGV A V).zero := by
  rw [← gv_zero_smul (tensorGV A V) (tensorGV A V).zero, tensorAct_smul_right, gv_zero_smul]

lemma tensorAct_neg_left {k : Type} [Field k] (A : DGAlg k) (V : GradedVect k)
    {p q : Int} (a : A.V p) (x : (tensorGV A V).V q) :
    tensorAct A V (A.neg a) x = (tensorGV A V).neg (tensorAct A V a x) := by
  rw [← gv_neg_one_smul A.toGradedVect, tensorAct_smul_left, gv_neg_one_smul]

lemma tensorAct_neg_right {k : Type} [Field k] (A : DGAlg k) (V : GradedVect k)
    {p q : Int} (a : A.V p) (x : (tensorGV A V).V q) :
    tensorAct A V a ((tensorGV A V).neg x) = (tensorGV A V).neg (tensorAct A V a x) := by
  rw [← gv_neg_one_smul (tensorGV A V), tensorAct_smul_right, gv_neg_one_smul]

lemma tensorAct_cast_left {k : Type} [Field k] (A : DGAlg k) (V : GradedVect k)
    {p p' q : Int} (ep : p = p') (a : A.V p) (x : (tensorGV A V).V q) :
    tensorAct A V (ep ▸ a) x = (by omega : p + q = p' + q) ▸ tensorAct A V a x := by
  cases ep; rfl

lemma tensorAct_cast_right {k : Type} [Field k] (A : DGAlg k) (V : GradedVect k)
    {p q q' : Int} (eq : q = q') (a : A.V p) (x : (tensorGV A V).V q) :
    tensorAct A V a (eq ▸ x) = (by omega : p + q = p + q') ▸ tensorAct A V a x := by
  cases eq; rfl

lemma tensorAct_assoc {k : Type} [Field k] (A : DGAlg k) (V : GradedVect k)
    {p q r : Int} (a : A.V p) (b : A.V q) (x : (tensorGV A V).V r) :
    (Int.add_assoc p q r) ▸ tensorAct A V (A.mul a b) x = tensorAct A V a (tensorAct A V b x) := by
  refine tensorLift_uniq A V (shiftByGV q (shiftByGV p (tensorGV A V)))
    (fun {r'} y => ((Int.add_assoc p q r') ▸ tensorAct A V (A.mul a b) y : (tensorGV A V).V (p + (q + r'))))
    (fun {r'} y => tensorAct A V a (tensorAct A V b y))
    (fun y₁ y₂ => by
      dsimp only [shiftByGV]
      rw [tensorAct_add_right, gv_cast_add])
    (fun c y => by
      dsimp only [shiftByGV]
      rw [tensorAct_smul_right, gv_cast_smul])
    (fun y₁ y₂ => by
      dsimp only [shiftByGV]
      rw [tensorAct_add_right, tensorAct_add_right])
    (fun c y => by
      dsimp only [shiftByGV]
      rw [tensorAct_smul_right, tensorAct_smul_right])
    (fun {r₁ r₂} c v => by
      dsimp only [shiftByGV]
      rw [tensorAct_t, tensorAct_t, tensorAct_cast_right, tensorAct_t]
      have hmul := A.mul_assoc a b c
      rw [← hmul, tensorT_cast_left]
      simp only [gv_cast_trans])
    x

lemma tensorAct_one {k : Type} [Field k] (A : DGAlg k) (V : GradedVect k)
    {p : Int} (x : (tensorGV A V).V p) :
    (Int.zero_add p) ▸ tensorAct A V A.one x = x := by
  refine tensorLift_uniq A V (tensorGV A V)
    (fun {p'} y => (Int.zero_add p') ▸ tensorAct A V A.one y)
    (fun {p'} y => y)
    (fun y₁ y₂ => by rw [tensorAct_add_right, gv_cast_add])
    (fun c y => by rw [tensorAct_smul_right, gv_cast_smul])
    (fun _ _ => rfl)
    (fun _ _ => rfl)
    (fun {r s} b v => by
      rw [tensorAct_t, gv_cast_trans]
      have h1 := A.one_mul b
      have h2 : tensorT A V b v = tensorT A V ((Int.zero_add r) ▸ A.mul A.one b) v := by
        rw [h1]
      rw [h2, tensorT_cast_left])
    x

end TensorMod

/-! ## Section 3: Recursive two-sided bar resolution levels -/

section BarLevels

noncomputable def barV {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) :
    Nat → GradedVect k
  | 0 => M.toGradedVect
  | n + 1 => shiftGV (tensorGV A (barV M n))

noncomputable abbrev barB0 {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (n : Nat) :
    GradedVect k :=
  tensorGV A (barV M n)

def toBarB {k : Type} [Field k] {A : DGAlg k} {M : DGMod A} {n : Nat} {d : Int}
    (v : (barV M (n + 1)).V d) : (barB0 M n).V (d + 1) := v

def ofBarB {k : Type} [Field k] {A : DGAlg k} {M : DGMod A} {n : Nat} {d : Int}
    (x : (barB0 M n).V (d + 1)) : (barV M (n + 1)).V d := x

noncomputable def barEps {k : Type} [Field k] {A : DGAlg k} (M : DGMod A)
    {d : Int} (x : (barB0 M 0).V d) : M.V d :=
  tensorLift A (barV M 0) M.toGradedVect
    (fun {_ _} a m => M.act a m)
    M.act_add_left M.act_add_right M.act_smul_left M.act_smul_right x

lemma barEps_add {k : Type} [Field k] {A : DGAlg k} (M : DGMod A)
    {d : Int} (x y : (barB0 M 0).V d) :
    barEps M ((barB0 M 0).add x y) = M.add (barEps M x) (barEps M y) :=
  tensorLift_add _ _ _ _ _ _ _ _ x y

lemma barEps_smul {k : Type} [Field k] {A : DGAlg k} (M : DGMod A)
    {d : Int} (c : k) (x : (barB0 M 0).V d) :
    barEps M ((barB0 M 0).smul c x) = M.smul c (barEps M x) :=
  tensorLift_smul _ _ _ _ _ _ _ _ c x

lemma barEps_neg {k : Type} [Field k] {A : DGAlg k} (M : DGMod A)
    {d : Int} (x : (barB0 M 0).V d) :
    barEps M ((barB0 M 0).neg x) = M.neg (barEps M x) := by
  rw [← gv_neg_one_smul (barB0 M 0), barEps_smul, gv_neg_one_smul]

lemma barEps_zero {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) {d : Int} :
    barEps M ((barB0 M 0).zero (p := d)) = M.zero := by
  rw [← gv_zero_smul (barB0 M 0) (barB0 M 0).zero, barEps_smul, gv_zero_smul]

lemma barEps_t {k : Type} [Field k] {A : DGAlg k} (M : DGMod A)
    {p q : Int} (a : A.V p) (m : M.V q) :
    barEps M (tensorT A (barV M 0) a m) = M.act a m :=
  tensorLift_t _ _ _ _ _ _ _ _ a m

lemma barEps_act {k : Type} [Field k] {A : DGAlg k} (M : DGMod A)
    {p q : Int} (a : A.V p) (x : (barB0 M 0).V q) :
    barEps M (tensorAct A (barV M 0) a x) = M.act a (barEps M x) := by
  refine tensorLift_uniq A (barV M 0) (shiftByGV p M.toGradedVect)
    (fun {q'} y => barEps M (tensorAct A (barV M 0) a y))
    (fun {q'} y => M.act a (barEps M y))
    (fun y₁ y₂ => by dsimp only [shiftByGV]; rw [tensorAct_add_right, barEps_add])
    (fun c y => by dsimp only [shiftByGV]; rw [tensorAct_smul_right, barEps_smul])
    (fun y₁ y₂ => by dsimp only [shiftByGV]; rw [barEps_add, M.act_add_right])
    (fun c y => by dsimp only [shiftByGV]; rw [barEps_smul, M.act_smul_right])
    (fun {r s} b m => by
      dsimp only [shiftByGV]
      rw [tensorAct_t]
      have hcast : ∀ {d₁ d₂ : Int} (e : d₁ = d₂) (z : (barB0 M 0).V d₁),
          barEps M (e ▸ z) = e ▸ barEps M z := fun e z => by cases e; rfl
      let m0 : M.V s := m
      rw [hcast, barEps_t M (A.mul a b) m0, M.act_assoc, barEps_t M b m0])
    x

noncomputable def barIota {k : Type} [Field k] {A : DGAlg k} (M : DGMod A)
    {d : Int} (m : M.V d) : (barB0 M 0).V d :=
  (Int.zero_add d) ▸ tensorT A (barV M 0) A.one m

lemma barIota_add {k : Type} [Field k] {A : DGAlg k} (M : DGMod A)
    {d : Int} (x y : M.V d) :
    barIota M (M.add x y) = (barB0 M 0).add (barIota M x) (barIota M y) := by
  unfold barIota
  exact (congrArg (fun u => (Int.zero_add d) ▸ u)
    (tensorT_add_right A (barV M 0) A.one x y)).trans (gv_cast_add (barB0 M 0) (Int.zero_add d) _ _)

lemma barIota_smul {k : Type} [Field k] {A : DGAlg k} (M : DGMod A)
    {d : Int} (c : k) (x : M.V d) :
    barIota M (M.smul c x) = (barB0 M 0).smul c (barIota M x) := by
  unfold barIota
  exact (congrArg (fun u => (Int.zero_add d) ▸ u)
    (tensorT_smul_right A (barV M 0) c A.one x)).trans (gv_cast_smul (barB0 M 0) (Int.zero_add d) c _)

lemma barIota_zero {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) {d : Int} :
    barIota M (M.zero (p := d)) = (barB0 M 0).zero := by
  rw [← gv_zero_smul M.toGradedVect M.zero, barIota_smul, gv_zero_smul]

lemma barEps_barIota {k : Type} [Field k] {A : DGAlg k} (M : DGMod A)
    {d : Int} (m : M.V d) :
    barEps M (barIota M m) = m := by
  unfold barIota
  have hcast : ∀ {d₁ d₂ : Int} (e : d₁ = d₂) (z : (barB0 M 0).V d₁),
      barEps M (e ▸ z) = e ▸ barEps M z := fun e z => by cases e; rfl
  rw [hcast, barEps_t, M.one_act]

noncomputable def barS {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (n : Nat)
    {d : Int} (x : (barB0 M n).V d) : (barB0 M (n + 1)).V (d - 1) :=
  (Int.zero_add (d - 1)) ▸
    tensorT A (barV M (n + 1)) A.one (ofBarB ((by omega : d = (d - 1) + 1) ▸ x))

lemma barS_add {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (n : Nat)
    {d : Int} (x y : (barB0 M n).V d) :
    barS M n ((barB0 M n).add x y) = (barB0 M (n + 1)).add (barS M n x) (barS M n y) := by
  unfold barS
  have h1 : ofBarB ((by omega : d = (d - 1) + 1) ▸ (barB0 M n).add x y) =
      (barV M (n + 1)).add (ofBarB ((by omega : d = (d - 1) + 1) ▸ x))
        (ofBarB ((by omega : d = (d - 1) + 1) ▸ y)) :=
    gv_cast_add (barB0 M n) _ x y
  rw [h1, tensorT_add_right, gv_cast_add]

lemma barS_smul {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (n : Nat)
    {d : Int} (c : k) (x : (barB0 M n).V d) :
    barS M n ((barB0 M n).smul c x) = (barB0 M (n + 1)).smul c (barS M n x) := by
  unfold barS
  have h1 : ofBarB ((by omega : d = (d - 1) + 1) ▸ (barB0 M n).smul c x) =
      (barV M (n + 1)).smul c (ofBarB ((by omega : d = (d - 1) + 1) ▸ x)) :=
    gv_cast_smul (barB0 M n) _ c x
  rw [h1, tensorT_smul_right, gv_cast_smul]

lemma barS_neg {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (n : Nat)
    {d : Int} (x : (barB0 M n).V d) :
    barS M n ((barB0 M n).neg x) = (barB0 M (n + 1)).neg (barS M n x) := by
  rw [← gv_neg_one_smul (barB0 M n), barS_smul, gv_neg_one_smul]

lemma barS_zero {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (n : Nat) {d : Int} :
    barS M n ((barB0 M n).zero (p := d)) = (barB0 M (n + 1)).zero := by
  rw [← gv_zero_smul (barB0 M n) (barB0 M n).zero, barS_smul, gv_zero_smul]

lemma barS_cast {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (n : Nat)
    {d₁ d₂ : Int} (e : d₁ = d₂) (x : (barB0 M n).V d₁) :
    barS M n (e ▸ x) = (by omega : d₁ - 1 = d₂ - 1) ▸ barS M n x := by
  cases e; rfl

structure BarTDData {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (n : Nat) where
  theta : ∀ {d : Int}, (barB0 M n).V d → (barB0 M n).V d
  theta_add : ∀ {d : Int} (x y : (barB0 M n).V d),
    theta ((barB0 M n).add x y) = (barB0 M n).add (theta x) (theta y)
  theta_smul : ∀ {d : Int} (c : k) (x : (barB0 M n).V d),
    theta ((barB0 M n).smul c x) = (barB0 M n).smul c (theta x)
  delta : ∀ {d : Int}, (barB0 M (n + 1)).V d → (barB0 M n).V (d + 1)
  delta_add : ∀ {d : Int} (x y : (barB0 M (n + 1)).V d),
    delta ((barB0 M (n + 1)).add x y) = (barB0 M n).add (delta x) (delta y)
  delta_smul : ∀ {d : Int} (c : k) (x : (barB0 M (n + 1)).V d),
    delta ((barB0 M (n + 1)).smul c x) = (barB0 M n).smul c (delta x)
  delta_t : ∀ {p q : Int} (a : A.V p) (v : (barV M (n + 1)).V q),
    delta (tensorT A (barV M (n + 1)) a v) =
      (by omega : p + (q + 1) = (p + q) + 1) ▸
        (barB0 M n).smul (sign p) (tensorAct A (barV M n) a (theta (toBarB v)))

noncomputable def mkBarDelta {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (n : Nat)
    (theta : ∀ {d : Int}, (barB0 M n).V d → (barB0 M n).V d)
    (theta_add : ∀ {d : Int} (x y : (barB0 M n).V d),
      theta ((barB0 M n).add x y) = (barB0 M n).add (theta x) (theta y))
    (theta_smul : ∀ {d : Int} (c : k) (x : (barB0 M n).V d),
      theta ((barB0 M n).smul c x) = (barB0 M n).smul c (theta x))
    {d : Int} (x : (barB0 M (n + 1)).V d) : (barB0 M n).V (d + 1) :=
  tensorLift A (barV M (n + 1)) (shiftGV (barB0 M n))
    (fun {p q} a v =>
      ((by omega : p + (q + 1) = (p + q) + 1) ▸
        (barB0 M n).smul (sign p) (tensorAct A (barV M n) a (theta (toBarB v))) :
        (barB0 M n).V ((p + q) + 1)))
    (fun a₁ a₂ v => by
      dsimp only [shiftGV]
      rw [tensorAct_add_left]
      dsimp only [barB0, tensorGV]
      rw [smul_add]
      have hca : ∀ {d₁ d₂ : Int} (e : d₁ = d₂) (u v : (barB0 M n).V d₁),
          e ▸ (u + v) = (e ▸ u) + (e ▸ v) := fun e _ _ => by cases e; rfl
      exact hca _ _ _)
    (fun a v₁ v₂ => by
      dsimp only [shiftGV]
      have hv : toBarB ((barV M (n + 1)).add v₁ v₂) = (barB0 M n).add (toBarB v₁) (toBarB v₂) := rfl
      rw [hv, theta_add, tensorAct_add_right]
      dsimp only [barB0, tensorGV]
      rw [smul_add]
      have hca : ∀ {d₁ d₂ : Int} (e : d₁ = d₂) (u v : (barB0 M n).V d₁),
          e ▸ (u + v) = (e ▸ u) + (e ▸ v) := fun e _ _ => by cases e; rfl
      exact hca _ _ _)
    (fun c a v => by
      dsimp only [shiftGV]
      rw [tensorAct_smul_left]
      dsimp only [barB0, tensorGV]
      have hcs : ∀ {d₁ d₂ : Int} (e : d₁ = d₂) (c' : k) (u : (barB0 M n).V d₁),
          e ▸ (c' • u) = c' • (e ▸ u) := fun e _ _ => by cases e; rfl
      rw [hcs, hcs, hcs, ← mul_smul, mul_comm (sign _) c, mul_smul])
    (fun c a v => by
      dsimp only [shiftGV]
      have hv : toBarB ((barV M (n + 1)).smul c v) = (barB0 M n).smul c (toBarB v) := rfl
      rw [hv, theta_smul, tensorAct_smul_right]
      dsimp only [barB0, tensorGV]
      have hcs : ∀ {d₁ d₂ : Int} (e : d₁ = d₂) (c' : k) (u : (barB0 M n).V d₁),
          e ▸ (c' • u) = c' • (e ▸ u) := fun e _ _ => by cases e; rfl
      rw [hcs, hcs, hcs, ← mul_smul, mul_comm (sign _) c, mul_smul])
    x

noncomputable def barTD {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) :
    (n : Nat) → BarTDData M n
  | 0 =>
    let th : ∀ {d : Int}, (barB0 M 0).V d → (barB0 M 0).V d :=
      fun x => (barB0 M 0).add x ((barB0 M 0).neg (barIota M (barEps M x)))
    let th_add : ∀ {d : Int} (x y : (barB0 M 0).V d),
        th ((barB0 M 0).add x y) = (barB0 M 0).add (th x) (th y) := fun x y => by
      dsimp only [th]
      rw [barEps_add, barIota_add]
      dsimp only [barB0, tensorGV]
      abel
    let th_smul : ∀ {d : Int} (c : k) (x : (barB0 M 0).V d),
        th ((barB0 M 0).smul c x) = (barB0 M 0).smul c (th x) := fun c x => by
      dsimp only [th]
      rw [barEps_smul, barIota_smul]
      dsimp only [barB0, tensorGV]
      rw [smul_add, smul_neg]
    { theta := th
      theta_add := th_add
      theta_smul := th_smul
      delta := mkBarDelta M 0 th th_add th_smul
      delta_add := fun x y => tensorLift_add _ _ _ _ _ _ _ _ x y
      delta_smul := fun c x => tensorLift_smul _ _ _ _ _ _ _ _ c x
      delta_t := fun a v => by unfold mkBarDelta; exact tensorLift_t _ _ _ _ _ _ _ _ a v }
  | n + 1 =>
    let prev := barTD M n
    let th : ∀ {d : Int}, (barB0 M (n + 1)).V d → (barB0 M (n + 1)).V d :=
      fun {d} x => (barB0 M (n + 1)).add x
        ((barB0 M (n + 1)).neg ((by omega : (d + 1) - 1 = d) ▸ barS M n (prev.delta x)))
    let th_add : ∀ {d : Int} (x y : (barB0 M (n + 1)).V d),
        th ((barB0 M (n + 1)).add x y) = (barB0 M (n + 1)).add (th x) (th y) := fun {d} x y => by
      dsimp only [th]
      rw [prev.delta_add, barS_add, gv_cast_add]
      dsimp only [barB0, tensorGV]
      abel
    let th_smul : ∀ {d : Int} (c : k) (x : (barB0 M (n + 1)).V d),
        th ((barB0 M (n + 1)).smul c x) = (barB0 M (n + 1)).smul c (th x) := fun {d} c x => by
      dsimp only [th]
      rw [prev.delta_smul, barS_smul, gv_cast_smul]
      dsimp only [barB0, tensorGV]
      rw [smul_add, smul_neg]
    { theta := th
      theta_add := th_add
      theta_smul := th_smul
      delta := mkBarDelta M (n + 1) th th_add th_smul
      delta_add := fun x y => tensorLift_add _ _ _ _ _ _ _ _ x y
      delta_smul := fun c x => tensorLift_smul _ _ _ _ _ _ _ _ c x
      delta_t := fun a v => by unfold mkBarDelta; exact tensorLift_t _ _ _ _ _ _ _ _ a v }

noncomputable def barTheta {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (n : Nat)
    {d : Int} (x : (barB0 M n).V d) : (barB0 M n).V d :=
  (barTD M n).theta x

noncomputable def barDelta {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (n : Nat)
    {d : Int} (x : (barB0 M (n + 1)).V d) : (barB0 M n).V (d + 1) :=
  (barTD M n).delta x

lemma barTheta_add {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (n : Nat)
    {d : Int} (x y : (barB0 M n).V d) :
    barTheta M n ((barB0 M n).add x y) = (barB0 M n).add (barTheta M n x) (barTheta M n y) :=
  (barTD M n).theta_add x y

lemma barTheta_smul {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (n : Nat)
    {d : Int} (c : k) (x : (barB0 M n).V d) :
    barTheta M n ((barB0 M n).smul c x) = (barB0 M n).smul c (barTheta M n x) :=
  (barTD M n).theta_smul c x

lemma barDelta_add {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (n : Nat)
    {d : Int} (x y : (barB0 M (n + 1)).V d) :
    barDelta M n ((barB0 M (n + 1)).add x y) = (barB0 M n).add (barDelta M n x) (barDelta M n y) :=
  (barTD M n).delta_add x y

lemma barDelta_smul {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (n : Nat)
    {d : Int} (c : k) (x : (barB0 M (n + 1)).V d) :
    barDelta M n ((barB0 M (n + 1)).smul c x) = (barB0 M n).smul c (barDelta M n x) :=
  (barTD M n).delta_smul c x

lemma barDelta_neg {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (n : Nat)
    {d : Int} (x : (barB0 M (n + 1)).V d) :
    barDelta M n ((barB0 M (n + 1)).neg x) = (barB0 M n).neg (barDelta M n x) := by
  rw [← gv_neg_one_smul (barB0 M (n + 1)), barDelta_smul, gv_neg_one_smul]

lemma barDelta_zero {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (n : Nat) {d : Int} :
    barDelta M n ((barB0 M (n + 1)).zero (p := d)) = (barB0 M n).zero := by
  rw [← gv_zero_smul (barB0 M (n + 1)) (barB0 M (n + 1)).zero, barDelta_smul, gv_zero_smul]

lemma barDelta_t {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (n : Nat)
    {p q : Int} (a : A.V p) (v : (barV M (n + 1)).V q) :
    barDelta M n (tensorT A (barV M (n + 1)) a v) =
      (by omega : p + (q + 1) = (p + q) + 1) ▸
        (barB0 M n).smul (sign p) (tensorAct A (barV M n) a (barTheta M n (toBarB v))) :=
  (barTD M n).delta_t a v

lemma barDelta_cast {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (n : Nat)
    {d₁ d₂ : Int} (e : d₁ = d₂) (x : (barB0 M (n + 1)).V d₁) :
    barDelta M n (e ▸ x) = (by omega : d₁ + 1 = d₂ + 1) ▸ barDelta M n x := by
  cases e; rfl

lemma barTheta_cast {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (n : Nat)
    {d₁ d₂ : Int} (e : d₁ = d₂) (x : (barB0 M n).V d₁) :
    barTheta M n (e ▸ x) = e ▸ barTheta M n x := by
  cases e; rfl

lemma barDelta_barS {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (n : Nat)
    {d : Int} (x : (barB0 M n).V d) :
    (by omega : (d - 1) + 1 = d) ▸ barDelta M n (barS M n x) = barTheta M n x := by
  unfold barS
  rw [barDelta_cast, barDelta_t, sign_zero, (barB0 M n).one_smul]
  dsimp only [toBarB, ofBarB]
  rw [barTheta_cast, tensorAct_cast_right, gv_cast_trans, gv_cast_trans, gv_cast_trans]
  exact tensorAct_one A (barV M n) (barTheta M n x)

lemma barDelta_act {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (n : Nat)
    {p q : Int} (a : A.V p) (x : (barB0 M (n + 1)).V q) :
    barDelta M n (tensorAct A (barV M (n + 1)) a x) =
      (by omega : p + (q + 1) = (p + q) + 1) ▸
        (barB0 M n).smul (sign p) (tensorAct A (barV M n) a (barDelta M n x)) := by
  refine tensorLift_uniq A (barV M (n + 1)) (shiftByGV p (shiftGV (barB0 M n)))
    (fun {q'} y => barDelta M n (tensorAct A (barV M (n + 1)) a y))
    (fun {q'} y => ((by omega : p + (q' + 1) = (p + q') + 1) ▸
      (barB0 M n).smul (sign p) (tensorAct A (barV M n) a (barDelta M n y)) : (barB0 M n).V ((p + q') + 1)))
    (fun y₁ y₂ => by
      dsimp only [shiftByGV, shiftGV]
      rw [tensorAct_add_right, barDelta_add])
    (fun c y => by
      dsimp only [shiftByGV, shiftGV]
      rw [tensorAct_smul_right, barDelta_smul])
    (fun y₁ y₂ => by
      dsimp only [shiftByGV, shiftGV]
      rw [barDelta_add, tensorAct_add_right]
      dsimp only [barB0, tensorGV]
      rw [smul_add]
      have hca : ∀ {d₁ d₂ : Int} (e : d₁ = d₂) (u v : (barB0 M n).V d₁),
          e ▸ (u + v) = (e ▸ u) + (e ▸ v) := fun e _ _ => by cases e; rfl
      exact hca _ _ _)
    (fun c y => by
      dsimp only [shiftByGV, shiftGV]
      rw [barDelta_smul, tensorAct_smul_right]
      dsimp only [barB0, tensorGV]
      have hcs : ∀ {d₁ d₂ : Int} (e : d₁ = d₂) (c' : k) (u : (barB0 M n).V d₁),
          e ▸ (c' • u) = c' • (e ▸ u) := fun e _ _ => by cases e; rfl
      rw [hcs, hcs, hcs, ← mul_smul, mul_comm (sign p) c, mul_smul])
    (fun {r s} b v => by
      dsimp only [shiftByGV, shiftGV]
      rw [tensorAct_t, barDelta_cast, barDelta_t, barDelta_t, tensorAct_cast_right,
        tensorAct_smul_right, ← tensorAct_assoc, sign_add]
      dsimp only [barB0, tensorGV]
      have hcs : ∀ {d₁ d₂ : Int} (e : d₁ = d₂) (c' : k) (u : (barB0 M n).V d₁),
          e ▸ (c' • u) = c' • (e ▸ u) := fun e _ _ => by cases e; rfl
      simp only [hcs, gv_cast_trans]
      rw [mul_smul])
    x

lemma barEps_barDelta_zero {k : Type} [Field k] {A : DGAlg k} (M : DGMod A)
    {d : Int} (x : (barB0 M 1).V d) :
    barEps M (barDelta M 0 x) = M.zero := by
  refine tensorLift_uniq A (barV M 1) (shiftGV M.toGradedVect)
    (fun {d'} y => barEps M (barDelta M 0 y))
    (fun {d'} _ => M.zero)
    (fun y₁ y₂ => by dsimp only [shiftGV]; rw [barDelta_add, barEps_add])
    (fun c y => by dsimp only [shiftGV]; rw [barDelta_smul, barEps_smul])
    (fun _ _ => by dsimp only [shiftGV]; rw [M.zero_add])
    (fun c _ => by dsimp only [shiftGV]; rw [gv_smul_zero])
    (fun {p q} a v => by
      dsimp only [shiftGV]
      rw [barDelta_t]
      have he_cast : ∀ {d₁ d₂ : Int} (e : d₁ = d₂) (z : (barB0 M 0).V d₁),
          barEps M (e ▸ z) = e ▸ barEps M z := fun e z => by cases e; rfl
      rw [he_cast, barEps_smul, barEps_act]
      have hth : barTheta M 0 (toBarB v) = (barB0 M 0).add (toBarB v) ((barB0 M 0).neg (barIota M (barEps M (toBarB v)))) := rfl
      rw [hth, barEps_add, barEps_neg, barEps_barIota, M.add_neg_cancel, mod_act_zero_right,
        gv_smul_zero, gv_cast_zero])
    x

structure BarIntDData {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (n : Nat) where
  d : ∀ {deg : Int}, (barB0 M n).V deg → (barB0 M n).V (deg + 1)
  d_add : ∀ {deg : Int} (x y : (barB0 M n).V deg),
    d ((barB0 M n).add x y) = (barB0 M n).add (d x) (d y)
  d_smul : ∀ {deg : Int} (c : k) (x : (barB0 M n).V deg),
    d ((barB0 M n).smul c x) = (barB0 M n).smul c (d x)

noncomputable def barIntDRec {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) :
    (n : Nat) → BarIntDData M n
  | 0 =>
    let d0 : ∀ {d : Int}, (barB0 M 0).V d → (barB0 M 0).V (d + 1) :=
      fun {d} x => tensorLift A (barV M 0) (shiftGV (barB0 M 0))
        (fun {p q} a m =>
          (barB0 M 0).add
            ((by omega : (p + 1) + q = (p + q) + 1) ▸ tensorT A (barV M 0) (A.d a) m)
            ((barB0 M 0).smul (sign p)
              ((by omega : p + (q + 1) = (p + q) + 1) ▸ tensorT A (barV M 0) a (M.d m))))
        (fun {p q} a₁ a₂ m => by
          dsimp only [shiftGV]
          let dm0 : (barV M 0).V (q + 1) := M.d (m : M.V q)
          rw [A.d_add, tensorT_add_left, gv_cast_add,
            tensorT_add_left A (barV M 0) a₁ a₂ dm0, gv_cast_add]
          dsimp only [barB0, tensorGV]
          rw [smul_add]
          abel)
        (fun {p q} a m₁ m₂ => by
          dsimp only [shiftGV]
          let dm₁ : (barV M 0).V (q + 1) := M.d (m₁ : M.V q)
          let dm₂ : (barV M 0).V (q + 1) := M.d (m₂ : M.V q)
          have hdm : (M.d ((barV M 0).add m₁ m₂) : (barV M 0).V (q + 1)) = (barV M 0).add dm₁ dm₂ :=
            M.d_add m₁ m₂
          rw [hdm, tensorT_add_right, gv_cast_add,
            tensorT_add_right A (barV M 0) a dm₁ dm₂, gv_cast_add]
          dsimp only [barB0, tensorGV]
          rw [smul_add]
          abel)
        (fun {p q} c a m => by
          dsimp only [shiftGV]
          let dm0 : (barV M 0).V (q + 1) := M.d (m : M.V q)
          rw [A.d_smul, tensorT_smul_left, gv_cast_smul,
            tensorT_smul_left A (barV M 0) c a dm0, gv_cast_smul]
          dsimp only [barB0, tensorGV]
          erw [smul_add, ← mul_smul, ← mul_smul, mul_comm (sign p) c])
        (fun {p q} c a m => by
          dsimp only [shiftGV]
          let m0 : M.V q := m
          let dm0 : (barV M 0).V (q + 1) := M.d m0
          have hdm : (M.d ((barV M 0).smul c m) : (barV M 0).V (q + 1)) = (barV M 0).smul c dm0 :=
            M.d_smul c m0
          rw [hdm, tensorT_smul_right, gv_cast_smul, tensorT_smul_right A (barV M 0) c a dm0,
            gv_cast_smul]
          dsimp only [barB0, tensorGV]
          erw [smul_add, ← mul_smul, ← mul_smul, mul_comm (sign p) c])
        x
    { d := d0
      d_add := fun x y => tensorLift_add _ _ _ _ _ _ _ _ x y
      d_smul := fun c x => tensorLift_smul _ _ _ _ _ _ _ _ c x }
  | n + 1 =>
    let prev := barIntDRec M n
    let dn : ∀ {d : Int}, (barB0 M (n + 1)).V d → (barB0 M (n + 1)).V (d + 1) :=
      fun {d} x => tensorLift A (barV M (n + 1)) (shiftGV (barB0 M (n + 1)))
        (fun {p q} a v =>
          (barB0 M (n + 1)).add
            ((by omega : (p + 1) + q = (p + q) + 1) ▸ tensorT A (barV M (n + 1)) (A.d a) v)
            ((barB0 M (n + 1)).neg ((barB0 M (n + 1)).smul (sign p)
              ((by omega : p + (q + 1) = (p + q) + 1) ▸ tensorT A (barV M (n + 1)) a (ofBarB (prev.d (toBarB v)))))))
        (fun {p q} a₁ a₂ v => by
          dsimp only [shiftGV]
          rw [A.d_add, tensorT_add_left, gv_cast_add, tensorT_add_left, gv_cast_add]
          dsimp only [barB0, tensorGV]
          rw [smul_add, neg_add_rev]
          abel)
        (fun {p q} a v₁ v₂ => by
          dsimp only [shiftGV]
          have hv : toBarB ((barV M (n + 1)).add v₁ v₂) = (barB0 M n).add (toBarB v₁) (toBarB v₂) := rfl
          rw [hv, prev.d_add]
          have hof : ofBarB ((barB0 M n).add (prev.d (toBarB v₁)) (prev.d (toBarB v₂))) =
              (barV M (n + 1)).add (ofBarB (prev.d (toBarB v₁))) (ofBarB (prev.d (toBarB v₂))) := rfl
          rw [hof, tensorT_add_right, gv_cast_add, tensorT_add_right, gv_cast_add]
          dsimp only [barB0, tensorGV]
          rw [smul_add, neg_add_rev]
          abel)
        (fun {p q} c a v => by
          dsimp only [shiftGV]
          rw [A.d_smul, tensorT_smul_left, gv_cast_smul, tensorT_smul_left, gv_cast_smul]
          dsimp only [barB0, tensorGV]
          rw [smul_add, smul_neg, ← mul_smul, ← mul_smul, mul_comm (sign p) c])
        (fun {p q} c a v => by
          dsimp only [shiftGV]
          have hv : toBarB ((barV M (n + 1)).smul c v) = (barB0 M n).smul c (toBarB v) := rfl
          rw [hv, prev.d_smul]
          have hof : ofBarB ((barB0 M n).smul c (prev.d (toBarB v))) =
              (barV M (n + 1)).smul c (ofBarB (prev.d (toBarB v))) := rfl
          rw [hof, tensorT_smul_right, gv_cast_smul, tensorT_smul_right, gv_cast_smul]
          dsimp only [barB0, tensorGV]
          rw [smul_add, smul_neg, ← mul_smul, ← mul_smul, mul_comm (sign p) c])
        x
    { d := dn
      d_add := fun x y => tensorLift_add _ _ _ _ _ _ _ _ x y
      d_smul := fun c x => tensorLift_smul _ _ _ _ _ _ _ _ c x }

noncomputable def barIntD {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (n : Nat)
    {d : Int} (x : (barB0 M n).V d) : (barB0 M n).V (d + 1) :=
  (barIntDRec M n).d x

lemma barIntD_add {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (n : Nat)
    {d : Int} (x y : (barB0 M n).V d) :
    barIntD M n ((barB0 M n).add x y) = (barB0 M n).add (barIntD M n x) (barIntD M n y) :=
  (barIntDRec M n).d_add x y

lemma barIntD_smul {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (n : Nat)
    {d : Int} (c : k) (x : (barB0 M n).V d) :
    barIntD M n ((barB0 M n).smul c x) = (barB0 M n).smul c (barIntD M n x) :=
  (barIntDRec M n).d_smul c x

lemma barIntD_zero {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (n : Nat) {d : Int} :
    barIntD M n ((barB0 M n).zero (p := d)) = (barB0 M n).zero := by
  rw [← gv_zero_smul (barB0 M n) (barB0 M n).zero, barIntD_smul, gv_zero_smul]

lemma barIntD_neg {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (n : Nat)
    {d : Int} (x : (barB0 M n).V d) :
    barIntD M n ((barB0 M n).neg x) = (barB0 M n).neg (barIntD M n x) := by
  rw [← gv_neg_one_smul (barB0 M n), barIntD_smul, gv_neg_one_smul]

lemma barIntD_zero_t {k : Type} [Field k] {A : DGAlg k} (M : DGMod A)
    {p q : Int} (a : A.V p) (m : M.V q) :
    barIntD M 0 (tensorT A (barV M 0) a m) =
      (barB0 M 0).add
        ((by omega : (p + 1) + q = (p + q) + 1) ▸ tensorT A (barV M 0) (A.d a) m)
        ((barB0 M 0).smul (sign p)
          ((by omega : p + (q + 1) = (p + q) + 1) ▸ tensorT A (barV M 0) a (M.d m))) :=
  by
    unfold barIntD barIntDRec
    dsimp only
    exact tensorLift_t A (barV M 0) (shiftGV (barB0 M 0)) _ _ _ _ _ a (m : (barV M 0).V q)

lemma barIntD_succ_t {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (n : Nat)
    {p q : Int} (a : A.V p) (v : (barV M (n + 1)).V q) :
    barIntD M (n + 1) (tensorT A (barV M (n + 1)) a v) =
      (barB0 M (n + 1)).add
        ((by omega : (p + 1) + q = (p + q) + 1) ▸ tensorT A (barV M (n + 1)) (A.d a) v)
        ((barB0 M (n + 1)).neg ((barB0 M (n + 1)).smul (sign p)
          ((by omega : p + (q + 1) = (p + q) + 1) ▸
            tensorT A (barV M (n + 1)) a (ofBarB (barIntD M n (toBarB v)))))) := by
  conv_lhs => unfold barIntD barIntDRec; dsimp only
  exact tensorLift_t A (barV M (n + 1)) (shiftGV (barB0 M (n + 1))) _ _ _ _ _ a v

lemma barIntD_cast {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (n : Nat)
    {d₁ d₂ : Int} (e : d₁ = d₂) (x : (barB0 M n).V d₁) :
    barIntD M n (e ▸ x) = (by omega : d₁ + 1 = d₂ + 1) ▸ barIntD M n x := by
  cases e; rfl

lemma barEps_barIntD {k : Type} [Field k] {A : DGAlg k} (M : DGMod A)
    {d : Int} (x : (barB0 M 0).V d) :
    barEps M (barIntD M 0 x) = M.d (barEps M x) := by
  refine tensorLift_uniq A (barV M 0) (shiftGV M.toGradedVect)
    (fun {d'} y => barEps M (barIntD M 0 y))
    (fun {d'} y => M.d (barEps M y))
    (fun y₁ y₂ => by dsimp only [shiftGV]; rw [barIntD_add, barEps_add])
    (fun c y => by dsimp only [shiftGV]; rw [barIntD_smul, barEps_smul])
    (fun y₁ y₂ => by dsimp only [shiftGV]; rw [barEps_add, M.d_add])
    (fun c y => by dsimp only [shiftGV]; rw [barEps_smul, M.d_smul])
    (fun {p q} a m => by
      dsimp only [shiftGV]
      let m0 : M.V q := m
      rw [barIntD_zero_t M a m0, barEps_add]
      have hcast : ∀ {d₁ d₂ : Int} (e : d₁ = d₂) (z : (barB0 M 0).V d₁),
          barEps M (e ▸ z) = e ▸ barEps M z := fun e z => by cases e; rfl
      rw [barEps_smul, hcast, hcast, barEps_t M (A.d a) m0, barEps_t M a (M.d m0),
        barEps_t M a m0, M.d_act])
    x

lemma barIntD_barIota {k : Type} [Field k] {A : DGAlg k} (M : DGMod A)
    {d : Int} (m : M.V d) :
    barIntD M 0 (barIota M m) = barIota M (M.d m) := by
  unfold barIota
  rw [barIntD_cast, barIntD_zero_t, A.d_one, tensorT_zero_left A (barV M 0) (m : (barV M 0).V d),
    gv_cast_zero, (barB0 M 0).zero_add, sign_zero, (barB0 M 0).one_smul, gv_cast_trans]

lemma barIntD_barS {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (n : Nat)
    {d : Int} (x : (barB0 M n).V d) :
    (by omega : (d - 1) + 1 = (d + 1) - 1) ▸ barIntD M (n + 1) (barS M n x) =
      (barB0 M (n + 1)).neg (barS M n (barIntD M n x)) := by
  unfold barS
  rw [barIntD_cast, barIntD_succ_t, A.d_one, tensorT_zero_left, gv_cast_zero,
    (barB0 M (n + 1)).zero_add, sign_zero, (barB0 M (n + 1)).one_smul, gv_cast_neg,
    gv_cast_trans, gv_cast_neg, gv_cast_trans]
  congr 1
  dsimp only [toBarB, ofBarB]
  rw [barIntD_cast]
  have hgen : ∀ {a₁ a₂ : Int} (e₁ : d + 1 = a₁ + 1) (e₂ : d + 1 = a₂ + 1)
      (e₃ : 0 + a₁ = (d + 1) - 1) (e₄ : 0 + a₂ = (d + 1) - 1)
      (z : (barB0 M n).V (d + 1)),
      e₃ ▸ tensorT A (barV M (n + 1)) A.one (ofBarB (e₁ ▸ z)) =
      e₄ ▸ tensorT A (barV M (n + 1)) A.one (ofBarB (e₂ ▸ z)) := by
    intro a₁ a₂ e₁ e₂ e₃ e₄ z
    have ha : a₁ = a₂ := by omega
    subst ha
    rfl
  exact hgen _ _ _ _ (barIntD M n x)

lemma barIntD_act {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (n : Nat)
    {p q : Int} (a : A.V p) (x : (barB0 M n).V q) :
    barIntD M n (tensorAct A (barV M n) a x) =
      (barB0 M n).add
        ((by omega : (p + 1) + q = (p + q) + 1) ▸ tensorAct A (barV M n) (A.d a) x)
        ((barB0 M n).smul (sign p)
          ((by omega : p + (q + 1) = (p + q) + 1) ▸ tensorAct A (barV M n) a (barIntD M n x))) := by
  refine tensorLift_uniq A (barV M n) (shiftByGV p (shiftGV (barB0 M n)))
    (fun {q'} y => barIntD M n (tensorAct A (barV M n) a y))
    (fun {q'} y => (barB0 M n).add
      ((by omega : (p + 1) + q' = (p + q') + 1) ▸ tensorAct A (barV M n) (A.d a) y)
      ((barB0 M n).smul (sign p)
        ((by omega : p + (q' + 1) = (p + q') + 1) ▸ tensorAct A (barV M n) a (barIntD M n y))))
    (fun y₁ y₂ => by dsimp only [shiftByGV, shiftGV]; rw [tensorAct_add_right, barIntD_add])
    (fun c y => by dsimp only [shiftByGV, shiftGV]; rw [tensorAct_smul_right, barIntD_smul])
    (fun y₁ y₂ => by
      dsimp only [shiftByGV, shiftGV]
      rw [tensorAct_add_right, gv_cast_add, barIntD_add, tensorAct_add_right, gv_cast_add]
      dsimp only [barB0, tensorGV]
      rw [smul_add]
      abel)
    (fun c y => by
      dsimp only [shiftByGV, shiftGV]
      rw [tensorAct_smul_right, gv_cast_smul, barIntD_smul, tensorAct_smul_right, gv_cast_smul]
      dsimp only [barB0, tensorGV]
      rw [smul_add, ← mul_smul, mul_comm (sign p) c, mul_smul])
    (fun {r s} b v => by
      dsimp only [shiftByGV, shiftGV]
      rw [tensorAct_t, barIntD_cast]
      cases n with
      | zero =>
        let v0 : M.V s := v
        rw [barIntD_zero_t M (A.mul a b) v0, barIntD_zero_t M b v0, tensorAct_t, tensorAct_add_right,
          tensorAct_smul_right, gv_cast_add, gv_cast_smul,
          A.d_mul, tensorT_add_left, gv_cast_add, gv_cast_add,
          tensorT_cast_left, tensorT_smul_left, tensorT_cast_left, gv_cast_smul, gv_cast_smul,
          gv_cast_add, gv_cast_smul,
          tensorAct_cast_right, tensorAct_cast_right, tensorAct_t,
          tensorAct_t A (barV M 0) a b (M.d v0 : (barV M 0).V (s + 1))]
        dsimp only [barB0, tensorGV]
        rw [smul_add, ← mul_smul, ← sign_add]
        simp only [gv_cast_trans]
        exact add_assoc _ _ _
      | succ m =>
        rw [barIntD_succ_t, barIntD_succ_t, tensorAct_t, tensorAct_add_right,
          tensorAct_neg_right, tensorAct_smul_right, gv_cast_add, gv_cast_neg, gv_cast_smul,
          A.d_mul, tensorT_add_left, gv_cast_add, gv_cast_add,
          tensorT_cast_left, tensorT_smul_left, tensorT_cast_left, gv_cast_smul, gv_cast_smul,
          gv_cast_add, gv_cast_neg, gv_cast_smul,
          tensorAct_cast_right, tensorAct_cast_right, tensorAct_t, tensorAct_t]
        dsimp only [barB0, tensorGV]
        rw [smul_add, smul_neg, ← mul_smul, ← sign_add]
        simp only [gv_cast_trans]
        exact add_assoc _ _ _)
    x

lemma barIntD_sq {k : Type} [Field k] {A : DGAlg k} (M : DGMod A)
    (n : Nat) {d : Int} (x : (barB0 M n).V d) :
    barIntD M n (barIntD M n x) = (barB0 M n).zero := by
  induction n generalizing d with
  | zero =>
    refine tensorLift_uniq A (barV M 0) (shiftGV (shiftGV (barB0 M 0)))
      (fun {d'} y => barIntD M 0 (barIntD M 0 y))
      (fun {d'} _ => (barB0 M 0).zero)
      (fun y₁ y₂ => by dsimp only [shiftGV]; rw [barIntD_add, barIntD_add])
      (fun c y => by dsimp only [shiftGV]; rw [barIntD_smul, barIntD_smul])
      (fun _ _ => by dsimp only [shiftGV]; exact (zero_add 0).symm)
      (fun c _ => by dsimp only [shiftGV]; exact (smul_zero c).symm)
      (fun {p q} a m => by
        dsimp only [shiftGV]
        have hm2 : M.d (M.d (m : M.V q)) = (barV M 0).zero := M.d_sq m
        rw [barIntD_zero_t M a m, barIntD_add, barIntD_smul, barIntD_cast, barIntD_cast,
          barIntD_zero_t M (A.d a) m, barIntD_zero_t M a (M.d m),
          A.d_sq, tensorT_zero_left, gv_cast_zero, (barB0 M 0).zero_add,
          hm2, tensorT_zero_right, gv_cast_zero, gv_smul_zero, gv_add_zero,
          gv_cast_smul, gv_cast_trans, gv_cast_trans, sign_add_one, gv_neg_smul]
        rw [(barB0 M 0).add_comm]
        exact (barB0 M 0).add_neg_cancel _)
      x
  | succ n ih =>
    refine tensorLift_uniq A (barV M (n + 1)) (shiftGV (shiftGV (barB0 M (n + 1))))
      (fun {d'} y => barIntD M (n + 1) (barIntD M (n + 1) y))
      (fun {d'} _ => (barB0 M (n + 1)).zero)
      (fun y₁ y₂ => by dsimp only [shiftGV]; rw [barIntD_add, barIntD_add])
      (fun c y => by dsimp only [shiftGV]; rw [barIntD_smul, barIntD_smul])
      (fun _ _ => by dsimp only [shiftGV]; exact (zero_add 0).symm)
      (fun c _ => by dsimp only [shiftGV]; exact (smul_zero c).symm)
      (fun {p q} a v => by
        dsimp only [shiftGV]
        rw [barIntD_succ_t, barIntD_add, barIntD_neg, barIntD_smul, barIntD_cast, barIntD_cast,
          barIntD_succ_t, barIntD_succ_t,
          A.d_sq, tensorT_zero_left, gv_cast_zero, (barB0 M (n + 1)).zero_add]
        have hv0 : ofBarB (barIntD M n (toBarB (ofBarB (barIntD M n (toBarB v))))) =
            (barV M (n + 1)).zero := ih (toBarB v)
        rw [hv0, tensorT_zero_right, gv_cast_zero, gv_smul_zero, gv_neg_zero, gv_add_zero,
          gv_cast_neg, gv_cast_smul, gv_cast_trans, gv_cast_trans, sign_add_one, gv_neg_smul,
          gv_neg_neg]
        exact (barB0 M (n + 1)).add_neg_cancel _)
      x

lemma barDelta_intD_cancel {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (n : Nat)
    (hth : ∀ {d : Int} (x : (barB0 M n).V d),
      barIntD M n (barTheta M n x) = barTheta M n (barIntD M n x))
    {d : Int} (x : (barB0 M (n + 1)).V d) :
    (barB0 M n).add (barIntD M n (barDelta M n x)) (barDelta M n (barIntD M (n + 1) x)) =
      (barB0 M n).zero := by
  refine tensorLift_uniq A (barV M (n + 1)) (shiftGV (shiftGV (barB0 M n)))
    (fun {d'} y => (barB0 M n).add (barIntD M n (barDelta M n y)) (barDelta M n (barIntD M (n + 1) y)))
    (fun {d'} _ => (barB0 M n).zero)
    (fun y₁ y₂ => by
      dsimp only [shiftGV]
      rw [barDelta_add, barIntD_add, barIntD_add, barDelta_add]
      change (_ + _) + (_ + _) = _
      abel)
    (fun c y => by
      dsimp only [shiftGV]
      rw [barDelta_smul, barIntD_smul, barIntD_smul, barDelta_smul]
      change _ • _ + _ • _ = _
      rw [← smul_add])
    (fun _ _ => by dsimp only [shiftGV]; exact (zero_add 0).symm)
    (fun c _ => by dsimp only [shiftGV]; exact (smul_zero c).symm)
    (fun {p q} a v => by
      dsimp only [shiftGV]
      have hto : toBarB (ofBarB (barIntD M n (toBarB v))) = barIntD M n (toBarB v) := rfl
      have hterm1 : barIntD M n (barDelta M n (tensorT A (barV M (n + 1)) a v)) =
          (barB0 M n).add
            ((barB0 M n).smul (sign p)
              ((by omega : (p + 1) + (q + 1) = (p + q) + 1 + 1) ▸
                tensorAct A (barV M n) (A.d a) (barTheta M n (toBarB v))))
            ((by omega : p + (q + 1 + 1) = (p + q) + 1 + 1) ▸
              tensorAct A (barV M n) a (barTheta M n (barIntD M n (toBarB v)))) := by
        rw [barDelta_t, barIntD_cast, barIntD_smul, barIntD_act, gv_cast_smul, gv_cast_add,
          gv_cast_smul, (barB0 M n).smul_add, ← (barB0 M n).smul_smul, sign_sq,
          (barB0 M n).one_smul, hth (toBarB v), gv_cast_trans, gv_cast_trans]
      have hterm2 : barDelta M n (barIntD M (n + 1) (tensorT A (barV M (n + 1)) a v)) =
          (barB0 M n).add
            ((by omega : (p + 1) + (q + 1) = (p + q) + 1 + 1) ▸
              (barB0 M n).smul (-sign p)
                (tensorAct A (barV M n) (A.d a) (barTheta M n (toBarB v))))
            ((barB0 M n).neg
              ((by omega : p + (q + 1 + 1) = (p + q) + 1 + 1) ▸
                tensorAct A (barV M n) a (barTheta M n (barIntD M n (toBarB v))))) := by
        rw [barIntD_succ_t, barDelta_add, barDelta_neg, barDelta_smul, barDelta_cast, barDelta_t,
          barDelta_cast, barDelta_t, hto, sign_add_one, gv_cast_trans, gv_cast_trans,
          gv_cast_smul, gv_cast_smul, ← (barB0 M n).smul_smul, sign_sq, (barB0 M n).one_smul]
      rw [hterm1, hterm2]
      have ha1 :
          (barB0 M n).smul (sign p)
            ((by omega : (p + 1) + (q + 1) = (p + q) + 1 + 1) ▸
              tensorAct A (barV M n) (A.d a) (barTheta M n (toBarB v))) =
          (barB0 M n).neg
            ((by omega : (p + 1) + (q + 1) = (p + q) + 1 + 1) ▸
              (barB0 M n).smul (-sign p)
                (tensorAct A (barV M n) (A.d a) (barTheta M n (toBarB v)))) := by
        rw [gv_cast_smul, gv_neg_smul, gv_neg_neg]
      rw [ha1]
      set X := (by omega : (p + 1) + (q + 1) = (p + q) + 1 + 1) ▸
        (barB0 M n).smul (-sign p) (tensorAct A (barV M n) (A.d a) (barTheta M n (toBarB v)))
      set Y := (by omega : p + (q + 1 + 1) = (p + q) + 1 + 1) ▸
        tensorAct A (barV M n) a (barTheta M n (barIntD M n (toBarB v)))
      change (-X + Y) + (X + -Y) = 0
      abel)
    x

lemma barIntD_theta_and_delta {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) :
    ∀ (n : Nat),
      (∀ {d : Int} (x : (barB0 M n).V d),
        barIntD M n (barTheta M n x) = barTheta M n (barIntD M n x)) ∧
      (∀ {d : Int} (x : (barB0 M (n + 1)).V d),
        (barB0 M n).add (barIntD M n (barDelta M n x)) (barDelta M n (barIntD M (n + 1) x)) =
          (barB0 M n).zero)
  | 0 =>
    have hth : ∀ {d : Int} (x : (barB0 M 0).V d),
        barIntD M 0 (barTheta M 0 x) = barTheta M 0 (barIntD M 0 x) := fun x => by
      change barIntD M 0 ((barB0 M 0).add x ((barB0 M 0).neg (barIota M (barEps M x)))) =
        (barB0 M 0).add (barIntD M 0 x) ((barB0 M 0).neg (barIota M (barEps M (barIntD M 0 x))))
      rw [barIntD_add, barIntD_neg, barIntD_barIota, barEps_barIntD]
    ⟨hth, barDelta_intD_cancel M 0 hth⟩
  | n + 1 =>
    let ih := barIntD_theta_and_delta M n
    have hth : ∀ {d : Int} (x : (barB0 M (n + 1)).V d),
        barIntD M (n + 1) (barTheta M (n + 1) x) = barTheta M (n + 1) (barIntD M (n + 1) x) :=
      fun {d} x => by
        change barIntD M (n + 1) ((barB0 M (n + 1)).add x
            ((barB0 M (n + 1)).neg ((by omega : (d + 1) - 1 = d) ▸ barS M n (barDelta M n x)))) =
          (barB0 M (n + 1)).add (barIntD M (n + 1) x)
            ((barB0 M (n + 1)).neg ((by omega : (d + 1 + 1) - 1 = d + 1) ▸
              barS M n (barDelta M n (barIntD M (n + 1) x))))
        have hs_cast : (by omega : ((d + 1) - 1) + 1 = d + 1) ▸
            barIntD M (n + 1) (barS M n (barDelta M n x)) =
            (barB0 M (n + 1)).neg ((by omega : (d + 1 + 1) - 1 = d + 1) ▸
              barS M n (barIntD M n (barDelta M n x))) := by
          rw [← gv_cast_neg (barB0 M (n + 1)), ← barIntD_barS M n (barDelta M n x),
            gv_cast_trans]
        rw [barIntD_add, barIntD_neg, barIntD_cast, hs_cast, gv_neg_neg]
        have hd_eq : (barB0 M n).neg (barIntD M n (barDelta M n x)) =
            barDelta M n (barIntD M (n + 1) x) := by
          have h := congrArg (barB0 M n).neg (gv_sub_eq_neg (barB0 M n) (ih.2 x))
          rwa [gv_neg_neg] at h
        congr 1
        rw [← hd_eq, barS_neg, gv_cast_neg, gv_neg_neg]
    ⟨hth, barDelta_intD_cancel M (n + 1) hth⟩

lemma barDelta_sq_of_barDelta_theta {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (n : Nat)
    (hbt : ∀ {d : Int} (x : (barB0 M (n + 1)).V d),
      barDelta M n (barTheta M (n + 1) x) = (barB0 M n).zero)
    {d : Int} (x : (barB0 M (n + 2)).V d) :
    barDelta M n (barDelta M (n + 1) x) = (barB0 M n).zero := by
  refine tensorLift_uniq A (barV M (n + 2)) (shiftGV (shiftGV (barB0 M n)))
    (fun {d'} y => barDelta M n (barDelta M (n + 1) y))
    (fun {d'} _ => (barB0 M n).zero)
    (fun y₁ y₂ => by dsimp only [shiftGV]; rw [barDelta_add, barDelta_add])
    (fun c y => by dsimp only [shiftGV]; rw [barDelta_smul, barDelta_smul])
    (fun _ _ => ((barB0 M n).zero_add _).symm)
    (fun c _ => (gv_smul_zero (barB0 M n) c).symm)
    (fun {p q} a v => by
      dsimp only [shiftGV]
      rw [barDelta_t, barDelta_cast, barDelta_smul, barDelta_act, hbt (toBarB v),
        tensorAct_zero_right, gv_smul_zero, gv_cast_zero,
        gv_smul_zero, gv_cast_zero])
    x

lemma barDelta_theta_and_sq {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) :
    ∀ (n : Nat),
      (∀ {d : Int} (x : (barB0 M (n + 1)).V d),
        barDelta M n (barTheta M (n + 1) x) = (barB0 M n).zero) ∧
      (∀ {d : Int} (x : (barB0 M (n + 2)).V d),
        barDelta M n (barDelta M (n + 1) x) = (barB0 M n).zero)
  | 0 =>
    have hbt : ∀ {d : Int} (x : (barB0 M 1).V d),
        barDelta M 0 (barTheta M 1 x) = (barB0 M 0).zero := fun {d} x => by
      change barDelta M 0 ((barB0 M 1).add x
          ((barB0 M 1).neg ((by omega : (d + 1) - 1 = d) ▸ barS M 0 (barDelta M 0 x)))) =
        (barB0 M 0).zero
      rw [barDelta_add, barDelta_neg, barDelta_cast, barDelta_barS]
      have hth0 : barTheta M 0 (barDelta M 0 x) =
          (barB0 M 0).add (barDelta M 0 x)
            ((barB0 M 0).neg (barIota M (barEps M (barDelta M 0 x)))) := rfl
      rw [hth0, barEps_barDelta_zero, barIota_zero, gv_neg_zero, gv_add_zero]
      exact (barB0 M 0).add_neg_cancel _
    ⟨hbt, barDelta_sq_of_barDelta_theta M 0 hbt⟩
  | n + 1 =>
    let ih := barDelta_theta_and_sq M n
    have hbt : ∀ {d : Int} (x : (barB0 M (n + 2)).V d),
        barDelta M (n + 1) (barTheta M (n + 2) x) = (barB0 M (n + 1)).zero := fun {d} x => by
      change barDelta M (n + 1) ((barB0 M (n + 2)).add x
          ((barB0 M (n + 2)).neg ((by omega : (d + 1) - 1 = d) ▸
            barS M (n + 1) (barDelta M (n + 1) x)))) =
        (barB0 M (n + 1)).zero
      rw [barDelta_add, barDelta_neg, barDelta_cast, barDelta_barS]
      have hth : barTheta M (n + 1) (barDelta M (n + 1) x) =
          (barB0 M (n + 1)).add (barDelta M (n + 1) x)
            ((barB0 M (n + 1)).neg ((by omega : (d + 1 + 1) - 1 = d + 1) ▸
              barS M n (barDelta M n (barDelta M (n + 1) x)))) := rfl
      rw [hth, ih.2 x, barS_zero, gv_cast_zero, gv_neg_zero, gv_add_zero]
      exact (barB0 M (n + 1)).add_neg_cancel _
    ⟨hbt, barDelta_sq_of_barDelta_theta M (n + 1) hbt⟩

end BarLevels

/-! ## Section 4: Assembling the full BarResolution A M -/

section FullBarResolution

noncomputable abbrev barTotalB_GV {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) :
    GradedVect k where
  V d := Π₀ n : Nat, GVPiece (barB0 M n) d
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· • ·)
  add_assoc := _root_.add_assoc
  add_comm := _root_.add_comm
  zero_add := _root_.zero_add
  add_neg_cancel := _root_.add_neg_cancel
  smul_add := _root_.smul_add
  add_smul := _root_.add_smul
  smul_smul := fun a b x => mul_smul a b x
  one_smul := fun x => one_smul k x

noncomputable abbrev barTotalV_GV {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) :
    GradedVect k where
  V q := Π₀ n : Nat, GVPiece (barV M n) q
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· • ·)
  add_assoc := _root_.add_assoc
  add_comm := _root_.add_comm
  zero_add := _root_.zero_add
  add_neg_cancel := _root_.add_neg_cancel
  smul_add := _root_.smul_add
  add_smul := _root_.add_smul
  smul_smul := fun a b x => mul_smul a b x
  one_smul := fun x => one_smul k x

noncomputable def barActLevel {k : Type} [Field k] {A : DGAlg k} (M : DGMod A)
    {p q : Int} (a : A.V p) (n : Nat) :
    GVPiece (barB0 M n) q →ₗ[k] GVPiece (barB0 M n) (p + q) where
  toFun x := ⟨tensorAct A (barV M n) a x.val⟩
  map_add' x y := GVPiece.ext (tensorAct_add_right A (barV M n) a x.val y.val)
  map_smul' c x := GVPiece.ext (tensorAct_smul_right A (barV M n) c a x.val)

noncomputable def barAct {k : Type} [Field k] {A : DGAlg k} (M : DGMod A)
    {p q : Int} (a : A.V p) (x : (barTotalB_GV M).V q) : (barTotalB_GV M).V (p + q) :=
  DFinsupp.lsum k (fun n => (DFinsupp.lsingle n).comp (barActLevel M a n)) x

lemma barAct_single {k : Type} [Field k] {A : DGAlg k} (M : DGMod A)
    {p q : Int} (a : A.V p) (n : Nat) (x : (barB0 M n).V q) :
    barAct M a (DFinsupp.single n ⟨x⟩) = DFinsupp.single n ⟨tensorAct A (barV M n) a x⟩ := by
  unfold barAct
  rw [DFinsupp.lsum_single]
  rfl

noncomputable def barDLevel {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (d : Int) :
    (n : Nat) → GVPiece (barB0 M n) d →ₗ[k] (barTotalB_GV M).V (d + 1)
  | 0 =>
    { toFun := fun x => DFinsupp.single 0 ⟨barIntD M 0 x.val⟩
      map_add' := fun x y => by
        rw [GVPiece.val_add, barIntD_add, GVPiece.mk_add, DFinsupp.single_add]
      map_smul' := fun c x => by
        rw [GVPiece.val_smul, barIntD_smul, GVPiece.mk_smul, DFinsupp.single_smul,
          RingHom.id_apply] }
  | n + 1 =>
    { toFun := fun x =>
        DFinsupp.single (n + 1) ⟨barIntD M (n + 1) x.val⟩ + DFinsupp.single n ⟨barDelta M n x.val⟩
      map_add' := fun x y => by
        rw [GVPiece.val_add, barIntD_add, barDelta_add, GVPiece.mk_add, GVPiece.mk_add,
          DFinsupp.single_add, DFinsupp.single_add]
        abel
      map_smul' := fun c x => by
        rw [GVPiece.val_smul, barIntD_smul, barDelta_smul, GVPiece.mk_smul, GVPiece.mk_smul,
          DFinsupp.single_smul, DFinsupp.single_smul, smul_add, RingHom.id_apply] }

noncomputable def barD {k : Type} [Field k] {A : DGAlg k} (M : DGMod A)
    {d : Int} (x : (barTotalB_GV M).V d) : (barTotalB_GV M).V (d + 1) :=
  DFinsupp.lsum k (barDLevel M d) x

lemma barD_single_zero {k : Type} [Field k] {A : DGAlg k} (M : DGMod A)
    {d : Int} (x : (barB0 M 0).V d) :
    barD M (DFinsupp.single 0 ⟨x⟩) = DFinsupp.single 0 ⟨barIntD M 0 x⟩ := by
  unfold barD
  rw [DFinsupp.lsum_single]
  rfl

lemma barD_single_succ {k : Type} [Field k] {A : DGAlg k} (M : DGMod A)
    (n : Nat) {d : Int} (x : (barB0 M (n + 1)).V d) :
    barD M (DFinsupp.single (n + 1) ⟨x⟩) =
      DFinsupp.single (n + 1) ⟨barIntD M (n + 1) x⟩ + DFinsupp.single n ⟨barDelta M n x⟩ := by
  unfold barD
  rw [DFinsupp.lsum_single]
  rfl

lemma barTotalB_ext_linear {k : Type} [Field k] {A : DGAlg k} (M : DGMod A)
    {d : Int} (W : Type*) [AddCommMonoid W] [Module k W]
    (g₁ g₂ : (barTotalB_GV M).V d →ₗ[k] W)
    (h : ∀ (n : Nat) (x : (barB0 M n).V d), g₁ (DFinsupp.single n ⟨x⟩) = g₂ (DFinsupp.single n ⟨x⟩))
    (x : (barTotalB_GV M).V d) : g₁ x = g₂ x := by
  have heq : g₁ = g₂ := DFinsupp.lhom_ext' fun n => LinearMap.ext fun y => h n y.val
  exact LinearMap.congr_fun heq x

noncomputable abbrev barTotalB {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) : DGMod A where
  toGradedVect := barTotalB_GV M
  act := barAct M
  act_add_left {p q} a b x := by
    refine barTotalB_ext_linear M ((barTotalB_GV M).V (p + q))
      (DFinsupp.lsum k (fun n => (DFinsupp.lsingle n).comp (barActLevel M (A.add a b) n)))
      (DFinsupp.lsum k (fun n => (DFinsupp.lsingle n).comp (barActLevel M a n)) +
       DFinsupp.lsum k (fun n => (DFinsupp.lsingle n).comp (barActLevel M b n)))
      (fun n y => by
        simp only [DFinsupp.lsum_single, LinearMap.add_apply, LinearMap.coe_comp,
          Function.comp_apply, DFinsupp.lsingle_apply]
        change (DFinsupp.single n ⟨tensorAct A (barV M n) (A.add a b) y⟩ : (barTotalB_GV M).V (p + q)) =
          DFinsupp.single n ⟨tensorAct A (barV M n) a y⟩ +
            DFinsupp.single n ⟨tensorAct A (barV M n) b y⟩
        rw [tensorAct_add_left, GVPiece.mk_add, DFinsupp.single_add])
      x
  act_add_right {p q} a x y := map_add (DFinsupp.lsum k (fun n => (DFinsupp.lsingle n).comp (barActLevel M a n))) x y
  act_smul_left {p q} c a x := by
    refine barTotalB_ext_linear M ((barTotalB_GV M).V (p + q))
      (DFinsupp.lsum k (fun n => (DFinsupp.lsingle n).comp (barActLevel M (A.smul c a) n)))
      (c • DFinsupp.lsum k (fun n => (DFinsupp.lsingle n).comp (barActLevel M a n)))
      (fun n y => by
        simp only [DFinsupp.lsum_single, LinearMap.smul_apply, LinearMap.coe_comp,
          Function.comp_apply, DFinsupp.lsingle_apply]
        change (DFinsupp.single n ⟨tensorAct A (barV M n) (A.smul c a) y⟩ : (barTotalB_GV M).V (p + q)) =
          c • DFinsupp.single n ⟨tensorAct A (barV M n) a y⟩
        rw [tensorAct_smul_left, GVPiece.mk_smul, DFinsupp.single_smul])
      x
  act_smul_right {p q} c a x := map_smul (DFinsupp.lsum k (fun n => (DFinsupp.lsingle n).comp (barActLevel M a n))) c x
  act_assoc {p q r} a b x := by
    let G₁ : (barTotalB_GV M).V r →ₗ[k] (barTotalB_GV M).V ((p + q) + r) :=
      DFinsupp.lsum k (fun n => (DFinsupp.lsingle n).comp (barActLevel M (A.mul a b) n))
    let G₂ : (barTotalB_GV M).V r →ₗ[k] (barTotalB_GV M).V (p + (q + r)) :=
      (DFinsupp.lsum k (fun n => (DFinsupp.lsingle n).comp (barActLevel M a n))).comp
        (DFinsupp.lsum k (fun n => (DFinsupp.lsingle n).comp (barActLevel M b n)))
    let castLM : (barTotalB_GV M).V ((p + q) + r) →ₗ[k] (barTotalB_GV M).V (p + (q + r)) :=
      { toFun := fun z => (Int.add_assoc p q r) ▸ z
        map_add' := fun z₁ z₂ => gv_cast_add (barTotalB_GV M) _ z₁ z₂
        map_smul' := fun c z => gv_cast_smul (barTotalB_GV M) _ c z }
    refine barTotalB_ext_linear M ((barTotalB_GV M).V (p + (q + r)))
      (castLM.comp G₁) G₂ (fun n y => ?_) x
    dsimp only [castLM, G₁, G₂, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
    change (Int.add_assoc p q r) ▸ barAct M (A.mul a b) (DFinsupp.single n ⟨y⟩) =
      barAct M a (barAct M b (DFinsupp.single n ⟨y⟩))
    rw [barAct_single, barAct_single, barAct_single]
    have hcast : ∀ {d₁ d₂ : Int} (e : d₁ = d₂) (z : (barB0 M n).V d₁),
        e ▸ (DFinsupp.single n ⟨z⟩ : (barTotalB_GV M).V d₁) = DFinsupp.single n ⟨e ▸ z⟩ := by
      intro d₁ d₂ e z; cases e; rfl
    rw [hcast, tensorAct_assoc]
  one_act {p} x := by
    let G₁ : (barTotalB_GV M).V p →ₗ[k] (barTotalB_GV M).V (0 + p) :=
      DFinsupp.lsum k (fun n => (DFinsupp.lsingle n).comp (barActLevel M A.one n))
    let castLM : (barTotalB_GV M).V (0 + p) →ₗ[k] (barTotalB_GV M).V p :=
      { toFun := fun z => (Int.zero_add p) ▸ z
        map_add' := fun z₁ z₂ => gv_cast_add (barTotalB_GV M) _ z₁ z₂
        map_smul' := fun c z => gv_cast_smul (barTotalB_GV M) _ c z }
    refine barTotalB_ext_linear M ((barTotalB_GV M).V p)
      (castLM.comp G₁) LinearMap.id (fun n y => ?_) x
    dsimp only [castLM, G₁, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.id_apply]
    change (Int.zero_add p) ▸ barAct M A.one (DFinsupp.single n ⟨y⟩) = DFinsupp.single n ⟨y⟩
    rw [barAct_single]
    have hcast : ∀ {d₁ d₂ : Int} (e : d₁ = d₂) (z : (barB0 M n).V d₁),
        e ▸ (DFinsupp.single n ⟨z⟩ : (barTotalB_GV M).V d₁) = DFinsupp.single n ⟨e ▸ z⟩ := by
      intro d₁ d₂ e z; cases e; rfl
    rw [hcast, tensorAct_one]
  d := barD M
  d_add {p} x y := map_add (DFinsupp.lsum k (barDLevel M p)) x y
  d_smul {p} c x := map_smul (DFinsupp.lsum k (barDLevel M p)) c x
  d_sq {p} x := by
    refine barTotalB_ext_linear M ((barTotalB_GV M).V (p + 1 + 1))
      ((DFinsupp.lsum k (barDLevel M (p + 1))).comp (DFinsupp.lsum k (barDLevel M p)))
      0 (fun n y => ?_) x
    dsimp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply]
    change barD M (barD M (DFinsupp.single n ⟨y⟩)) = 0
    cases n with
    | zero =>
      rw [barD_single_zero, barD_single_zero, barIntD_sq, GVPiece.mk_zero, DFinsupp.single_zero]
    | succ m =>
      rw [barD_single_succ]
      have hd_add : ∀ {d} (u v : (barTotalB_GV M).V d), barD M (u + v) = barD M u + barD M v :=
        fun u v => map_add (DFinsupp.lsum k (barDLevel M _)) u v
      rw [hd_add, barD_single_succ]
      cases m with
      | zero =>
        rw [barD_single_zero, barIntD_sq, GVPiece.mk_zero, DFinsupp.single_zero, zero_add]
        rw [← DFinsupp.single_add]
        have h0 := (barIntD_theta_and_delta M 0).2 y
        rw [(barB0 M 0).add_comm] at h0
        have hsum : (⟨barDelta M 0 (barIntD M 1 y)⟩ + ⟨barIntD M 0 (barDelta M 0 y)⟩ :
            GVPiece (barB0 M 0) (p + 1 + 1)) = 0 := GVPiece.ext h0
        rw [hsum, DFinsupp.single_zero]
      | succ r =>
        rw [barD_single_succ, barIntD_sq, GVPiece.mk_zero, DFinsupp.single_zero, zero_add]
        have h1 := (barIntD_theta_and_delta M (r + 1)).2 y
        have h2 := (barDelta_theta_and_sq M r).2 y
        rw [(barB0 M (r + 1)).add_comm] at h1
        have hsum1 : (⟨barDelta M (r + 1) (barIntD M (r + 2) y)⟩ +
            ⟨barIntD M (r + 1) (barDelta M (r + 1) y)⟩ :
            GVPiece (barB0 M (r + 1)) (p + 1 + 1)) = 0 := GVPiece.ext h1
        have hsum2 : (⟨barDelta M r (barDelta M (r + 1) y)⟩ :
            GVPiece (barB0 M r) (p + 1 + 1)) = 0 := GVPiece.ext h2
        rw [hsum2, DFinsupp.single_zero, add_zero, ← DFinsupp.single_add, hsum1,
          DFinsupp.single_zero]
  d_act {p q} a x := by
    let D_op : (barTotalB_GV M).V (p + q) →ₗ[k] (barTotalB_GV M).V (p + q + 1) :=
      DFinsupp.lsum k (barDLevel M (p + q))
    let Act_op : (barTotalB_GV M).V q →ₗ[k] (barTotalB_GV M).V (p + q) :=
      DFinsupp.lsum k (fun n => (DFinsupp.lsingle n).comp (barActLevel M a n))
    let Act_da : (barTotalB_GV M).V q →ₗ[k] (barTotalB_GV M).V ((p + 1) + q) :=
      DFinsupp.lsum k (fun n => (DFinsupp.lsingle n).comp (barActLevel M (A.d a) n))
    let Act_a1 : (barTotalB_GV M).V (q + 1) →ₗ[k] (barTotalB_GV M).V (p + (q + 1)) :=
      DFinsupp.lsum k (fun n => (DFinsupp.lsingle n).comp (barActLevel M a n))
    let D_q : (barTotalB_GV M).V q →ₗ[k] (barTotalB_GV M).V (q + 1) :=
      DFinsupp.lsum k (barDLevel M q)
    let cast1 : (barTotalB_GV M).V ((p + 1) + q) →ₗ[k] (barTotalB_GV M).V (p + q + 1) :=
      { toFun := fun z => (by omega : (p + 1) + q = p + q + 1) ▸ z
        map_add' := fun z₁ z₂ => gv_cast_add (barTotalB_GV M) _ z₁ z₂
        map_smul' := fun c z => gv_cast_smul (barTotalB_GV M) _ c z }
    let cast2 : (barTotalB_GV M).V (p + (q + 1)) →ₗ[k] (barTotalB_GV M).V (p + q + 1) :=
      { toFun := fun z => (by omega : p + (q + 1) = p + q + 1) ▸ z
        map_add' := fun z₁ z₂ => gv_cast_add (barTotalB_GV M) _ z₁ z₂
        map_smul' := fun c z => gv_cast_smul (barTotalB_GV M) _ c z }
    have hres := barTotalB_ext_linear M ((barTotalB_GV M).V (p + q + 1))
      (D_op.comp Act_op)
      ((cast1.comp Act_da) + ((sign (k := k) p) • (cast2.comp (Act_a1.comp D_q))))
      (fun n y => by
        simp only [D_op, Act_op, Act_da, Act_a1, D_q, cast1, cast2, LinearMap.add_apply,
          LinearMap.smul_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk,
          AddHom.coe_mk]
        change barD M (barAct M a (DFinsupp.single n ⟨y⟩)) =
          ((by omega : (p + 1) + q = p + q + 1) ▸ barAct M (A.d a) (DFinsupp.single n ⟨y⟩)) +
            (sign (k := k) p) • ((by omega : p + (q + 1) = p + q + 1) ▸
              barAct M a (barD M (DFinsupp.single n ⟨y⟩)))
        have hcast : ∀ {d₁ d₂ : Int} (e : d₁ = d₂) (m : Nat) (z : (barB0 M m).V d₁),
            e ▸ (DFinsupp.single m ⟨z⟩ : (barTotalB_GV M).V d₁) = DFinsupp.single m ⟨e ▸ z⟩ := by
          intro d₁ d₂ e m z; cases e; rfl
        cases n with
        | zero =>
          rw [barAct_single, barD_single_zero, barIntD_act, GVPiece.mk_add, GVPiece.mk_smul,
            barAct_single, hcast, barD_single_zero, barAct_single, hcast,
            ← DFinsupp.single_smul, ← DFinsupp.single_add]
        | succ m =>
          rw [barAct_single, barD_single_succ, barIntD_act, barDelta_act, gv_cast_smul,
            GVPiece.mk_add, GVPiece.mk_smul, GVPiece.mk_smul,
            barAct_single, hcast, barD_single_succ]
          have ha_add : ∀ {d} (u v : (barTotalB_GV M).V d), barAct M a (u + v) = barAct M a u + barAct M a v :=
            fun u v => map_add (DFinsupp.lsum k (fun r => (DFinsupp.lsingle r).comp (barActLevel M a r))) u v
          rw [ha_add, barAct_single, barAct_single,
            gv_cast_add (barTotalB_GV M), hcast, hcast, smul_add,
            ← DFinsupp.single_smul, ← DFinsupp.single_smul,
            DFinsupp.single_add]
          exact add_assoc _ _ _)
      x
    simpa only [D_op, Act_op, Act_da, Act_a1, D_q, cast1, cast2, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk, barD, barAct] using hres

noncomputable def barTotalEpsLevel {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (d : Int) :
    (n : Nat) → GVPiece (barB0 M n) d →ₗ[k] GVPiece M.toGradedVect d
  | 0 =>
    { toFun := fun x => ⟨barEps M x.val⟩
      map_add' := fun x y => GVPiece.ext (barEps_add M x.val y.val)
      map_smul' := fun c x => GVPiece.ext (barEps_smul M c x.val) }
  | _ + 1 => 0

noncomputable def barTotalEps {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) :
    DGModHom (barTotalB M) M where
  f {d} x := (DFinsupp.lsum k (barTotalEpsLevel M d) x).val
  map_add {d} (x y : (barTotalB_GV M).V d) :=
    congrArg GVPiece.val (map_add (DFinsupp.lsum k (barTotalEpsLevel M d)) x y)
  map_smul {d} c (x : (barTotalB_GV M).V d) :=
    congrArg GVPiece.val (map_smul (DFinsupp.lsum k (barTotalEpsLevel M d)) c x)
  map_act {p q} a x := by
    let F_lhs : (barTotalB_GV M).V q →ₗ[k] GVPiece M.toGradedVect (p + q) :=
      (DFinsupp.lsum k (barTotalEpsLevel M (p + q))).comp
        (DFinsupp.lsum k (fun n => (DFinsupp.lsingle n).comp (barActLevel M a n)))
    let actM : GVPiece M.toGradedVect q →ₗ[k] GVPiece M.toGradedVect (p + q) :=
      { toFun := fun m => ⟨M.act a m.val⟩
        map_add' := fun m₁ m₂ => GVPiece.ext (M.act_add_right a m₁.val m₂.val)
        map_smul' := fun c m => GVPiece.ext (M.act_smul_right c a m.val) }
    let F_rhs : (barTotalB_GV M).V q →ₗ[k] GVPiece M.toGradedVect (p + q) :=
      actM.comp (DFinsupp.lsum k (barTotalEpsLevel M q))
    refine congrArg GVPiece.val (barTotalB_ext_linear M (GVPiece M.toGradedVect (p + q))
      F_lhs F_rhs (fun n y => ?_) x)
    dsimp only [F_lhs, F_rhs, actM, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [DFinsupp.lsum_single, LinearMap.coe_comp, Function.comp_apply, DFinsupp.lsingle_apply,
      DFinsupp.lsum_single, DFinsupp.lsum_single]
    cases n with
    | zero =>
      dsimp only [barTotalEpsLevel, barActLevel, LinearMap.coe_mk, AddHom.coe_mk]
      exact GVPiece.ext (barEps_act M a y)
    | succ m =>
      dsimp only [barTotalEpsLevel, barActLevel, LinearMap.zero_apply]
      exact GVPiece.ext (mod_act_zero_right M a).symm
  map_d {d} x := by
    let F_lhs : (barTotalB_GV M).V d →ₗ[k] GVPiece M.toGradedVect (d + 1) :=
      (DFinsupp.lsum k (barTotalEpsLevel M (d + 1))).comp (DFinsupp.lsum k (barDLevel M d))
    let dM : GVPiece M.toGradedVect d →ₗ[k] GVPiece M.toGradedVect (d + 1) :=
      { toFun := fun m => ⟨M.d m.val⟩
        map_add' := fun m₁ m₂ => GVPiece.ext (M.d_add m₁.val m₂.val)
        map_smul' := fun c m => GVPiece.ext (M.d_smul c m.val) }
    let F_rhs : (barTotalB_GV M).V d →ₗ[k] GVPiece M.toGradedVect (d + 1) :=
      dM.comp (DFinsupp.lsum k (barTotalEpsLevel M d))
    refine congrArg GVPiece.val (barTotalB_ext_linear M (GVPiece M.toGradedVect (d + 1))
      F_lhs F_rhs (fun n y => ?_) x)
    dsimp only [F_lhs, F_rhs, dM, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [DFinsupp.lsum_single, DFinsupp.lsum_single]
    cases n with
    | zero =>
      dsimp only [barDLevel, barTotalEpsLevel, LinearMap.coe_mk, AddHom.coe_mk]
      rw [DFinsupp.lsum_single]
      exact GVPiece.ext (barEps_barIntD M y)
    | succ m =>
      dsimp only [barDLevel, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_add, DFinsupp.lsum_single, DFinsupp.lsum_single]
      cases m with
      | zero =>
        dsimp only [barTotalEpsLevel, LinearMap.zero_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [zero_add]
        exact GVPiece.ext (by change barEps M (barDelta M 0 y) = M.d M.zero; rw [barEps_barDelta_zero, mod_d_zero])
      | succ r =>
        dsimp only [barTotalEpsLevel, LinearMap.zero_apply]
        rw [add_zero]
        exact GVPiece.ext (by change M.zero = M.d M.zero; exact (mod_d_zero M).symm)

noncomputable def barTotalSLevel {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) (d : Int)
    (n : Nat) : GVPiece (barB0 M n) d →ₗ[k] (barTotalB_GV M).V (d - 1) where
  toFun x := DFinsupp.single (n + 1) ⟨barS M n x.val⟩
  map_add' x y := by rw [GVPiece.val_add, barS_add, GVPiece.mk_add, DFinsupp.single_add]
  map_smul' c x := by rw [GVPiece.val_smul, barS_smul, GVPiece.mk_smul, DFinsupp.single_smul, RingHom.id_apply]

noncomputable def barTotalS {k : Type} [Field k] {A : DGAlg k} (M : DGMod A)
    {d : Int} (x : (barTotalB_GV M).V d) : (barTotalB_GV M).V (d - 1) :=
  DFinsupp.lsum k (barTotalSLevel M d) x

lemma barTotalS_single {k : Type} [Field k] {A : DGAlg k} (M : DGMod A)
    (n : Nat) {d : Int} (x : (barB0 M n).V d) :
    barTotalS M (DFinsupp.single n ⟨x⟩) = DFinsupp.single (n + 1) ⟨barS M n x⟩ := by
  unfold barTotalS
  rw [DFinsupp.lsum_single]
  rfl

noncomputable def barTotalT {k : Type} [Field k] {A : DGAlg k} (M : DGMod A)
    {p q : Int} (a : A.V p) (v : (barTotalV_GV M).V q) : (barTotalB_GV M).V (p + q) :=
  DFinsupp.lsum k (fun n =>
    { toFun := fun v_n => DFinsupp.single n ⟨tensorT A (barV M n) a v_n.val⟩
      map_add' := fun v₁ v₂ => by rw [GVPiece.val_add, tensorT_add_right, GVPiece.mk_add, DFinsupp.single_add]
      map_smul' := fun c v_n => by rw [GVPiece.val_smul, tensorT_smul_right, GVPiece.mk_smul, DFinsupp.single_smul, RingHom.id_apply] }) v

lemma barTotalT_single {k : Type} [Field k] {A : DGAlg k} (M : DGMod A)
    {p q : Int} (a : A.V p) (n : Nat) (v_n : (barV M n).V q) :
    barTotalT M a (DFinsupp.single n ⟨v_n⟩) = DFinsupp.single n ⟨tensorT A (barV M n) a v_n⟩ := by
  unfold barTotalT
  rw [DFinsupp.lsum_single]
  rfl

noncomputable def barTotalLiftLinear {k : Type} [Field k] {A : DGAlg k} (M : DGMod A)
    (W : GradedVect k)
    (φ : ∀ {p q : Int}, A.V p → (barTotalV_GV M).V q → W.V (p + q))
    (h₁ : ∀ {p q : Int} (a₁ a₂ : A.V p) (v : (barTotalV_GV M).V q),
      φ (A.add a₁ a₂) v = W.add (φ a₁ v) (φ a₂ v))
    (h₂ : ∀ {p q : Int} (a : A.V p) (v₁ v₂ : (barTotalV_GV M).V q),
      φ a ((barTotalV_GV M).add v₁ v₂) = W.add (φ a v₁) (φ a v₂))
    (h₃ : ∀ {p q : Int} (c : k) (a : A.V p) (v : (barTotalV_GV M).V q),
      φ (A.smul c a) v = W.smul c (φ a v))
    (h₄ : ∀ {p q : Int} (c : k) (a : A.V p) (v : (barTotalV_GV M).V q),
      φ a ((barTotalV_GV M).smul c v) = W.smul c (φ a v))
    (d : Int) :
    (barTotalB_GV M).V d →ₗ[k] GVPiece W d :=
  DFinsupp.lsum k fun n =>
    let φn : ∀ {p q : Int}, A.V p → (barV M n).V q → W.V (p + q) :=
      fun a v_n => φ a (DFinsupp.single n ⟨v_n⟩)
    have hn₁ : ∀ {p q : Int} (a₁ a₂ : A.V p) (v_n : (barV M n).V q),
        φn (A.add a₁ a₂) v_n = W.add (φn a₁ v_n) (φn a₂ v_n) := fun a₁ a₂ v_n => h₁ a₁ a₂ _
    have hn₂ : ∀ {p q : Int} (a : A.V p) (v₁ v₂ : (barV M n).V q),
        φn a ((barV M n).add v₁ v₂) = W.add (φn a v₁) (φn a v₂) := fun a v₁ v₂ => by
      dsimp only [φn]; rw [GVPiece.mk_add, DFinsupp.single_add]; exact h₂ a _ _
    have hn₃ : ∀ {p q : Int} (c : k) (a : A.V p) (v_n : (barV M n).V q),
        φn (A.smul c a) v_n = W.smul c (φn a v_n) := fun c a v_n => h₃ c a _
    have hn₄ : ∀ {p q : Int} (c : k) (a : A.V p) (v_n : (barV M n).V q),
        φn a ((barV M n).smul c v_n) = W.smul c (φn a v_n) := fun c a v_n => by
      dsimp only [φn]; rw [GVPiece.mk_smul, DFinsupp.single_smul]; exact h₄ c a _
    { toFun := fun (x_n : GVPiece (barB0 M n) d) =>
        ⟨tensorLift A (barV M n) W φn hn₁ hn₂ hn₃ hn₄ x_n.val⟩
      map_add' := fun x₁ x₂ => GVPiece.ext (tensorLift_add A (barV M n) W φn hn₁ hn₂ hn₃ hn₄ x₁.val x₂.val)
      map_smul' := fun c x_n => GVPiece.ext (tensorLift_smul A (barV M n) W φn hn₁ hn₂ hn₃ hn₄ c x_n.val) }

lemma barTotalLiftLinear_single {k : Type} [Field k] {A : DGAlg k} (M : DGMod A)
    (W : GradedVect k)
    (φ : ∀ {p q : Int}, A.V p → (barTotalV_GV M).V q → W.V (p + q))
    (h₁ : ∀ {p q : Int} (a₁ a₂ : A.V p) (v : (barTotalV_GV M).V q),
      φ (A.add a₁ a₂) v = W.add (φ a₁ v) (φ a₂ v))
    (h₂ : ∀ {p q : Int} (a : A.V p) (v₁ v₂ : (barTotalV_GV M).V q),
      φ a ((barTotalV_GV M).add v₁ v₂) = W.add (φ a v₁) (φ a v₂))
    (h₃ : ∀ {p q : Int} (c : k) (a : A.V p) (v : (barTotalV_GV M).V q),
      φ (A.smul c a) v = W.smul c (φ a v))
    (h₄ : ∀ {p q : Int} (c : k) (a : A.V p) (v : (barTotalV_GV M).V q),
      φ a ((barTotalV_GV M).smul c v) = W.smul c (φ a v))
    (n : Nat) {p q : Int} (a : A.V p) (v_n : (barV M n).V q) :
    barTotalLiftLinear M W φ h₁ h₂ h₃ h₄ (p + q) (DFinsupp.single n ⟨tensorT A (barV M n) a v_n⟩) =
      ⟨φ a (DFinsupp.single n ⟨v_n⟩)⟩ := by
  unfold barTotalLiftLinear
  rw [DFinsupp.lsum_single]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  apply GVPiece.ext
  rw [tensorLift_t]

noncomputable def barTensorFree {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) :
    IsTensorFree A (barTotalB M) where
  V := barTotalV_GV M
  t {p q} a v := barTotalT M a v
  t_add_left {p q} a₁ a₂ v := by
    let F₁ : (barTotalV_GV M).V q →ₗ[k] (barTotalB_GV M).V (p + q) :=
      DFinsupp.lsum k (fun n =>
        { toFun := fun v_n => DFinsupp.single n ⟨tensorT A (barV M n) (A.add a₁ a₂) v_n.val⟩
          map_add' := fun v₁ v₂ => by rw [GVPiece.val_add, tensorT_add_right, GVPiece.mk_add, DFinsupp.single_add]
          map_smul' := fun c v_n => by rw [GVPiece.val_smul, tensorT_smul_right, GVPiece.mk_smul, DFinsupp.single_smul, RingHom.id_apply] })
    let F₂ : (barTotalV_GV M).V q →ₗ[k] (barTotalB_GV M).V (p + q) :=
      DFinsupp.lsum k (fun n =>
        { toFun := fun v_n => DFinsupp.single n ⟨tensorT A (barV M n) a₁ v_n.val⟩
          map_add' := fun v₁ v₂ => by rw [GVPiece.val_add, tensorT_add_right, GVPiece.mk_add, DFinsupp.single_add]
          map_smul' := fun c v_n => by rw [GVPiece.val_smul, tensorT_smul_right, GVPiece.mk_smul, DFinsupp.single_smul, RingHom.id_apply] }) +
      DFinsupp.lsum k (fun n =>
        { toFun := fun v_n => DFinsupp.single n ⟨tensorT A (barV M n) a₂ v_n.val⟩
          map_add' := fun v₁ v₂ => by rw [GVPiece.val_add, tensorT_add_right, GVPiece.mk_add, DFinsupp.single_add]
          map_smul' := fun c v_n => by rw [GVPiece.val_smul, tensorT_smul_right, GVPiece.mk_smul, DFinsupp.single_smul, RingHom.id_apply] })
    have hF : F₁ = F₂ := DFinsupp.lhom_ext' fun n => LinearMap.ext fun v_n => by
      simp only [F₁, F₂, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
        DFinsupp.lsingle_apply, DFinsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk]
      rw [tensorT_add_left, GVPiece.mk_add, DFinsupp.single_add]
    exact LinearMap.congr_fun hF v
  t_add_right {p q} a v₁ v₂ := map_add (DFinsupp.lsum k _) v₁ v₂
  t_smul_left {p q} c a v := by
    let F₁ : (barTotalV_GV M).V q →ₗ[k] (barTotalB_GV M).V (p + q) :=
      DFinsupp.lsum k (fun n =>
        { toFun := fun v_n => DFinsupp.single n ⟨tensorT A (barV M n) (A.smul c a) v_n.val⟩
          map_add' := fun v₁ v₂ => by rw [GVPiece.val_add, tensorT_add_right, GVPiece.mk_add, DFinsupp.single_add]
          map_smul' := fun c' v_n => by rw [GVPiece.val_smul, tensorT_smul_right, GVPiece.mk_smul, DFinsupp.single_smul, RingHom.id_apply] })
    let F₂ : (barTotalV_GV M).V q →ₗ[k] (barTotalB_GV M).V (p + q) :=
      c • DFinsupp.lsum k (fun n =>
        { toFun := fun v_n => DFinsupp.single n ⟨tensorT A (barV M n) a v_n.val⟩
          map_add' := fun v₁ v₂ => by rw [GVPiece.val_add, tensorT_add_right, GVPiece.mk_add, DFinsupp.single_add]
          map_smul' := fun c' v_n => by rw [GVPiece.val_smul, tensorT_smul_right, GVPiece.mk_smul, DFinsupp.single_smul, RingHom.id_apply] })
    have hF : F₁ = F₂ := DFinsupp.lhom_ext' fun n => LinearMap.ext fun v_n => by
      simp only [F₁, F₂, LinearMap.smul_apply, LinearMap.coe_comp, Function.comp_apply,
        DFinsupp.lsingle_apply, DFinsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk]
      rw [tensorT_smul_left, GVPiece.mk_smul, DFinsupp.single_smul]
    exact LinearMap.congr_fun hF v
  t_smul_right {p q} c a v := map_smul (DFinsupp.lsum k _) c v
  t_act {p q r} a b v := by
    let F₁ : (barTotalV_GV M).V r →ₗ[k] (barTotalB_GV M).V (p + (q + r)) :=
      { toFun := fun w => (Int.add_assoc p q r) ▸ barTotalT M (A.mul a b) w
        map_add' := fun w₁ w₂ => by
          have hadd : barTotalT M (A.mul a b) (w₁ + w₂) =
              barTotalT M (A.mul a b) w₁ + barTotalT M (A.mul a b) w₂ :=
            map_add (DFinsupp.lsum k _) w₁ w₂
          rw [hadd, gv_cast_add (barTotalB_GV M)]
        map_smul' := fun c w => by
          have hsmul : barTotalT M (A.mul a b) (c • w) = c • barTotalT M (A.mul a b) w :=
            map_smul (DFinsupp.lsum k _) c w
          rw [hsmul, gv_cast_smul (barTotalB_GV M), RingHom.id_apply] }
    let F₂ : (barTotalV_GV M).V r →ₗ[k] (barTotalB_GV M).V (p + (q + r)) :=
      (DFinsupp.lsum k (fun n => (DFinsupp.lsingle n).comp (barActLevel M a n))).comp
        (DFinsupp.lsum k (fun n =>
          { toFun := fun v_n => DFinsupp.single n ⟨tensorT A (barV M n) b v_n.val⟩
            map_add' := fun v₁ v₂ => by rw [GVPiece.val_add, tensorT_add_right, GVPiece.mk_add, DFinsupp.single_add]
            map_smul' := fun c v_n => by rw [GVPiece.val_smul, tensorT_smul_right, GVPiece.mk_smul, DFinsupp.single_smul, RingHom.id_apply] }))
    have hF : F₁ = F₂ := DFinsupp.lhom_ext' fun n => LinearMap.ext fun v_n => by
      dsimp only [F₁, F₂, LinearMap.coe_comp, Function.comp_apply, DFinsupp.lsingle_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [DFinsupp.lsum_single]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      change (Int.add_assoc p q r) ▸ barTotalT M (A.mul a b) (DFinsupp.single n v_n) =
        barAct M a (DFinsupp.single n ⟨tensorT A (barV M n) b v_n.val⟩)
      have hv_eq : v_n = ⟨v_n.val⟩ := rfl
      rw [hv_eq, barTotalT_single, barAct_single]
      have hcast : ∀ {d₁ d₂ : Int} (e : d₁ = d₂) (z : (barB0 M n).V d₁),
          e ▸ (DFinsupp.single n ⟨z⟩ : (barTotalB_GV M).V d₁) = DFinsupp.single n ⟨e ▸ z⟩ := by
        intro d₁ d₂ e z; cases e; rfl
      rw [hcast, tensorAct_t]
    exact LinearMap.congr_fun hF v
  lift W φ h₁ h₂ h₃ h₄ {d} x :=
    (barTotalLiftLinear M W φ h₁ h₂ h₃ h₄ d x).val
  lift_add W φ h₁ h₂ h₃ h₄ {d} x y :=
    congrArg GVPiece.val ((barTotalLiftLinear M W φ h₁ h₂ h₃ h₄ d).map_add x y)
  lift_smul W φ h₁ h₂ h₃ h₄ {d} c x :=
    congrArg GVPiece.val ((barTotalLiftLinear M W φ h₁ h₂ h₃ h₄ d).map_smul c x)
  lift_t W φ h₁ h₂ h₃ h₄ {p q} a v := by
    let G₁ : (barTotalV_GV M).V q →ₗ[k] GVPiece W (p + q) :=
      (barTotalLiftLinear M W φ h₁ h₂ h₃ h₄ (p + q)).comp
        (DFinsupp.lsum k (fun n =>
          ({ toFun := fun (v_n : GVPiece (barV M n) q) =>
               (DFinsupp.single n ⟨tensorT A (barV M n) a v_n.val⟩ : (barTotalB_GV M).V (p + q))
             map_add' := fun v₁ v₂ => by rw [GVPiece.val_add, tensorT_add_right, GVPiece.mk_add, DFinsupp.single_add]
             map_smul' := fun c v_n => by rw [GVPiece.val_smul, tensorT_smul_right, GVPiece.mk_smul, DFinsupp.single_smul, RingHom.id_apply] } :
            GVPiece (barV M n) q →ₗ[k] (barTotalB_GV M).V (p + q))))
    let G₂ : (barTotalV_GV M).V q →ₗ[k] GVPiece W (p + q) :=
      { toFun := fun w => ⟨φ a w⟩
        map_add' := fun w₁ w₂ => GVPiece.ext (h₂ a w₁ w₂)
        map_smul' := fun c w => GVPiece.ext (h₄ c a w) }
    have hG : G₁ = G₂ := DFinsupp.lhom_ext' fun n => LinearMap.ext fun v_n => by
      dsimp only [G₁, G₂, LinearMap.coe_comp, Function.comp_apply, DFinsupp.lsingle_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [DFinsupp.lsum_single]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      exact barTotalLiftLinear_single M W φ h₁ h₂ h₃ h₄ n a v_n.val
    exact congrArg GVPiece.val (LinearMap.congr_fun hG v)
  lift_uniq W g₁ g₂ hg₁_add hg₁_smul hg₂_add hg₂_smul ht {d} x := by
    let L₁ : (barTotalB_GV M).V d →ₗ[k] GVPiece W d :=
      { toFun := fun y => ⟨g₁ y⟩
        map_add' := fun y₁ y₂ => GVPiece.ext (hg₁_add y₁ y₂)
        map_smul' := fun c y => GVPiece.ext (hg₁_smul c y) }
    let L₂ : (barTotalB_GV M).V d →ₗ[k] GVPiece W d :=
      { toFun := fun y => ⟨g₂ y⟩
        map_add' := fun y₁ y₂ => GVPiece.ext (hg₂_add y₁ y₂)
        map_smul' := fun c y => GVPiece.ext (hg₂_smul c y) }
    refine congrArg GVPiece.val (barTotalB_ext_linear M (GVPiece W d) L₁ L₂ (fun n y => ?_) x)
    apply GVPiece.ext
    refine tensorLift_uniq A (barV M n) W
      (fun {d'} z => g₁ (DFinsupp.single n ⟨z⟩))
      (fun {d'} z => g₂ (DFinsupp.single n ⟨z⟩))
      (fun z₁ z₂ => by rw [GVPiece.mk_add, DFinsupp.single_add]; exact hg₁_add _ _)
      (fun c z => by rw [GVPiece.mk_smul, DFinsupp.single_smul]; exact hg₁_smul c _)
      (fun z₁ z₂ => by rw [GVPiece.mk_add, DFinsupp.single_add]; exact hg₂_add _ _)
      (fun c z => by rw [GVPiece.mk_smul, DFinsupp.single_smul]; exact hg₂_smul c _)
      (fun {r s} a v_n => by
        rw [← barTotalT_single M a n v_n]
        exact ht a (DFinsupp.single n ⟨v_n⟩))
      y

lemma barTotalB_lsum_tail_zero {k : Type} [Field k] {A : DGAlg k} (M : DGMod A)
    {d d' : Int} (n m : Nat)
    (F : ∀ s : Nat, GVPiece (barB0 M s) d →ₗ[k] (barTotalB_GV M).V d')
    (hF : ∀ (s : Nat) (b : GVPiece (barB0 M s) d) (r : Nat),
      (n < s → b = 0) → m < r → (F s b) r = 0)
    (y : (barTotalB_GV M).V d) (hy : ∀ r : Nat, n < r → y r = 0) :
    ∀ r : Nat, m < r → (DFinsupp.lsum k F y) r = 0 := by
  let P : (barTotalB_GV M).V d → Prop := fun z =>
    (∀ r : Nat, n < r → z r = 0) → ∀ r : Nat, m < r → (DFinsupp.lsum k F z) r = 0
  have h0 : P 0 := fun _ r _ => by rw [map_zero]; rfl
  have hstep : P y := DFinsupp.induction y h0 (fun s b g hs hb ih hz r hr => by
    have hbs : b = (DFinsupp.single s b + g : (barTotalB_GV M).V d) s := by
      rw [DFinsupp.add_apply, DFinsupp.single_eq_same, hs, add_zero]
    have hb_zero : n < s → b = 0 := fun hs_lt => hbs.trans (hz s hs_lt)
    have hg_zero : ∀ u, n < u → g u = 0 := fun u hu => by
      by_cases hus : u = s
      · subst hus; exact hs
      · have := hz u hu
        rwa [DFinsupp.add_apply, DFinsupp.single_apply, dif_neg (Ne.symm hus), zero_add] at this
    rw [map_add, DFinsupp.add_apply, DFinsupp.lsum_single, hF s b r hb_zero hr, ih hg_zero r hr,
      add_zero])
  exact hstep hy

noncomputable def buildBarResolution {k : Type} [Field k] (A : DGAlg k) (M : DGMod A) :
    BarResolution A M where
  B := barTotalB M
  eps := barTotalEps M
  iota {d} m := DFinsupp.single 0 ⟨barIota M m⟩
  iota_add {d} x y := by rw [barIota_add, GVPiece.mk_add, DFinsupp.single_add]
  iota_smul {d} c x := by rw [barIota_smul, GVPiece.mk_smul, DFinsupp.single_smul]
  eps_iota {d} x := by
    change (DFinsupp.lsum k (barTotalEpsLevel M d) (DFinsupp.single 0 ⟨barIota M x⟩)).val = x
    rw [DFinsupp.lsum_single]
    exact barEps_barIota M x
  s {d} x := barTotalS M x
  s_add {d} x y := map_add (DFinsupp.lsum k (barTotalSLevel M d)) x y
  s_smul {d} c x := map_smul (DFinsupp.lsum k (barTotalSLevel M d)) c x
  eps_s {d} x := by
    let F : (barTotalB_GV M).V d →ₗ[k] GVPiece M.toGradedVect (d - 1) :=
      (DFinsupp.lsum k (barTotalEpsLevel M (d - 1))).comp (DFinsupp.lsum k (barTotalSLevel M d))
    refine congrArg GVPiece.val (barTotalB_ext_linear M (GVPiece M.toGradedVect (d - 1)) F 0
      (fun n y => ?_) x)
    dsimp only [F, LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply]
    rw [DFinsupp.lsum_single]
    dsimp only [barTotalSLevel, LinearMap.coe_mk, AddHom.coe_mk]
    rw [DFinsupp.lsum_single]
    rfl
  contracting {d} x := by
    let S_d : (barTotalB_GV M).V d →ₗ[k] (barTotalB_GV M).V (d - 1) :=
      DFinsupp.lsum k (barTotalSLevel M d)
    let D_s : (barTotalB_GV M).V (d - 1) →ₗ[k] (barTotalB_GV M).V ((d - 1) + 1) :=
      DFinsupp.lsum k (barDLevel M (d - 1))
    let D_d : (barTotalB_GV M).V d →ₗ[k] (barTotalB_GV M).V (d + 1) :=
      DFinsupp.lsum k (barDLevel M d)
    let S_d1 : (barTotalB_GV M).V (d + 1) →ₗ[k] (barTotalB_GV M).V ((d + 1) - 1) :=
      DFinsupp.lsum k (barTotalSLevel M (d + 1))
    let c1 : (barTotalB_GV M).V ((d - 1) + 1) →ₗ[k] (barTotalB_GV M).V d :=
      { toFun := fun z => (by omega : (d - 1) + 1 = d) ▸ z
        map_add' := fun z₁ z₂ => gv_cast_add (barTotalB_GV M) _ z₁ z₂
        map_smul' := fun c z => gv_cast_smul (barTotalB_GV M) _ c z }
    let c2 : (barTotalB_GV M).V ((d + 1) - 1) →ₗ[k] (barTotalB_GV M).V d :=
      { toFun := fun z => (by omega : (d + 1) - 1 = d) ▸ z
        map_add' := fun z₁ z₂ => gv_cast_add (barTotalB_GV M) _ z₁ z₂
        map_smul' := fun c z => gv_cast_smul (barTotalB_GV M) _ c z }
    let IotaEps : (barTotalB_GV M).V d →ₗ[k] (barTotalB_GV M).V d :=
      { toFun := fun z => DFinsupp.single 0 ⟨barIota M ((barTotalEps M).f z)⟩
        map_add' := fun z₁ z₂ => by
          rw [(barTotalEps M).map_add, barIota_add, GVPiece.mk_add, DFinsupp.single_add]
        map_smul' := fun c z => by
          rw [(barTotalEps M).map_smul, barIota_smul, GVPiece.mk_smul, DFinsupp.single_smul,
            RingHom.id_apply] }
    refine barTotalB_ext_linear M ((barTotalB_GV M).V d)
      ((c1.comp (D_s.comp S_d)) + (c2.comp (S_d1.comp D_d)))
      (LinearMap.id - IotaEps)
      (fun n y => ?_) x
    dsimp only [c1, c2, D_s, S_d, S_d1, D_d, IotaEps, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk]
    change ((by omega : (d - 1) + 1 = d) ▸ barD M (barTotalS M (DFinsupp.single n ⟨y⟩))) +
        ((by omega : (d + 1) - 1 = d) ▸ barTotalS M (barD M (DFinsupp.single n ⟨y⟩))) =
      DFinsupp.single n ⟨y⟩ - DFinsupp.single 0 ⟨barIota M ((barTotalEps M).f (DFinsupp.single n ⟨y⟩))⟩
    have hcast : ∀ {d₁ d₂ : Int} (e : d₁ = d₂) (m : Nat) (z : (barB0 M m).V d₁),
        e ▸ (DFinsupp.single m ⟨z⟩ : (barTotalB_GV M).V d₁) = DFinsupp.single m ⟨e ▸ z⟩ := by
      intro d₁ d₂ e m z; cases e; rfl
    have heps_n : ∀ (m : Nat) (z : (barB0 M (m + 1)).V d),
        (barTotalEps M).f (DFinsupp.single (m + 1) ⟨z⟩) = M.zero := fun m z => by
      change (DFinsupp.lsum k (barTotalEpsLevel M d) (DFinsupp.single (m + 1) ⟨z⟩)).val = M.zero
      rw [DFinsupp.lsum_single]
      rfl
    cases n with
    | zero =>
      rw [barTotalS_single, barD_single_succ, gv_cast_add (barTotalB_GV M), hcast, hcast,
        barD_single_zero, barTotalS_single, hcast]
      have h1 : (by omega : (d - 1) + 1 = d) ▸ barDelta M 0 (barS M 0 y) =
          (barB0 M 0).add y ((barB0 M 0).neg (barIota M (barEps M y))) :=
        barDelta_barS M 0 y
      have h2 : (by omega : (d - 1) + 1 = d) ▸ barIntD M 1 (barS M 0 y) =
          (barB0 M 1).neg ((by omega : (d + 1) - 1 = d) ▸ barS M 0 (barIntD M 0 y)) := by
        have hb := barIntD_barS M 0 y
        have h3 : (by omega : (d - 1) + 1 = d) ▸ barIntD M 1 (barS M 0 y) =
            (by omega : (d + 1) - 1 = d) ▸ ((by omega : (d - 1) + 1 = (d + 1) - 1) ▸
              barIntD M 1 (barS M 0 y)) := by
          rw [gv_cast_trans]
        rw [h3, hb, gv_cast_neg]
      rw [h1, h2]
      have heps0 : (barTotalEps M).f (DFinsupp.single 0 ⟨y⟩) = barEps M y := by
        change (DFinsupp.lsum k (barTotalEpsLevel M d) (DFinsupp.single 0 ⟨y⟩)).val = _
        rw [DFinsupp.lsum_single]
        rfl
      have hgv_add : ∀ {d'} (u v : (barTotalB_GV M).V d'), (barTotalB_GV M).add u v = u + v :=
        fun _ _ => rfl
      rw [heps0, hgv_add, GVPiece.mk_neg, GVPiece.mk_sub, DFinsupp.single_neg, DFinsupp.single_sub]
      abel
    | succ m =>
      have hs_add : ∀ {d'} (u v : (barTotalB_GV M).V d'),
          barTotalS M (u + v) = barTotalS M u + barTotalS M v :=
        fun u v => map_add (DFinsupp.lsum k (barTotalSLevel M _)) u v
      have hgv_add : ∀ {d'} (u v : (barTotalB_GV M).V d'), (barTotalB_GV M).add u v = u + v :=
        fun _ _ => rfl
      rw [barTotalS_single, barD_single_succ, gv_cast_add (barTotalB_GV M), hgv_add, hcast, hcast,
        barD_single_succ, hs_add,
        barTotalS_single, barTotalS_single, gv_cast_add (barTotalB_GV M), hgv_add, hcast, hcast,
        heps_n m y, barIota_zero, GVPiece.mk_zero, DFinsupp.single_zero, sub_zero]
      have h1 : (by omega : (d - 1) + 1 = d) ▸ barDelta M (m + 1) (barS M (m + 1) y) =
          (barB0 M (m + 1)).add y
            ((barB0 M (m + 1)).neg ((by omega : (d + 1) - 1 = d) ▸ barS M m (barDelta M m y))) :=
        barDelta_barS M (m + 1) y
      have h2 : (by omega : (d - 1) + 1 = d) ▸ barIntD M (m + 2) (barS M (m + 1) y) =
          (barB0 M (m + 2)).neg
            ((by omega : (d + 1) - 1 = d) ▸ barS M (m + 1) (barIntD M (m + 1) y)) := by
        have hb := barIntD_barS M (m + 1) y
        have h3 : (by omega : (d - 1) + 1 = d) ▸ barIntD M (m + 2) (barS M (m + 1) y) =
            (by omega : (d + 1) - 1 = d) ▸ ((by omega : (d - 1) + 1 = (d + 1) - 1) ▸
              barIntD M (m + 2) (barS M (m + 1) y)) := by
          rw [gv_cast_trans]
        rw [h3, hb, gv_cast_neg]
      rw [h1, h2]
      rw [GVPiece.mk_neg, GVPiece.mk_sub, DFinsupp.single_neg, DFinsupp.single_sub]
      abel
  barStage n d x := ∀ m : Nat, n < m → x m = 0
  barStage_zero_mem n d m _ := rfl
  barStage_add n d x y hx hy m hm := by
    change x m + y m = 0
    rw [hx m hm, hy m hm, add_zero]
  barStage_neg n d x hx m hm := by
    change -(x m) = 0
    rw [hx m hm, neg_zero]
  barStage_smul n d c x hx m hm := by
    change c • x m = 0
    rw [hx m hm, smul_zero]
  barStage_act n {q d} a x hx m hm :=
    barTotalB_lsum_tail_zero M n n
      (fun s => (DFinsupp.lsingle s).comp (barActLevel M a s))
      (fun s b r hbs hr => by
        dsimp only [LinearMap.coe_comp, Function.comp_apply, DFinsupp.lsingle_apply, barActLevel,
          LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hsr : s = r
        · subst hsr
          have hb0 : b.val = (barB0 M s).zero := congrArg GVPiece.val (hbs hr)
          rw [hb0, tensorAct_zero_right, GVPiece.mk_zero, DFinsupp.single_zero]
          rfl
        · rw [DFinsupp.single_apply, dif_neg hsr])
      x hx m hm
  barStage_d n {d} x hx m hm :=
    barTotalB_lsum_tail_zero M n n (barDLevel M d)
      (fun s b r hbs hr => by
        cases s with
        | zero =>
          dsimp only [barDLevel, LinearMap.coe_mk, AddHom.coe_mk]
          rw [DFinsupp.single_apply, dif_neg (by omega : 0 ≠ r)]
        | succ s' =>
          dsimp only [barDLevel, LinearMap.coe_mk, AddHom.coe_mk]
          rw [DFinsupp.add_apply, DFinsupp.single_apply, DFinsupp.single_apply]
          by_cases hns : n < s' + 1
          · have hb0 : b.val = (barB0 M (s' + 1)).zero := congrArg GVPiece.val (hbs hns)
            rw [hb0, barIntD_zero, barDelta_zero, GVPiece.mk_zero, GVPiece.mk_zero]
            by_cases h1 : s' + 1 = r
            · subst h1; rw [dif_pos rfl, dif_neg (by omega : s' ≠ s' + 1), add_zero]
            · rw [dif_neg h1, zero_add]
              by_cases h2 : s' = r
              · subst h2; rw [dif_pos rfl]
              · rw [dif_neg h2]
          · rw [dif_neg (by omega : s' + 1 ≠ r), dif_neg (by omega : s' ≠ r), add_zero])
      x hx m hm
  barStage_mono n d x hx m hm := hx m (Nat.lt_trans (Nat.lt_succ_self n) hm)
  iota_mem_zero {d} x m hm := by
    rw [DFinsupp.single_apply, dif_neg (by omega : 0 ≠ m)]
  s_mem_succ n {d} x hx m hm :=
    barTotalB_lsum_tail_zero M n (n + 1) (barTotalSLevel M d)
      (fun s b r hbs hr => by
        dsimp only [barTotalSLevel, LinearMap.coe_mk, AddHom.coe_mk]
        rw [DFinsupp.single_apply]
        by_cases hsr : s + 1 = r
        · subst hsr
          have hb0 : b.val = (barB0 M s).zero := congrArg GVPiece.val (hbs (by omega))
          rw [dif_pos rfl, hb0, barS_zero, GVPiece.mk_zero]
        · rw [dif_neg hsr])
      x hx m hm
  tensorFree := barTensorFree M

lemma exists_barResolution {k : Type} [Field k] (A : DGAlg k) (M : DGMod A) :
    Nonempty (BarResolution A M) :=
  ⟨buildBarResolution A M⟩

end FullBarResolution

/-! ## Section 5: Semi-free filtration implies bar-stage section (Conjunct 2) -/

section SemiFreeSection

lemma bar_s_zero {k : Type} [Field k] {A : DGAlg k} {M : DGMod A} (BR : BarResolution A M)
    {d : Int} : BR.s (BR.B.zero (p := d)) = BR.B.zero := by
  rw [← gv_zero_smul BR.B.toGradedVect BR.B.zero, BR.s_smul, gv_zero_smul]

lemma bar_iota_zero {k : Type} [Field k] {A : DGAlg k} {M : DGMod A} (BR : BarResolution A M)
    {d : Int} : BR.iota (M.zero (p := d)) = BR.B.zero := by
  rw [← gv_zero_smul M.toGradedVect M.zero, BR.iota_smul, gv_zero_smul]

lemma bar_d_iota {k : Type} [Field k] {A : DGAlg k} {M : DGMod A} (BR : BarResolution A M)
    {d : Int} (m : M.V d) :
    BR.B.d (BR.iota m) = BR.iota (M.d m) := by
  have hc1 := BR.contracting (BR.iota m)
  rw [BR.eps_iota, BR.B.add_neg_cancel] at hc1
  have hd := congrArg BR.B.d hc1
  rw [BR.B.d_add, mod_cast_d BR.B _ (BR.B.d (BR.s (BR.iota m))), BR.B.d_sq,
    gv_cast_zero BR.B.toGradedVect, BR.B.zero_add, mod_d_zero,
    mod_cast_d BR.B _ (BR.s (BR.B.d (BR.iota m)))] at hd
  have hds : BR.B.d (BR.s (BR.B.d (BR.iota m))) = BR.B.zero := by
    have hc := congrArg (fun z => (by omega : ((d + 1) - 1) + 1 = d + 1) ▸ z) hd
    rw [gv_cast_trans, gv_cast_zero] at hc
    exact hc
  have hc2 := BR.contracting (BR.B.d (BR.iota m))
  rw [BR.B.d_sq, bar_s_zero, gv_cast_zero BR.B.toGradedVect, gv_add_zero,
    hds, gv_cast_zero BR.B.toGradedVect, BR.eps.map_d, BR.eps_iota] at hc2
  have hc3 := congrArg (fun z => BR.B.add z (BR.iota (M.d m))) hc2.symm
  rw [BR.B.add_assoc, gv_neg_add_cancel, gv_add_zero, BR.B.zero_add] at hc3
  exact hc3

lemma barStage_mono_le {k : Type} [Field k] {A : DGAlg k} {M : DGMod A}
    (BR : BarResolution A M) {m n : Nat} (hmn : m ≤ n) {d : Int} {x : BR.B.V d}
    (hx : BR.barStage m d x) : BR.barStage n d x := by
  induction hmn with
  | refl => exact hx
  | step _ ih => exact BR.barStage_mono _ d x ih

lemma finSum_add {k : Type} [Field k] (W : GradedVect k) {d : Int} {r : Nat}
    (f g : Fin r → W.V d) :
    W.add (finSum W f) (finSum W g) = finSum W (fun j => W.add (f j) (g j)) := by
  have h : (⟨W.add (finSum W f) (finSum W g)⟩ : GVPiece W d) =
      ⟨finSum W (fun j => W.add (f j) (g j))⟩ := by
    rw [GVPiece.mk_add, finSum_eq_sum, finSum_eq_sum, finSum_eq_sum, ← Finset.sum_add_distrib]
    rfl
  exact congrArg GVPiece.val h

lemma finSum_smul {k : Type} [Field k] (W : GradedVect k) {d : Int} {r : Nat}
    (c : k) (f : Fin r → W.V d) :
    W.smul c (finSum W f) = finSum W (fun j => W.smul c (f j)) := by
  have h : (⟨W.smul c (finSum W f)⟩ : GVPiece W d) =
      ⟨finSum W (fun j => W.smul c (f j))⟩ := by
    rw [GVPiece.mk_smul, finSum_eq_sum, finSum_eq_sum, Finset.smul_sum]
    rfl
  exact congrArg GVPiece.val h

lemma finSum_act {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) {p q : Int} (a : A.V p) :
    ∀ {r : Nat} (f : Fin r → M.V q),
      M.act a (finSum M.toGradedVect f) = finSum M.toGradedVect (fun j => M.act a (f j))
  | 0, _ => mod_act_zero_right M a
  | r + 1, f => by
    dsimp only [finSum]
    rw [M.act_add_right, finSum_act M a (fun j => f j.succ)]

lemma finSum_d {k : Type} [Field k] {A : DGAlg k} (M : DGMod A) {d : Int} :
    ∀ {r : Nat} (f : Fin r → M.V d),
      M.d (finSum M.toGradedVect f) = finSum M.toGradedVect (fun j => M.d (f j))
  | 0, _ => mod_d_zero M
  | r + 1, f => by
    dsimp only [finSum]
    rw [M.d_add, finSum_d M (fun j => f j.succ)]

lemma hom_map_finSum {k : Type} [Field k] {A : DGAlg k} {M N : DGMod A} (h : DGModHom M N)
    {d : Int} :
    ∀ {r : Nat} (f : Fin r → M.V d),
      h.f (finSum M.toGradedVect f) = finSum N.toGradedVect (fun j => h.f (f j))
  | 0, _ => hom_map_zero h
  | r + 1, f => by
    dsimp only [finSum]
    rw [h.map_add, hom_map_finSum h (fun j => f j.succ)]

lemma finSum_stage {k : Type} [Field k] {A : DGAlg k} {M : DGMod A} {p : Nat}
    (F : SemiFreeFiltration M p) (i : Fin (p + 1)) {d : Int} :
    ∀ {r : Nat} (f : Fin r → M.V d),
      (∀ j, F.stage i d (f j)) → F.stage i d (finSum M.toGradedVect f)
  | 0, _, _ => F.stage_zero_mem i d
  | r + 1, f, hf => by
    dsimp only [finSum]
    exact F.stage_add i d _ _ (hf ⟨0, Nat.zero_lt_succ r⟩)
      (finSum_stage F i (fun j => f j.succ) (fun j => hf j.succ))

lemma finSum_barStage {k : Type} [Field k] {A : DGAlg k} {M : DGMod A}
    (BR : BarResolution A M) (n : Nat) {d : Int} :
    ∀ {r : Nat} (f : Fin r → BR.B.V d),
      (∀ j, BR.barStage n d (f j)) → BR.barStage n d (finSum BR.B.toGradedVect f)
  | 0, _, _ => BR.barStage_zero_mem n d
  | r + 1, f, hf => by
    dsimp only [finSum]
    exact BR.barStage_add n d _ _ (hf ⟨0, Nat.zero_lt_succ r⟩)
      (finSum_barStage BR n (fun j => f j.succ) (fun j => hf j.succ))

structure PartialSection {k : Type} [Field k] {A : DGAlg k} {M : DGMod A}
    (BR : BarResolution A M) {p : Nat} (F : SemiFreeFiltration M p) (i : Fin (p + 1)) where
  f : ∀ {d : Int} (x : M.V d), F.stage i d x → BR.B.V d
  map_add : ∀ {d : Int} (x y : M.V d) (hx : F.stage i d x) (hy : F.stage i d y)
    (hxy : F.stage i d (M.add x y)),
    f (M.add x y) hxy = BR.B.add (f x hx) (f y hy)
  map_smul : ∀ {d : Int} (c : k) (x : M.V d) (hx : F.stage i d x)
    (hcx : F.stage i d (M.smul c x)),
    f (M.smul c x) hcx = BR.B.smul c (f x hx)
  map_act : ∀ {q d : Int} (a : A.V q) (x : M.V d) (hx : F.stage i d x)
    (hax : F.stage i (q + d) (M.act a x)),
    f (M.act a x) hax = BR.B.act a (f x hx)
  map_d : ∀ {d : Int} (x : M.V d) (hx : F.stage i d x)
    (hdx : F.stage i (d + 1) (M.d x)),
    f (M.d x) hdx = BR.B.d (f x hx)
  eps_f : ∀ {d : Int} (x : M.V d) (hx : F.stage i d x),
    BR.eps.f (f x hx) = x
  mem_barStage : ∀ {d : Int} (x : M.V d) (hx : F.stage i d x),
    BR.barStage i.1 d (f x hx)

def partialSectionZero {k : Type} [Field k] {A : DGAlg k} {M : DGMod A}
    (BR : BarResolution A M) {p : Nat} (F : SemiFreeFiltration M p) :
    PartialSection BR F ⟨0, Nat.zero_lt_succ p⟩ where
  f _ _ := BR.B.zero
  map_add _ _ _ _ _ := (BR.B.zero_add BR.B.zero).symm
  map_smul c _ _ _ := (gv_smul_zero BR.B.toGradedVect c).symm
  map_act a _ _ _ := (mod_act_zero_right BR.B a).symm
  map_d _ _ _ := (mod_d_zero BR.B).symm
  eps_f {d} x hx := by
    have hx0 : x = M.zero := (F.stage_bot d x).mp hx
    rw [hom_map_zero BR.eps, hx0]
  mem_barStage {d} _ _ := BR.barStage_zero_mem 0 d

lemma partialSection_map_zero {k : Type} [Field k] {A : DGAlg k} {M : DGMod A}
    (BR : BarResolution A M) {p : Nat} (F : SemiFreeFiltration M p)
    (i : Fin (p + 1)) (ps : PartialSection BR F i) {d : Int}
    (h0 : F.stage i d M.zero) :
    ps.f M.zero h0 = BR.B.zero := by
  have hsm := ps.map_smul 0 M.zero (F.stage_zero_mem i d)
    (by rw [gv_zero_smul]; exact F.stage_zero_mem i d)
  have hirrel : ∀ {x y : M.V d} (e : x = y) (hx : F.stage i d x) (hy : F.stage i d y),
      ps.f x hx = ps.f y hy := fun e hx hy => by cases e; rfl
  have h1 := hirrel (gv_zero_smul M.toGradedVect M.zero)
    (by rw [gv_zero_smul]; exact F.stage_zero_mem i d) h0
  rw [← h1, hsm, gv_zero_smul]

lemma partialSection_map_cast {k : Type} [Field k] {A : DGAlg k} {M : DGMod A}
    (BR : BarResolution A M) {p : Nat} (F : SemiFreeFiltration M p)
    (i : Fin (p + 1)) (ps : PartialSection BR F i) {d₁ d₂ : Int} (e : d₁ = d₂)
    (x : M.V d₁) (hx₁ : F.stage i d₁ x) (hx₂ : F.stage i d₂ (e ▸ x)) :
    ps.f (e ▸ x) hx₂ = e ▸ ps.f x hx₁ := by
  cases e; rfl

lemma partialSection_map_finSum {k : Type} [Field k] {A : DGAlg k} {M : DGMod A}
    (BR : BarResolution A M) {p : Nat} (F : SemiFreeFiltration M p)
    (i : Fin (p + 1)) (ps : PartialSection BR F i) {d : Int} :
    ∀ {r : Nat} (f : Fin r → M.V d) (hf : ∀ j, F.stage i d (f j))
      (hsum : F.stage i d (finSum M.toGradedVect f)),
      ps.f (finSum M.toGradedVect f) hsum =
        finSum BR.B.toGradedVect (fun j => ps.f (f j) (hf j))
  | 0, _, _, hsum => partialSection_map_zero BR F i ps hsum
  | r + 1, f, hf, hsum => by
    dsimp only [finSum]
    have hrest : F.stage i d (finSum M.toGradedVect (fun j => f j.succ)) :=
      finSum_stage F i (fun j => f j.succ) (fun j => hf j.succ)
    rw [ps.map_add _ _ (hf ⟨0, Nat.zero_lt_succ r⟩) hrest hsum,
      partialSection_map_finSum BR F i ps (fun j => f j.succ) (fun j => hf j.succ) hrest]

def partialSectionStep {k : Type} [Field k] {A : DGAlg k} {M : DGMod A}
    (BR : BarResolution A M) {p : Nat} (F : SemiFreeFiltration M p) (i : Fin p)
    (prev : PartialSection BR F ⟨i.1, Nat.lt_succ_of_lt i.2⟩) :
    PartialSection BR F ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ :=
  let i0 : Fin (p + 1) := ⟨i.1, Nat.lt_succ_of_lt i.2⟩
  let i1 : Fin (p + 1) := ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
  let b : ∀ j : Fin (F.rank i), BR.B.V (F.genDeg i j) := fun j =>
    let g := F.gen i j
    let y0 := prev.f (M.d g) (F.gen_d_mem i j)
    let u := BR.iota g
    let z := BR.B.add (BR.B.d u) (BR.B.neg y0)
    let sz := (by omega : (F.genDeg i j + 1) - 1 = F.genDeg i j) ▸ BR.s z
    BR.B.add u (BR.B.neg sz)
  have hb_d : ∀ j : Fin (F.rank i), BR.B.d (b j) = prev.f (M.d (F.gen i j)) (F.gen_d_mem i j) := by
    intro j
    dsimp only [b]
    set g := F.gen i j
    set y0 := prev.f (M.d g) (F.gen_d_mem i j)
    set u := BR.iota g
    set z := BR.B.add (BR.B.d u) (BR.B.neg y0)
    have hz_d : BR.B.d z = BR.B.zero := by
      dsimp only [z]
      rw [BR.B.d_add, mod_d_neg, BR.B.d_sq, BR.B.zero_add]
      have hy0_d : BR.B.d y0 = prev.f (M.d (M.d g)) (F.stage_d i0 _ (F.gen_d_mem i j)) :=
        (prev.map_d (M.d g) (F.gen_d_mem i j) _).symm
      have hps_eq : ∀ {d' : Int} {x₁ x₂ : M.V d'} (e : x₁ = x₂)
          (hx₁ : F.stage i0 d' x₁) (hx₂ : F.stage i0 d' x₂),
          prev.f x₁ hx₁ = prev.f x₂ hx₂ := fun e hx₁ hx₂ => by cases e; rfl
      have hzero : prev.f M.zero (F.stage_zero_mem i0 (F.genDeg i j + 1 + 1)) = BR.B.zero := by
        have hsm := prev.map_smul 0 (M.zero (p := F.genDeg i j + 1 + 1))
          (F.stage_zero_mem i0 (F.genDeg i j + 1 + 1))
          (F.stage_smul i0 (F.genDeg i j + 1 + 1) 0 _ (F.stage_zero_mem i0 (F.genDeg i j + 1 + 1)))
        rw [hps_eq (gv_zero_smul M.toGradedVect (M.zero (p := F.genDeg i j + 1 + 1))) _
          (F.stage_zero_mem i0 (F.genDeg i j + 1 + 1)), gv_zero_smul] at hsm
        exact hsm
      rw [hy0_d, hps_eq (M.d_sq g) _ (F.stage_zero_mem i0 _), hzero, gv_neg_zero]
    have hz_eps : BR.eps.f z = M.zero := by
      dsimp only [z]
      rw [BR.eps.map_add, hom_map_neg, BR.eps.map_d, BR.eps_iota, prev.eps_f, M.add_neg_cancel]
    have hdsz : BR.B.d ((by omega : (F.genDeg i j + 1) - 1 = F.genDeg i j) ▸ BR.s z) = z := by
      have hc := BR.contracting z
      rw [hz_d, bar_s_zero, gv_cast_zero BR.B.toGradedVect, gv_add_zero, hz_eps, bar_iota_zero,
        gv_neg_zero, gv_add_zero] at hc
      rw [mod_cast_d BR.B _ (BR.s z)]
      exact hc
    rw [BR.B.d_add, mod_d_neg, hdsz]
    dsimp only [z]
    exact gv_sub_self_cancel BR.B.toGradedVect (BR.B.d u) y0
  have hb_eps : ∀ j : Fin (F.rank i), BR.eps.f (b j) = F.gen i j := by
    intro j
    dsimp only [b]
    rw [BR.eps.map_add, hom_map_neg, BR.eps_iota, hom_map_cast, BR.eps_s, gv_cast_zero,
      gv_neg_zero, gv_add_zero]
  have hb_stage : ∀ j : Fin (F.rank i), BR.barStage (i.1 + 1) (F.genDeg i j) (b j) := by
    intro j
    dsimp only [b]
    have hu : BR.barStage (i.1 + 1) (F.genDeg i j) (BR.iota (F.gen i j)) :=
      barStage_mono_le BR (Nat.zero_le _) (BR.iota_mem_zero _)
    have hdu : BR.barStage i.1 (F.genDeg i j + 1) (BR.B.d (BR.iota (F.gen i j))) :=
      BR.barStage_d i.1 _ (barStage_mono_le BR (Nat.zero_le _) (BR.iota_mem_zero _))
    have hy0 : BR.barStage i.1 (F.genDeg i j + 1)
        (prev.f (M.d (F.gen i j)) (F.gen_d_mem i j)) :=
      prev.mem_barStage _ _
    have hz : BR.barStage i.1 (F.genDeg i j + 1) _ :=
      BR.barStage_add i.1 _ _ _ hdu (BR.barStage_neg i.1 _ _ hy0)
    have hsz : BR.barStage (i.1 + 1) (F.genDeg i j)
        ((by omega : (F.genDeg i j + 1) - 1 = F.genDeg i j) ▸
          BR.s (BR.B.add (BR.B.d (BR.iota (F.gen i j)))
            (BR.B.neg (prev.f (M.d (F.gen i j)) (F.gen_d_mem i j))))) := by
      have hs := BR.s_mem_succ i.1 _ hz
      have hc : ∀ {d₁ d₂ : Int} (e : d₁ = d₂) (w : BR.B.V d₁),
          BR.barStage (i.1 + 1) d₁ w → BR.barStage (i.1 + 1) d₂ (e ▸ w) := by
        intro d₁ d₂ e w hw; cases e; exact hw
      exact hc _ _ hs
    exact BR.barStage_add (i.1 + 1) _ _ _ hu (BR.barStage_neg (i.1 + 1) _ _ hsz)
  let fn : ∀ {d : Int} (x : M.V d), F.stage i1 d x → BR.B.V d := fun {d} x hx =>
    BR.B.add (prev.f (F.decompY i d x hx) (F.decompY_mem i d x hx))
      (finSum BR.B.toGradedVect (fun j =>
        (Int.sub_add_cancel d (F.genDeg i j)) ▸ BR.B.act (F.decompC i d x hx j) (b j)))
  have fn_eq : ∀ {d : Int} (x : M.V d) (hx : F.stage i1 d x)
      (y : M.V d) (hy : F.stage i0 d y)
      (c : ∀ j : Fin (F.rank i), A.V (d - F.genDeg i j))
      (hxeq : x = M.add y (finSum M.toGradedVect (fun j =>
        (Int.sub_add_cancel d (F.genDeg i j)) ▸ M.act (c j) (F.gen i j)))),
      fn x hx = BR.B.add (prev.f y hy) (finSum BR.B.toGradedVect (fun j =>
        (Int.sub_add_cancel d (F.genDeg i j)) ▸ BR.B.act (c j) (b j))) := by
    intro d x hx y hy c hxeq
    have hdec := F.decomp_eq i d x hx
    have huniq := F.decomp_uniq i d (F.decompY i d x hx) y (F.decompC i d x hx) c
      (F.decompY_mem i d x hx) hy (hdec.symm.trans hxeq)
    obtain ⟨hy_eq, hc_eq⟩ := huniq
    have hps_eq : ∀ {d' : Int} {x₁ x₂ : M.V d'} (e : x₁ = x₂)
        (hx₁ : F.stage i0 d' x₁) (hx₂ : F.stage i0 d' x₂),
        prev.f x₁ hx₁ = prev.f x₂ hx₂ := fun e hx₁ hx₂ => by cases e; rfl
    dsimp only [fn]
    congr 1
    · exact hps_eq hy_eq _ _
    · congr 1
      funext j
      rw [hc_eq j]
  { f := fn
    map_add := fun {d} x₁ x₂ hx₁ hx₂ hxy => by
      let y := M.add (F.decompY i d x₁ hx₁) (F.decompY i d x₂ hx₂)
      have hy : F.stage i0 d y := F.stage_add i0 d _ _ (F.decompY_mem i d x₁ hx₁)
        (F.decompY_mem i d x₂ hx₂)
      let c : ∀ j : Fin (F.rank i), A.V (d - F.genDeg i j) := fun j =>
        A.add (F.decompC i d x₁ hx₁ j) (F.decompC i d x₂ hx₂ j)
      have heq : M.add x₁ x₂ = M.add y (finSum M.toGradedVect (fun j =>
          (Int.sub_add_cancel d (F.genDeg i j)) ▸ M.act (c j) (F.gen i j))) := by
        conv_lhs => rw [F.decomp_eq i d x₁ hx₁, F.decomp_eq i d x₂ hx₂]
        rw [M.add_assoc, ← M.add_assoc (finSum M.toGradedVect _),
          M.add_comm (finSum M.toGradedVect _) (F.decompY i d x₂ hx₂),
          M.add_assoc (F.decompY i d x₂ hx₂), ← M.add_assoc (F.decompY i d x₁ hx₁),
          finSum_add]
        congr 1
        congr 1
        funext j
        rw [M.act_add_left, gv_cast_add]
      rw [fn_eq (M.add x₁ x₂) hxy y hy c heq, prev.map_add _ _ (F.decompY_mem i d x₁ hx₁)
        (F.decompY_mem i d x₂ hx₂) hy]
      dsimp only [fn]
      symm
      rw [BR.B.add_assoc, ← BR.B.add_assoc (finSum BR.B.toGradedVect _),
        BR.B.add_comm (finSum BR.B.toGradedVect _) (prev.f (F.decompY i d x₂ hx₂) _),
        BR.B.add_assoc (prev.f (F.decompY i d x₂ hx₂) _), ← BR.B.add_assoc (prev.f _ _)]
      congr 1
      rw [finSum_add]
      congr 1
      funext j
      rw [BR.B.act_add_left, gv_cast_add]
    map_smul := fun {d} k0 x hx hcx => by
      let y := M.smul k0 (F.decompY i d x hx)
      have hy : F.stage i0 d y := F.stage_smul i0 d k0 _ (F.decompY_mem i d x hx)
      let c : ∀ j : Fin (F.rank i), A.V (d - F.genDeg i j) := fun j =>
        A.smul k0 (F.decompC i d x hx j)
      have heq : M.smul k0 x = M.add y (finSum M.toGradedVect (fun j =>
          (Int.sub_add_cancel d (F.genDeg i j)) ▸ M.act (c j) (F.gen i j))) := by
        conv_lhs => rw [F.decomp_eq i d x hx]
        rw [M.smul_add, finSum_smul]
        congr 1
        congr 1
        funext j
        rw [M.act_smul_left, gv_cast_smul]
      rw [fn_eq (M.smul k0 x) hcx y hy c heq, prev.map_smul k0 _ (F.decompY_mem i d x hx) hy]
      dsimp only [fn]
      rw [BR.B.smul_add, finSum_smul]
      congr 1
      congr 1
      funext j
      rw [BR.B.act_smul_left, gv_cast_smul]
    map_act := fun {q d} a x hx hax => by
      let y := M.act a (F.decompY i d x hx)
      have hy : F.stage i0 (q + d) y := F.stage_act i0 a _ (F.decompY_mem i d x hx)
      let c : ∀ j : Fin (F.rank i), A.V ((q + d) - F.genDeg i j) := fun j =>
        (by omega : q + (d - F.genDeg i j) = (q + d) - F.genDeg i j) ▸
          A.mul a (F.decompC i d x hx j)
      have hterm_M : ∀ j : Fin (F.rank i),
          M.act a ((Int.sub_add_cancel d (F.genDeg i j)) ▸ M.act (F.decompC i d x hx j) (F.gen i j)) =
            (Int.sub_add_cancel (q + d) (F.genDeg i j)) ▸ M.act (c j) (F.gen i j) := fun j => by
        dsimp only [c]
        rw [mod_cast_act_right M, ← M.act_assoc, mod_cast_act_left M]
        rw [gv_cast_trans, gv_cast_trans]
      have hterm_B : ∀ j : Fin (F.rank i),
          BR.B.act a ((Int.sub_add_cancel d (F.genDeg i j)) ▸ BR.B.act (F.decompC i d x hx j) (b j)) =
            (Int.sub_add_cancel (q + d) (F.genDeg i j)) ▸ BR.B.act (c j) (b j) := fun j => by
        dsimp only [c]
        rw [mod_cast_act_right BR.B, ← BR.B.act_assoc, mod_cast_act_left BR.B]
        rw [gv_cast_trans, gv_cast_trans]
      have heq : M.act a x = M.add y (finSum M.toGradedVect (fun j =>
          (Int.sub_add_cancel (q + d) (F.genDeg i j)) ▸ M.act (c j) (F.gen i j))) := by
        conv_lhs => rw [F.decomp_eq i d x hx]
        rw [M.act_add_right, finSum_act]
        congr 1
        congr 1
        funext j
        exact hterm_M j
      rw [fn_eq (M.act a x) hax y hy c heq, prev.map_act a _ (F.decompY_mem i d x hx) hy]
      dsimp only [fn]
      rw [BR.B.act_add_right, finSum_act]
      congr 1
      congr 1
      funext j
      exact (hterm_B j).symm
    map_d := fun {d} x hx hdx => by
      let y := M.add (M.d (F.decompY i d x hx))
        (finSum M.toGradedVect (fun j =>
          (by omega : (d - F.genDeg i j) + (F.genDeg i j + 1) = d + 1) ▸
            M.smul (sign (d - F.genDeg i j))
              (M.act (F.decompC i d x hx j) (M.d (F.gen i j)))))
      have hy : F.stage i0 (d + 1) y := by
        refine F.stage_add i0 (d + 1) _ _ (F.stage_d i0 _ (F.decompY_mem i d x hx)) ?_
        refine finSum_stage F i0 _ (fun j => ?_)
        have hs : F.stage i0 ((d - F.genDeg i j) + (F.genDeg i j + 1))
            (M.smul (sign (d - F.genDeg i j))
              (M.act (F.decompC i d x hx j) (M.d (F.gen i j)))) :=
          F.stage_smul i0 _ _ _ (F.stage_act i0 _ _ (F.gen_d_mem i j))
        have hcast : ∀ {d₁ d₂ : Int} (e : d₁ = d₂) (w : M.V d₁),
            F.stage i0 d₁ w → F.stage i0 d₂ (e ▸ w) := by
          intro d₁ d₂ e w hw; cases e; exact hw
        exact hcast _ _ hs
      let c : ∀ j : Fin (F.rank i), A.V ((d + 1) - F.genDeg i j) := fun j =>
        (by omega : (d - F.genDeg i j) + 1 = (d + 1) - F.genDeg i j) ▸
          A.d (F.decompC i d x hx j)
      have hterm_M : ∀ j : Fin (F.rank i),
          M.d ((Int.sub_add_cancel d (F.genDeg i j)) ▸ M.act (F.decompC i d x hx j) (F.gen i j)) =
            M.add
              ((by omega : (d - F.genDeg i j) + (F.genDeg i j + 1) = d + 1) ▸
                M.smul (sign (d - F.genDeg i j))
                  (M.act (F.decompC i d x hx j) (M.d (F.gen i j))))
              ((Int.sub_add_cancel (d + 1) (F.genDeg i j)) ▸ M.act (c j) (F.gen i j)) := fun j => by
        dsimp only [c]
        rw [mod_cast_d M, M.d_act, gv_cast_add, gv_cast_smul, gv_cast_trans, gv_cast_trans,
          mod_cast_act_left M, gv_cast_trans, M.add_comm, ← gv_cast_smul]
      have heq : M.d x = M.add y (finSum M.toGradedVect (fun j =>
          (Int.sub_add_cancel (d + 1) (F.genDeg i j)) ▸ M.act (c j) (F.gen i j))) := by
        conv_lhs => rw [F.decomp_eq i d x hx]
        rw [M.d_add, finSum_d]
        have hf : finSum M.toGradedVect (fun j =>
            M.d ((Int.sub_add_cancel d (F.genDeg i j)) ▸
              M.act (F.decompC i d x hx j) (F.gen i j))) =
            M.add
              (finSum M.toGradedVect (fun j =>
                (by omega : (d - F.genDeg i j) + (F.genDeg i j + 1) = d + 1) ▸
                  M.smul (sign (d - F.genDeg i j))
                    (M.act (F.decompC i d x hx j) (M.d (F.gen i j)))))
              (finSum M.toGradedVect (fun j =>
                (Int.sub_add_cancel (d + 1) (F.genDeg i j)) ▸ M.act (c j) (F.gen i j))) := by
          rw [finSum_add]
          congr 1
          funext j
          exact hterm_M j
        rw [hf, ← M.add_assoc]
      rw [fn_eq (M.d x) hdx y hy c heq]
      dsimp only [fn, y]
      let termM : Fin (F.rank i) → M.V (d + 1) := fun j =>
        (by omega : (d - F.genDeg i j) + (F.genDeg i j + 1) = d + 1) ▸
          M.smul (sign (d - F.genDeg i j))
            (M.act (F.decompC i d x hx j) (M.d (F.gen i j)))
      have htermM_mem : ∀ j, F.stage i0 (d + 1) (termM j) := fun j => by
        have hs := F.stage_smul i0 _ (sign (d - F.genDeg i j)) _
          (F.stage_act i0 (F.decompC i d x hx j) _ (F.gen_d_mem i j))
        have hcast : ∀ {d₁ d₂ : Int} (e : d₁ = d₂) (w : M.V d₁),
            F.stage i0 d₁ w → F.stage i0 d₂ (e ▸ w) := by
          intro d₁ d₂ e w hw; cases e; exact hw
        exact hcast _ _ hs
      have h1 : F.stage i0 (d + 1) (M.d (F.decompY i d x hx)) :=
        F.stage_d i0 _ (F.decompY_mem i d x hx)
      have h2 : F.stage i0 (d + 1) (finSum M.toGradedVect termM) :=
        finSum_stage F i0 termM htermM_mem
      have h_prev_y : prev.f (M.add (M.d (F.decompY i d x hx)) (finSum M.toGradedVect termM)) hy =
          BR.B.add (BR.B.d (prev.f (F.decompY i d x hx) (F.decompY_mem i d x hx)))
            (finSum BR.B.toGradedVect (fun j =>
              (by omega : (d - F.genDeg i j) + (F.genDeg i j + 1) = d + 1) ▸
                BR.B.smul (sign (d - F.genDeg i j))
                  (BR.B.act (F.decompC i d x hx j) (BR.B.d (b j))))) := by
        rw [prev.map_add _ _ h1 h2 hy, prev.map_d _ (F.decompY_mem i d x hx) h1,
          partialSection_map_finSum BR F i0 prev termM htermM_mem]
        congr 1
        congr 1
        funext j
        have hact_mem : F.stage i0 ((d - F.genDeg i j) + (F.genDeg i j + 1))
            (M.act (F.decompC i d x hx j) (M.d (F.gen i j))) :=
          F.stage_act i0 (F.decompC i d x hx j) _ (F.gen_d_mem i j)
        have hsm_mem : F.stage i0 ((d - F.genDeg i j) + (F.genDeg i j + 1))
            (M.smul (sign (d - F.genDeg i j)) (M.act (F.decompC i d x hx j) (M.d (F.gen i j)))) :=
          F.stage_smul i0 _ _ _ hact_mem
        rw [partialSection_map_cast BR F i0 prev _ _ hsm_mem (htermM_mem j),
          prev.map_smul _ _ hact_mem hsm_mem,
          prev.map_act _ _ (F.gen_d_mem i j) hact_mem, hb_d j]
      have hterm_B : ∀ j : Fin (F.rank i),
          BR.B.d ((Int.sub_add_cancel d (F.genDeg i j)) ▸ BR.B.act (F.decompC i d x hx j) (b j)) =
            BR.B.add
              ((by omega : (d - F.genDeg i j) + (F.genDeg i j + 1) = d + 1) ▸
                BR.B.smul (sign (d - F.genDeg i j))
                  (BR.B.act (F.decompC i d x hx j) (BR.B.d (b j))))
              ((Int.sub_add_cancel (d + 1) (F.genDeg i j)) ▸ BR.B.act (c j) (b j)) := fun j => by
        dsimp only [c]
        rw [mod_cast_d BR.B, BR.B.d_act, gv_cast_add, gv_cast_smul, gv_cast_trans, gv_cast_trans,
          mod_cast_act_left BR.B, gv_cast_trans, BR.B.add_comm, ← gv_cast_smul]
      rw [h_prev_y, BR.B.d_add, finSum_d, BR.B.add_assoc]
      congr 1
      rw [finSum_add]
      congr 1
      funext j
      exact (hterm_B j).symm
    eps_f := fun {d} x hx => by
      dsimp only [fn]
      rw [BR.eps.map_add, prev.eps_f, hom_map_finSum]
      conv_rhs => rw [F.decomp_eq i d x hx]
      congr 1
      congr 1
      funext j
      rw [hom_map_cast, BR.eps.map_act, hb_eps j]
    mem_barStage := fun {d} x hx => by
      dsimp only [fn]
      refine BR.barStage_add (i.1 + 1) d _ _ ?_ ?_
      · exact BR.barStage_mono i.1 d _ (prev.mem_barStage _ _)
      · refine finSum_barStage BR (i.1 + 1) _ (fun j => ?_)
        have ha := BR.barStage_act (i.1 + 1) (F.decompC i d x hx j) (b j) (hb_stage j)
        have hcast : ∀ {d₁ d₂ : Int} (e : d₁ = d₂) (w : BR.B.V d₁),
            BR.barStage (i.1 + 1) d₁ w → BR.barStage (i.1 + 1) d₂ (e ▸ w) := by
          intro d₁ d₂ e w hw; cases e; exact hw
        exact hcast _ _ ha }

def partialSectionAt {k : Type} [Field k] {A : DGAlg k} {M : DGMod A}
    (BR : BarResolution A M) {p : Nat} (F : SemiFreeFiltration M p) :
    ∀ (m : Nat) (hm : m ≤ p), PartialSection BR F ⟨m, Nat.lt_succ_of_le hm⟩
  | 0, _ => partialSectionZero BR F
  | m + 1, hm =>
    partialSectionStep BR F ⟨m, hm⟩ (partialSectionAt BR F m (Nat.le_of_lt hm))

lemma semiFree_section {k : Type} [Field k] (A : DGAlg k) (M : DGMod A)
    (BR : BarResolution A M) (p : Nat) (hp : IsFiniteSemiFreeLen M p) :
    ∃ σ : DGModHom M BR.B,
      (∀ d (x : M.V d), BR.eps.f (σ.f x) = x) ∧
      (∀ d (x : M.V d), BR.barStage p d (σ.f x)) := by
  obtain ⟨F⟩ := hp
  let ps := partialSectionAt BR F p (le_refl p)
  refine ⟨⟨fun {d} x => ps.f x (F.stage_top d x),
    fun {d} x y => ps.map_add x y _ _ _,
    fun {d} c x => ps.map_smul c x _ _,
    fun {q d} a x => ps.map_act a x _ _,
    fun {d} x => ps.map_d x _ _⟩,
    fun d x => ps.eps_f x (F.stage_top d x),
    fun d x => ps.mem_barStage x (F.stage_top d x)⟩

end SemiFreeSection

/-! ## Section 6: Dual numbers algebra and trivial module (Conjuncts 3 & 4) -/

section DualNumbers

lemma non_semiFree_of_annihilator {k : Type} [Field k] {A : DGAlg k} (M : DGMod A)
    (e : A.V 0) (he : e ≠ A.zero)
    (hann : ∀ (d : Int) (x : M.V d), M.act e x = M.zero)
    (hne : ∃ m : M.V 0, m ≠ M.zero) :
    ¬ IsFiniteSemiFree M := by
  rintro ⟨p, ⟨F⟩⟩
  have hrank_zero : ∀ i : Fin p, F.rank i = 0 := by
    intro i
    by_contra hr
    have hrpos : 0 < F.rank i := Nat.pos_of_ne_zero hr
    let j0 : Fin (F.rank i) := ⟨0, hrpos⟩
    let d0 := F.genDeg i j0
    let c1 : ∀ j : Fin (F.rank i), A.V (d0 - F.genDeg i j) := fun j =>
      if hj : j = j0 then
        (by rw [hj]; omega : 0 = d0 - F.genDeg i j) ▸ e
      else A.zero
    let c2 : ∀ j : Fin (F.rank i), A.V (d0 - F.genDeg i j) := fun _ => A.zero
    have hsum1 : finSum M.toGradedVect (fun j =>
        (Int.sub_add_cancel d0 (F.genDeg i j)) ▸ M.act (c1 j) (F.gen i j)) = M.zero := by
      have hterm : ∀ j, ((Int.sub_add_cancel d0 (F.genDeg i j)) ▸ M.act (c1 j) (F.gen i j)) = M.zero := by
        intro j
        by_cases hj : j = j0
        · dsimp only [c1]
          rw [dif_pos hj, mod_cast_act_left M, gv_cast_trans, hann, gv_cast_zero]
        · dsimp only [c1]
          rw [dif_neg hj, mod_act_zero_left, gv_cast_zero]
      have hz : finSum M.toGradedVect (fun _ : Fin (F.rank i) => (M.zero (p := d0))) = M.zero :=
        congrArg GVPiece.val (by
          change (⟨finSum M.toGradedVect _⟩ : GVPiece M.toGradedVect d0) = 0
          rw [finSum_eq_sum, GVPiece.mk_zero]
          simp)
      have hfun : (fun j => (Int.sub_add_cancel d0 (F.genDeg i j)) ▸ M.act (c1 j) (F.gen i j)) =
          fun _ => M.zero := funext hterm
      rw [hfun, hz]
    have hsum2 : finSum M.toGradedVect (fun j =>
        (Int.sub_add_cancel d0 (F.genDeg i j)) ▸ M.act (c2 j) (F.gen i j)) = M.zero := by
      have hterm : ∀ j, ((Int.sub_add_cancel d0 (F.genDeg i j)) ▸ M.act (c2 j) (F.gen i j)) = M.zero :=
        fun j => by dsimp only [c2]; rw [mod_act_zero_left, gv_cast_zero]
      have hz : finSum M.toGradedVect (fun _ : Fin (F.rank i) => (M.zero (p := d0))) = M.zero :=
        congrArg GVPiece.val (by
          change (⟨finSum M.toGradedVect _⟩ : GVPiece M.toGradedVect d0) = 0
          rw [finSum_eq_sum, GVPiece.mk_zero]
          simp)
      have hfun : (fun j => (Int.sub_add_cancel d0 (F.genDeg i j)) ▸ M.act (c2 j) (F.gen i j)) =
          fun _ => M.zero := funext hterm
      rw [hfun, hz]
    have heq : M.add M.zero (finSum M.toGradedVect (fun j =>
          (Int.sub_add_cancel d0 (F.genDeg i j)) ▸ M.act (c1 j) (F.gen i j))) =
        M.add M.zero (finSum M.toGradedVect (fun j =>
          (Int.sub_add_cancel d0 (F.genDeg i j)) ▸ M.act (c2 j) (F.gen i j))) := by
      rw [hsum1, hsum2]
    have huniq := F.decomp_uniq i d0 M.zero M.zero c1 c2
      (F.stage_zero_mem _ _) (F.stage_zero_mem _ _) heq
    have hc := huniq.2 j0
    dsimp only [c1, c2] at hc
    rw [dif_pos rfl] at hc
    have hc0 : e = A.zero := by
      have hcast : ∀ {d₁ d₂ : Int} (h : d₁ = d₂) (x : A.V d₁), h ▸ x = A.zero → x = A.zero := by
        intro d₁ d₂ h x hx; cases h; exact hx
      exact hcast _ e hc
    exact he hc0
  have hstep : ∀ (i : Fin p) (d : Int) (x : M.V d),
      F.stage ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ d x →
      F.stage ⟨i.1, Nat.lt_succ_of_lt i.2⟩ d x := by
    intro i d x hx
    have hdec := F.decomp_eq i d x hx
    have hrank := hrank_zero i
    have hfin : finSum M.toGradedVect (fun j =>
        (Int.sub_add_cancel d (F.genDeg i j)) ▸ M.act (F.decompC i d x hx j) (F.gen i j)) =
        M.zero := by
      have h_emp : (Finset.univ : Finset (Fin (F.rank i))) = ∅ := by
        ext j; exact Fin.elim0 (hrank ▸ j)
      exact congrArg GVPiece.val (by
        change (⟨finSum M.toGradedVect _⟩ : GVPiece M.toGradedVect d) = 0
        rw [finSum_eq_sum, h_emp, Finset.sum_empty])
    rw [hfin, gv_add_zero] at hdec
    rw [hdec]
    exact F.decompY_mem i d x hx
  have hdown : ∀ (m : Nat) (hm : m ≤ p) (d : Int) (x : M.V d),
      F.stage ⟨m, Nat.lt_succ_of_le hm⟩ d x → F.stage ⟨0, Nat.zero_lt_succ p⟩ d x := by
    intro m
    induction m with
    | zero => intro _ _ _ hx; exact hx
    | succ r ih =>
      intro hm d x hx
      exact ih (Nat.le_of_lt hm) d x (hstep ⟨r, hm⟩ d x hx)
  obtain ⟨m₀, hm₀⟩ := hne
  have hm_bot := hdown p (le_refl p) 0 m₀ (F.stage_top 0 m₀)
  exact hm₀ ((F.stage_bot 0 m₀).mp hm_bot)

lemma dualNumbersTrivMod_isFinDimDegZero (k : Type) [Field k] :
    IsFinDimDegZero (dualNumbersTrivMod k) := by
  refine ⟨fun d hd x => funext fun h => False.elim (hd h),
    1, fun x _ => x rfl, fun v h => v 0, ?_, ?_, ?_, ?_⟩
  · intro x y _; rfl
  · intro c x _; rfl
  · intro x; funext h; cases h; rfl
  · intro v; funext j; obtain ⟨j0, hj0⟩ := j; have : j0 = 0 := by omega
    subst this; rfl

lemma dualNumbersTrivMod_not_semiFree (k : Type) [Field k] :
    ¬ IsFiniteSemiFree (dualNumbersTrivMod k) := by
  refine non_semiFree_of_annihilator (dualNumbersTrivMod k)
    (fun _ => (0, 1)) ?_ ?_ ⟨fun _ => 1, ?_⟩
  · intro h
    have h1 : ((0 : k), (1 : k)) = (0, 0) := congrFun h rfl
    exact one_ne_zero (congrArg Prod.snd h1)
  · intro d x
    funext h
    dsimp only [dualNumbersTrivMod]
    rw [dif_pos rfl, zero_mul]
  · intro h
    exact one_ne_zero (congrFun h rfl)

lemma dualNumbers_ker_eq_im_of_section {k : Type} [Field k]
    (M : DGMod (dualNumbersAlg k))
    (BR : BarResolution (dualNumbersAlg k) M)
    (σ : DGModHom M BR.B)
    (hsec : ∀ d (x : M.V d), BR.eps.f (σ.f x) = x)
    (m : M.V 0)
    (hm : M.act ((fun _ => (0, 1)) : (dualNumbersAlg k).V 0) m = M.zero) :
    ∃ u : M.V 0, M.act ((fun _ => (0, 1)) : (dualNumbersAlg k).V 0) u = m := by
  let A := dualNumbersAlg k
  let eps0 : A.V 0 := fun _ => (0, 1)
  let φ : ∀ {p q : Int}, A.V p → BR.tensorFree.V.V q → BR.B.V (p + q) :=
    fun {p q} a v =>
      if hp : p = 0 then
        BR.tensorFree.t (fun _ => ((a hp).2, 0)) v
      else BR.B.zero
  have h1 : ∀ {p q : Int} (a₁ a₂ : A.V p) (v : BR.tensorFree.V.V q),
      φ (A.add a₁ a₂) v = BR.B.add (φ a₁ v) (φ a₂ v) := by
    intro p q a₁ a₂ v
    dsimp only [φ]
    by_cases hp : p = 0
    · subst hp
      rw [dif_pos rfl, dif_pos rfl, dif_pos rfl]
      refine Eq.trans ?_ (BR.tensorFree.t_add_left (fun _ => ((a₁ rfl).2, 0)) (fun _ => ((a₂ rfl).2, 0)) v)
      congr 1
      funext h; cases h; apply Prod.ext <;> simp [A, dualNumbersAlg]
    · simp only [dif_neg hp]; exact (BR.B.zero_add BR.B.zero).symm
  have h2 : ∀ {p q : Int} (a : A.V p) (v₁ v₂ : BR.tensorFree.V.V q),
      φ a (BR.tensorFree.V.add v₁ v₂) = BR.B.add (φ a v₁) (φ a v₂) := by
    intro p q a v₁ v₂
    dsimp only [φ]
    by_cases hp : p = 0
    · simp only [dif_pos hp]; exact BR.tensorFree.t_add_right _ _ _
    · simp only [dif_neg hp]; exact (BR.B.zero_add BR.B.zero).symm
  have h3 : ∀ {p q : Int} (c : k) (a : A.V p) (v : BR.tensorFree.V.V q),
      φ (A.smul c a) v = BR.B.smul c (φ a v) := by
    intro p q c a v
    dsimp only [φ]
    by_cases hp : p = 0
    · subst hp
      rw [dif_pos rfl, dif_pos rfl]
      refine Eq.trans ?_ (BR.tensorFree.t_smul_left c (fun _ => ((a rfl).2, 0)) v)
      congr 1
      funext h; cases h; apply Prod.ext <;> simp [A, dualNumbersAlg]
    · simp only [dif_neg hp]; exact (gv_smul_zero BR.B.toGradedVect c).symm
  have h4 : ∀ {p q : Int} (c : k) (a : A.V p) (v : BR.tensorFree.V.V q),
      φ a (BR.tensorFree.V.smul c v) = BR.B.smul c (φ a v) := by
    intro p q c a v
    dsimp only [φ]
    by_cases hp : p = 0
    · simp only [dif_pos hp]; exact BR.tensorFree.t_smul_right _ _ _
    · simp only [dif_neg hp]; exact (gv_smul_zero BR.B.toGradedVect c).symm
  let S : ∀ {d : Int}, BR.B.V d → BR.B.V d := fun {d} x =>
    BR.tensorFree.lift BR.B.toGradedVect φ h1 h2 h3 h4 x
  have hS_add : ∀ {d : Int} (x y : BR.B.V d), S (BR.B.add x y) = BR.B.add (S x) (S y) :=
    fun x y => BR.tensorFree.lift_add _ _ h1 h2 h3 h4 x y
  have hS_smul : ∀ {d : Int} (c : k) (x : BR.B.V d), S (BR.B.smul c x) = BR.B.smul c (S x) :=
    fun c x => BR.tensorFree.lift_smul _ _ h1 h2 h3 h4 c x
  have hid : ∀ {d : Int} (x : BR.B.V d),
      BR.B.add (S ((Int.zero_add d) ▸ BR.B.act eps0 x))
        ((Int.zero_add d) ▸ BR.B.act eps0 (S x)) = x := by
    intro d x
    refine BR.tensorFree.lift_uniq BR.B.toGradedVect
      (fun {d'} y => BR.B.add (S ((Int.zero_add d') ▸ BR.B.act eps0 y))
        ((Int.zero_add d') ▸ BR.B.act eps0 (S y)))
      (fun {d'} y => y)
      (fun y₁ y₂ => by
        rw [BR.B.act_add_right, gv_cast_add, hS_add, hS_add, BR.B.act_add_right, gv_cast_add,
          ← BR.B.add_assoc, ← BR.B.add_assoc]
        congr 1
        rw [BR.B.add_assoc, BR.B.add_assoc]
        congr 1
        exact BR.B.add_comm _ _)
      (fun c y => by
        rw [BR.B.act_smul_right, gv_cast_smul, hS_smul, hS_smul, BR.B.act_smul_right,
          gv_cast_smul, BR.B.smul_add])
      (fun _ _ => rfl)
      (fun _ _ => rfl)
      (fun {p q} a v => by
        by_cases hp : p = 0
        · subst hp
          have hS_t : S (BR.tensorFree.t a v) = BR.tensorFree.t (fun _ => ((a rfl).2, 0)) v := by
            dsimp only [S]
            rw [BR.tensorFree.lift_t]
            dsimp only [φ]
            rw [dif_pos rfl]
          have hmul1 : A.mul eps0 a = fun _ => (0, (a rfl).1) := by
            funext h; cases h; apply Prod.ext <;> simp [A, dualNumbersAlg, eps0]
          have hmul2 : A.mul eps0 (fun (_ : (0 : Int) = 0) => ((a rfl).2, (0 : k))) =
              (fun (_ : (0 : Int) + 0 = 0) => ((0 : k), (a rfl).2)) := by
            funext h; cases h; apply Prod.ext <;> simp [A, dualNumbersAlg, eps0]
          have hact1 : (Int.zero_add (0 + q)) ▸ BR.B.act eps0 (BR.tensorFree.t a v) =
              BR.tensorFree.t (fun _ => (0, (a rfl).1)) v := by
            have ht := BR.tensorFree.t_act eps0 a v
            rw [hmul1] at ht
            rw [← ht, gv_cast_trans]
            rfl
          have hact2 : (Int.zero_add (0 + q)) ▸ BR.B.act eps0 (S (BR.tensorFree.t a v)) =
              BR.tensorFree.t (fun _ => (0, (a rfl).2)) v := by
            rw [hS_t]
            have ht := BR.tensorFree.t_act eps0 (fun (_ : (0 : Int) = 0) => ((a rfl).2, (0 : k))) v
            rw [hmul2] at ht
            rw [← ht, gv_cast_trans]
            rfl
          rw [hact1, hact2]
          have hS1 : S (BR.tensorFree.t (fun _ : (0 : Int) = 0 => ((0 : k), (a rfl).1)) v) =
              BR.tensorFree.t (fun _ : (0 : Int) = 0 => ((a rfl).1, (0 : k))) v :=
            (BR.tensorFree.lift_t BR.B.toGradedVect (fun {p q} => φ) h1 h2 h3 h4
              (fun _ : (0 : Int) = 0 => ((0 : k), (a rfl).1)) v).trans (by
                dsimp only [φ]
                rw [dif_pos rfl])
          rw [hS1]
          have ha_split : A.add (fun _ : (0 : Int) = 0 => ((a rfl).1, (0 : k)))
              (fun _ : (0 : Int) = 0 => ((0 : k), (a rfl).2)) = a := by
            funext h; cases h; apply Prod.ext <;> simp [A, dualNumbersAlg]
          exact (BR.tensorFree.t_add_left (fun _ : (0 : Int) = 0 => ((a rfl).1, (0 : k)))
            (fun _ : (0 : Int) = 0 => ((0 : k), (a rfl).2)) v).symm.trans
            (congrArg (fun u => BR.tensorFree.t u v) ha_split)
        · have ha0 : a = A.zero := funext fun h => False.elim (hp h)
          have ht0 : BR.tensorFree.t a v = BR.B.zero := by
            rw [ha0, ← gv_zero_smul A.toGradedVect A.zero, BR.tensorFree.t_smul_left,
              gv_zero_smul]
          have hS0 : S (BR.B.zero (p := p + q)) = BR.B.zero := by
            have h := hS_smul (0 : k) (BR.B.zero (p := p + q))
            rw [gv_zero_smul] at h
            rw [h, gv_zero_smul]
          rw [ht0, mod_act_zero_right, gv_cast_zero BR.B.toGradedVect, hS0, mod_act_zero_right,
            gv_cast_zero BR.B.toGradedVect, BR.B.zero_add])
      x
  have hσ := hid (σ.f m)
  have hact_σ : BR.B.act eps0 (σ.f m) = BR.B.zero := by
    rw [← σ.map_act, hm, hom_map_zero]
  have hS0 : S (BR.B.zero (p := 0)) = BR.B.zero := by
    have h := hS_smul (0 : k) (BR.B.zero (p := 0))
    rw [gv_zero_smul] at h
    rw [h, gv_zero_smul]
  change BR.B.add (S (BR.B.act eps0 (σ.f m))) (BR.B.act eps0 (S (σ.f m))) = σ.f m at hσ
  rw [hact_σ, hS0, BR.B.zero_add] at hσ
  refine ⟨BR.eps.f (S (σ.f m)), ?_⟩
  have hres := congrArg BR.eps.f hσ
  rw [BR.eps.map_act, hsec 0 m] at hres
  exact hres

lemma dualNumbers_semiFree_of_ker_eq_im {k : Type} [Field k]
    (M : DGMod (dualNumbersAlg k))
    (hfin : IsFinDimDegZero M)
    (hker : ∀ m : M.V 0, M.act ((fun _ => (0, 1)) : (dualNumbersAlg k).V 0) m = M.zero →
      ∃ u : M.V 0, M.act ((fun _ => (0, 1)) : (dualNumbersAlg k).V 0) u = m) :
    IsFiniteSemiFree M := by
  let A := dualNumbersAlg k
  let eps0 : A.V 0 := fun _ => (0, 1)
  obtain ⟨hdeg0, n, toCoord, ofCoord, h_add, h_smul, h_left, h_right⟩ := hfin
  let eCoord : GVPiece M.toGradedVect 0 ≃ₗ[k] (Fin n → k) :=
    { toFun := fun x => toCoord x.val
      invFun := fun v => ⟨ofCoord v⟩
      left_inv := fun x => GVPiece.ext (h_left x.val)
      right_inv := fun v => h_right v
      map_add' := fun x y => funext (h_add x.val y.val)
      map_smul' := fun c x => funext (h_smul c x.val) }
  have : Module.Finite k (GVPiece M.toGradedVect 0) :=
    Module.Finite.equiv eCoord.symm
  let T : GVPiece M.toGradedVect 0 →ₗ[k] GVPiece M.toGradedVect 0 :=
    { toFun := fun x => ⟨M.act eps0 x.val⟩
      map_add' := fun x y => GVPiece.ext (M.act_add_right eps0 x.val y.val)
      map_smul' := fun c x => GVPiece.ext (M.act_smul_right c eps0 x.val) }
  have hT2 : ∀ x : GVPiece M.toGradedVect 0, T (T x) = 0 := by
    intro x
    apply GVPiece.ext
    dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk, GVPiece.val_zero]
    have hmul : A.mul eps0 eps0 = A.zero := by
      funext h; cases h; apply Prod.ext <;> simp [A, dualNumbersAlg, eps0]
    have hassoc := M.act_assoc eps0 eps0 x.val
    rw [hmul, mod_act_zero_left] at hassoc
    exact hassoc.symm
  let Rng := LinearMap.range T
  have : Module.Finite k Rng := inferInstance
  let r := Module.finrank k Rng
  let b := Module.finBasis k Rng
  let g : Fin r → M.V 0 := fun j =>
    (Classical.choose (LinearMap.mem_range.mp (b j).2)).val
  have hg_T : ∀ j : Fin r, M.act eps0 (g j) = (b j).1.val := fun j =>
    congrArg GVPiece.val (Classical.choose_spec (LinearMap.mem_range.mp (b j).2))
  have hm_cast : ∀ {d₁ : Int} (e : d₁ = d₁) (x : M.V d₁), e ▸ x = x := by
    intro d₁ e x; cases e; rfl
  have hact_formula : ∀ (a : A.V 0) (m : M.V 0),
      M.act a m = M.add (M.smul (a rfl).1 m) (M.smul (a rfl).2 (M.act eps0 m)) := by
    intro a m
    have ha : a = A.add (A.smul (a rfl).1 A.one) (A.smul (a rfl).2 eps0) := by
      funext h; cases h; apply Prod.ext <;> simp [A, dualNumbersAlg, eps0]
    conv_lhs => rw [ha]
    rw [M.act_add_left, M.act_smul_left, M.act_smul_left]
    congr 1
    have h1 : M.act A.one m = m := M.one_act m
    rw [h1]
  have hlin_indep : ∀ (c : Fin r → A.V 0),
      finSum M.toGradedVect (fun j => (Int.sub_add_cancel 0 0) ▸ M.act (c j) (g j)) = M.zero →
      ∀ j, c j = A.zero := by
    intro c hsum j
    have hsum' : (∑ j' : Fin r, (⟨M.act (c j') (g j')⟩ : GVPiece M.toGradedVect 0)) = 0 := by
      apply GVPiece.ext
      rw [← finSum_eq_sum]
      simpa [hm_cast] using hsum
    have hsum_T : T (∑ j' : Fin r, (⟨M.act (c j') (g j')⟩ : GVPiece M.toGradedVect 0)) = 0 := by
      rw [hsum', map_zero]
    rw [map_sum] at hsum_T
    have hterm_T : ∀ j' : Fin r,
        T ⟨M.act (c j') (g j')⟩ = (c j' rfl).1 • (b j').1 := by
      intro j'
      apply GVPiece.ext
      dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk, GVPiece.val_smul]
      rw [hact_formula (c j') (g j'), M.act_add_right, M.act_smul_right, M.act_smul_right]
      have hg2 : M.act eps0 (M.act eps0 (g j')) = M.zero :=
        congrArg GVPiece.val (hT2 ⟨g j'⟩)
      rw [hg2, gv_smul_zero, gv_add_zero, hg_T j']
    simp_rw [hterm_T] at hsum_T
    have hsum_Rng : (∑ j' : Fin r, (c j' rfl).1 • b j') = 0 := by
      apply Subtype.ext
      simpa using hsum_T
    have hc1 : ∀ j' : Fin r, (c j' rfl).1 = 0 := by
      have hli := linearIndependent_iff'.mp b.linearIndependent Finset.univ
        (fun j' => (c j' rfl).1) hsum_Rng
      exact fun j' => hli j' (Finset.mem_univ j')
    have hsum2 : (∑ j' : Fin r, (c j' rfl).2 • (b j').1) = 0 := by
      rw [← hsum']
      congr 1
      funext j'
      apply GVPiece.ext
      dsimp only [GVPiece.val_smul]
      rw [hact_formula (c j') (g j'), hc1 j', gv_zero_smul, M.zero_add, hg_T j']
    have hsum2_Rng : (∑ j' : Fin r, (c j' rfl).2 • b j') = 0 := by
      apply Subtype.ext
      simpa using hsum2
    have hc2 : ∀ j' : Fin r, (c j' rfl).2 = 0 := by
      have hli := linearIndependent_iff'.mp b.linearIndependent Finset.univ
        (fun j' => (c j' rfl).2) hsum2_Rng
      exact fun j' => hli j' (Finset.mem_univ j')
    funext h
    exact Prod.ext (hc1 j) (hc2 j)
  have hspan : ∀ m : M.V 0, ∃ c : Fin r → A.V 0,
      m = finSum M.toGradedVect (fun j => (Int.sub_add_cancel 0 0) ▸ M.act (c j) (g j)) := by
    intro m
    let Tm : Rng := ⟨T ⟨m⟩, LinearMap.mem_range.mpr ⟨⟨m⟩, rfl⟩⟩
    let c1 : Fin r → k := fun j => b.repr Tm j
    let s1 : M.V 0 := (∑ j : Fin r, c1 j • (⟨g j⟩ : GVPiece M.toGradedVect 0)).val
    have hTs1 : T ⟨s1⟩ = T ⟨m⟩ := by
      have hs1_eq : (⟨s1⟩ : GVPiece M.toGradedVect 0) = ∑ j : Fin r, c1 j • ⟨g j⟩ := rfl
      rw [hs1_eq, map_sum]
      have hsum_b : (∑ j : Fin r, T (c1 j • ⟨g j⟩)) = (∑ j : Fin r, c1 j • b j).1 := by
        rw [AddSubmonoidClass.coe_finsetSum]
        congr 1
        funext j
        rw [map_smul]
        apply GVPiece.ext
        dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk, GVPiece.val_smul, SetLike.val_smul]
        rw [hg_T j]
      rw [hsum_b, b.sum_repr Tm]
    have hdiff_ker : M.act eps0 (M.add m (M.neg s1)) = M.zero := by
      rw [M.act_add_right, mod_act_neg_right]
      have heq : M.act eps0 m = M.act eps0 s1 := (congrArg GVPiece.val hTs1).symm
      rw [heq]
      exact M.add_neg_cancel _
    obtain ⟨u, hu⟩ := hker (M.add m (M.neg s1)) hdiff_ker
    let diffRng : Rng := ⟨⟨M.add m (M.neg s1)⟩, LinearMap.mem_range.mpr ⟨⟨u⟩, GVPiece.ext hu⟩⟩
    let c2 : Fin r → k := fun j => b.repr diffRng j
    let c : Fin r → A.V 0 := fun j _ => (c1 j, c2 j)
    refine ⟨c, ?_⟩
    have hfin_eq : finSum M.toGradedVect (fun j => (Int.sub_add_cancel 0 0) ▸ M.act (c j) (g j)) =
        M.add s1 (M.add m (M.neg s1)) := by
      refine congrArg GVPiece.val ?_
      change (⟨finSum M.toGradedVect _⟩ : GVPiece M.toGradedVect 0) =
        ⟨M.add s1 (M.add m (M.neg s1))⟩
      rw [finSum_eq_sum]
      have hterm : ∀ j : Fin r, (⟨(Int.sub_add_cancel 0 0) ▸ M.act (c j) (g j)⟩ : GVPiece M.toGradedVect 0) =
          c1 j • ⟨g j⟩ + c2 j • (b j).1 := fun j => by
        apply GVPiece.ext
        dsimp only [GVPiece.val_add, GVPiece.val_smul]
        change M.act (c j) (g j) = M.add (M.smul (c1 j) (g j)) (M.smul (c2 j) (b j).1.val)
        rw [hact_formula (c j) (g j), hg_T j]
      simp_rw [hterm, Finset.sum_add_distrib]
      have h2sum : (∑ j : Fin r, c2 j • (b j).1) = ⟨M.add m (M.neg s1)⟩ := by
        have hb2 := congrArg Subtype.val (b.sum_repr diffRng)
        simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using hb2
      rw [h2sum]
      rfl
    rw [hfin_eq, M.add_comm s1 (M.add m (M.neg s1)), M.add_assoc, gv_neg_add_cancel, gv_add_zero]
  refine ⟨1, ⟨{
    stage := fun i d x => if i.1 = 0 then x = M.zero else True
    stage_zero_mem := fun i d => by split_ifs; all_goals trivial
    stage_add := fun i d x y hx hy => by
      split_ifs with hi
      · rw [if_pos hi] at hx hy; rw [hx, hy, M.zero_add]
    stage_neg := fun i d x hx => by
      split_ifs with hi
      · rw [if_pos hi] at hx; rw [hx, gv_neg_zero]
    stage_smul := fun i d c x hx => by
      split_ifs with hi
      · rw [if_pos hi] at hx; rw [hx, gv_smul_zero]
    stage_act := fun i {q d} a x hx => by
      split_ifs with hi
      · rw [if_pos hi] at hx; rw [hx, mod_act_zero_right]
    stage_d := fun i {d} x hx => by
      split_ifs with hi
      · rw [if_pos hi] at hx; rw [hx, mod_d_zero]
    stage_bot := fun d x => by simp
    stage_mono := fun i d x _ => by simp
    stage_top := fun d x => by simp
    rank := fun _ => r
    genDeg := fun _ _ => 0
    gen := fun _ j => g j
    gen_mem := fun _ _ => by simp
    gen_d_mem := fun i j => by
      have hi : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin 2).1 = 0 := Nat.lt_one_iff.mp i.2
      rw [if_pos hi]
      exact hdeg0 (0 + 1) (by decide) (M.d (g j))
    decompY := fun _ d _ _ => M.zero
    decompC := fun _ d x _ =>
      if hd : d = 0 then
        fun j => (by omega : 0 = d - 0) ▸ (Classical.choose (hspan (hd ▸ x)) j)
      else fun _ => A.zero
    decompY_mem := fun i _ _ _ => by
      have hi : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin 2).1 = 0 := Nat.lt_one_iff.mp i.2
      rw [if_pos hi]
    decomp_eq := fun _ d x _ => by
      by_cases hd : d = 0
      · subst hd
        simp only [M.zero_add]
        exact Classical.choose_spec (hspan x)
      · simp only [dif_neg hd]
        rw [hdeg0 d hd x, M.zero_add]
        have hfin0 : finSum M.toGradedVect (fun j =>
            (Int.sub_add_cancel d 0) ▸ M.act (A.zero (p := d - 0)) (g j)) = M.zero := by
          refine congrArg GVPiece.val ?_
          change (⟨finSum M.toGradedVect _⟩ : GVPiece M.toGradedVect d) = 0
          rw [finSum_eq_sum]
          have h0 : ∀ j : Fin r,
              (⟨(Int.sub_add_cancel d 0) ▸ M.act (A.zero (p := d - 0)) (g j)⟩ : GVPiece M.toGradedVect d) = 0 :=
            fun j => GVPiece.ext (by rw [mod_act_zero_left, gv_cast_zero M.toGradedVect]; rfl)
          simp [h0]
        exact hfin0.symm
    decomp_uniq := fun i d y₁ y₂ c₁ c₂ hy₁ hy₂ heq => by
      have hi : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin 2).1 = 0 := Nat.lt_one_iff.mp i.2
      dsimp only at hy₁ hy₂
      rw [if_pos hi] at hy₁ hy₂
      subst hy₁; subst hy₂
      refine ⟨rfl, fun j => ?_⟩
      by_cases hd : d = 0
      · subst hd
        rw [M.zero_add, M.zero_add] at heq
        have hdiff : finSum M.toGradedVect (fun j' =>
            (Int.sub_add_cancel 0 0) ▸ M.act (A.add (c₁ j') (A.neg (c₂ j'))) (g j')) = M.zero := by
          have hsub : finSum M.toGradedVect (fun j' =>
              (Int.sub_add_cancel 0 0) ▸ M.act (A.add (c₁ j') (A.neg (c₂ j'))) (g j')) =
              M.add
                (finSum M.toGradedVect (fun j' => (Int.sub_add_cancel 0 0) ▸ M.act (c₁ j') (g j')))
                (M.neg (finSum M.toGradedVect (fun j' => (Int.sub_add_cancel 0 0) ▸ M.act (c₂ j') (g j')))) := by
            refine congrArg GVPiece.val ?_
            change (⟨finSum M.toGradedVect _⟩ : GVPiece M.toGradedVect 0) =
              ⟨M.add (finSum M.toGradedVect _) (M.neg (finSum M.toGradedVect _))⟩
            rw [finSum_eq_sum, GVPiece.mk_add, GVPiece.mk_neg, finSum_eq_sum, finSum_eq_sum,
              ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
            congr 1
            funext j'
            apply GVPiece.ext
            dsimp only [GVPiece.val_add, GVPiece.val_neg]
            rw [M.act_add_left, mod_act_neg_left]
          rw [hsub, heq, M.add_neg_cancel]
        have h0 := hlin_indep (fun j' => A.add (c₁ j') (A.neg (c₂ j'))) hdiff j
        have hres := gv_sub_eq_neg A.toGradedVect h0
        rwa [gv_neg_neg] at hres
      · funext h; exact False.elim (hd (by omega))
  }⟩⟩

end DualNumbers

/-! ## Section 7: Non-local k × k counterexample (Conjunct 5) -/

section ProdField

lemma prodFieldLeft_section {k : Type} [Field k]
    (BR : BarResolution (prodFieldAlg k) (prodFieldLeftMod k)) :
    ∃ σ : DGModHom (prodFieldLeftMod k) BR.B,
      (∀ d (x : (prodFieldLeftMod k).V d), BR.eps.f (σ.f x) = x) ∧
      (∀ d (x : (prodFieldLeftMod k).V d), BR.barStage 0 d (σ.f x)) := by
  let A := prodFieldAlg k
  let M := prodFieldLeftMod k
  let e1 : A.V 0 := fun _ => (1, 0)
  let m0 : M.V 0 := fun _ => 1
  let b : BR.B.V 0 := BR.B.act e1 (BR.iota m0)
  have hm0_act : M.act e1 m0 = m0 := by
    funext h; dsimp only [M, prodFieldLeftMod, e1, m0]; rw [dif_pos rfl, one_mul]
  have hb_eps : BR.eps.f b = m0 := by
    dsimp only [b]
    rw [BR.eps.map_act, BR.eps_iota, hm0_act]
  have hb_d : BR.B.d b = BR.B.zero := by
    dsimp only [b]
    rw [BR.B.d_act]
    have hde1 : A.d e1 = A.zero := rfl
    have hdm0 : M.d m0 = M.zero := rfl
    have hdiota : BR.B.d (BR.iota m0) = BR.B.zero := by
      rw [bar_d_iota BR m0, hdm0, bar_iota_zero]
    have h1 : ∀ {e : ((0 : Int) + 1) + 0 = (0 : Int) + 0 + 1},
        e ▸ BR.B.act (A.d e1) (BR.iota m0) = BR.B.zero := fun {_} => by
      rw [hde1, mod_act_zero_left]
    have h2 : ∀ {e : (0 : Int) + ((0 : Int) + 1) = (0 : Int) + 0 + 1},
        e ▸ BR.B.act e1 (BR.B.d (BR.iota m0)) = BR.B.zero := fun {_} => by
      rw [hdiota, mod_act_zero_right]
    rw [h1 (e := by decide), h2 (e := by decide), BR.B.zero_add, gv_smul_zero]
  have hb_stage : BR.barStage 0 0 b := by
    dsimp only [b]
    exact BR.barStage_act 0 e1 (BR.iota m0) (BR.iota_mem_zero m0)
  have ha_b : ∀ (a : A.V 0), BR.B.act a b = BR.B.smul (a rfl).1 b := by
    intro a
    dsimp only [b]
    have hassoc : BR.B.act (A.mul a e1) (BR.iota m0) = BR.B.act a (BR.B.act e1 (BR.iota m0)) :=
      BR.B.act_assoc a e1 (BR.iota m0)
    have hmul : A.mul a e1 = A.smul (a rfl).1 e1 := by
      funext h; cases h; apply Prod.ext <;> simp [A, prodFieldAlg, e1]
    rw [← hassoc]
    exact Eq.trans (congrArg (fun u => BR.B.act u (BR.iota m0)) hmul)
      (BR.B.act_smul_left (a rfl).1 e1 (BR.iota m0))
  let f : ∀ {d : Int}, M.V d → BR.B.V d := fun {d} x =>
    if hd : d = 0 then
      hd.symm ▸ BR.B.smul (x hd) b
    else BR.B.zero
  have hf_add : ∀ {d : Int} (x y : M.V d), f (M.add x y) = BR.B.add (f x) (f y) := by
    intro d x y
    dsimp only [f]
    by_cases hd : d = 0
    · simp only [dif_pos hd]
      have hadd : (M.add x y) hd = x hd + y hd := rfl
      rw [hadd, BR.B.add_smul, gv_cast_add]
    · simp only [dif_neg hd]; exact (BR.B.zero_add BR.B.zero).symm
  have hf_smul : ∀ {d : Int} (c : k) (x : M.V d), f (M.smul c x) = BR.B.smul c (f x) := by
    intro d c x
    dsimp only [f]
    by_cases hd : d = 0
    · simp only [dif_pos hd]
      have hsm : (M.smul c x) hd = c * x hd := rfl
      rw [hsm, BR.B.smul_smul, gv_cast_smul]
    · simp only [dif_neg hd]; exact (gv_smul_zero BR.B.toGradedVect c).symm
  have hf0 : ∀ (d' : Int), f (M.zero (p := d')) = BR.B.zero := fun d' => by
    dsimp only [f]
    by_cases h : d' = 0
    · subst h
      rw [dif_pos rfl]
      have hz : (M.zero (p := 0)) rfl = (0 : k) := rfl
      refine Eq.trans (congrArg (fun e : k => BR.B.smul e b) hz) ?_
      exact gv_zero_smul BR.B.toGradedVect b
    · rw [dif_neg h]
  have hf_act : ∀ {p q : Int} (a : A.V p) (x : M.V q), f (M.act a x) = BR.B.act a (f x) := by
    intro p q a x
    by_cases hp : p = 0
    · subst hp
      by_cases hq : q = 0
      · subst hq
        dsimp only [f]
        rw [dif_pos (show (0 : Int) + 0 = 0 from rfl), dif_pos rfl]
        have hact_val : (M.act a x) (show (0 : Int) + 0 = 0 from rfl) = x rfl * (a rfl).1 := by
          dsimp only [M, prodFieldLeftMod]; rw [dif_pos rfl, mul_comm]
        have h1 : BR.B.smul ((M.act a x) (show (0 : Int) + 0 = 0 from rfl)) b =
            BR.B.smul (x rfl * (a rfl).1) b :=
          congrArg (fun c => BR.B.smul c b) hact_val
        have h2 : BR.B.act a (BR.B.smul (x rfl) b) = BR.B.smul (x rfl * (a rfl).1) b :=
          (BR.B.act_smul_right (x rfl) a b).trans
            ((congrArg (BR.B.smul (x rfl)) (ha_b a)).trans (BR.B.smul_smul (x rfl) (a rfl).1 b).symm)
        exact h1.trans h2.symm
      · have hpq : (0 : Int) + q ≠ 0 := by omega
        dsimp only [f]
        rw [dif_neg hpq, dif_neg hq, mod_act_zero_right]
    · have ha0 : a = A.zero := funext fun h => False.elim (hp h)
      rw [ha0, mod_act_zero_left]
      exact (hf0 (p + q)).trans (mod_act_zero_left BR.B (f x)).symm
  have hf_d : ∀ {d : Int} (x : M.V d), f (M.d x) = BR.B.d (f x) := by
    intro d x
    have hdx : M.d x = M.zero := rfl
    rw [hdx, hf0 (d + 1)]
    dsimp only [f]
    by_cases hd : d = 0
    · subst hd
      rw [dif_pos rfl]
      exact ((BR.B.d_smul (x rfl) b).trans (by rw [hb_d, gv_smul_zero])).symm
    · rw [dif_neg hd, mod_d_zero]
  refine ⟨⟨f, hf_add, hf_smul, hf_act, hf_d⟩, ?_, ?_⟩
  · intro d x
    dsimp only [f]
    by_cases hd : d = 0
    · subst hd
      rw [dif_pos rfl]
      refine (BR.eps.map_smul (x rfl) b).trans ((congrArg (M.smul (x rfl)) hb_eps).trans ?_)
      funext h; cases h; exact mul_one _
    · rw [dif_neg hd, hom_map_zero]
      funext h; exact False.elim (hd h)
  · intro d x
    dsimp only [f]
    by_cases hd : d = 0
    · subst hd
      rw [dif_pos rfl]
      exact BR.barStage_smul 0 0 (x rfl) b hb_stage
    · rw [dif_neg hd]
      exact BR.barStage_zero_mem 0 d

lemma prodFieldLeftMod_not_semiFree (k : Type) [Field k] :
    ¬ IsFiniteSemiFree (prodFieldLeftMod k) := by
  refine non_semiFree_of_annihilator (prodFieldLeftMod k)
    (fun _ => (0, 1)) ?_ ?_ ⟨fun _ => 1, ?_⟩
  · intro h
    have h1 : ((0 : k), (1 : k)) = (0, 0) := congrFun h rfl
    exact one_ne_zero (congrArg Prod.snd h1)
  · intro d x
    funext h
    dsimp only [prodFieldLeftMod]
    rw [dif_pos rfl, zero_mul]
  · intro h
    exact one_ne_zero (congrArg (fun u => u rfl) h)

end ProdField

end OMA.P_mo_366928

theorem OMA.solution : type_of% @OMA.S_mo_366928.main := by
  intro k _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun A M => OMA.P_mo_366928.exists_barResolution A M
  · exact fun A M BR p hp => OMA.P_mo_366928.semiFree_section A M BR p hp
  · intro M hfin
    refine ⟨?_, ?_⟩
    · rintro ⟨p, hp⟩ BR
      obtain ⟨σ, hsec, _⟩ := OMA.P_mo_366928.semiFree_section (dualNumbersAlg k) M BR p hp
      exact ⟨σ, hsec⟩
    · intro hsec
      obtain ⟨BR⟩ := OMA.P_mo_366928.exists_barResolution (dualNumbersAlg k) M
      obtain ⟨σ, hσ⟩ := hsec BR
      refine OMA.P_mo_366928.dualNumbers_semiFree_of_ker_eq_im M hfin ?_
      exact fun m hm => OMA.P_mo_366928.dualNumbers_ker_eq_im_of_section M BR σ hσ m hm
  · exact ⟨OMA.P_mo_366928.dualNumbersTrivMod_isFinDimDegZero k,
      OMA.P_mo_366928.dualNumbersTrivMod_not_semiFree k⟩
  · exact ⟨fun BR => OMA.P_mo_366928.prodFieldLeft_section BR,
      OMA.P_mo_366928.prodFieldLeftMod_not_semiFree k⟩

