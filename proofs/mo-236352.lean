import OMAStatements.S_mo_236352
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_236352.Pf

lemma e_sub {A M : Type} [AddCommGroup A] [CommGroup M] {f : A → M}
    (h : ∀ x y, f (x + y) = f x * f y) (x y : A) : f (x - y) = f x * (f y)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, ← h, sub_add_cancel]

lemma e_zero {A M : Type} [AddCommGroup A] [CommGroup M] {f : A → M}
    (h : ∀ x y, f (x + y) = f x * f y) : f 0 = 1 := by
  have := h 0 0
  rw [add_zero] at this
  exact left_eq_mul.mp this

lemma e_neg {A M : Type} [AddCommGroup A] [CommGroup M] {f : A → M}
    (h : ∀ x y, f (x + y) = f x * f y) (x : A) : f (-x) = (f x)⁻¹ := by
  have := e_sub h 0 x
  rwa [zero_sub, e_zero h, one_mul] at this

@[simp] lemma Fa_res01_0_sub {I : Type} (F : EquivAddCech I) (i j : I) : ∀ x y, F.res01_0 i j (x - y) = F.res01_0 i j x - F.res01_0 i j y := fun x y => map_sub (AddMonoidHom.mk' (F.res01_0 i j) (F.res01_0_add i j)) x y
@[simp] lemma Fa_res01_0_neg {I : Type} (F : EquivAddCech I) (i j : I) : ∀ x, F.res01_0 i j (-x) = -F.res01_0 i j x := fun x => map_neg (AddMonoidHom.mk' (F.res01_0 i j) (F.res01_0_add i j)) x
@[simp] lemma Fa_res01_0_zero {I : Type} (F : EquivAddCech I) (i j : I) : F.res01_0 i j 0 = 0 := map_zero (AddMonoidHom.mk' (F.res01_0 i j) (F.res01_0_add i j))
@[simp] lemma Fa_res01_1_sub {I : Type} (F : EquivAddCech I) (i j : I) : ∀ x y, F.res01_1 i j (x - y) = F.res01_1 i j x - F.res01_1 i j y := fun x y => map_sub (AddMonoidHom.mk' (F.res01_1 i j) (F.res01_1_add i j)) x y
@[simp] lemma Fa_res01_1_neg {I : Type} (F : EquivAddCech I) (i j : I) : ∀ x, F.res01_1 i j (-x) = -F.res01_1 i j x := fun x => map_neg (AddMonoidHom.mk' (F.res01_1 i j) (F.res01_1_add i j)) x
@[simp] lemma Fa_res01_1_zero {I : Type} (F : EquivAddCech I) (i j : I) : F.res01_1 i j 0 = 0 := map_zero (AddMonoidHom.mk' (F.res01_1 i j) (F.res01_1_add i j))
@[simp] lemma Fa_res12_0_sub {I : Type} (F : EquivAddCech I) (i j k : I) : ∀ x y, F.res12_0 i j k (x - y) = F.res12_0 i j k x - F.res12_0 i j k y := fun x y => map_sub (AddMonoidHom.mk' (F.res12_0 i j k) (F.res12_0_add i j k)) x y
@[simp] lemma Fa_res12_0_neg {I : Type} (F : EquivAddCech I) (i j k : I) : ∀ x, F.res12_0 i j k (-x) = -F.res12_0 i j k x := fun x => map_neg (AddMonoidHom.mk' (F.res12_0 i j k) (F.res12_0_add i j k)) x
@[simp] lemma Fa_res12_0_zero {I : Type} (F : EquivAddCech I) (i j k : I) : F.res12_0 i j k 0 = 0 := map_zero (AddMonoidHom.mk' (F.res12_0 i j k) (F.res12_0_add i j k))
@[simp] lemma Fa_res12_1_sub {I : Type} (F : EquivAddCech I) (i j k : I) : ∀ x y, F.res12_1 i j k (x - y) = F.res12_1 i j k x - F.res12_1 i j k y := fun x y => map_sub (AddMonoidHom.mk' (F.res12_1 i j k) (F.res12_1_add i j k)) x y
@[simp] lemma Fa_res12_1_neg {I : Type} (F : EquivAddCech I) (i j k : I) : ∀ x, F.res12_1 i j k (-x) = -F.res12_1 i j k x := fun x => map_neg (AddMonoidHom.mk' (F.res12_1 i j k) (F.res12_1_add i j k)) x
@[simp] lemma Fa_res12_1_zero {I : Type} (F : EquivAddCech I) (i j k : I) : F.res12_1 i j k 0 = 0 := map_zero (AddMonoidHom.mk' (F.res12_1 i j k) (F.res12_1_add i j k))
@[simp] lemma Fa_res12_2_sub {I : Type} (F : EquivAddCech I) (i j k : I) : ∀ x y, F.res12_2 i j k (x - y) = F.res12_2 i j k x - F.res12_2 i j k y := fun x y => map_sub (AddMonoidHom.mk' (F.res12_2 i j k) (F.res12_2_add i j k)) x y
@[simp] lemma Fa_res12_2_neg {I : Type} (F : EquivAddCech I) (i j k : I) : ∀ x, F.res12_2 i j k (-x) = -F.res12_2 i j k x := fun x => map_neg (AddMonoidHom.mk' (F.res12_2 i j k) (F.res12_2_add i j k)) x
@[simp] lemma Fa_res12_2_zero {I : Type} (F : EquivAddCech I) (i j k : I) : F.res12_2 i j k 0 = 0 := map_zero (AddMonoidHom.mk' (F.res12_2 i j k) (F.res12_2_add i j k))
@[simp] lemma Fa_res23_0_sub {I : Type} (F : EquivAddCech I) (i j k l : I) : ∀ x y, F.res23_0 i j k l (x - y) = F.res23_0 i j k l x - F.res23_0 i j k l y := fun x y => map_sub (AddMonoidHom.mk' (F.res23_0 i j k l) (F.res23_0_add i j k l)) x y
@[simp] lemma Fa_res23_0_neg {I : Type} (F : EquivAddCech I) (i j k l : I) : ∀ x, F.res23_0 i j k l (-x) = -F.res23_0 i j k l x := fun x => map_neg (AddMonoidHom.mk' (F.res23_0 i j k l) (F.res23_0_add i j k l)) x
@[simp] lemma Fa_res23_0_zero {I : Type} (F : EquivAddCech I) (i j k l : I) : F.res23_0 i j k l 0 = 0 := map_zero (AddMonoidHom.mk' (F.res23_0 i j k l) (F.res23_0_add i j k l))
@[simp] lemma Fa_res23_1_sub {I : Type} (F : EquivAddCech I) (i j k l : I) : ∀ x y, F.res23_1 i j k l (x - y) = F.res23_1 i j k l x - F.res23_1 i j k l y := fun x y => map_sub (AddMonoidHom.mk' (F.res23_1 i j k l) (F.res23_1_add i j k l)) x y
@[simp] lemma Fa_res23_1_neg {I : Type} (F : EquivAddCech I) (i j k l : I) : ∀ x, F.res23_1 i j k l (-x) = -F.res23_1 i j k l x := fun x => map_neg (AddMonoidHom.mk' (F.res23_1 i j k l) (F.res23_1_add i j k l)) x
@[simp] lemma Fa_res23_1_zero {I : Type} (F : EquivAddCech I) (i j k l : I) : F.res23_1 i j k l 0 = 0 := map_zero (AddMonoidHom.mk' (F.res23_1 i j k l) (F.res23_1_add i j k l))
@[simp] lemma Fa_res23_2_sub {I : Type} (F : EquivAddCech I) (i j k l : I) : ∀ x y, F.res23_2 i j k l (x - y) = F.res23_2 i j k l x - F.res23_2 i j k l y := fun x y => map_sub (AddMonoidHom.mk' (F.res23_2 i j k l) (F.res23_2_add i j k l)) x y
@[simp] lemma Fa_res23_2_neg {I : Type} (F : EquivAddCech I) (i j k l : I) : ∀ x, F.res23_2 i j k l (-x) = -F.res23_2 i j k l x := fun x => map_neg (AddMonoidHom.mk' (F.res23_2 i j k l) (F.res23_2_add i j k l)) x
@[simp] lemma Fa_res23_2_zero {I : Type} (F : EquivAddCech I) (i j k l : I) : F.res23_2 i j k l 0 = 0 := map_zero (AddMonoidHom.mk' (F.res23_2 i j k l) (F.res23_2_add i j k l))
@[simp] lemma Fa_res23_3_sub {I : Type} (F : EquivAddCech I) (i j k l : I) : ∀ x y, F.res23_3 i j k l (x - y) = F.res23_3 i j k l x - F.res23_3 i j k l y := fun x y => map_sub (AddMonoidHom.mk' (F.res23_3 i j k l) (F.res23_3_add i j k l)) x y
@[simp] lemma Fa_res23_3_neg {I : Type} (F : EquivAddCech I) (i j k l : I) : ∀ x, F.res23_3 i j k l (-x) = -F.res23_3 i j k l x := fun x => map_neg (AddMonoidHom.mk' (F.res23_3 i j k l) (F.res23_3_add i j k l)) x
@[simp] lemma Fa_res23_3_zero {I : Type} (F : EquivAddCech I) (i j k l : I) : F.res23_3 i j k l 0 = 0 := map_zero (AddMonoidHom.mk' (F.res23_3 i j k l) (F.res23_3_add i j k l))
@[simp] lemma Fa_tau0_sub {I : Type} (F : EquivAddCech I) (i : I) : ∀ x y, F.tau0 i (x - y) = F.tau0 i x - F.tau0 i y := fun x y => map_sub (AddMonoidHom.mk' (F.tau0 i) (F.tau0_add i)) x y
@[simp] lemma Fa_tau0_neg {I : Type} (F : EquivAddCech I) (i : I) : ∀ x, F.tau0 i (-x) = -F.tau0 i x := fun x => map_neg (AddMonoidHom.mk' (F.tau0 i) (F.tau0_add i)) x
@[simp] lemma Fa_tau0_zero {I : Type} (F : EquivAddCech I) (i : I) : F.tau0 i 0 = 0 := map_zero (AddMonoidHom.mk' (F.tau0 i) (F.tau0_add i))
@[simp] lemma Fa_tau1_sub {I : Type} (F : EquivAddCech I) (i j : I) : ∀ x y, F.tau1 i j (x - y) = F.tau1 i j x - F.tau1 i j y := fun x y => map_sub (AddMonoidHom.mk' (F.tau1 i j) (F.tau1_add i j)) x y
@[simp] lemma Fa_tau1_neg {I : Type} (F : EquivAddCech I) (i j : I) : ∀ x, F.tau1 i j (-x) = -F.tau1 i j x := fun x => map_neg (AddMonoidHom.mk' (F.tau1 i j) (F.tau1_add i j)) x
@[simp] lemma Fa_tau1_zero {I : Type} (F : EquivAddCech I) (i j : I) : F.tau1 i j 0 = 0 := map_zero (AddMonoidHom.mk' (F.tau1 i j) (F.tau1_add i j))
@[simp] lemma Fa_tau2_sub {I : Type} (F : EquivAddCech I) (i j k : I) : ∀ x y, F.tau2 i j k (x - y) = F.tau2 i j k x - F.tau2 i j k y := fun x y => map_sub (AddMonoidHom.mk' (F.tau2 i j k) (F.tau2_add i j k)) x y
@[simp] lemma Fa_tau2_neg {I : Type} (F : EquivAddCech I) (i j k : I) : ∀ x, F.tau2 i j k (-x) = -F.tau2 i j k x := fun x => map_neg (AddMonoidHom.mk' (F.tau2 i j k) (F.tau2_add i j k)) x
@[simp] lemma Fa_tau2_zero {I : Type} (F : EquivAddCech I) (i j k : I) : F.tau2 i j k 0 = 0 := map_zero (AddMonoidHom.mk' (F.tau2 i j k) (F.tau2_add i j k))
@[simp] lemma Fa_tau3_sub {I : Type} (F : EquivAddCech I) (i j k l : I) : ∀ x y, F.tau3 i j k l (x - y) = F.tau3 i j k l x - F.tau3 i j k l y := fun x y => map_sub (AddMonoidHom.mk' (F.tau3 i j k l) (F.tau3_add i j k l)) x y
@[simp] lemma Fa_tau3_neg {I : Type} (F : EquivAddCech I) (i j k l : I) : ∀ x, F.tau3 i j k l (-x) = -F.tau3 i j k l x := fun x => map_neg (AddMonoidHom.mk' (F.tau3 i j k l) (F.tau3_add i j k l)) x
@[simp] lemma Fa_tau3_zero {I : Type} (F : EquivAddCech I) (i j k l : I) : F.tau3 i j k l 0 = 0 := map_zero (AddMonoidHom.mk' (F.tau3 i j k l) (F.tau3_add i j k l))
@[simp] lemma Gm_res01_0_inv {I : Type} (G : EquivMulCech I) (i j : I) : ∀ x, G.res01_0 i j x⁻¹ = (G.res01_0 i j x)⁻¹ := fun x => map_inv (MonoidHom.mk' (G.res01_0 i j) (G.res01_0_mul i j)) x
@[simp] lemma Gm_res01_0_one {I : Type} (G : EquivMulCech I) (i j : I) : G.res01_0 i j 1 = 1 := map_one (MonoidHom.mk' (G.res01_0 i j) (G.res01_0_mul i j))
@[simp] lemma Gm_res01_1_inv {I : Type} (G : EquivMulCech I) (i j : I) : ∀ x, G.res01_1 i j x⁻¹ = (G.res01_1 i j x)⁻¹ := fun x => map_inv (MonoidHom.mk' (G.res01_1 i j) (G.res01_1_mul i j)) x
@[simp] lemma Gm_res01_1_one {I : Type} (G : EquivMulCech I) (i j : I) : G.res01_1 i j 1 = 1 := map_one (MonoidHom.mk' (G.res01_1 i j) (G.res01_1_mul i j))
@[simp] lemma Gm_res12_0_inv {I : Type} (G : EquivMulCech I) (i j k : I) : ∀ x, G.res12_0 i j k x⁻¹ = (G.res12_0 i j k x)⁻¹ := fun x => map_inv (MonoidHom.mk' (G.res12_0 i j k) (G.res12_0_mul i j k)) x
@[simp] lemma Gm_res12_0_one {I : Type} (G : EquivMulCech I) (i j k : I) : G.res12_0 i j k 1 = 1 := map_one (MonoidHom.mk' (G.res12_0 i j k) (G.res12_0_mul i j k))
@[simp] lemma Gm_res12_1_inv {I : Type} (G : EquivMulCech I) (i j k : I) : ∀ x, G.res12_1 i j k x⁻¹ = (G.res12_1 i j k x)⁻¹ := fun x => map_inv (MonoidHom.mk' (G.res12_1 i j k) (G.res12_1_mul i j k)) x
@[simp] lemma Gm_res12_1_one {I : Type} (G : EquivMulCech I) (i j k : I) : G.res12_1 i j k 1 = 1 := map_one (MonoidHom.mk' (G.res12_1 i j k) (G.res12_1_mul i j k))
@[simp] lemma Gm_res12_2_inv {I : Type} (G : EquivMulCech I) (i j k : I) : ∀ x, G.res12_2 i j k x⁻¹ = (G.res12_2 i j k x)⁻¹ := fun x => map_inv (MonoidHom.mk' (G.res12_2 i j k) (G.res12_2_mul i j k)) x
@[simp] lemma Gm_res12_2_one {I : Type} (G : EquivMulCech I) (i j k : I) : G.res12_2 i j k 1 = 1 := map_one (MonoidHom.mk' (G.res12_2 i j k) (G.res12_2_mul i j k))
@[simp] lemma Gm_tau0_inv {I : Type} (G : EquivMulCech I) (i : I) : ∀ x, G.tau0 i x⁻¹ = (G.tau0 i x)⁻¹ := fun x => map_inv (MonoidHom.mk' (G.tau0 i) (G.tau0_mul i)) x
@[simp] lemma Gm_tau0_one {I : Type} (G : EquivMulCech I) (i : I) : G.tau0 i 1 = 1 := map_one (MonoidHom.mk' (G.tau0 i) (G.tau0_mul i))
@[simp] lemma Gm_tau1_inv {I : Type} (G : EquivMulCech I) (i j : I) : ∀ x, G.tau1 i j x⁻¹ = (G.tau1 i j x)⁻¹ := fun x => map_inv (MonoidHom.mk' (G.tau1 i j) (G.tau1_mul i j)) x
@[simp] lemma Gm_tau1_one {I : Type} (G : EquivMulCech I) (i j : I) : G.tau1 i j 1 = 1 := map_one (MonoidHom.mk' (G.tau1 i j) (G.tau1_mul i j))
@[simp] lemma Gm_tau2_inv {I : Type} (G : EquivMulCech I) (i j k : I) : ∀ x, G.tau2 i j k x⁻¹ = (G.tau2 i j k x)⁻¹ := fun x => map_inv (MonoidHom.mk' (G.tau2 i j k) (G.tau2_mul i j k)) x
@[simp] lemma Gm_tau2_one {I : Type} (G : EquivMulCech I) (i j k : I) : G.tau2 i j k 1 = 1 := map_one (MonoidHom.mk' (G.tau2 i j k) (G.tau2_mul i j k))
@[simp] lemma Si_iota0_sub {I : Type} (S : EquivExpCechSystem I) (i : I) : ∀ x y, S.iota0 i (x - y) = S.iota0 i x - S.iota0 i y := fun x y => map_sub (AddMonoidHom.mk' (S.iota0 i) (S.iota0_add i)) x y
@[simp] lemma Si_iota0_neg {I : Type} (S : EquivExpCechSystem I) (i : I) : ∀ x, S.iota0 i (-x) = -S.iota0 i x := fun x => map_neg (AddMonoidHom.mk' (S.iota0 i) (S.iota0_add i)) x
@[simp] lemma Si_iota0_zero {I : Type} (S : EquivExpCechSystem I) (i : I) : S.iota0 i 0 = 0 := map_zero (AddMonoidHom.mk' (S.iota0 i) (S.iota0_add i))
@[simp] lemma Si_iota1_sub {I : Type} (S : EquivExpCechSystem I) (i j : I) : ∀ x y, S.iota1 i j (x - y) = S.iota1 i j x - S.iota1 i j y := fun x y => map_sub (AddMonoidHom.mk' (S.iota1 i j) (S.iota1_add i j)) x y
@[simp] lemma Si_iota1_neg {I : Type} (S : EquivExpCechSystem I) (i j : I) : ∀ x, S.iota1 i j (-x) = -S.iota1 i j x := fun x => map_neg (AddMonoidHom.mk' (S.iota1 i j) (S.iota1_add i j)) x
@[simp] lemma Si_iota1_zero {I : Type} (S : EquivExpCechSystem I) (i j : I) : S.iota1 i j 0 = 0 := map_zero (AddMonoidHom.mk' (S.iota1 i j) (S.iota1_add i j))
@[simp] lemma Si_iota2_sub {I : Type} (S : EquivExpCechSystem I) (i j k : I) : ∀ x y, S.iota2 i j k (x - y) = S.iota2 i j k x - S.iota2 i j k y := fun x y => map_sub (AddMonoidHom.mk' (S.iota2 i j k) (S.iota2_add i j k)) x y
@[simp] lemma Si_iota2_neg {I : Type} (S : EquivExpCechSystem I) (i j k : I) : ∀ x, S.iota2 i j k (-x) = -S.iota2 i j k x := fun x => map_neg (AddMonoidHom.mk' (S.iota2 i j k) (S.iota2_add i j k)) x
@[simp] lemma Si_iota2_zero {I : Type} (S : EquivExpCechSystem I) (i j k : I) : S.iota2 i j k 0 = 0 := map_zero (AddMonoidHom.mk' (S.iota2 i j k) (S.iota2_add i j k))
@[simp] lemma Si_iota3_sub {I : Type} (S : EquivExpCechSystem I) (i j k l : I) : ∀ x y, S.iota3 i j k l (x - y) = S.iota3 i j k l x - S.iota3 i j k l y := fun x y => map_sub (AddMonoidHom.mk' (S.iota3 i j k l) (S.iota3_add i j k l)) x y
@[simp] lemma Si_iota3_neg {I : Type} (S : EquivExpCechSystem I) (i j k l : I) : ∀ x, S.iota3 i j k l (-x) = -S.iota3 i j k l x := fun x => map_neg (AddMonoidHom.mk' (S.iota3 i j k l) (S.iota3_add i j k l)) x
@[simp] lemma Si_iota3_zero {I : Type} (S : EquivExpCechSystem I) (i j k l : I) : S.iota3 i j k l 0 = 0 := map_zero (AddMonoidHom.mk' (S.iota3 i j k l) (S.iota3_add i j k l))
@[simp] lemma S_exp0_sub {I : Type} (S : EquivExpCechSystem I) (i : I) : ∀ x y, S.exp0 i (x - y) = S.exp0 i x * (S.exp0 i y)⁻¹ := fun x y => e_sub (S.exp0_add i) x y
@[simp] lemma S_exp0_neg {I : Type} (S : EquivExpCechSystem I) (i : I) : ∀ x, S.exp0 i (-x) = (S.exp0 i x)⁻¹ := fun x => e_neg (S.exp0_add i) x
@[simp] lemma S_exp0_zero {I : Type} (S : EquivExpCechSystem I) (i : I) : S.exp0 i 0 = 1 := e_zero (S.exp0_add i)
@[simp] lemma S_exp1_sub {I : Type} (S : EquivExpCechSystem I) (i j : I) : ∀ x y, S.exp1 i j (x - y) = S.exp1 i j x * (S.exp1 i j y)⁻¹ := fun x y => e_sub (S.exp1_add i j) x y
@[simp] lemma S_exp1_neg {I : Type} (S : EquivExpCechSystem I) (i j : I) : ∀ x, S.exp1 i j (-x) = (S.exp1 i j x)⁻¹ := fun x => e_neg (S.exp1_add i j) x
@[simp] lemma S_exp1_zero {I : Type} (S : EquivExpCechSystem I) (i j : I) : S.exp1 i j 0 = 1 := e_zero (S.exp1_add i j)
@[simp] lemma S_exp2_sub {I : Type} (S : EquivExpCechSystem I) (i j k : I) : ∀ x y, S.exp2 i j k (x - y) = S.exp2 i j k x * (S.exp2 i j k y)⁻¹ := fun x y => e_sub (S.exp2_add i j k) x y
@[simp] lemma S_exp2_neg {I : Type} (S : EquivExpCechSystem I) (i j k : I) : ∀ x, S.exp2 i j k (-x) = (S.exp2 i j k x)⁻¹ := fun x => e_neg (S.exp2_add i j k) x
@[simp] lemma S_exp2_zero {I : Type} (S : EquivExpCechSystem I) (i j k : I) : S.exp2 i j k 0 = 1 := e_zero (S.exp2_add i j k)

section Gen
variable {I : Type}


lemma dA0_add (F : EquivAddCech I) (f g : AddC0 F) (i j : I) :
    deltaAdd0 F (fun i => f i + g i) i j = deltaAdd0 F f i j + deltaAdd0 F g i j := by
  simp only [deltaAdd0, F.res01_0_add, F.res01_1_add]; abel

lemma dA1_add (F : EquivAddCech I) (a b : AddC1 F) (i j k : I) :
    deltaAdd1 F (fun i j => a i j + b i j) i j k = deltaAdd1 F a i j k + deltaAdd1 F b i j k := by
  simp only [deltaAdd1, F.res12_0_add, F.res12_1_add, F.res12_2_add]; abel

lemma dA1_sub (F : EquivAddCech I) (a b : AddC1 F) (i j k : I) :
    deltaAdd1 F (fun i j => a i j - b i j) i j k = deltaAdd1 F a i j k - deltaAdd1 F b i j k := by
  simp only [deltaAdd1, Fa_res12_0_sub, Fa_res12_1_sub, Fa_res12_2_sub]; abel

lemma dA2_add (F : EquivAddCech I) (a b : AddC2 F) (i j k l : I) :
    deltaAdd2 F (fun i j k => a i j k + b i j k) i j k l =
      deltaAdd2 F a i j k l + deltaAdd2 F b i j k l := by
  simp only [deltaAdd2, F.res23_0_add, F.res23_1_add, F.res23_2_add, F.res23_3_add]; abel

lemma dA1_tau (F : EquivAddCech I) (a : AddC1 F) (i j k : I) :
    F.tau2 i j k (deltaAdd1 F a i j k) = deltaAdd1 F (fun i j => F.tau1 i j (a i j)) i j k := by
  simp only [deltaAdd1, F.tau2_add, Fa_tau2_sub, F.tau_res12_0, F.tau_res12_1, F.tau_res12_2]

lemma dA2_tau (F : EquivAddCech I) (a : AddC2 F) (i j k l : I) :
    F.tau3 i j k l (deltaAdd2 F a i j k l) =
      deltaAdd2 F (fun i j k => F.tau2 i j k (a i j k)) i j k l := by
  simp only [deltaAdd2, F.tau3_add, Fa_tau3_sub, F.tau_res23_0, F.tau_res23_1, F.tau_res23_2,
    F.tau_res23_3]

lemma dd0 (F : EquivAddCech I) (f : AddC0 F) (i j k : I) :
    deltaAdd1 F (deltaAdd0 F f) i j k = 0 := by
  simp only [deltaAdd1, deltaAdd0, Fa_res12_0_sub, Fa_res12_1_sub, Fa_res12_2_sub,
    F.compat02_0, F.compat02_1, F.compat02_2]
  abel

lemma dM0_mul (G : EquivMulCech I) (f g : MulC0 G) (i j : I) :
    deltaMul0 G (fun i => f i * g i) i j = deltaMul0 G f i j * deltaMul0 G g i j := by
  simp only [deltaMul0, G.res01_0_mul, G.res01_1_mul, mul_inv]
  ac_rfl

lemma dM1_mul (G : EquivMulCech I) (f g : MulC1 G) (i j k : I) :
    deltaMul1 G (fun i j => f i j * g i j) i j k = deltaMul1 G f i j k * deltaMul1 G g i j k := by
  simp only [deltaMul1, G.res12_0_mul, G.res12_1_mul, G.res12_2_mul, mul_inv]
  ac_rfl

lemma dM0_tau (G : EquivMulCech I) (h : MulC0 G) (i j : I) :
    G.tau1 i j (deltaMul0 G h i j) = deltaMul0 G (fun i => G.tau0 i (h i)) i j := by
  simp only [deltaMul0, G.tau1_mul, Gm_tau1_inv, G.tau_res01_0, G.tau_res01_1]

lemma dM1_tau (G : EquivMulCech I) (g : MulC1 G) (i j k : I) :
    G.tau2 i j k (deltaMul1 G g i j k) = deltaMul1 G (fun i j => G.tau1 i j (g i j)) i j k := by
  simp only [deltaMul1, G.tau2_mul, Gm_tau2_inv, G.tau_res12_0, G.tau_res12_1, G.tau_res12_2]

variable (S : EquivExpCechSystem I)

lemma exp_dA0 (f : AddC0 S.A) (i j : I) :
    S.exp1 i j (deltaAdd0 S.A f i j) = deltaMul0 S.M (fun i => S.exp0 i (f i)) i j := by
  simp only [deltaAdd0, S_exp1_sub, S.exp_res01_0, S.exp_res01_1, deltaMul0]

lemma exp_dA1 (a : AddC1 S.A) (i j k : I) :
    S.exp2 i j k (deltaAdd1 S.A a i j k) = deltaMul1 S.M (fun i j => S.exp1 i j (a i j)) i j k := by
  simp only [deltaAdd1, S.exp2_add, S_exp2_sub, S.exp_res12_0, S.exp_res12_1, S.exp_res12_2,
    deltaMul1]

lemma iota_dZ1 (b : AddC1 S.Z) (i j k : I) :
    S.iota2 i j k (deltaAdd1 S.Z b i j k) = deltaAdd1 S.A (fun i j => S.iota1 i j (b i j)) i j k := by
  simp only [deltaAdd1, S.iota2_add, Si_iota2_sub, S.iota_res12_0, S.iota_res12_1,
    S.iota_res12_2]

lemma iota_dZ2 (c : AddC2 S.Z) (i j k l : I) :
    S.iota3 i j k l (deltaAdd2 S.Z c i j k l) =
      deltaAdd2 S.A (fun i j k => S.iota2 i j k (c i j k)) i j k l := by
  simp only [deltaAdd2, S.iota3_add, Si_iota3_sub, S.iota_res23_0, S.iota_res23_1,
    S.iota_res23_2, S.iota_res23_3]

end Gen

section Main1
variable {I : Type} (S : EquivExpCechSystem I)

lemma normInv (g : MulC1 S.M) : IsInvMul1 S.M (norm1 S g) := by
  intro i j
  simp only [norm1, S.M.tau1_mul, S.M.tau1_invol]
  exact mul_comm _ _

lemma transInv (c : AddC2 S.Z) : IsInvAdd2 S.Z (transfer2 S c) := by
  intro i j k
  simp only [transfer2, S.Z.tau2_add, S.Z.tau2_invol]
  exact add_comm _ _

lemma normCoc (g : MulC1 S.M) (hg : IsMulCocycle1 S.M g) : IsMulCocycle1 S.M (norm1 S g) := by
  intro i j k
  show deltaMul1 S.M (fun i j => g i j * S.M.tau1 i j (g i j)) i j k = 1
  rw [dM1_mul, ← dM1_tau, hg, Gm_tau2_one, mul_one]

lemma transCoc (c : AddC2 S.Z) (hc : IsAddCocycle2 S.Z c) : IsAddCocycle2 S.Z (transfer2 S c) := by
  intro i j k l
  show deltaAdd2 S.Z (fun i j k => c i j k + S.Z.tau2 i j k (c i j k)) i j k l = 0
  rw [dA2_add, ← dA2_tau, hc, Fa_tau3_zero, add_zero]

lemma normCoh (g₁ g₂ : MulC1 S.M) (h : MulCohom1 S.M g₁ g₂) :
    MulCohom1Inv S.M (norm1 S g₁) (norm1 S g₂) := by
  obtain ⟨h, hh⟩ := h
  refine ⟨fun i => h i * S.M.tau0 i (h i), ?_, ?_⟩
  · intro i
    simp only [S.M.tau0_mul, S.M.tau0_invol]
    exact mul_comm _ _
  · intro i j
    simp only [norm1, hh i j, S.M.tau1_mul]
    rw [dM0_mul, ← dM0_tau]
    ac_rfl

lemma transCoh (c₁ c₂ : AddC2 S.Z) (h : AddCohom2 S.Z c₁ c₂) :
    AddCohom2Inv S.Z (transfer2 S c₁) (transfer2 S c₂) := by
  obtain ⟨b, hb⟩ := h
  refine ⟨fun i j => b i j + S.Z.tau1 i j (b i j), ?_, ?_⟩
  · intro i j
    simp only [S.Z.tau1_add, S.Z.tau1_invol]
    exact add_comm _ _
  · intro i j k
    simp only [transfer2, hb i j k, S.Z.tau2_add]
    rw [dA1_add, ← dA1_tau]
    abel

lemma eulerWD (g₁ g₂ : MulC1 S.M) (c₁ c₂ : AddC2 S.Z) (h : MulCohom1 S.M g₁ g₂)
    (h₁ : IsEulerClass S g₁ c₁) (h₂ : IsEulerClass S g₂ c₂) : AddCohom2 S.Z c₁ c₂ := by
  obtain ⟨h, hh⟩ := h
  obtain ⟨a₁, ha₁, hc₁⟩ := h₁
  obtain ⟨a₂, ha₂, hc₂⟩ := h₂
  choose f hf using fun i => S.exp0_surj i (h i)
  have key : ∀ i j, S.exp1 i j (a₁ i j - a₂ i j - deltaAdd0 S.A f i j) = 1 := by
    intro i j
    rw [S_exp1_sub, S_exp1_sub, exp_dA0, ha₁, ha₂, hh i j]
    simp only [hf]
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul, mul_comm]
  choose b hb using fun i j => S.exact1 i j _ (key i j)
  refine ⟨b, fun i j k => S.iota2_inj i j k _ _ ?_⟩
  rw [S.iota2_add, iota_dZ1, hc₁, hc₂]
  simp only [hb]
  rw [dA1_sub, dA1_sub, dd0]
  abel

lemma eulerAdd (g₁ g₂ : MulC1 S.M) (c₁ c₂ : AddC2 S.Z)
    (h₁ : IsEulerClass S g₁ c₁) (h₂ : IsEulerClass S g₂ c₂) :
    IsEulerClass S (mulC1 g₁ g₂) (addC2 c₁ c₂) := by
  obtain ⟨a₁, ha₁, hc₁⟩ := h₁
  obtain ⟨a₂, ha₂, hc₂⟩ := h₂
  refine ⟨fun i j => a₁ i j + a₂ i j, fun i j => ?_, fun i j k => ?_⟩
  · simp only [S.exp1_add, ha₁, ha₂, mulC1]
  · simp only [addC2, S.iota2_add, hc₁, hc₂]
    rw [dA1_add]

lemma eulerInvUniq (g : MulC1 S.M) (c₁ c₂ : AddC2 S.Z)
    (h₁ : IsEulerClassInv S g c₁) (h₂ : IsEulerClassInv S g c₂) : AddCohom2Inv S.Z c₁ c₂ := by
  obtain ⟨a₁, hi₁, ha₁, hc₁⟩ := h₁
  obtain ⟨a₂, hi₂, ha₂, hc₂⟩ := h₂
  have key : ∀ i j, S.exp1 i j (a₁ i j - a₂ i j) = 1 := by
    intro i j
    rw [S_exp1_sub, ha₁, ha₂, mul_inv_cancel]
  choose b hb using fun i j => S.exact1 i j _ (key i j)
  refine ⟨b, fun i j => S.iota1_inj i j _ _ ?_, fun i j k => S.iota2_inj i j k _ _ ?_⟩
  · rw [S.iota1_tau, hb, Fa_tau1_sub, hi₁, hi₂]
  · rw [S.iota2_add, iota_dZ1, hc₁, hc₂]
    simp only [hb]
    rw [dA1_sub]
    abel

lemma eulerComm (g : MulC1 S.M) (c : AddC2 S.Z) (h : IsEulerClass S g c) :
    IsEulerClassInv S (norm1 S g) (transfer2 S c) := by
  obtain ⟨a, ha, hc⟩ := h
  refine ⟨fun i j => a i j + S.A.tau1 i j (a i j), ?_, ?_, ?_⟩
  · intro i j
    simp only [S.A.tau1_add, S.A.tau1_invol]
    exact add_comm _ _
  · intro i j
    simp only [S.exp1_add, S.exp1_tau, ha, norm1]
  · intro i j k
    simp only [transfer2, S.iota2_add, S.iota2_tau, hc]
    rw [dA1_add, dA1_tau]

end Main1

section Main3
variable {I : Type} (S : EquivExpCechSystem I)

lemma ecInj (hA : IsAcyclic12 S.A) (g : MulC1 S.M) (c : AddC2 S.Z)
    (h : IsEulerClass S g c) (hc : IsAddCoboundary2 S.Z c) : IsMulCoboundary1 S.M g := by
  obtain ⟨a, ha, hac⟩ := h
  obtain ⟨b, hb⟩ := hc
  have hcoc : IsAddCocycle1 S.A (fun i j => a i j - S.iota1 i j (b i j)) := by
    intro i j k
    rw [dA1_sub, ← iota_dZ1, ← hb, hac, sub_self]
  obtain ⟨f, hf⟩ := hA.1 _ hcoc
  refine ⟨fun i => S.exp0 i (f i), fun i j => ?_⟩
  have e : a i j = deltaAdd0 S.A f i j + S.iota1 i j (b i j) := by
    have hfij := hf i j
    try simp only at hfij
    rw [← hfij]; abel
  rw [← ha, e, S.exp1_add, S.exp1_iota, mul_one, exp_dA0]

lemma ecSurj (hA : IsAcyclic12 S.A) (c : AddC2 S.Z) (hc : IsAddCocycle2 S.Z c) :
    ∃ g, IsMulCocycle1 S.M g ∧ IsEulerClass S g c := by
  have hcoc : IsAddCocycle2 S.A (fun i j k => S.iota2 i j k (c i j k)) := by
    intro i j k l
    rw [← iota_dZ2, hc, Si_iota3_zero]
  obtain ⟨a, ha⟩ := hA.2 _ hcoc
  refine ⟨fun i j => S.exp1 i j (a i j), fun i j k => ?_, a, fun i j => rfl, ha⟩
  rw [← exp_dA1, ← ha, S.exp2_iota]

lemma ecInjInv (hA : IsAcyclic12Inv S.A) (g : MulC1 S.M) (c : AddC2 S.Z)
    (h : IsEulerClassInv S g c) (hc : IsAddCoboundary2Inv S.Z c) : IsMulCoboundary1Inv S.M g := by
  obtain ⟨a, hai, ha, hac⟩ := h
  obtain ⟨b, hbi, hb⟩ := hc
  have hcoc : IsAddCocycle1 S.A (fun i j => a i j - S.iota1 i j (b i j)) := by
    intro i j k
    rw [dA1_sub, ← iota_dZ1, ← hb, hac, sub_self]
  have hinv : IsInvAdd1 S.A (fun i j => a i j - S.iota1 i j (b i j)) := by
    intro i j
    simp only [Fa_tau1_sub, hai i j, ← S.iota1_tau, hbi i j]
  obtain ⟨f, hfi, hf⟩ := hA.1 _ hinv hcoc
  refine ⟨fun i => S.exp0 i (f i), fun i => ?_, fun i j => ?_⟩
  · simp only [← S.exp0_tau, hfi i]
  have e : a i j = deltaAdd0 S.A f i j + S.iota1 i j (b i j) := by
    have hfij := hf i j
    try simp only at hfij
    rw [← hfij]; abel
  rw [← ha, e, S.exp1_add, S.exp1_iota, mul_one, exp_dA0]

lemma ecSurjInv (hA : IsAcyclic12Inv S.A) (c : AddC2 S.Z) (hci : IsInvAdd2 S.Z c)
    (hc : IsAddCocycle2 S.Z c) :
    ∃ g, IsInvMul1 S.M g ∧ IsMulCocycle1 S.M g ∧ IsEulerClassInv S g c := by
  have hcoc : IsAddCocycle2 S.A (fun i j k => S.iota2 i j k (c i j k)) := by
    intro i j k l
    rw [← iota_dZ2, hc, Si_iota3_zero]
  have hinv : IsInvAdd2 S.A (fun i j k => S.iota2 i j k (c i j k)) := by
    intro i j k
    simp only [← S.iota2_tau, hci i j k]
  obtain ⟨a, hai, ha⟩ := hA.2 _ hinv hcoc
  refine ⟨fun i j => S.exp1 i j (a i j), fun i j => ?_, fun i j k => ?_, a, hai, fun i j => rfl, ha⟩
  · simp only [← S.exp1_tau, hai i j]
  · rw [← exp_dA1, ← ha, S.exp2_iota]

lemma normUniq (hA : IsAcyclic12Inv S.A) (g g' : MulC1 S.M) (c c' : AddC2 S.Z)
    (h : IsEulerClass S g c) (_hg' : IsInvMul1 S.M g') (h' : IsEulerClassInv S g' c')
    (hcc : AddCohom2Inv S.Z c' (transfer2 S c)) : MulCohom1Inv S.M g' (norm1 S g) := by
  obtain ⟨a₂, hi₂, ha₂, hc₂⟩ := eulerComm S g c h
  obtain ⟨a', hi', ha', hc'⟩ := h'
  obtain ⟨b, hbi, hb⟩ := hcc
  have hcoc : IsAddCocycle1 S.A (fun i j => a' i j - a₂ i j - S.iota1 i j (b i j)) := by
    intro i j k
    rw [dA1_sub, dA1_sub, ← iota_dZ1, ← hc', ← hc₂, hb, S.iota2_add]
    abel
  have hinv : IsInvAdd1 S.A (fun i j => a' i j - a₂ i j - S.iota1 i j (b i j)) := by
    intro i j
    simp only [Fa_tau1_sub, hi' i j, hi₂ i j, ← S.iota1_tau, hbi i j]
  obtain ⟨f, hfi, hf⟩ := hA.1 _ hinv hcoc
  refine ⟨fun i => S.exp0 i (f i), fun i => ?_, fun i j => ?_⟩
  · simp only [← S.exp0_tau, hfi i]
  have e : a' i j = a₂ i j + S.iota1 i j (b i j) + deltaAdd0 S.A f i j := by
    have hfij := hf i j
    try simp only at hfij
    rw [← hfij]; abel
  rw [← ha', e, S.exp1_add, S.exp1_add, S.exp1_iota, mul_one, exp_dA0, ha₂]

end Main3

section Wit

/-- the coefficient system -/
def Zw : EquivAddCech (Fin 4) where
  F0 := fun _ => Unit
  F1 := fun _ _ => Unit
  F2 := fun _ _ _ => ℤ × ℤ
  F3 := fun _ _ _ _ => Unit
  inst0 := fun _ => inferInstanceAs (AddCommGroup Unit)
  inst1 := fun _ _ => inferInstanceAs (AddCommGroup Unit)
  inst2 := fun _ _ _ => inferInstanceAs (AddCommGroup (ℤ × ℤ))
  inst3 := fun _ _ _ _ => inferInstanceAs (AddCommGroup Unit)
  res01_0 := fun _ _ _ => ()
  res01_1 := fun _ _ _ => ()
  res12_0 := fun _ _ _ _ => (0 : ℤ × ℤ)
  res12_1 := fun _ _ _ _ => (0 : ℤ × ℤ)
  res12_2 := fun _ _ _ _ => (0 : ℤ × ℤ)
  res23_0 := fun _ _ _ _ _ => ()
  res23_1 := fun _ _ _ _ _ => ()
  res23_2 := fun _ _ _ _ _ => ()
  res23_3 := fun _ _ _ _ _ => ()
  res01_0_add := fun _ _ _ _ => rfl
  res01_1_add := fun _ _ _ _ => rfl
  res12_0_add := fun _ _ _ _ _ => (add_zero (0 : ℤ × ℤ)).symm
  res12_1_add := fun _ _ _ _ _ => (add_zero (0 : ℤ × ℤ)).symm
  res12_2_add := fun _ _ _ _ _ => (add_zero (0 : ℤ × ℤ)).symm
  res23_0_add := fun _ _ _ _ _ _ => rfl
  res23_1_add := fun _ _ _ _ _ _ => rfl
  res23_2_add := fun _ _ _ _ _ _ => rfl
  res23_3_add := fun _ _ _ _ _ _ => rfl
  compat02_0 := fun _ _ _ _ => rfl
  compat02_1 := fun _ _ _ _ => rfl
  compat02_2 := fun _ _ _ _ => rfl
  compat13_0 := fun _ _ _ _ _ => rfl
  compat13_1 := fun _ _ _ _ _ => rfl
  compat13_2 := fun _ _ _ _ _ => rfl
  compat13_3 := fun _ _ _ _ _ => rfl
  compat13_4 := fun _ _ _ _ _ => rfl
  compat13_5 := fun _ _ _ _ _ => rfl
  tau0 := fun _ x => x
  tau1 := fun _ _ x => x
  tau2 := fun _ _ _ (x : ℤ × ℤ) => x.swap
  tau3 := fun _ _ _ _ x => x
  tau0_add := fun _ _ _ => rfl
  tau1_add := fun _ _ _ _ => rfl
  tau2_add := fun _ _ _ _ _ => rfl
  tau3_add := fun _ _ _ _ _ _ => rfl
  tau0_invol := fun _ _ => rfl
  tau1_invol := fun _ _ _ => rfl
  tau2_invol := fun _ _ _ _ => rfl
  tau3_invol := fun _ _ _ _ _ => rfl
  tau_res01_0 := fun _ _ _ => rfl
  tau_res01_1 := fun _ _ _ => rfl
  tau_res12_0 := fun _ _ _ _ => rfl
  tau_res12_1 := fun _ _ _ _ => rfl
  tau_res12_2 := fun _ _ _ _ => rfl
  tau_res23_0 := fun _ _ _ _ _ => rfl
  tau_res23_1 := fun _ _ _ _ _ => rfl
  tau_res23_2 := fun _ _ _ _ _ => rfl
  tau_res23_3 := fun _ _ _ _ _ => rfl

/-- the additive system -/
def Aw : EquivAddCech (Fin 4) where
  F0 := fun _ => Unit
  F1 := fun _ _ => Fin 4 → ℤ × ℤ
  F2 := fun _ _ _ => ℤ × ℤ
  F3 := fun _ _ _ _ => Unit
  inst0 := fun _ => inferInstanceAs (AddCommGroup Unit)
  inst1 := fun _ _ => inferInstanceAs (AddCommGroup (Fin 4 → ℤ × ℤ))
  inst2 := fun _ _ _ => inferInstanceAs (AddCommGroup (ℤ × ℤ))
  inst3 := fun _ _ _ _ => inferInstanceAs (AddCommGroup Unit)
  res01_0 := fun _ _ _ => (0 : Fin 4 → ℤ × ℤ)
  res01_1 := fun _ _ _ => (0 : Fin 4 → ℤ × ℤ)
  res12_0 := fun _ _ _ _ => (0 : ℤ × ℤ)
  res12_1 := fun _ _ _ _ => (0 : ℤ × ℤ)
  res12_2 := fun _ _ k (v : Fin 4 → ℤ × ℤ) => v k
  res23_0 := fun _ _ _ _ _ => ()
  res23_1 := fun _ _ _ _ _ => ()
  res23_2 := fun _ _ _ _ _ => ()
  res23_3 := fun _ _ _ _ _ => ()
  res01_0_add := fun _ _ _ _ => (add_zero (0 : Fin 4 → ℤ × ℤ)).symm
  res01_1_add := fun _ _ _ _ => (add_zero (0 : Fin 4 → ℤ × ℤ)).symm
  res12_0_add := fun _ _ _ _ _ => (add_zero (0 : ℤ × ℤ)).symm
  res12_1_add := fun _ _ _ _ _ => (add_zero (0 : ℤ × ℤ)).symm
  res12_2_add := fun _ _ _ _ _ => rfl
  res23_0_add := fun _ _ _ _ _ _ => rfl
  res23_1_add := fun _ _ _ _ _ _ => rfl
  res23_2_add := fun _ _ _ _ _ _ => rfl
  res23_3_add := fun _ _ _ _ _ _ => rfl
  compat02_0 := fun _ _ _ _ => rfl
  compat02_1 := fun _ _ _ _ => rfl
  compat02_2 := fun _ _ _ _ => rfl
  compat13_0 := fun _ _ _ _ _ => rfl
  compat13_1 := fun _ _ _ _ _ => rfl
  compat13_2 := fun _ _ _ _ _ => rfl
  compat13_3 := fun _ _ _ _ _ => rfl
  compat13_4 := fun _ _ _ _ _ => rfl
  compat13_5 := fun _ _ _ _ _ => rfl
  tau0 := fun _ x => x
  tau1 := fun _ _ (v : Fin 4 → ℤ × ℤ) k => (v k).swap
  tau2 := fun _ _ _ (x : ℤ × ℤ) => x.swap
  tau3 := fun _ _ _ _ x => x
  tau0_add := fun _ _ _ => rfl
  tau1_add := fun _ _ _ _ => rfl
  tau2_add := fun _ _ _ _ _ => rfl
  tau3_add := fun _ _ _ _ _ _ => rfl
  tau0_invol := fun _ _ => rfl
  tau1_invol := fun _ _ _ => rfl
  tau2_invol := fun _ _ _ _ => rfl
  tau3_invol := fun _ _ _ _ _ => rfl
  tau_res01_0 := fun _ _ _ => rfl
  tau_res01_1 := fun _ _ _ => rfl
  tau_res12_0 := fun _ _ _ _ => rfl
  tau_res12_1 := fun _ _ _ _ => rfl
  tau_res12_2 := fun _ _ _ _ => rfl
  tau_res23_0 := fun _ _ _ _ _ => rfl
  tau_res23_1 := fun _ _ _ _ _ => rfl
  tau_res23_2 := fun _ _ _ _ _ => rfl
  tau_res23_3 := fun _ _ _ _ _ => rfl

/-- the multiplicative system -/
def Mw : EquivMulCech (Fin 4) where
  G0 := fun _ => Unit
  G1 := fun _ _ => Multiplicative (Fin 4 → ℤ × ℤ)
  G2 := fun _ _ _ => Unit
  inst0 := fun _ => inferInstanceAs (CommGroup Unit)
  inst1 := fun _ _ => inferInstanceAs (CommGroup (Multiplicative (Fin 4 → ℤ × ℤ)))
  inst2 := fun _ _ _ => inferInstanceAs (CommGroup Unit)
  res01_0 := fun _ _ _ => (1 : Multiplicative (Fin 4 → ℤ × ℤ))
  res01_1 := fun _ _ _ => (1 : Multiplicative (Fin 4 → ℤ × ℤ))
  res12_0 := fun _ _ _ _ => ()
  res12_1 := fun _ _ _ _ => ()
  res12_2 := fun _ _ _ _ => ()
  res01_0_mul := fun _ _ _ _ => (mul_one (1 : Multiplicative (Fin 4 → ℤ × ℤ))).symm
  res01_1_mul := fun _ _ _ _ => (mul_one (1 : Multiplicative (Fin 4 → ℤ × ℤ))).symm
  res12_0_mul := fun _ _ _ _ _ => rfl
  res12_1_mul := fun _ _ _ _ _ => rfl
  res12_2_mul := fun _ _ _ _ _ => rfl
  compat02_0 := fun _ _ _ _ => rfl
  compat02_1 := fun _ _ _ _ => rfl
  compat02_2 := fun _ _ _ _ => rfl
  tau0 := fun _ x => x
  tau1 := fun _ _ (v : Multiplicative (Fin 4 → ℤ × ℤ)) =>
    Multiplicative.ofAdd (fun k => (Multiplicative.toAdd v k).swap)
  tau2 := fun _ _ _ x => x
  tau0_mul := fun _ _ _ => rfl
  tau1_mul := fun _ _ _ _ => rfl
  tau2_mul := fun _ _ _ _ _ => rfl
  tau0_invol := fun _ _ => rfl
  tau1_invol := fun _ _ _ => rfl
  tau2_invol := fun _ _ _ _ => rfl
  tau_res01_0 := fun _ _ _ => rfl
  tau_res01_1 := fun _ _ _ => rfl
  tau_res12_0 := fun _ _ _ _ => rfl
  tau_res12_1 := fun _ _ _ _ => rfl
  tau_res12_2 := fun _ _ _ _ => rfl

/-- the exponential system -/
def Sw : EquivExpCechSystem (Fin 4) where
  Z := Zw
  A := Aw
  M := Mw
  iota0 := fun _ _ => ()
  iota1 := fun _ _ _ => (0 : Fin 4 → ℤ × ℤ)
  iota2 := fun _ _ _ (z : ℤ × ℤ) => z
  iota3 := fun _ _ _ _ _ => ()
  iota0_add := fun _ _ _ => rfl
  iota1_add := fun _ _ _ _ => (add_zero (0 : Fin 4 → ℤ × ℤ)).symm
  iota2_add := fun _ _ _ _ _ => rfl
  iota3_add := fun _ _ _ _ _ _ => rfl
  iota1_inj := fun _ _ _ _ _ => rfl
  iota2_inj := fun _ _ _ _ _ h => h
  iota3_inj := fun _ _ _ _ _ _ _ => rfl
  iota_res01_0 := fun _ _ _ => rfl
  iota_res01_1 := fun _ _ _ => rfl
  iota_res12_0 := fun _ _ _ _ => rfl
  iota_res12_1 := fun _ _ _ _ => rfl
  iota_res12_2 := fun _ _ _ _ => rfl
  iota_res23_0 := fun _ _ _ _ _ => rfl
  iota_res23_1 := fun _ _ _ _ _ => rfl
  iota_res23_2 := fun _ _ _ _ _ => rfl
  iota_res23_3 := fun _ _ _ _ _ => rfl
  iota1_tau := fun _ _ _ => rfl
  iota2_tau := fun _ _ _ _ => rfl
  exp0 := fun _ _ => ()
  exp1 := fun _ _ (a : Fin 4 → ℤ × ℤ) => Multiplicative.ofAdd a
  exp2 := fun _ _ _ _ => ()
  exp0_add := fun _ _ _ => rfl
  exp1_add := fun _ _ _ _ => rfl
  exp2_add := fun _ _ _ _ _ => rfl
  exp_res01_0 := fun _ _ _ => rfl
  exp_res01_1 := fun _ _ _ => rfl
  exp_res12_0 := fun _ _ _ _ => rfl
  exp_res12_1 := fun _ _ _ _ => rfl
  exp_res12_2 := fun _ _ _ _ => rfl
  exp0_tau := fun _ _ => rfl
  exp1_tau := fun _ _ _ => rfl
  exp1_iota := fun _ _ _ => rfl
  exp2_iota := fun _ _ _ _ => rfl
  exact1 := fun _ _ a h => ⟨(), (h : a = 0).symm⟩
  exact2 := fun _ _ _ a _ => ⟨a, rfl⟩
  exp0_surj := fun _ _ => ⟨(), rfl⟩
  exp1_surj := fun _ _ m => ⟨Multiplicative.toAdd m, rfl⟩
  exp0_inv_surj := fun _ _ _ => ⟨(), rfl, rfl⟩
  exp1_inv_surj := fun _ _ m h => ⟨Multiplicative.toAdd m, h, rfl⟩

end Wit

section Wit2

lemma dA1w (a : AddC1 Sw.A) (i j k : Fin 4) :
    deltaAdd1 Sw.A a i j k = (show Fin 4 → ℤ × ℤ from a i j) k := by
  show (0 : ℤ × ℤ) - 0 + (show Fin 4 → ℤ × ℤ from a i j) k = _
  simp

lemma dA0w (f : AddC0 Sw.A) (i j : Fin 4) :
    deltaAdd0 Sw.A f i j = 0 := by
  show (0 : Fin 4 → ℤ × ℤ) - 0 = 0
  simp

lemma dZ1w (b : AddC1 Sw.Z) (i j k : Fin 4) :
    deltaAdd1 Sw.Z b i j k = 0 := by
  show (0 : ℤ × ℤ) - 0 + 0 = 0
  simp

/-- the witness class -/
def cw : AddC2 Sw.Z := fun i j k =>
  (if i = 0 ∧ j = 1 ∧ k = 2 then ((1, 0) : ℤ × ℤ) else 0 : ℤ × ℤ)

/-- its lift -/
def aw : AddC1 Sw.A := fun i j => (fun k => cw i j k : Fin 4 → ℤ × ℤ)

/-- the line bundle -/
def gw : MulC1 Sw.M := fun i j => (Multiplicative.ofAdd (aw i j) : Multiplicative (Fin 4 → ℤ × ℤ))

lemma acw : IsAcyclic12 Sw.A := by
  refine ⟨fun a ha => ⟨0, fun i j => ?_⟩, fun c _ => ⟨fun i j => (fun k => c i j k : Fin 4 → ℤ × ℤ),
    fun i j k => (dA1w _ i j k).symm⟩⟩
  rw [dA0w]
  exact funext fun k => (dA1w a i j k).symm.trans (ha i j k)

lemma acwInv : IsAcyclic12Inv Sw.A := by
  refine ⟨fun a _ ha => ⟨0, fun i => rfl, fun i j => ?_⟩,
    fun c hc _ => ⟨fun i j => (fun k => c i j k : Fin 4 → ℤ × ℤ), fun i j => funext fun k => hc i j k,
    fun i j k => (dA1w _ i j k).symm⟩⟩
  rw [dA0w]
  exact funext fun k => (dA1w a i j k).symm.trans (ha i j k)

lemma ecw : IsEulerClass Sw gw cw := ⟨aw, fun _ _ => rfl, fun i j k => (dA1w aw i j k).symm⟩

lemma wit : ∃ (S : EquivExpCechSystem (Fin 4)) (g : MulC1 S.M) (c : AddC2 S.Z),
      IsAcyclic12 S.A ∧
      IsAcyclic12Inv S.A ∧
      IsMulCocycle1 S.M g ∧
      IsAddCocycle2 S.Z c ∧
      IsEulerClass S g c ∧
      ¬ IsAddCoboundary2 S.Z c ∧
      ¬ AddCohom2 S.Z c (tauAdd2 S.Z c) ∧
      ¬ IsAddCoboundary2Inv S.Z (transfer2 S c) ∧
      IsEulerClassInv S (norm1 S g) (transfer2 S c) := by
  refine ⟨Sw, gw, cw, acw, acwInv, fun _ _ _ => rfl, fun _ _ _ _ => rfl, ecw, ?_, ?_, ?_,
    eulerComm Sw gw cw ecw⟩
  · rintro ⟨b, hb⟩
    have h := hb 0 1 2
    rw [dZ1w] at h
    have h1 := congrArg (fun x : ℤ × ℤ => x.1) h
    revert h1
    decide
  · rintro ⟨b, hb⟩
    have h := hb 0 1 2
    rw [dZ1w, add_zero] at h
    have h1 := congrArg (fun x : ℤ × ℤ => x.1) h
    revert h1
    decide
  · rintro ⟨b, _, hb⟩
    have h := hb 0 1 2
    rw [dZ1w] at h
    have h1 := congrArg (fun x : ℤ × ℤ => x.1) h
    revert h1
    decide

end Wit2

end OMA.S_mo_236352.Pf

open OMA.S_mo_236352 OMA.S_mo_236352.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_236352.main := by
  refine ⟨fun I S => ⟨fun g hg => ⟨normInv S g, normCoc S g hg⟩, normCoh S, fun g₁ g₂ i j => ?_,
    fun c hc => ⟨transInv S c, transCoc S c hc⟩, transCoh S, fun c₁ c₂ i j k => ?_, eulerWD S,
    eulerAdd S, fun g c h => ⟨normInv S g, transInv S c, eulerComm S g c h,
      fun c' h' => eulerInvUniq S _ _ _ h' (eulerComm S g c h)⟩⟩,
    fun I S => ⟨fun g hg => ?_, fun c hc => ?_⟩,
    fun I S hA hAi => ⟨ecInj S hA, ecSurj S hA, fun g c _ h hc => ecInjInv S hAi g c h hc,
      ecSurjInv S hAi, normUniq S hAi⟩, wit⟩
  · simp only [norm1, mulC1, S.M.tau1_mul]
    ac_rfl
  · simp only [transfer2, addC2, S.Z.tau2_add]
    abel
  · funext i j
    simp only [norm1, mulC1, hg i j]
  · funext i j k
    simp only [transfer2, addC2, hc i j k]
