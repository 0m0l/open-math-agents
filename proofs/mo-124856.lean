import OMAStatements.S_mo_124856

open OMA.S_mo_124856

namespace OMA.P_mo_124856

abbrev K := ZMod 2
abbrev G := FreeMonoid (Fin 3)
abbrev B := MonoidAlgebra K G

lemma zmod2_eq_one_of_ne_zero {c : K} (hc : c ≠ 0) : c = 1 := by
  fin_cases c
  · exact absurd rfl hc
  · rfl

lemma eq_one_of_mul_eq_one {x b : B} (hxb : x * b = 1) : b = 1 := by
  classical
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, zero_mul] at hxb
    exact zero_ne_one hxb
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, mul_zero] at hxb
    exact zero_ne_one hxb
  have hxne : x.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h
    exact hx0 (MonoidAlgebra.coeff_injective h)
  have hbne : b.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h
    exact hb0 (MonoidAlgebra.coeff_injective h)
  obtain ⟨u, hu, hu_max⟩ := Finset.exists_max_image x.coeff.support (fun w : G => w.toList.length) hxne
  obtain ⟨v, hv, hv_max⟩ := Finset.exists_max_image b.coeff.support (fun w : G => w.toList.length) hbne
  have huniq : UniqueMul x.coeff.support b.coeff.support u v := by
    intro u1 v1 hu1 hv1 heq
    have hlu : u1.toList.length ≤ u.toList.length := hu_max u1 hu1
    have hlv : v1.toList.length ≤ v.toList.length := hv_max v1 hv1
    have hlist : u1.toList ++ v1.toList = u.toList ++ v.toList := by
      simpa [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList heq
    have hlen : u1.toList.length + v1.toList.length = u.toList.length + v.toList.length := by
      simpa [List.length_append] using congrArg List.length hlist
    have hlu_eq : u1.toList.length = u.toList.length := by omega
    obtain ⟨heq1, heq2⟩ := List.append_inj hlist hlu_eq
    exact ⟨FreeMonoid.toList.injective heq1, FreeMonoid.toList.injective heq2⟩
  have hmul : (x * b).coeff (u * v) = x.coeff u * b.coeff v :=
    MonoidAlgebra.coeff_mul_mul_of_uniqueMul huniq
  have hne0 : (1 : B).coeff (u * v) ≠ 0 := by
    rw [← hxb, hmul]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hu) (Finsupp.mem_support_iff.mp hv)
  have huv1 : u * v = 1 := by
    by_contra hne
    rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (Ne.symm hne)] at hne0
    exact hne0 rfl
  have hvlen : v.toList.length = 0 := by
    have h := congrArg (fun w : G => w.toList.length) huv1
    simp only [FreeMonoid.toList_mul, List.length_append, FreeMonoid.toList_one, List.length_nil] at h
    omega
  have hv1 : v = 1 := by
    apply FreeMonoid.toList.injective
    rw [FreeMonoid.toList_one]
    exact List.eq_nil_of_length_eq_zero hvlen
  apply MonoidAlgebra.coeff_injective
  ext m
  by_cases hm : m = 1
  · subst hm
    rw [MonoidAlgebra.coeff_one_one]
    apply zmod2_eq_one_of_ne_zero
    rw [← hv1]
    exact Finsupp.mem_support_iff.mp hv
  · rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (Ne.symm hm)]
    by_contra hmc
    have hm_mem : m ∈ b.coeff.support := Finsupp.mem_support_iff.mpr hmc
    have hmlen : m.toList.length ≤ 0 := hvlen ▸ hv_max m hm_mem
    have hm1 : m = 1 := by
      apply FreeMonoid.toList.injective
      rw [FreeMonoid.toList_one]
      exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hmlen)
    exact hm hm1

abbrev V := (Bool × ℕ) →₀ K

noncomputable def w (n : ℕ) : V := Finsupp.single (false, n) 1
noncomputable def u (n : ℕ) : V := Finsupp.single (true, n) 1

def W : Submodule K V where
  carrier := { v : V | ∀ n : ℕ, v (true, n) = 0 }
  add_mem' {v1 v2} h1 h2 n := by simp [h1 n, h2 n]
  zero_mem' n := by simp
  smul_mem' c {v} hv n := by simp [hv n]

lemma w_mem_W (n : ℕ) : w n ∈ W := by
  intro m
  simp [w]

noncomputable def fx : ℕ → V
  | 0 => 0
  | 1 => 0
  | n + 2 => if n % 2 = 0 then -(u (n / 2 + 1) + fx (n / 2)) else 0

lemma fx_odd (n : ℕ) : fx (2 * n + 1) = 0 := by
  cases n with
  | zero => simp [fx]
  | succ k =>
    change fx ((2 * k + 1) + 2) = 0
    simp [fx]

lemma fx_even_succ (n : ℕ) : fx (2 * n + 2) = -(u (n + 1) + fx n) := by
  rw [fx]
  have hmod : (2 * n) % 2 = 0 := by omega
  have hdiv : (2 * n) / 2 = n := by omega
  simp [hmod, hdiv]

noncomputable def opX : Module.End K V :=
  Finsupp.linearCombination K fun p => match p with
    | (false, n) => fx n
    | (true, _) => 0

noncomputable def opY : Module.End K V :=
  Finsupp.linearCombination K fun p => match p with
    | (false, n) => w (2 * n + 1)
    | (true, n) => w (2 * n)

noncomputable def opZ : Module.End K V :=
  Finsupp.linearCombination K fun p => match p with
    | (false, n) => u (n + 1)
    | (true, _) => 0

lemma opX_w (n : ℕ) : opX (w n) = fx n := by
  simp [opX, w]

lemma opX_u (n : ℕ) : opX (u n) = 0 := by
  simp [opX, u]

lemma opY_w (n : ℕ) : opY (w n) = w (2 * n + 1) := by
  simp [opY, w]

lemma opY_u (n : ℕ) : opY (u n) = w (2 * n) := by
  simp [opY, u]

lemma opZ_w (n : ℕ) : opZ (w n) = u (n + 1) := by
  simp [opZ, w]

lemma opZ_u (n : ℕ) : opZ (u n) = 0 := by
  simp [opZ, u]

noncomputable def ρ : B →ₐ[K] Module.End K V :=
  MonoidAlgebra.lift K (Module.End K V) G (FreeMonoid.lift ![opX, opY, opZ])

noncomputable def bx : B := MonoidAlgebra.of K G (FreeMonoid.of 0)
noncomputable def by_ : B := MonoidAlgebra.of K G (FreeMonoid.of 1)
noncomputable def bz : B := MonoidAlgebra.of K G (FreeMonoid.of 2)

lemma ρ_bx : ρ bx = opX := by
  simp [ρ, bx]

lemma ρ_by : ρ by_ = opY := by
  simp [ρ, by_]

lemma ρ_bz : ρ bz = opZ := by
  simp [ρ, bz]

lemma mapsTo_W_of_w (T : Module.End K V) (hT : ∀ n : ℕ, T (w n) ∈ W) :
    ∀ v ∈ W, T v ∈ W := by
  intro v hv
  have hsum : v = ∑ p ∈ v.support, v p • Finsupp.single p 1 := by
    conv_lhs => rw [← Finsupp.sum_single v]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl ?_
    intro p _
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsum, map_sum]
  refine Submodule.sum_mem W ?_
  intro p hp
  rw [map_smul]
  refine Submodule.smul_mem W (v p) ?_
  rcases p with ⟨b, n⟩
  cases b with
  | false => exact hT n
  | true =>
    exfalso
    exact (Finsupp.mem_support_iff.mp hp) (hv n)

noncomputable def A : Subring B where
  carrier := { b : B | ∀ v ∈ W, ρ b v ∈ W }
  mul_mem' {a b} ha hb v hv := by
    simpa [map_mul, Module.End.mul_apply] using ha _ (hb v hv)
  one_mem' v hv := by
    simpa using hv
  add_mem' {a b} ha hb v hv := by
    simpa [map_add] using W.add_mem (ha v hv) (hb v hv)
  zero_mem' v _ := by
    simp [W.zero_mem]
  neg_mem' {a} ha v hv := by
    simpa [map_neg] using W.neg_mem (ha v hv)

lemma mem_A_00 : 1 + bx * by_ ∈ A := by
  apply mapsTo_W_of_w
  intro n
  simp [map_add, map_mul, ρ_bx, ρ_by, Module.End.mul_apply, opY_w, opX_w, fx_odd, w_mem_W]

lemma mem_A_01 : bx + bz + bx * by_ * bz ∈ A := by
  apply mapsTo_W_of_w
  intro n
  have h : ρ (bx + bz + bx * by_ * bz) (w n) = 0 := by
    simp only [map_add, map_mul, ρ_bx, ρ_by, ρ_bz, LinearMap.add_apply, Module.End.mul_apply,
      opX_w, opZ_w, opY_u]
    have hmul : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [hmul, fx_even_succ]
    abel
  rw [h]
  exact W.zero_mem

lemma mem_A_10 : by_ ∈ A := by
  apply mapsTo_W_of_w
  intro n
  simp [ρ_by, opY_w, w_mem_W]

lemma mem_A_11 : 1 + by_ * bz ∈ A := by
  apply mapsTo_W_of_w
  intro n
  simp only [map_add, map_one, map_mul, ρ_by, ρ_bz, LinearMap.add_apply, Module.End.one_apply,
    Module.End.mul_apply, opZ_w, opY_u]
  exact W.add_mem (w_mem_W n) (w_mem_W (2 * (n + 1)))

lemma not_mem_A_inv00 : 1 + bz * by_ ∉ A := by
  intro hmem
  have hW := hmem (w 0) (w_mem_W 0)
  have hval := hW 2
  simp only [map_add, map_one, map_mul, ρ_by, ρ_bz, LinearMap.add_apply, Module.End.one_apply,
    Module.End.mul_apply, opY_w, opZ_w, Finsupp.add_apply] at hval
  simp [w, u] at hval

abbrev Q (b : B) := B ⧸ Submodule.span B ({b} : Set B)

abbrev Idx := { b : B // b ≠ 1 }

def M : Type := ∀ i : Idx, B →+ Q i.1

noncomputable instance : AddCommGroup M := inferInstanceAs (AddCommGroup (∀ i : Idx, B →+ Q i.1))

noncomputable instance : SMul B M where
  smul r m i :=
    { toFun := fun x => r • m i x
      map_zero' := by simp
      map_add' := fun x y => by simp [smul_add] }

noncomputable instance : Module B M where
  one_smul m := by
    funext i
    apply AddMonoidHom.ext
    intro x
    exact one_smul B (m i x)
  mul_smul r s m := by
    funext i
    apply AddMonoidHom.ext
    intro x
    exact mul_smul r s (m i x)
  smul_zero r := by
    funext i
    apply AddMonoidHom.ext
    intro x
    exact smul_zero r
  smul_add r m1 m2 := by
    funext i
    apply AddMonoidHom.ext
    intro x
    exact smul_add r (m1 i x) (m2 i x)
  add_smul r s m := by
    funext i
    apply AddMonoidHom.ext
    intro x
    exact add_smul r s (m i x)
  zero_smul m := by
    funext i
    apply AddMonoidHom.ext
    intro x
    exact zero_smul B (m i x)

noncomputable instance : SMul Bᵐᵒᵖ M where
  smul r m i :=
    { toFun := fun x => m i (MulOpposite.unop r * x)
      map_zero' := by simp
      map_add' := fun x y => by simp [mul_add] }

noncomputable instance : Module Bᵐᵒᵖ M where
  one_smul m := by
    funext i
    apply AddMonoidHom.ext
    intro x
    change m i (1 * x) = m i x
    rw [one_mul]
  mul_smul r s m := by
    funext i
    apply AddMonoidHom.ext
    intro x
    change m i ((MulOpposite.unop s * MulOpposite.unop r) * x) = m i (MulOpposite.unop s * (MulOpposite.unop r * x))
    rw [mul_assoc]
  smul_zero r := by
    funext i
    apply AddMonoidHom.ext
    intro x
    rfl
  smul_add r m1 m2 := by
    funext i
    apply AddMonoidHom.ext
    intro x
    rfl
  add_smul r s m := by
    funext i
    apply AddMonoidHom.ext
    intro x
    change m i ((MulOpposite.unop r + MulOpposite.unop s) * x) = m i (MulOpposite.unop r * x) + m i (MulOpposite.unop s * x)
    rw [add_mul, map_add]
  zero_smul m := by
    funext i
    apply AddMonoidHom.ext
    intro x
    change m i (0 * x) = 0
    rw [zero_mul, map_zero]

noncomputable instance : SMulCommClass B Bᵐᵒᵖ M where
  smul_comm r s m := by
    funext i
    apply AddMonoidHom.ext
    intro x
    rfl

noncomputable instance : SMul A M where
  smul a m := (a.1 : B) • m

noncomputable instance : Module A M where
  one_smul m := one_smul B m
  mul_smul a1 a2 m := mul_smul a1.1 a2.1 m
  smul_zero a := smul_zero a.1
  smul_add a m1 m2 := smul_add a.1 m1 m2
  add_smul a1 a2 m := add_smul a1.1 a2.1 m
  zero_smul m := zero_smul B m

noncomputable instance : SMul Aᵐᵒᵖ M where
  smul a m := MulOpposite.op (MulOpposite.unop a).1 • m

noncomputable instance : Module Aᵐᵒᵖ M where
  one_smul m := one_smul Bᵐᵒᵖ m
  mul_smul a1 a2 m := mul_smul (MulOpposite.op (MulOpposite.unop a1).1) (MulOpposite.op (MulOpposite.unop a2).1) m
  smul_zero a := smul_zero (MulOpposite.op (MulOpposite.unop a).1)
  smul_add a m1 m2 := smul_add (MulOpposite.op (MulOpposite.unop a).1) m1 m2
  add_smul a1 a2 m := by
    change MulOpposite.op ((MulOpposite.unop a1).1 + (MulOpposite.unop a2).1) • m = _
    rw [MulOpposite.op_add, add_smul]
    rfl
  zero_smul m := zero_smul Bᵐᵒᵖ m

noncomputable instance : SMulCommClass A Aᵐᵒᵖ M where
  smul_comm a1 a2 m := smul_comm a1.1 (MulOpposite.op (MulOpposite.unop a2).1) m

noncomputable def annCell (b : B) : B →+ Q b where
  toFun x := algebraMap K B (x.coeff 1) • Submodule.Quotient.mk (1 : B)
  map_zero' := by simp
  map_add' x y := by
    change algebraMap K B ((x + y).coeff 1) • _ = _
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, add_smul]

lemma annCell_smul (b x : B) : b • annCell b x = 0 := by
  change b • (algebraMap K B (x.coeff 1) • (Submodule.Quotient.mk (1 : B) : Q b)) = 0
  rw [smul_smul, ← Algebra.commutes, ← smul_smul]
  have hb : b • (Submodule.Quotient.mk (1 : B) : Q b) = 0 := by
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span (Set.mem_singleton b)
  rw [hb, smul_zero]

lemma annCell_one_ne_zero {b : B} (hb : b ≠ 1) : annCell b 1 ≠ 0 := by
  intro h
  change algebraMap K B ((1 : B).coeff 1) • (Submodule.Quotient.mk (1 : B) : Q b) = 0 at h
  rw [MonoidAlgebra.coeff_one_one, map_one, one_smul, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_span_singleton] at h
  obtain ⟨x, hx⟩ := h
  exact hb (eq_one_of_mul_eq_one hx)

abbrev R : Type := TrivSqZeroExt A M

lemma isClassical_R : IsClassical R := by
  classical
  intro r hr
  have hfst : r.fst = 1 := by
    by_contra hne
    have hb : r.fst.1 ≠ 1 := fun h => hne (Subtype.ext h)
    let m0 : M := fun i => if i.1 = r.fst.1 then annCell i.1 else 0
    have hm0_ne : m0 ≠ 0 := by
      intro hzero
      have h1 := congrArg (fun m : M => m ⟨r.fst.1, hb⟩ 1) hzero
      simp only [m0, ↓reduceIte] at h1
      exact annCell_one_ne_zero hb h1
    have hrm0 : r * TrivSqZeroExt.inr m0 = 0 := by
      apply TrivSqZeroExt.ext
      · simp
      · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_inr,
          MulOpposite.op_zero, zero_smul, add_zero, TrivSqZeroExt.snd_zero]
        funext i
        apply AddMonoidHom.ext
        intro x
        change r.fst.1 • (if i.1 = r.fst.1 then annCell i.1 else 0) x = 0
        split_ifs with hi
        · rw [← hi]
          exact annCell_smul i.1 x
        · simp
    have hinr0 : TrivSqZeroExt.inr m0 = (0 : R) := hr.2 _ hrm0
    exact hm0_ne (TrivSqZeroExt.inr_injective hinr0)
  let rinv : R := TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (-r.snd)
  refine ⟨⟨r, rinv, ?_, ?_⟩, rfl⟩
  · apply TrivSqZeroExt.ext
    · simp [rinv, hfst]
    · simp [rinv, hfst]
  · apply TrivSqZeroExt.ext
    · simp [rinv, hfst]
    · simp [rinv, hfst]

noncomputable def XB : Matrix (Fin 2) (Fin 2) B :=
  ![![1 + bx * by_, bx + bz + bx * by_ * bz], ![by_, 1 + by_ * bz]]

noncomputable def XBInv : Matrix (Fin 2) (Fin 2) B :=
  ![![1 + bz * by_, -(bx + bz + bz * by_ * bx)], ![-by_, 1 + by_ * bx]]

lemma XB_mul_XBInv : XB * XBInv = 1 := by
  funext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [XB, XBInv] <;> noncomm_ring

lemma XBInv_mul_XB : XBInv * XB = 1 := by
  funext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [XB, XBInv] <;> noncomm_ring

noncomputable def XA : Matrix (Fin 2) (Fin 2) A :=
  ![![⟨1 + bx * by_, mem_A_00⟩, ⟨bx + bz + bx * by_ * bz, mem_A_01⟩],
    ![⟨by_, mem_A_10⟩, ⟨1 + by_ * bz, mem_A_11⟩]]

lemma XA_val (i j : Fin 2) : (XA i j).1 = XB i j := by
  fin_cases i <;> fin_cases j <;> rfl

noncomputable def XR : Matrix (Fin 2) (Fin 2) R :=
  XA.map TrivSqZeroExt.inl

lemma XR_not_unit : ¬ IsUnit XR := by
  rintro ⟨u, hu⟩
  let Z := u.inv
  have hmul : XR * Z = 1 := by rw [← hu]; exact u.val_inv
  have hB : XB * Z.map (fun r => r.fst.1) = 1 := by
    funext i j
    have hij := congrArg (fun mat : Matrix (Fin 2) (Fin 2) R => (mat i j).fst.1) hmul
    simp only [XR, Matrix.mul_apply, TrivSqZeroExt.fst_sum, AddSubmonoidClass.coe_finsetSum,
      TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, Matrix.map_apply, Subring.coe_mul, XA_val] at hij
    have h1 : ((1 : Matrix (Fin 2) (Fin 2) R) i j).fst.1 = (1 : Matrix (Fin 2) (Fin 2) B) i j := by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [h1] at hij
    simpa [Matrix.mul_apply] using hij
  have hZeq : Z.map (fun r => r.fst.1) = XBInv := by
    calc Z.map (fun r => r.fst.1)
      _ = 1 * Z.map (fun r => r.fst.1) := (one_mul _).symm
      _ = (XBInv * XB) * Z.map (fun r => r.fst.1) := by rw [XBInv_mul_XB]
      _ = XBInv * (XB * Z.map (fun r => r.fst.1)) := mul_assoc _ _ _
      _ = XBInv * 1 := by rw [hB]
      _ = XBInv := mul_one _
  have h00 := congrArg (fun mat : Matrix (Fin 2) (Fin 2) B => mat 0 0) hZeq
  simp only [Matrix.map_apply, XBInv, Matrix.cons_val_zero] at h00
  exact not_mem_A_inv00 (h00 ▸ (Z 0 0).fst.2)

lemma XR_right_reg (Z : Matrix (Fin 2) (Fin 2) R) (hZ : Z * XR = 0) : Z = 0 := by
  have hB : Z.map (fun r => r.fst.1) * XB = 0 := by
    funext i j
    have hij := congrArg (fun mat : Matrix (Fin 2) (Fin 2) R => (mat i j).fst.1) hZ
    simp only [XR, Matrix.mul_apply, TrivSqZeroExt.fst_sum, AddSubmonoidClass.coe_finsetSum,
      TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, Matrix.map_apply, Subring.coe_mul, XA_val,
      Matrix.zero_apply, TrivSqZeroExt.fst_zero, ZeroMemClass.coe_zero] at hij
    simpa [Matrix.mul_apply] using hij
  have hZfst : Z.map (fun r => r.fst.1) = 0 := by
    calc Z.map (fun r => r.fst.1)
      _ = Z.map (fun r => r.fst.1) * 1 := (mul_one _).symm
      _ = Z.map (fun r => r.fst.1) * (XB * XBInv) := by rw [XB_mul_XBInv]
      _ = (Z.map (fun r => r.fst.1) * XB) * XBInv := (mul_assoc _ _ _).symm
      _ = 0 * XBInv := by rw [hB]
      _ = 0 := zero_mul _
  have hfst0 : ∀ i j, (Z i j).fst = 0 := by
    intro i j
    apply Subtype.ext
    simpa [Matrix.map_apply] using congrArg (fun mat : Matrix (Fin 2) (Fin 2) B => mat i j) hZfst
  have hsnd_eq : ∀ i j, ∑ k : Fin 2, MulOpposite.op (XB k j) • (Z i k).snd = 0 := by
    intro i j
    have hij := congrArg (fun mat : Matrix (Fin 2) (Fin 2) R => (mat i j).snd) hZ
    simp only [XR, Matrix.mul_apply, TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_mul,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inl, smul_zero, zero_add, Matrix.map_apply,
      Matrix.zero_apply, TrivSqZeroExt.snd_zero] at hij
    change ∑ k : Fin 2, MulOpposite.op (XA k j).1 • (Z i k).snd = 0 at hij
    simpa only [XA_val] using hij
  have hsnd0 : ∀ i r, (Z i r).snd = 0 := by
    intro i r
    have hcalc :
        ∑ j : Fin 2, MulOpposite.op (XBInv j r) • (∑ k : Fin 2, MulOpposite.op (XB k j) • (Z i k).snd) = 0 := by
      simp [hsnd_eq]
    have hcalc2 :
        ∑ j : Fin 2, MulOpposite.op (XBInv j r) • (∑ k : Fin 2, MulOpposite.op (XB k j) • (Z i k).snd) =
          (Z i r).snd := by
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have hinner : ∀ k : Fin 2,
          ∑ j : Fin 2, (MulOpposite.op (XBInv j r) * MulOpposite.op (XB k j)) • (Z i k).snd =
            MulOpposite.op ((XB * XBInv) k r) • (Z i k).snd := by
        intro k
        rw [← Finset.sum_smul, Matrix.mul_apply]
        congr 1
      simp_rw [hinner, XB_mul_XBInv]
      rw [Finset.sum_eq_single r]
      · simp
      · intro k _ hkr
        simp [hkr]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    rw [← hcalc2, hcalc]
  funext i j
  apply TrivSqZeroExt.ext
  · exact hfst0 i j
  · exact hsnd0 i j

lemma XR_left_reg (Z : Matrix (Fin 2) (Fin 2) R) (hZ : XR * Z = 0) : Z = 0 := by
  have hB : XB * Z.map (fun r => r.fst.1) = 0 := by
    funext i j
    have hij := congrArg (fun mat : Matrix (Fin 2) (Fin 2) R => (mat i j).fst.1) hZ
    simp only [XR, Matrix.mul_apply, TrivSqZeroExt.fst_sum, AddSubmonoidClass.coe_finsetSum,
      TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, Matrix.map_apply, Subring.coe_mul, XA_val,
      Matrix.zero_apply, TrivSqZeroExt.fst_zero, ZeroMemClass.coe_zero] at hij
    simpa [Matrix.mul_apply] using hij
  have hZfst : Z.map (fun r => r.fst.1) = 0 := by
    calc Z.map (fun r => r.fst.1)
      _ = 1 * Z.map (fun r => r.fst.1) := (one_mul _).symm
      _ = (XBInv * XB) * Z.map (fun r => r.fst.1) := by rw [XBInv_mul_XB]
      _ = XBInv * (XB * Z.map (fun r => r.fst.1)) := mul_assoc _ _ _
      _ = XBInv * 0 := by rw [hB]
      _ = 0 := mul_zero _
  have hfst0 : ∀ i j, (Z i j).fst = 0 := by
    intro i j
    apply Subtype.ext
    simpa [Matrix.map_apply] using congrArg (fun mat : Matrix (Fin 2) (Fin 2) B => mat i j) hZfst
  have hsnd_eq : ∀ i j, ∑ k : Fin 2, XB i k • (Z k j).snd = 0 := by
    intro i j
    have hij := congrArg (fun mat : Matrix (Fin 2) (Fin 2) R => (mat i j).snd) hZ
    simp only [XR, Matrix.mul_apply, TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_mul,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inl, smul_zero, add_zero, Matrix.map_apply,
      Matrix.zero_apply, TrivSqZeroExt.snd_zero] at hij
    change ∑ k : Fin 2, (XA i k).1 • (Z k j).snd = 0 at hij
    simpa only [XA_val] using hij
  have hsnd0 : ∀ r j, (Z r j).snd = 0 := by
    intro r j
    have hcalc :
        ∑ i : Fin 2, XBInv r i • (∑ k : Fin 2, XB i k • (Z k j).snd) = 0 := by
      simp [hsnd_eq]
    have hcalc2 :
        ∑ i : Fin 2, XBInv r i • (∑ k : Fin 2, XB i k • (Z k j).snd) =
          (Z r j).snd := by
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have hinner : ∀ k : Fin 2,
          ∑ i : Fin 2, (XBInv r i * XB i k) • (Z k j).snd =
            ((XBInv * XB) r k) • (Z k j).snd := by
        intro k
        rw [← Finset.sum_smul, Matrix.mul_apply]
      simp_rw [hinner, XBInv_mul_XB]
      rw [Finset.sum_eq_single r]
      · simp
      · intro k _ hkr
        simp [Ne.symm hkr]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    rw [← hcalc2, hcalc]
  funext i j
  apply TrivSqZeroExt.ext
  · exact hfst0 i j
  · exact hsnd0 i j

lemma not_isClassical_matR : ¬ IsClassical (Matrix (Fin 2) (Fin 2) R) := by
  intro hcl
  exact XR_not_unit (hcl XR ⟨XR_right_reg, XR_left_reg⟩)

end OMA.P_mo_124856

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_124856.main) := by
  intro hmain
  have hiff := hmain OMA.P_mo_124856.R (Matrix (Fin 2) (Fin 2) OMA.P_mo_124856.R)
    ⟨ModuleCat.matrixEquivalence OMA.P_mo_124856.R (0 : Fin 2)⟩
  exact OMA.P_mo_124856.not_isClassical_matR (hiff.mp OMA.P_mo_124856.isClassical_R)
