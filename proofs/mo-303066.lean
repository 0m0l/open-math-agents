import OMAStatements.S_mo_303066
import Mathlib

namespace OMA.P_mo_303066

open DihedralGroup Matrix TensorProduct
open scoped Kronecker

abbrev D := DihedralGroup 4
abbrev GG := D × D

def cZ (i : ZMod 4) : ℤ := ![1, 0, -1, 0] i
def sZ (i : ZMod 4) : ℤ := ![0, 1, 0, -1] i

def MZf : D → Matrix (Fin 2) (Fin 2) ℤ
  | r i => !![cZ i, -sZ i; sZ i, cZ i]
  | sr i => !![cZ i, -sZ i; -sZ i, -cZ i]

theorem MZf_mul : ∀ a b : D, MZf (a * b) = MZf a * MZf b := by
  decide +kernel

theorem MZf_one : MZf 1 = 1 := by decide +kernel

def MZ : D →* Matrix (Fin 2) (Fin 2) ℤ where
  toFun := MZf
  map_one' := MZf_one
  map_mul' := MZf_mul

theorem MZ_col : ∀ i j : Fin 2, ∃ a : D, ∀ i' : Fin 2, MZ a i' j = if i' = i then 1 else 0 := by
  decide +kernel

theorem MZ_sr0 : MZ (sr 0) = !![1, 0; 0, -1] := by decide +kernel

theorem MZ_one : MZ 1 = 1 := MZ.map_one

def J2 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]

theorem MZ_J2 : ∀ a : D, MZ a * J2 * (MZ a)ᵀ = (MZ a).det • J2 := by decide +kernel

theorem MZ_orth : ∀ a : D, MZ a * (MZ a)ᵀ = 1 := by decide +kernel

def PZ : GG →* Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ where
  toFun g := MZ g.1 ⊗ₖ MZ g.2
  map_one' := by simp
  map_mul' x y := by simp [Matrix.mul_kronecker_mul]

def JZ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ := J2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℤ)

theorem kron_transpose {m n : Type} (A : Matrix m m ℤ) (B : Matrix n n ℤ) :
    (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := (Matrix.kroneckerMap_transpose _ _ _).symm

theorem kron_neg {m n : Type} (A : Matrix m m ℤ) (B : Matrix n n ℤ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext i j; simp [Matrix.kroneckerMap_apply]

theorem PZ_J (g : GG) : PZ g * JZ * (PZ g)ᵀ = (MZ g.1).det • JZ := by
  show (MZ g.1 ⊗ₖ MZ g.2) * (J2 ⊗ₖ 1) * (MZ g.1 ⊗ₖ MZ g.2)ᵀ = _
  rw [kron_transpose, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    MZ_J2, Matrix.mul_one, MZ_orth, JZ, Matrix.smul_kronecker]

theorem J2_transpose : J2ᵀ = -J2 := by decide +kernel

theorem JZ_transpose : JZᵀ = -JZ := by
  unfold JZ
  rw [kron_transpose, J2_transpose, Matrix.transpose_one, kron_neg]

noncomputable def castM {n : Type} [Fintype n] [DecidableEq n] : Matrix n n ℤ →* Matrix n n ℂ :=
  (Int.castRingHom ℂ).mapMatrix.toMonoidHom

noncomputable def toE {n : Type} [Fintype n] [DecidableEq n] :
    Matrix n n ℂ →* Module.End ℂ (n → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix n n ℂ ≃ₐ[ℂ] Module.End ℂ (n → ℂ)).toRingEquiv.toMonoidHom

theorem toE_apply {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (v : n → ℂ) :
    toE M v = M *ᵥ v := rfl

noncomputable def stdR : Representation ℂ D (Fin 2 → ℂ) := toE.comp (castM.comp MZ)

noncomputable def rho : Representation ℂ GG (Fin 2 × Fin 2 → ℂ) := toE.comp (castM.comp PZ)

noncomputable def chi : GG →* ℂ :=
  (Int.castRingHom ℂ).toMonoidHom.comp (Matrix.detMonoidHom.comp (MZ.comp (MonoidHom.fst D D)))

noncomputable def sig : Representation ℂ GG ℂ where
  toFun g := chi g • LinearMap.id
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [mul_comm]

def Gp : Subgroup GG where
  carrier := {g | g.2 = 1 ∨ g.2 = sr 0}
  mul_mem' := by
    rintro ⟨a, b⟩ ⟨c, d⟩ (h1 | h1) (h2 | h2) <;> simp_all
  one_mem' := Or.inl rfl
  inv_mem' := by
    rintro ⟨a, b⟩ (h | h) <;> simp_all


abbrev PP := Fin 2 × Fin 2
abbrev V4 := PP → ℂ

theorem mem_bot_iff {H V : Type} [Monoid H] [AddCommGroup V] [Module ℂ V]
    {τ : Representation ℂ H V} (v : V) : v ∈ (⊥ : Subrepresentation τ) ↔ v = 0 :=
  Submodule.mem_bot ℂ

theorem irr_of {H V : Type} [Monoid H] [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ H V) (v0 : V) (hv0 : v0 ≠ 0)
    (h : ∀ W : Subrepresentation τ, ∀ w ∈ W, w ≠ 0 → ∀ v, v ∈ W) : τ.IsIrreducible := by
  refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := ?_ }
  · intro e
    have h1 : v0 ∈ (⊤ : Subrepresentation τ) := Submodule.mem_top
    rw [← e, mem_bot_iff] at h1
    exact hv0 h1
  · intro W
    by_cases hW : ∃ w ∈ W, w ≠ 0
    · right
      obtain ⟨w, hw, hne⟩ := hW
      exact SetLike.ext fun v => ⟨fun _ => Submodule.mem_top, fun _ => h W w hw hne v⟩
    · left
      push Not at hW
      exact SetLike.ext fun v => ⟨fun hv => (mem_bot_iff v).2 (hW v hv),
        fun hv => by rw [mem_bot_iff] at hv; rw [hv]; exact W.toSubmodule.zero_mem⟩

theorem stdR_apply (a : D) (v : Fin 2 → ℂ) (i : Fin 2) :
    stdR a v i = ∑ j, ((MZ a i j : ℤ) : ℂ) * v j := by
  simp [stdR, toE_apply, castM, Matrix.mulVec, dotProduct]

theorem stdR_single (a : D) (j : Fin 2) : stdR a (Pi.single j 1) = fun i => ((MZ a i j : ℤ) : ℂ) := by
  funext i
  rw [stdR_apply]
  simp [Pi.single_apply]

def sgn (i : Fin 2) : ℂ := if i = 0 then 1 else -1

theorem stdR_sr0 (v : Fin 2 → ℂ) : stdR (sr 0) v = fun i => sgn i * v i := by
  funext i
  rw [stdR_apply, MZ_sr0]
  fin_cases i <;> simp [Fin.sum_univ_two, sgn]

theorem span_all {H ι : Type} [Monoid H] [Fintype ι] [DecidableEq ι]
    {τ : Representation ℂ H (ι → ℂ)} (W : Subrepresentation τ)
    (hall : ∀ i, Pi.single i (1 : ℂ) ∈ W) (v : ι → ℂ) : v ∈ W := by
  rw [pi_eq_sum_univ' v]
  exact W.toSubmodule.sum_mem fun i _ => W.toSubmodule.smul_mem (v i) (hall i)

theorem irr2 {H : Type} [Monoid H] (τ : Representation ℂ H (Fin 2 → ℂ))
    (h : ∀ a : D, ∃ g, τ g = stdR a) : τ.IsIrreducible := by
  apply irr_of τ (Pi.single 0 1) (by simp)
  intro W w hw hne
  have key : ∀ i, Pi.single i (1 : ℂ) ∈ W → ∀ j, Pi.single j (1 : ℂ) ∈ W := by
    intro i hi j
    obtain ⟨a, ha⟩ := MZ_col j i
    obtain ⟨g, hg⟩ := h a
    have h2 := W.apply_mem_toSubmodule g hi
    rw [hg, stdR_single] at h2
    suffices e : Pi.single j (1 : ℂ) = fun i_1 => ((MZ a i_1 i : ℤ) : ℂ) by rw [e]; exact h2
    funext i'
    rw [ha i']
    by_cases e : i' = j
    · subst e; simp
    · simp [e, Pi.single_apply]
  obtain ⟨gs, hgs⟩ := h (sr 0)
  have hsw : stdR (sr 0) w ∈ W := by
    rw [← hgs]; exact W.apply_mem_toSubmodule gs hw
  obtain ⟨i0, hi0⟩ : ∃ i0, w i0 ≠ 0 := by
    by_contra hc; push Not at hc; exact hne (funext hc)
  have hu : Pi.single i0 (1 : ℂ) ∈ W := by
    have hi : i0 = 0 ∨ i0 = 1 := by fin_cases i0 <;> simp
    rcases hi with rfl | rfl
    · have hm := W.toSubmodule.smul_mem (2 * w 0)⁻¹ (W.toSubmodule.add_mem hw hsw)
      suffices e : Pi.single 0 (1 : ℂ) = (2 * w 0)⁻¹ • (w + (stdR (sr 0)) w) by
        rw [e]; exact hm
      funext i
      rw [stdR_sr0]
      have : (2 : ℂ) * w 0 ≠ 0 := mul_ne_zero two_ne_zero hi0
      fin_cases i <;> simp [sgn] <;> field_simp <;> ring
    · have hm := W.toSubmodule.smul_mem (2 * w 1)⁻¹ (W.toSubmodule.sub_mem hw hsw)
      suffices e : Pi.single 1 (1 : ℂ) = (2 * w 1)⁻¹ • (w - (stdR (sr 0)) w) by
        rw [e]; exact hm
      funext i
      rw [stdR_sr0]
      have : (2 : ℂ) * w 1 ≠ 0 := mul_ne_zero two_ne_zero hi0
      fin_cases i <;> simp [sgn] <;> field_simp <;> ring
  exact span_all W (key i0 hu)

theorem irr1 {H : Type} [Monoid H] (τ : Representation ℂ H ℂ) : τ.IsIrreducible := by
  apply irr_of τ 1 one_ne_zero
  intro W w hw hne v
  have h1 : (v * w⁻¹) • w ∈ W := W.toSubmodule.smul_mem _ hw
  rwa [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hne, mul_one] at h1

theorem rho_apply (g : GG) (v : V4) (p : PP) :
    rho g v p = ∑ j, ∑ l, ((MZ g.1 p.1 j : ℤ) : ℂ) * ((MZ g.2 p.2 l : ℤ) : ℂ) * v (j, l) := by
  simp [rho, toE_apply, castM, Matrix.mulVec, dotProduct, PZ, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply]

theorem rho_single (g : GG) (q : PP) :
    rho g (Pi.single q 1) = fun p => ((MZ g.1 p.1 q.1 : ℤ) : ℂ) * ((MZ g.2 p.2 q.2 : ℤ) : ℂ) := by
  funext p
  rw [rho_apply]
  obtain ⟨j0, l0⟩ := q
  simp only [Pi.single_apply, Prod.ext_iff, Fin.sum_univ_two]
  fin_cases j0 <;> fin_cases l0 <;> simp

theorem sgn_mul (a b : Fin 2) : 1 + sgn a * sgn b = if b = a then 2 else 0 := by
  fin_cases a <;> fin_cases b <;> norm_num [sgn]

theorem rho_s1 (v : V4) : rho (sr 0, 1) v = fun p => sgn p.1 * v p := by
  funext ⟨i, k⟩
  rw [rho_apply]
  simp only [MZ_sr0, MZ_one]
  fin_cases i <;> fin_cases k <;> simp [Fin.sum_univ_two, sgn, Matrix.one_apply]

theorem rho_s2 (v : V4) : rho (1, sr 0) v = fun p => sgn p.2 * v p := by
  funext ⟨i, k⟩
  rw [rho_apply]
  simp only [MZ_sr0, MZ_one]
  fin_cases i <;> fin_cases k <;> simp [Fin.sum_univ_two, sgn, Matrix.one_apply]

theorem irr_rho : rho.IsIrreducible := by
  apply irr_of rho (Pi.single (0, 0) 1) (by simp)
  intro W w hw hne
  have key : ∀ q, Pi.single q (1 : ℂ) ∈ W → ∀ p, Pi.single p (1 : ℂ) ∈ W := by
    intro q hq p
    obtain ⟨a, ha⟩ := MZ_col p.1 q.1
    obtain ⟨b, hb⟩ := MZ_col p.2 q.2
    have h2 := W.apply_mem_toSubmodule (a, b) hq
    rw [rho_single] at h2
    suffices e : Pi.single p (1 : ℂ) =
        fun p' : PP => ((MZ (a, b).1 p'.1 q.1 : ℤ) : ℂ) * ((MZ (a, b).2 p'.2 q.2 : ℤ) : ℂ) by
      rw [e]; exact h2
    funext p'
    simp only [ha, hb]
    by_cases e : p' = p
    · subst e; simp
    · rw [Pi.single_apply, if_neg e]
      by_cases e1 : p'.1 = p.1
      · have e2 : p'.2 ≠ p.2 := fun e2 => e (Prod.ext e1 e2)
        simp [e2]
      · simp [e1]
  obtain ⟨p0, hp0⟩ : ∃ p0, w p0 ≠ 0 := by
    by_contra hc; push Not at hc; exact hne (funext hc)
  have h1 : w + sgn p0.1 • rho (sr 0, 1) w ∈ W :=
    W.toSubmodule.add_mem hw (W.toSubmodule.smul_mem _ (W.apply_mem_toSubmodule _ hw))
  have h2 := W.toSubmodule.add_mem h1
    (W.toSubmodule.smul_mem (sgn p0.2) (W.apply_mem_toSubmodule (1, sr 0) h1))
  have h3 := W.toSubmodule.smul_mem (4 * w p0)⁻¹ h2
  have hu : Pi.single p0 (1 : ℂ) ∈ W := by
    suffices e : Pi.single p0 (1 : ℂ) = (4 * w p0)⁻¹ • (w + sgn p0.1 • rho (sr 0, 1) w +
        sgn p0.2 • rho (1, sr 0) (w + sgn p0.1 • rho (sr 0, 1) w)) by
      rw [e]; exact h3
    funext p
    rw [rho_s2, rho_s1]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have e1 : w p + sgn p0.1 * (sgn p.1 * w p) = (1 + sgn p0.1 * sgn p.1) * w p := by ring
    have e2 : w p + sgn p0.1 * (sgn p.1 * w p) + sgn p0.2 * (sgn p.2 * (w p + sgn p0.1 * (sgn p.1 * w p)))
        = (1 + sgn p0.2 * sgn p.2) * ((1 + sgn p0.1 * sgn p.1) * w p) := by ring
    rw [e2, sgn_mul, sgn_mul]
    have : (4 : ℂ) * w p0 ≠ 0 := mul_ne_zero (by norm_num) hp0
    by_cases e : p = p0
    · subst e; simp; field_simp; ring
    · rw [Pi.single_apply, if_neg e]
      by_cases f1 : p.1 = p0.1
      · have f2 : p.2 ≠ p0.2 := fun f2 => e (Prod.ext f1 f2)
        simp [f2]
      · simp [f1]
  exact span_all W (key p0 hu)


noncomputable def eV (p : PP) : V4 := Pi.single p 1

noncomputable def T (J : Matrix PP PP ℂ) : V4 ⊗[ℂ] V4 := ∑ p, ∑ q, J p q • (eV p ⊗ₜ eV q)

theorem toE_eV (A : Matrix PP PP ℂ) (q : PP) : toE A (eV q) = ∑ r, A r q • eV r := by
  rw [toE_apply, eV, Matrix.mulVec_single_one]
  conv_lhs => rw [pi_eq_sum_univ' (A.col q)]
  rfl

theorem sum4 {β : Type} [AddCommMonoid β] (F : PP → PP → PP → PP → β) :
    ∑ p, ∑ q, ∑ r, ∑ s, F p q r s = ∑ r, ∑ s, ∑ q, ∑ p, F p q r s := by
  calc ∑ p, ∑ q, ∑ r, ∑ s, F p q r s = ∑ p, ∑ r, ∑ q, ∑ s, F p q r s :=
        Finset.sum_congr rfl (fun p _ => Finset.sum_comm)
    _ = ∑ r, ∑ p, ∑ q, ∑ s, F p q r s := Finset.sum_comm
    _ = ∑ r, ∑ p, ∑ s, ∑ q, F p q r s :=
        Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun p _ => Finset.sum_comm))
    _ = ∑ r, ∑ s, ∑ p, ∑ q, F p q r s := Finset.sum_congr rfl (fun r _ => Finset.sum_comm)
    _ = ∑ r, ∑ s, ∑ q, ∑ p, F p q r s :=
        Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => Finset.sum_comm))

theorem map_T (A J : Matrix PP PP ℂ) :
    TensorProduct.map (toE A) (toE A) (T J) = T (A * J * Aᵀ) := by
  calc TensorProduct.map (toE A) (toE A) (T J)
        = ∑ p, ∑ q, J p q • (toE A (eV p) ⊗ₜ toE A (eV q)) := by
          simp only [T, map_sum, map_smul, TensorProduct.map_tmul]
    _ = ∑ p, ∑ q, ∑ r, ∑ s, (A r p * J p q * A s q) • (eV r ⊗ₜ eV s) := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          rw [toE_eV, toE_eV, TensorProduct.sum_tmul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [TensorProduct.tmul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [TensorProduct.smul_tmul_smul, smul_smul]
          congr 1
          ring
    _ = ∑ r, ∑ s, ∑ q, ∑ p, (A r p * J p q * A s q) • (eV r ⊗ₜ eV s) := sum4 _
    _ = T (A * J * Aᵀ) := by
          simp only [T, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.sum_smul]

theorem comm_T (J : Matrix PP PP ℂ) : TensorProduct.comm ℂ V4 V4 (T J) = T Jᵀ := by
  simp only [T, map_sum, map_smul, TensorProduct.comm_tmul, Matrix.transpose_apply]
  exact Finset.sum_comm

theorem T_smul (c : ℂ) (J : Matrix PP PP ℂ) : T (c • J) = c • T J := by
  simp [T, Finset.smul_sum, smul_smul]

theorem T_neg (J : Matrix PP PP ℂ) : T (-J) = -T J := by
  have h : T (-J) + T J = 0 := by
    simp only [T, ← Finset.sum_add_distrib, Matrix.neg_apply, ← add_smul, neg_add_cancel, zero_smul,
      Finset.sum_const_zero]
  exact eq_neg_of_add_eq_zero_left h

noncomputable def Jc : Matrix PP PP ℂ := castM JZ

theorem castM_apply {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) :
    castM A = A.map (fun x => (x : ℂ)) := rfl

theorem Jc_transpose : Jcᵀ = -Jc := by
  rw [Jc, castM_apply, ← Matrix.transpose_map, JZ_transpose]
  ext i j; simp

theorem rho_J (g : GG) : castM (PZ g) * Jc * (castM (PZ g))ᵀ = chi g • Jc := by
  have h := congrArg castM (PZ_J g)
  rw [map_mul, map_mul] at h
  have ht : castM (PZ g)ᵀ = (castM (PZ g))ᵀ := by
    rw [castM_apply, castM_apply, Matrix.transpose_map]
  rw [ht] at h
  show castM (PZ g) * castM JZ * (castM (PZ g))ᵀ = chi g • castM JZ
  rw [h]
  ext i j
  simp [castM_apply, chi, Matrix.smul_apply, -zsmul_eq_mul]

noncomputable def w0 : V4 ⊗[ℂ] V4 := T Jc

theorem w0_mem : w0 ∈ (OMA.S_mo_303066.antisymmSubrep rho).toSubmodule := by
  show w0 ∈ LinearMap.ker ((TensorProduct.comm ℂ V4 V4).toLinearMap + LinearMap.id)
  rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, LinearEquiv.coe_coe, w0,
    comm_T, Jc_transpose, T_neg, neg_add_cancel]

theorem rho_w0 (g : GG) : TensorProduct.map (rho g) (rho g) w0 = chi g • w0 := by
  show TensorProduct.map (toE (castM (PZ g))) (toE (castM (PZ g))) (T Jc) = chi g • T Jc
  rw [map_T, rho_J, T_smul]

noncomputable def phi : V4 ⊗[ℂ] V4 →ₗ[ℂ] ℂ :=
  TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ (LinearMap.proj (0, 0)) (LinearMap.proj (1, 0)))

theorem phi_w0 : phi w0 = 1 := by
  simp only [w0, T, map_sum, map_smul, phi, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
    LinearMap.mul_apply', LinearMap.proj_apply, eV]
  simp [Pi.single_apply, Jc, castM_apply, JZ, J2, Matrix.kroneckerMap_apply]

theorem w0_ne : w0 ≠ 0 := by
  intro h
  have := phi_w0
  rw [h, map_zero] at this
  exact zero_ne_one this


noncomputable def Fl : ℂ →ₗ[ℂ] (OMA.S_mo_303066.antisymmSubrep rho).toSubmodule :=
  LinearMap.toSpanSingleton ℂ _ ⟨w0, w0_mem⟩

theorem sig_apply (g : GG) (c : ℂ) : sig g c = chi g * c := rfl

theorem Fl_apply (c : ℂ) : Fl c = c • (⟨w0, w0_mem⟩ : (OMA.S_mo_303066.antisymmSubrep rho).toSubmodule) :=
  rfl

theorem F_eq (g : GG) (c : ℂ) :
    Fl (sig g c) = (OMA.S_mo_303066.antisymmSubrep rho).toRepresentation g (Fl c) := by
  apply Subtype.ext
  rw [sig_apply, Fl_apply, Fl_apply, Submodule.coe_smul]
  simp only [Subrepresentation.toRepresentation, MonoidHom.coe_mk, OneHom.coe_mk,
    LinearMap.coe_restrict_apply, Submodule.coe_smul]
  rw [map_smul, Representation.tprod_apply, rho_w0, smul_smul, mul_comm]

noncomputable def F : sig.IntertwiningMap (OMA.S_mo_303066.antisymmSubrep rho).toRepresentation :=
  ⟨Fl, fun g => LinearMap.ext fun c => F_eq g c⟩

theorem F_inj : Function.Injective F := by
  intro c c' h
  have hne : (⟨w0, w0_mem⟩ : (OMA.S_mo_303066.antisymmSubrep rho).toSubmodule) ≠ 0 := by
    intro e; exact w0_ne (congrArg Subtype.val e)
  have h' : Fl c = Fl c' := h
  rw [Fl_apply, Fl_apply] at h'
  have h3 := congrArg (fun y : (OMA.S_mo_303066.antisymmSubrep rho).toSubmodule =>
    phi (y : V4 ⊗[ℂ] V4)) h'
  simp only [Submodule.coe_smul, map_smul, phi_w0, smul_eq_mul, mul_one] at h3
  exact h3

theorem MZ11_mul : ∀ c d : D, (c = 1 ∨ c = sr 0) → (d = 1 ∨ d = sr 0) →
    MZ (c * d) 1 1 = MZ c 1 1 * MZ d 1 1 := by decide +kernel

noncomputable def psi : Gp →* ℂ where
  toFun g := ((MZ g.1.2 1 1 : ℤ) : ℂ)
  map_one' := by simp [MZ_one]
  map_mul' x y := by
    rw [← Int.cast_mul, ← MZ11_mul _ _ x.2 y.2]
    rfl

noncomputable def rho1 : Representation ℂ Gp (Fin 2 → ℂ) :=
  stdR.comp ((MonoidHom.fst D D).comp Gp.subtype)

noncomputable def rho2 : Representation ℂ Gp (Fin 2 → ℂ) where
  toFun g := psi g • rho1 g
  map_one' := by simp
  map_mul' x y := by rw [map_mul, map_mul, smul_mul_smul_comm]

theorem irr_rho1 : rho1.IsIrreducible := irr2 rho1 (fun a => ⟨⟨(a, 1), Or.inl rfl⟩, rfl⟩)

theorem irr_rho2 : rho2.IsIrreducible := by
  apply irr2 rho2
  intro a
  refine ⟨⟨(a, 1), Or.inl rfl⟩, ?_⟩
  show psi _ • stdR a = stdR a
  simp [psi, MZ_one]

noncomputable def eL : V4 ≃ₗ[ℂ] (Fin 2 → ℂ) × (Fin 2 → ℂ) where
  toFun f := (fun i => f (i, 0), fun i => f (i, 1))
  invFun p := fun x => if x.2 = 0 then p.1 x.1 else p.2 x.1
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
  left_inv f := by
    funext ⟨i, k⟩
    fin_cases k <;> simp
  right_inv p := by
    ext i <;> simp

theorem eL_int (g : Gp) :
    eL.toLinearMap ∘ₗ (rho.comp Gp.subtype) g = (rho1.prod rho2) g ∘ₗ eL.toLinearMap := by
  obtain ⟨⟨a, c⟩, hc⟩ := g
  apply LinearMap.ext
  intro f
  rcases hc with h | h <;> (simp only at h; subst h) <;> ext i <;>
    simp [rho_apply, stdR_apply, MZ_one, MZ_sr0, Fin.sum_univ_two, Matrix.one_apply, eL, rho1,
      rho2, psi]

noncomputable def eqRho : Representation.Equiv (rho.comp Gp.subtype) (rho1.prod rho2) :=
  Representation.Equiv.mk eL eL_int

noncomputable def eqSig : Representation.Equiv (sig.comp Gp.subtype) (sig.comp Gp.subtype) :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ ℂ) (fun _ => rfl)

theorem noInj (f : Representation.IntertwiningMap (sig.comp Gp.subtype) (rho1.tprod rho2)) :
    ¬ Function.Injective f := by
  intro hf
  let z : Gp := ⟨(1, sr 0), Or.inr rfl⟩
  have h1 := LinearMap.congr_fun (f.isIntertwining' z) 1
  have hs : (sig.comp Gp.subtype) z 1 = 1 := by
    show chi (1, sr 0) • (1 : ℂ) = 1
    simp [chi, MZ_one]
  have hr1 : rho1 z = 1 := map_one stdR
  have hr2 : rho2 z = (-1 : ℂ) • 1 := by
    show psi z • rho1 z = _
    rw [hr1]
    congr 1
    show ((MZ (sr 0) 1 1 : ℤ) : ℂ) = -1
    rw [MZ_sr0]
    simp
  have ht : ∀ x, (rho1.tprod rho2) z x = -x := by
    intro x
    rw [Representation.tprod_apply, hr1, hr2, TensorProduct.map_smul_right]
    simp
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hs, ht] at h1
  have h0 : f 1 = 0 := by
    have h2 : (2 : ℂ) • f 1 = 0 := by
      rw [two_smul]
      nth_rewrite 1 [show f 1 = f.toLinearMap 1 from rfl]
      rw [h1]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  exact one_ne_zero (hf (h0.trans (map_zero f).symm))

end OMA.P_mo_303066

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303066.main) := by
  intro h
  obtain ⟨f, hf⟩ := h OMA.P_mo_303066.GG OMA.P_mo_303066.Gp ℂ OMA.P_mo_303066.V4 ℂ (Fin 2 → ℂ)
    (Fin 2 → ℂ) OMA.P_mo_303066.sig OMA.P_mo_303066.rho
    (OMA.P_mo_303066.sig.comp OMA.P_mo_303066.Gp.subtype) OMA.P_mo_303066.rho1
    OMA.P_mo_303066.rho2 (OMA.P_mo_303066.irr1 _) OMA.P_mo_303066.irr_rho
    (OMA.P_mo_303066.irr1 _) OMA.P_mo_303066.irr_rho1 OMA.P_mo_303066.irr_rho2
    ⟨OMA.P_mo_303066.eqSig⟩ ⟨OMA.P_mo_303066.eqRho⟩ ⟨OMA.P_mo_303066.F, OMA.P_mo_303066.F_inj⟩
  exact OMA.P_mo_303066.noInj f hf
