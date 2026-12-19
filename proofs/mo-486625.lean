import OMAStatements.S_mo_486625
import Mathlib

namespace MO486625

open Matrix

abbrev G (l : ℕ) := Matrix.specialOrthogonalGroup (Fin l → Fin 2) ℝ

def tens {l : ℕ} (A : Fin l → Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ :=
  Matrix.of fun i j => ∏ k : Fin l, A k (i k) (j k)

lemma tens_apply {l : ℕ} (A : Fin l → Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin l → Fin 2) :
    tens A i j = ∏ k : Fin l, A k (i k) (j k) := rfl

lemma tens_mul {l : ℕ} (A B : Fin l → Matrix (Fin 2) (Fin 2) ℝ) :
    tens A * tens B = tens (fun k => A k * B k) := by
  ext i j
  simp only [Matrix.mul_apply, tens_apply]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ, Finset.prod_mul_distrib]

lemma tens_one {l : ℕ} : tens (fun _ : Fin l => (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
  ext i j
  rw [tens_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [Matrix.one_apply_ne h]
    obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.one_apply_ne hk)

lemma tens_smul {l : ℕ} (c : Fin l → ℝ) (A : Fin l → Matrix (Fin 2) (Fin 2) ℝ) :
    tens (fun k => c k • A k) = (∏ k, c k) • tens A := by
  ext i j
  simp [tens_apply, Finset.prod_mul_distrib]

lemma tens_transpose {l : ℕ} (A : Fin l → Matrix (Fin 2) (Fin 2) ℝ) :
    (tens A)ᵀ = tens (fun k => (A k)ᵀ) := by
  ext i j
  simp [tens_apply]

def J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

lemma J_mem : J ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  simp [J]

lemma J_mul_J : J * J = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]

lemma J_transpose : Jᵀ = -J := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J]

lemma J_comm (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) : J * A = A * J := by
  obtain ⟨h1, h2, -⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp hA
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

def Jf (n : ℕ) : Fin (n + 3) → Matrix (Fin 2) (Fin 2) ℝ :=
  fun k => if (k : ℕ) < 3 then J else 1

lemma Jf_mem (n : ℕ) (k : Fin (n + 3)) : Jf n k ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  unfold Jf
  split_ifs
  · exact J_mem
  · exact one_mem _

def W (n : ℕ) : Matrix (Fin (n + 3) → Fin 2) (Fin (n + 3) → Fin 2) ℝ := tens (Jf n)

lemma prod3 (n : ℕ) : ∏ k : Fin (n + 3), (if (k : ℕ) < 3 then (-1 : ℝ) else 1) = -1 := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
  have h : ∀ x : Fin n,
      (if ((x.succ.succ.succ : Fin (n + 3)) : ℕ) < 3 then (-1 : ℝ) else 1) = 1 := by
    intro x
    refine if_neg ?_
    rw [Fin.val_succ, Fin.val_succ, Fin.val_succ]
    omega
  rw [Finset.prod_congr rfl (fun x _ => h x)]
  simp only [Fin.val_succ, Fin.val_zero, Finset.prod_const_one]
  norm_num

lemma W_mul_W (n : ℕ) : W n * W n = -1 := by
  rw [W, tens_mul]
  have : (fun k => Jf n k * Jf n k) =
      fun k : Fin (n + 3) =>
        (if (k : ℕ) < 3 then (-1 : ℝ) else 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    funext k
    by_cases h : (k : ℕ) < 3 <;> simp [Jf, h, J_mul_J]
  rw [this, tens_smul, prod3, tens_one]
  simp

lemma W_transpose (n : ℕ) : (W n)ᵀ = -W n := by
  rw [W, tens_transpose]
  have : (fun k => (Jf n k)ᵀ) =
      fun k : Fin (n + 3) => (if (k : ℕ) < 3 then (-1 : ℝ) else 1) • Jf n k := by
    funext k
    by_cases h : (k : ℕ) < 3 <;> simp [Jf, h, J_transpose]
  rw [this, tens_smul, prod3]
  simp

lemma W_comm (n : ℕ) (A : Fin (n + 3) → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : ∀ k, A k ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    W n * tens A = tens A * W n := by
  rw [W, tens_mul, tens_mul]
  congr 1
  funext k
  by_cases h : (k : ℕ) < 3 <;> simp [Jf, h, J_comm _ (hA k)]

lemma rot_orth {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℝ)
    (hV : V * V = -1) (hVt : Vᵀ = -V) (t : ℝ) :
    (Real.cos t • (1 : Matrix ι ι ℝ) + Real.sin t • V) *
      (Real.cos t • (1 : Matrix ι ι ℝ) + Real.sin t • V)ᵀ = 1 := by
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one,
    hVt]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_neg, hV, smul_neg]
  have h1 : (1 : Matrix ι ι ℝ) = (Real.cos t ^ 2 + Real.sin t ^ 2) • (1 : Matrix ι ι ℝ) := by
    rw [Real.cos_sq_add_sin_sq, one_smul]
  conv_rhs => rw [h1]
  module

lemma rot_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℝ)
    (hV : V * V = -1) (t : ℝ) :
    (Real.cos (t / 2) • (1 : Matrix ι ι ℝ) + Real.sin (t / 2) • V) *
      (Real.cos (t / 2) • (1 : Matrix ι ι ℝ) + Real.sin (t / 2) • V) =
      Real.cos t • (1 : Matrix ι ι ℝ) + Real.sin t • V := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, hV, smul_neg]
  have hc : Real.cos t = Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2 := by
    have h := Real.cos_two_mul (t / 2)
    have h2 := Real.sin_sq_add_cos_sq (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h
    linarith
  have hs : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    have h := Real.sin_two_mul (t / 2)
    rwa [show 2 * (t / 2) = t by ring] at h
  rw [hc, hs]
  module

lemma rot_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℝ)
    (hV : V * V = -1) (hVt : Vᵀ = -V) (t : ℝ) :
    Real.cos t • (1 : Matrix ι ι ℝ) + Real.sin t • V ∈ Matrix.specialOrthogonalGroup ι ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨rot_orth V hV hVt t, ?_⟩
  rw [← rot_sq V hV t, Matrix.det_mul]
  have h := congrArg Matrix.det (rot_orth V hV hVt (t / 2))
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  exact h

lemma W_mem (n : ℕ) : W n ∈ Matrix.specialOrthogonalGroup (Fin (n + 3) → Fin 2) ℝ := by
  have h := rot_mem (W n) (W_mul_W n) (W_transpose n) (Real.pi / 2)
  simpa using h

def e012 (n : ℕ) : Fin (n + 3) → Fin 2 := fun k => if (k : ℕ) < 3 then 1 else 0
def e0 (n : ℕ) : Fin (n + 3) → Fin 2 := fun k => if (k : ℕ) = 0 then 1 else 0
def e12 (n : ℕ) : Fin (n + 3) → Fin 2 := fun k => if (k : ℕ) = 0 then 0 else e012 n k
def e1 (n : ℕ) : Fin (n + 3) → Fin 2 := fun k => if (k : ℕ) = 1 then 1 else 0

lemma test1 (n : ℕ) (A : Fin (n + 3) → Matrix (Fin 2) (Fin 2) ℝ)
    (hA : ∀ k, A k ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    tens A 0 (e012 n) = - tens A (e0 n) (e12 n) := by
  rw [tens_apply, tens_apply, Fin.prod_univ_succ, Fin.prod_univ_succ (n := n + 2)]
  obtain ⟨-, h2, -⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp (hA 0)
  simp [e012, e0, e12, h2]

lemma test2 (n : ℕ) (A : Fin (n + 3) → Matrix (Fin 2) (Fin 2) ℝ) :
    tens A 0 0 * tens A 0 (e012 n) = tens A 0 (e0 n) * tens A 0 (e12 n) := by
  simp only [tens_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun k _ => ?_)
  by_cases h : (k : ℕ) = 0
  · simp [e012, e0, e12, h]
    ring
  · simp [e012, e0, e12, h]

lemma W_00 (n : ℕ) : W n 0 0 = 0 := by
  rw [W, tens_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [Jf, J])

lemma W_0e0 (n : ℕ) : W n 0 (e0 n) = 0 := by
  rw [W, tens_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp [Jf, J, e0])

lemma W_0e012 (n : ℕ) : W n 0 (e012 n) = -1 := by
  rw [W, tens_apply, ← prod3 n]
  refine Finset.prod_congr rfl (fun k _ => ?_)
  by_cases h : (k : ℕ) < 3
  · simp [Jf, J, e012, h]
  · have h1 : e012 n k = 0 := by simp [e012, h]
    have h2 : Jf n k = 1 := by simp [Jf, h]
    rw [h1, h2, if_neg h]
    exact Matrix.one_apply_eq 0

lemma W_e0e12 (n : ℕ) : W n (e0 n) (e12 n) = 1 := by
  have h := test1 n (Jf n) (Jf_mem n)
  have h2 := W_0e012 n
  rw [W] at h2
  show tens (Jf n) (e0 n) (e12 n) = 1
  linarith

def dvec (n : ℕ) : (Fin (n + 3) → Fin 2) → ℝ :=
  fun i => (if i = 0 then -1 else 1) * (if i = e1 n then -1 else 1)

lemma D_mem (n : ℕ) :
    Matrix.diagonal (dvec n) ∈ Matrix.specialOrthogonalGroup (Fin (n + 3) → Fin 2) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    simp only [dvec]
    split_ifs <;> norm_num
  · rw [Matrix.det_diagonal]
    simp only [dvec, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
    norm_num

lemma e012_ne_zero (n : ℕ) : e012 n ≠ 0 := fun h => by
  have := congrFun h 0
  simp [e012] at this

lemma e0_ne_zero (n : ℕ) : e0 n ≠ 0 := fun h => by
  have := congrFun h 0
  simp [e0] at this

lemma d_0 (n : ℕ) : dvec n 0 = -1 := by
  have h : (0 : Fin (n + 3) → Fin 2) ≠ e1 n := fun h => by
    have := congrFun h ⟨1, by omega⟩
    simp [e1] at this
  simp [dvec, h]

lemma d_e012 (n : ℕ) : dvec n (e012 n) = 1 := by
  have h' : e012 n ≠ e1 n := fun h => by
    have := congrFun h 0
    simp [e012, e1] at this
  simp [dvec, e012_ne_zero n, h']

lemma d_e0 (n : ℕ) : dvec n (e0 n) = 1 := by
  have h' : e0 n ≠ e1 n := fun h => by
    have := congrFun h 0
    simp [e0, e1] at this
  simp [dvec, e0_ne_zero n, h']

lemma d_e12 (n : ℕ) : dvec n (e12 n) = 1 := by
  have h : e12 n ≠ 0 := fun h => by
    have := congrFun h ⟨1, by omega⟩
    simp [e12, e012] at this
  have h' : e12 n ≠ e1 n := fun h => by
    have := congrFun h ⟨2, by omega⟩
    simp [e12, e012, e1] at this
  simp [dvec, h, h']

lemma coe_inv {l : ℕ} (g : G l) :
    ((g⁻¹ : G l) : Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ) =
      (g : Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ)ᵀ := by
  ext i j
  rfl

lemma continuous_inv_G {l : ℕ} : Continuous (fun g : G l => g⁻¹) := by
  refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
  exact (continuous_subtype_val.matrix_transpose).congr (fun g => (coe_inv g).symm)

def Nrm {Γ : Type*} [Group Γ] (T : Set Γ) : Subgroup Γ where
  carrier := {g | ∀ t ∈ T, g * t * g⁻¹ ∈ T ∧ g⁻¹ * t * g ∈ T}
  mul_mem' := by
    intro a b ha hb t ht
    constructor
    · have h := (ha _ (hb t ht).1).1
      simpa [mul_assoc] using h
    · have h := (hb _ (ha t ht).2).2
      simpa [mul_assoc] using h
  one_mem' := by
    intro t ht
    simpa using ht
  inv_mem' := by
    intro a ha t ht
    simpa using (ha t ht).symm

lemma mem_Nrm {Γ : Type*} [Group Γ] (T : Set Γ) (g : Γ) :
    g ∈ Nrm T ↔ ∀ t ∈ T, g * t * g⁻¹ ∈ T ∧ g⁻¹ * t * g ∈ T := Iff.rfl

lemma isClosed_Nrm {l : ℕ} (T : Set (G l)) (hT : IsClosed T) :
    IsClosed (Nrm T : Set (G l)) := by
  have h : (Nrm T : Set (G l)) =
      ⋂ t ∈ T, ((fun g : G l => g * t * g⁻¹) ⁻¹' T ∩ (fun g : G l => g⁻¹ * t * g) ⁻¹' T) := by
    ext g
    simp [mem_Nrm]
  rw [h]
  refine isClosed_biInter (fun t _ => IsClosed.inter (hT.preimage ?_) (hT.preimage ?_))
  · exact (continuous_id.mul continuous_const).mul continuous_inv_G
  · exact (continuous_inv_G.mul continuous_const).mul continuous_id

lemma mem_T {l : ℕ} (M : G l) :
    M ∈ OMA.S_mo_486625.tensorSO2Set l ↔
      ∃ A : Fin l → Matrix.specialOrthogonalGroup (Fin 2) ℝ,
        (M : Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ) =
          tens (fun k => (A k : Matrix (Fin 2) (Fin 2) ℝ)) := Iff.rfl

theorem main_n (n : ℕ) :
    ¬ ∃ H : Subgroup (G (n + 3)),
        IsClosed (H : Set (G (n + 3))) ∧ H ≠ ⊤ ∧
        (∀ K : Subgroup (G (n + 3)), IsClosed (K : Set (G (n + 3))) → H ≤ K → K = H ∨ K = ⊤) ∧
        connectedComponentIn (H : Set (G (n + 3))) 1 = OMA.S_mo_486625.tensorSO2Set (n + 3) := by
  rintro ⟨H, hHc, -, hmax, hT⟩
  have h1H : (1 : G (n + 3)) ∈ (H : Set (G (n + 3))) := H.one_mem
  have h1T : (1 : G (n + 3)) ∈ OMA.S_mo_486625.tensorSO2Set (n + 3) := by
    rw [← hT]
    exact mem_connectedComponentIn h1H
  have hTH : OMA.S_mo_486625.tensorSO2Set (n + 3) ⊆ (H : Set (G (n + 3))) := by
    rw [← hT]
    exact connectedComponentIn_subset _ _
  have hTpre : IsPreconnected (OMA.S_mo_486625.tensorSO2Set (n + 3)) := by
    rw [← hT]
    exact isPreconnected_connectedComponentIn
  have hTmax : ∀ s : Set (G (n + 3)), IsPreconnected s → (1 : G (n + 3)) ∈ s →
      s ⊆ (H : Set (G (n + 3))) → s ⊆ OMA.S_mo_486625.tensorSO2Set (n + 3) := by
    intro s hs h1 hsH
    rw [← hT]
    exact hs.subset_connectedComponentIn h1 hsH
  have hTclosed : IsClosed (OMA.S_mo_486625.tensorSO2Set (n + 3)) :=
    closure_subset_iff_isClosed.1
      (hTmax _ hTpre.closure (subset_closure h1T) (closure_minimal hTH hHc))
  have hconj : ∀ h ∈ H, ∀ t ∈ OMA.S_mo_486625.tensorSO2Set (n + 3),
      h * t * h⁻¹ ∈ OMA.S_mo_486625.tensorSO2Set (n + 3) := by
    intro h hh t ht
    have hcont : Continuous (fun g : G (n + 3) => h * g * h⁻¹) :=
      (continuous_const.mul continuous_id).mul continuous_const
    have hsub := hTmax
      ((fun g : G (n + 3) => h * g * h⁻¹) '' OMA.S_mo_486625.tensorSO2Set (n + 3))
      (hTpre.image _ hcont.continuousOn) ⟨1, h1T, by simp⟩
      (by
        rintro _ ⟨g, hg, rfl⟩
        exact H.mul_mem (H.mul_mem hh (hTH hg)) (H.inv_mem hh))
    exact hsub ⟨t, ht, rfl⟩
  have hHN : H ≤ Nrm (OMA.S_mo_486625.tensorSO2Set (n + 3)) := by
    intro h hh
    refine (mem_Nrm _ _).2 (fun t ht => ⟨hconj h hh t ht, ?_⟩)
    have h3 := hconj h⁻¹ (H.inv_mem hh) t ht
    simpa using h3
  rcases hmax _ (isClosed_Nrm _ hTclosed) hHN with hN | hN
  · let γ : ℝ → G (n + 3) := fun t =>
      ⟨Real.cos t • (1 : Matrix (Fin (n + 3) → Fin 2) (Fin (n + 3) → Fin 2) ℝ) +
        Real.sin t • W n, rot_mem (W n) (W_mul_W n) (W_transpose n) t⟩
    have hγc : Continuous γ := Continuous.subtype_mk (by fun_prop) _
    have hγN : ∀ t, γ t ∈ Nrm (OMA.S_mo_486625.tensorSO2Set (n + 3)) := by
      intro t
      refine (mem_Nrm _ _).2 (fun m hm => ?_)
      obtain ⟨A, hA⟩ := (mem_T m).1 hm
      have hcomm : γ t * m = m * γ t := by
        apply Subtype.ext
        show (Real.cos t • (1 : Matrix (Fin (n + 3) → Fin 2) (Fin (n + 3) → Fin 2) ℝ) +
            Real.sin t • W n) * (m : Matrix (Fin (n + 3) → Fin 2) (Fin (n + 3) → Fin 2) ℝ) =
          (m : Matrix (Fin (n + 3) → Fin 2) (Fin (n + 3) → Fin 2) ℝ) *
            (Real.cos t • (1 : Matrix (Fin (n + 3) → Fin 2) (Fin (n + 3) → Fin 2) ℝ) +
              Real.sin t • W n)
        rw [hA]
        simp [Matrix.add_mul, Matrix.mul_add, W_comm n _ (fun k => (A k).2)]
      constructor
      · rw [hcomm, mul_inv_cancel_right]
        exact hm
      · rw [mul_assoc, ← hcomm, inv_mul_cancel_left]
        exact hm
    have hγT : Set.range γ ⊆ OMA.S_mo_486625.tensorSO2Set (n + 3) := by
      apply hTmax _ (isPreconnected_range hγc)
      · exact ⟨0, Subtype.ext (by simp [γ])⟩
      · rintro _ ⟨t, rfl⟩
        have h3 := hγN t
        rw [hN] at h3
        exact h3
    obtain ⟨A, hA⟩ := (mem_T _).1 (hγT ⟨1, rfl⟩)
    have h2 := test2 n (fun k => (A k : Matrix (Fin 2) (Fin 2) ℝ))
    rw [← hA] at h2
    have hc := Real.cos_one_pos
    have hs : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
    have q1 : (γ 1 : Matrix (Fin (n + 3) → Fin 2) (Fin (n + 3) → Fin 2) ℝ) 0 0 =
        Real.cos 1 := by
      show (Real.cos 1 • (1 : Matrix (Fin (n + 3) → Fin 2) (Fin (n + 3) → Fin 2) ℝ) +
        Real.sin 1 • W n) 0 0 = _
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, W_00, Matrix.one_apply_eq]
      simp
    have q2 : (γ 1 : Matrix (Fin (n + 3) → Fin 2) (Fin (n + 3) → Fin 2) ℝ) 0 (e012 n) =
        -Real.sin 1 := by
      show (Real.cos 1 • (1 : Matrix (Fin (n + 3) → Fin 2) (Fin (n + 3) → Fin 2) ℝ) +
        Real.sin 1 • W n) 0 (e012 n) = _
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, W_0e012,
        Matrix.one_apply_ne (e012_ne_zero n).symm]
      simp
    have q3 : (γ 1 : Matrix (Fin (n + 3) → Fin 2) (Fin (n + 3) → Fin 2) ℝ) 0 (e0 n) = 0 := by
      show (Real.cos 1 • (1 : Matrix (Fin (n + 3) → Fin 2) (Fin (n + 3) → Fin 2) ℝ) +
        Real.sin 1 • W n) 0 (e0 n) = _
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, W_0e0,
        Matrix.one_apply_ne (e0_ne_zero n).symm]
      simp
    rw [q1, q2, q3] at h2
    nlinarith [mul_pos hc hs]
  · let D : G (n + 3) := ⟨Matrix.diagonal (dvec n), D_mem n⟩
    let Wg : G (n + 3) := ⟨W n, W_mem n⟩
    have hWT : Wg ∈ OMA.S_mo_486625.tensorSO2Set (n + 3) :=
      (mem_T Wg).2 ⟨fun k => ⟨Jf n k, Jf_mem n k⟩, rfl⟩
    have hD : D ∈ Nrm (OMA.S_mo_486625.tensorSO2Set (n + 3)) := by
      rw [hN]
      exact Subgroup.mem_top _
    obtain ⟨A, hA⟩ := (mem_T _).1 (((mem_Nrm _ _).1 hD) Wg hWT).1
    have h1 := test1 n (fun k => (A k : Matrix (Fin 2) (Fin 2) ℝ)) (fun k => (A k).2)
    rw [← hA] at h1
    have hcoe : ((D * Wg * D⁻¹ : G (n + 3)) :
        Matrix (Fin (n + 3) → Fin 2) (Fin (n + 3) → Fin 2) ℝ) =
        Matrix.diagonal (dvec n) * W n * Matrix.diagonal (dvec n) := by
      show Matrix.diagonal (dvec n) * W n *
        ((D⁻¹ : G (n + 3)) : Matrix (Fin (n + 3) → Fin 2) (Fin (n + 3) → Fin 2) ℝ) = _
      rw [coe_inv]
      show Matrix.diagonal (dvec n) * W n * (Matrix.diagonal (dvec n))ᵀ = _
      rw [Matrix.diagonal_transpose]
    rw [hcoe] at h1
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, d_0, d_e012, d_e0, d_e12, W_0e012,
      W_e0e12] at h1
    norm_num at h1

end MO486625

theorem OMA.solution : type_of% @OMA.S_mo_486625.main := by
  intro l hl
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 3 := ⟨l - 3, by omega⟩
  exact MO486625.main_n n
