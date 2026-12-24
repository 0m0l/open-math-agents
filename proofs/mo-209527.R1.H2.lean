import OMAReductions.R_mo_209527_R1

-- Adapted from the proof of MO 209527 in #276767.
open OMA.S_mo_209527
open scoped RealInnerProductSpace

theorem OMA.solution : OMA.R_mo_209527_R1.H2 := by
  intro E _ _ r a b y O c len dual finiteOrbit dominant reflection hw gram hc normal
  classical
  have raiseWeight (j : Fin r) (y : E) (hy : y ∈ O j) :
      ∃ m : Fin r → ℕ, b j - y = ∑ i, (m i : ℝ) • a i := by
    let S := {z ∈ O j | ∃ m : Fin r → ℕ, z - y = ∑ i, (m i : ℝ) • a i}
    have hS : S.Nonempty := ⟨y,hy,fun _ => 0,by simp⟩
    have hfin : S.Finite := (finiteOrbit j).subset fun _ h => h.1
    let ρ := ∑ i, b i
    obtain ⟨z,hzs,hmax⟩ := Finset.exists_max_image hfin.toFinset (fun z => ⟪ρ,z⟫)
      (by simpa using hS)
    simp only [Set.Finite.mem_toFinset] at hzs hmax
    obtain ⟨hz,m,hm⟩ := hzs
    have he : z = b j := by
      apply dominant j z hz
      intro i
      by_contra! hn
      obtain ⟨k,hk,hmem⟩ := reflection j z hz i
      have hk' : (k : ℝ) < 0 := by
        by_contra! h
        apply hn.not_ge
        rw [hk]; exact mul_nonneg h (by positivity)
      have hkn : k < 0 := by exact_mod_cast hk'
      have hz' : z - (k : ℝ) • a i ∈ S := by
        refine ⟨hmem,fun l => m l + if i = l then (-k).toNat else 0,?_⟩
        rw [sub_right_comm,hm]
        have heq : ((-k).toNat : ℝ) = -(k : ℝ) := by
          rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_neg]
        simp [add_smul,ite_smul,Finset.sum_add_distrib,heq,sub_eq_add_neg]
      have hh := hmax _ hz'
      have hr : ⟪ρ,a i⟫ = ‖a i‖ ^ 2 / 2 := by
        simp [ρ,sum_inner,dual]
      change ⟪ρ,z - (k : ℝ) • a i⟫ ≤ ⟪ρ,z⟫ at hh
      rw [inner_sub_right,real_inner_smul_right,hr,← hk] at hh
      linarith
    exact ⟨m,he ▸ hm⟩

  have normY (i) : ‖y i‖ ^ 2 = ‖b i‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using gram i i
  have separation (i j : Fin r) :
      0 ≤ ⟪b i, b j - y j⟫ ∧
      (i = j → y i ≠ b i → 1 ≤ ⟪b i, b j - y j⟫) := by
    obtain ⟨m,hm⟩ := raiseWeight j _ (hw j)
    have h : ⟪b i, b j - y j⟫ = m i * (‖a i‖ ^ 2 / 2) := by
      rw [hm, inner_sum]
      simp [real_inner_smul_right, dual]
    constructor
    · rw [h]; positivity
    rintro rfl hn
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hn))
    have he := norm_sub_sq_real (b i) (y i)
    rw [normY] at he
    have hmpos : m i ≠ 0 := by
      intro hzero
      rw [inner_sub_right,real_inner_self_eq_norm_sq,hzero,Nat.cast_zero,zero_mul] at h
      nlinarith
    have ha := len i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rw [h]
    exact one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hmpos) (by rcases ha with h'|h'|h' <;> linarith)

  let v := ∑ i, c i • b i
  let u := ∑ i, c i • y i
  have hv : v = ∑ i, c i • b i := rfl
  have normU : ‖u‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [u,v,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,gram]
  rw [Finset.sum_sub_distrib]
  change ‖v‖ ≤ weightConstant b * ‖v - u‖
  let d := fun i => if y i = b i then (0 : ℝ) else c i
  have hdi (i) : d i ^ 2 ≤ c i * ⟪v,b i - y i⟫ := by
    rw [hv,sum_inner]
    simp only [real_inner_smul_left]
    have hi := Finset.single_le_sum (f := fun j => c j * ⟪b j,b i - y i⟫)
      (fun j _ => mul_nonneg (hc j) (separation j i).1) (Finset.mem_univ i)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (hc i))
    dsimp [d]
    split
    · next h => simp [h]
    · next hn =>
        rw [sq]
        exact mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right (hc i) ((separation i i).2 rfl hn)) (hc i)
  have hd : (∑ i, d i ^ 2) ≤ ‖v - u‖ ^ 2 / 2 := by
    refine le_trans (Finset.sum_le_sum (fun i _ => hdi i)) ?_
    have hsub : v - u = ∑ i, c i • (b i - y i) := by
      rw [hv]
      simp [u,smul_sub,Finset.sum_sub_distrib]
    have he : ⟪v,v - u⟫ = ∑ i, c i * ⟪v,b i - y i⟫ := by
      rw [hsub,inner_sum]; simp [real_inner_smul_right]
    rw [← he,inner_sub_right,real_inner_self_eq_norm_sq,norm_sub_sq_real,normU]
    linarith
  have hvb : ‖v‖ ≤ ∑ i, d i * ‖b i‖ := by
    by_cases h0 : v = 0
    · rw [h0,norm_zero]
      exact Finset.sum_nonneg fun i _ => mul_nonneg
        (by dsimp [d]; split <;> simp [hc]) (norm_nonneg _)
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h0)
    rw [← sq,← real_inner_self_eq_norm_sq,Finset.mul_sum]
    conv_lhs => rhs; rw [hv]
    rw [inner_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [real_inner_smul_right]
    dsimp [d]
    split
    · next h =>
        simpa only [zero_mul,mul_zero] using
          (mul_nonpos_of_nonneg_of_nonpos (hc i) (normal i h))
    · rw [mul_left_comm ‖v‖]
      exact mul_le_mul_of_nonneg_left (real_inner_le_norm v _) (hc i)
  have hcap : (∑ i, ‖b i‖ ^ 2) ≤ 2 * weightConstant b ^ 2 := by
    unfold weightConstant
    rw [Real.sq_sqrt (by positivity)]
    linarith
  have hb : 0 ≤ weightConstant b := Real.sqrt_nonneg _
  have hsq := (pow_le_pow_left₀ (norm_nonneg _) hvb 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ d (fun i => ‖b i‖))
  have h := hsq.trans (mul_le_mul hd hcap (by positivity) (by positivity))
  apply le_of_sq_le_sq _ (mul_nonneg hb (norm_nonneg _))
  linarith
