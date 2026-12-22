import OMAStatements.S_mo_198405

namespace OMA.S_mo_198405
open Matrix Finset
noncomputable section

private theorem had {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (H : Matrix ι ι ℝ)
    (hrow : ∀ i, ∑ j, (H i j)^2 ≤ 1) : |H.det| ≤ 1 := by
  classical
  let N := Fintype.card ι
  have hN : 0 < N := Fintype.card_pos
  have hp : (0:ℝ)<N := by exact_mod_cast hN
  let G := H*Hᵀ
  have hg : G.PosSemidef := by simpa [G] using posSemidef_self_mul_conjTranspose H
  let e := hg.1.eigenvalues
  have he i : 0 ≤ e i := hg.eigenvalues_nonneg i
  have hd : H.det^2=∏ i, e i := by
    calc H.det^2 = G.det := by simp [G,det_mul,pow_two]
         _ = _ := by simpa [e] using hg.1.det_eq_prod_eigenvalues
  have hs : ∑ i, e i ≤ (N:ℝ) := by
    calc
      _ = G.trace := by simpa [e] using hg.1.trace_eq_sum_eigenvalues.symm
      _ ≤ ∑ _ : ι, (1:ℝ) := Finset.sum_le_sum (fun i _ => by simpa [G,mul_apply,pow_two] using hrow i)
      _ = _ := by simp [N]
  let w := fun _ : ι => (N:ℝ)⁻¹
  have hw i : 0 ≤ w i := (inv_pos.mpr hp).le
  have h1 : ∑ i, w i=1 := by simp [w,N,hp.ne']
  have hm : ∑ i, w i*e i ≤ 1 := by
    simp only [w,←Finset.mul_sum]
    simpa [hp.ne'] using mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hp.le)
  have hgeom : (∏ i, e i ^ w i)=(H.det^2)^((N:ℝ)⁻¹) := by
    rw [hd]
    exact Real.finsetProd_rpow univ e (fun i _ => he i) _
  have hle := (Real.geom_mean_le_arith_mean_weighted univ w e (fun i _ => hw i) h1
    (fun i _ => he i)).trans hm
  rw [hgeom] at hle
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (sq_nonneg _) _) hle N
  rw [Real.rpow_inv_natCast_pow (sq_nonneg _) hN.ne',one_pow] at hpow
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

private theorem energy_row {n : ℕ} (hn : 0 < n) (s : ℝ) (w : Fin n → ℝ)
    (hw : ∑ j, w j=0) :
    (1-s)^2 + ∑ j, (s/n+w j)^2 = 1-shape n s+∑ j, (w j)^2 := by
  have he (j : Fin n) : (s/n+w j)^2 = (s/n)^2 + (2*(s/n))*w j + (w j)^2 := by ring
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,hw,mul_zero,add_zero,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,shape]
  field_simp [show (n:ℝ) ≠ 0 by exact_mod_cast hn.ne']
  ring

private theorem ball_bound {n : ℕ} (hn : 0 < n) (u : Idx n → ℝ) (v : Idx n → Fin n → ℝ)
    (hs : ∀ i, ∑ j, v i j = 0) (hb : ∀ i, ∑ j, (v i j)^2 ≤ shape n (u i)) :
    |(bary u v).det| ≤ 1 := by
  apply had
  intro i
  simp only [bary,Matrix.of_apply,Fintype.sum_sum_type,Fintype.sum_unique,Sum.elim_inl,Sum.elim_inr]
  rw [energy_row hn _ _ (hs i)]
  linarith [hb i]

end
end OMA.S_mo_198405

namespace OMA.S_mo_198405
noncomputable section

private theorem scalar {n : ℕ} (hn : 2 ≤ n) {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) :
    0 < stretch n h ∧
    (stretch n h)^2 * (1-1/(n:ℝ)) = shape n h ∧
    ∀ s : ℝ, 0 ≤ s → (s ≤ 1 ∨ h=1) →
      shape n (h*s) ≤ (stretch n h)^2 * shape n s := by
  have hN : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hd : (0:ℝ) < n-1 := by linarith
  have hnum : 0 < 2*(n:ℝ) - (n+1)*h := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ n+1 by linarith) (sub_nonneg.mpr h1)]
  have hb := div_pos (mul_pos hh hnum) hd
  have hb2 : (stretch n h)^2 = h*(2*n-(n+1)*h)/(n-1:ℝ) := Real.sq_sqrt hb.le
  refine ⟨Real.sqrt_pos.mpr hb,?_,?_⟩
  · rw [hb2,shape]
    field_simp [hn0.ne',hd.ne']
  · intro s hs hr
    have hid : (stretch n h)^2 * shape n s - shape n (h*s) =
        (2*h*(n+1)/(n-1))*(1-h)*s*(1-s) := by
      rw [hb2,shape,shape]
      field_simp [hn0.ne',hd.ne']
      ring
    apply sub_nonneg.mp
    rw [hid]
    rcases hr with hsmall|rfl
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h1)) hs) (sub_nonneg.mpr hsmall)
    · simp

private theorem zeroSumScale {n : ℕ} (w : Fin n → ℝ) (hw : ∑ j, w j=0) (b : ℝ) :
    ∑ j, b*w j=0 := by rw [← Finset.mul_sum,hw,mul_zero]

end
end OMA.S_mo_198405

namespace OMA.S_mo_198405
open Matrix Finset
noncomputable section

private def core (n : ℕ) (h b : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => b*(if i=j then 1 else 0) + (h-b)/n

private def frame (n : ℕ) (h b : ℝ) : Matrix (Idx n) (Idx n) ℝ :=
  Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 (Matrix.of fun _ _ => 1-h) (core n h b)

private theorem detFrame {n : ℕ} (hn : 0 < n) (h b : ℝ) (hb : 0 < b) :
    (frame n h b).det = h*b^(n-1) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  let u : Fin n → ℝ := fun _ => (h-b)/(n*b)
  let v : Fin n → ℝ := fun _ => 1
  have he : core n h b = b • (1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit v) := by
    ext i j
    simp [core,Matrix.one_apply,Matrix.mul_apply,u,v,Matrix.smul_apply,smul_eq_mul]
    split <;> field_simp [hb.ne',hn']
    ring
  rw [frame,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,one_mul,he,Matrix.det_smul,
    Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp only [Fintype.card_fin,dotProduct,v,u,one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have e : b^n=b^(n-1)*b := by rw [←pow_succ]; congr 1; omega
  rw [e]
  field_simp [hb.ne',hn']
  ring

private theorem scaleBary {n : ℕ} (hn : 0 < n) (u : Idx n → ℝ) (v : Idx n → Fin n → ℝ)
    (hs : ∀ i, ∑ j, v i j=0) (h b : ℝ) :
    bary u v * frame n h b = bary (fun i => h*u i) (fun i j => b*v i j) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have sum (i : Idx n) : ∑ l, (u i/n+v i l) = u i := by
    simp [Finset.sum_add_distrib,hs]
    field_simp
  ext i j
  cases j with
  | inl a =>
    cases a
    simp only [mul_apply,Fintype.sum_sum_type,Fintype.sum_unique,bary,of_apply,frame,fromBlocks,
      Sum.elim_inl,Sum.elim_inr,one_apply_eq,mul_one,← Finset.sum_mul,sum]
    ring
  | inr j =>
    simp only [mul_apply,Fintype.sum_sum_type,Fintype.sum_unique,bary,of_apply,frame,fromBlocks,core,
      Sum.elim_inl,Sum.elim_inr,Matrix.zero_apply,mul_zero,zero_add,mul_add,Finset.sum_add_distrib,
      ← Finset.sum_mul,sum]
    simp [mul_ite]
    ring

end
end OMA.S_mo_198405

namespace OMA.S_mo_198405
open Matrix Finset
noncomputable section

private def pole {n : ℕ} : Idx n → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
private def side {n : ℕ} : Idx n → Fin n → ℝ :=
  Sum.elim (fun _ _ => 0) (fun i j => (if i=j then 1 else 0) - 1/(n:ℝ))

private theorem sideSum {n : ℕ} (hn : 0 < n) (i : Idx n) : ∑ j, side i j=0 := by
  cases i with
  | inl a => simp [side]
  | inr i =>
    simp [side,Finset.sum_sub_distrib,show (n:ℝ) ≠ 0 by exact_mod_cast hn.ne']

private theorem sideSq {n : ℕ} (hn : 0 < n) (i : Fin n) :
    ∑ j, (side (Sum.inr i) j)^2 = 1-1/(n:ℝ) := by
  have he (j : Fin n) : (side (Sum.inr i) j)^2 =
      (if j=i then (1-2/(n:ℝ)) else 0) + (1/(n:ℝ))^2 := by
    by_cases h : j=i <;> simp [side,h,Ne.symm]
    ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [show (n:ℝ) ≠ 0 by exact_mod_cast hn.ne']
  ring

private theorem refBary (n : ℕ) : bary (@pole n) side = 1 := by
  ext i j
  cases i with
  | inl a => cases a; cases j with
             | inl b => cases b; simp [bary,pole,side]
             | inr j => simp [bary,pole,side]
  | inr i =>
    cases j with
    | inl b => simp [bary,pole]
    | inr j => by_cases h : i=j <;> simp [bary,pole,side,Matrix.one_apply,h]

private theorem achieve {n : ℕ} (hn : 2 ≤ n) {ε h b : ℝ}
    (hdep : (n+1 : ℝ)*h ≤ n*ε) (hnε : 0 ≤ ε) (hh : 0 < h) (hb : 0 < b)
    (he : b^2*(1-1/(n:ℝ))=shape n h) :
    ∃ u v, admissible n ε u v ∧ |(bary u v).det| = h*b^(n-1) := by
  have hn' : 0<n := by omega
  refine ⟨fun i => h*pole i,fun i j => b*side i j,?_,?_⟩
  · intro i
    refine ⟨?_,?_,zeroSumScale _ (sideSum hn' i) b,?_⟩
    · cases i <;> simp [pole,hh.le]
    · cases i <;> simp [pole,hdep,mul_nonneg (Nat.cast_nonneg n) hnε]
    · cases i with
      | inl a => simp [pole,side,shape]
      | inr i => simpa [pole,mul_pow,← Finset.mul_sum,sideSq hn'] using he.le
  · rw [← scaleBary hn' pole side (sideSum hn') h b,refBary,Matrix.one_mul,detFrame hn' h b hb,
      abs_of_nonneg (mul_nonneg hh.le (pow_nonneg hb.le _))]

end
end OMA.S_mo_198405

namespace OMA.S_mo_198405
open Matrix Finset
noncomputable section

private theorem upperVol {n : ℕ} (hn : 2 ≤ n) {ε h b : ℝ} (hh : 0 < h) (hb : 0 < b)
    (hscale : ∀ s : ℝ, 0 ≤ s → (s ≤ 1 ∨ h=1) → shape n (h*s) ≤ b^2*shape n s)
    (u : Idx n → ℝ) (v : Idx n → Fin n → ℝ) (hA : admissible n ε u v)
    (hdepth : ∀ i, u i ≤ h ∨ h=1) : |(bary u v).det| ≤ h*b^(n-1) := by
  let p (i : Idx n) := u i/h
  let w (i : Idx n) (j : Fin n) := v i j/b
  have hpu (i : Idx n) : h*p i = u i := by dsimp [p]; field_simp
  have hwu (i : Idx n) (j : Fin n) : b*w i j=v i j := by dsimp [w]; field_simp
  have hs (i : Idx n) : ∑ j, w i j=0 := by
    simp [w,← Finset.sum_div,(hA i).2.2.1]
  have hnorm (i : Idx n) : ∑ j, (w i j)^2 ≤ shape n (p i) := by
    have hs' := hscale (p i) (div_nonneg (hA i).1 hh.le)
      ((hdepth i).imp_left (fun t => (div_le_one hh).mpr t))
    rw [hpu] at hs'
    simpa only [w,div_pow,←Finset.sum_div] using
      (div_le_iff₀ (sq_pos_of_pos hb)).mpr (by
        rw [mul_comm (shape n (p i))]
        exact (hA i).2.2.2.trans hs')
  have hmat := scaleBary (show 0<n by omega) p w hs h b
  simp only [hpu,hwu] at hmat
  rw [← hmat,Matrix.det_mul,abs_mul,detFrame (by omega) h b hb,
    abs_of_nonneg (mul_nonneg hh.le (pow_nonneg hb.le _))]
  exact mul_le_of_le_one_left (by positivity) (ball_bound (by omega) p w hs hnorm)

end
end OMA.S_mo_198405

open OMA.S_mo_198405 in
theorem OMA.solution : type_of% @OMA.S_mo_198405.main := by
  refine ⟨fun ε hε _ => by rw [Real.diam_Icc (by linarith)]; ring,?_⟩
  intro n hn ε hε _
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  let H := (n:ℝ)*ε/(n+1)
  let h := q n ε
  let b := stretch n h
  have hp : 0 < h := lt_min (by norm_num) (div_pos (mul_pos hn' hε) (by positivity))
  have h1 : h ≤ 1 := min_le_left .. 
  obtain ⟨hb,hs,hsc⟩ := scalar hn hp h1
  have hdep : (n+1 : ℝ)*h ≤ n*ε := by
    have hh : h ≤ H := min_le_right .. 
    simpa [mul_comm] using (le_div_iff₀ (show (0:ℝ)<n+1 by positivity)).mp hh
  obtain ⟨u,v,hu,he⟩ := achieve hn hdep hε.le hp hb hs
  refine ⟨⟨u,v,hu,by simpa [volume,optimalVolume,h,b] using congrArg (regularVolume n * ·) he⟩,?_⟩
  rintro _ ⟨p,w,ha,rfl⟩
  apply mul_le_mul_of_nonneg_left _ (by unfold regularVolume; positivity)
  apply upperVol hn hp hb hsc p w ha
  intro i
  by_cases hH : 1 ≤ H
  · exact Or.inr (min_eq_left hH)
  · left
    change p i ≤ min 1 H
    rw [min_eq_right (le_of_not_ge hH)]
    apply (le_div_iff₀ (by positivity)).mpr
    simpa [mul_comm] using (ha i).2.1
