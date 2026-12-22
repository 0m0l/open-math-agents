import OMAStatements.S_mo_295723

open OMA.S_mo_295723

namespace OMA.P_mo_295723

open MvPolynomial
open scoped BigOperators

theorem bilinear (m n K : ℕ) (hm : 0 < m) (hn : 0 < n) (hK : K + 2 = m + n)
    (A : Fin K → Matrix (Fin m) (Fin n) ℂ) :
    ∃ (x : Fin n → ℂ) (y : Fin m → ℂ),
      x ≠ 0 ∧ y ≠ 0 ∧ ∀ k, dotProduct y ((A k).mulVec x) = 0 := by
  classical
  let S := MvPolynomial (Fin m × Fin n) ℂ
  let T := MvPolynomial (Fin m ⊕ Fin n) ℂ
  let f : S →ₐ[ℂ] T := aeval fun p : Fin m × Fin n => X (Sum.inl p.1) * X (Sum.inr p.2)
  have hf (p : Fin m × Fin n) : f (X p) = X (Sum.inl p.1) * X (Sum.inr p.2) :=
    aeval_X _ _
  let B := f.range
  let g : S →ₐ[ℂ] B := f.rangeRestrict
  have hg : Function.Surjective g := f.rangeRestrict_surjective
  letI : IsNoetherianRing B := isNoetherianRing_of_surjective S B g.toRingHom hg
  let w : Fin m ⊕ Fin n → ℕ := Sum.elim
    (fun i => if i.val + 1 = m then m+n else i.val) (fun j => m-1+j.val)
  let cut (t : ℕ) : T →ₐ[ℂ] T := aeval fun i => if t ≤ w i then X i else 0
  have hcutX (t : ℕ) (i : Fin m ⊕ Fin n) : cut t (X i) = (if t ≤ w i then X i else 0) :=
    aeval_X _ _
  let P (t : ℕ) : Ideal B := RingHom.ker ((cut t).comp B.val).toRingHom
  have hprime (t : ℕ) : (P t).IsPrime := RingHom.ker_isPrime _
  have hcut (t : ℕ) : (cut (t+1)).comp (cut t) = cut (t+1) := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases hi : t ≤ w i
    · simp only [AlgHom.comp_apply, hcutX, if_pos hi]
    · have hi' : ¬ t+1 ≤ w i := by omega
      simp only [AlgHom.comp_apply, hcutX, if_neg hi, if_neg hi', map_zero]
  have hp_lt (t : ℕ) (ht : t < m+n-1) : P t < P (t+1) := by
    have hle : P t ≤ P (t+1) := by
      intro b hb
      change cut t b.val = 0 at hb
      change cut (t+1) b.val = 0
      have hh := AlgHom.congr_fun (hcut t) b.val
      change cut (t+1) (cut t b.val) = cut (t+1) b.val at hh
      rw [← hh, hb, map_zero]
    have hw : ∃ i : Fin m, ∃ j : Fin n,
        t ≤ w (Sum.inl i) ∧ t ≤ w (Sum.inr j) ∧
          (w (Sum.inl i) = t ∨ w (Sum.inr j) = t) := by
      by_cases h : t < m-1
      · refine ⟨⟨t, by omega⟩, ⟨0, hn⟩, ?_⟩
        have h' : t+1 ≠ m := by omega
        simp [w, h', show t ≤ m-1 by omega]
      · refine ⟨⟨m-1, by omega⟩, ⟨t-(m-1), by omega⟩, ?_⟩
        simp [w, show m-1+1=m by omega, show t ≤ m+n by omega,
          show m-1+(t-(m-1))=t by omega]
    obtain ⟨i,j,hi,hj,he⟩ := hw
    have hmem : g (X (i,j)) ∈ P (t+1) := by
      change cut (t+1) (f (X (i,j))) = 0
      rw [hf, map_mul, hcutX, hcutX]
      rcases he with he | he
      · simp [he]
      · simp [he]
    have hnot : g (X (i,j)) ∉ P t := by
      change cut t (f (X (i,j))) ≠ 0
      rw [hf, map_mul, hcutX, hcutX, if_pos hi, if_pos hj]
      exact mul_ne_zero (X_ne_zero _) (X_ne_zero _)
    exact lt_of_le_not_ge hle (fun hh => hnot (hh hmem))
  have hheight (t : ℕ) (ht : t ≤ m+n-1) : (t : ℕ∞) ≤ (P t).height := by
    induction t with
    | zero => simp
    | succ t ih =>
      letI := hprime t
      letI := hprime (t+1)
      have hh := Ideal.height_add_one_le_of_lt_of_isPrime (hp_lt t (by omega))
      rw [Nat.cast_succ]
      exact (add_le_add_left (ih (by omega)) 1).trans hh
  let L (k : Fin K) : S := ∑ i, ∑ j, C (A k i j) * X (i,j)
  let I : Ideal B := Ideal.span (↑(Finset.univ.image (fun k => g (L k))) : Set B)
  let E := P (m+n-1)
  letI : E.IsPrime := hprime _
  have hfinal : (cut (m+n-1)).comp f = (Algebra.ofId ℂ T).comp (aeval (fun _ : Fin m × Fin n => (0 : ℂ))) := by
    apply MvPolynomial.algHom_ext
    intro p
    have hj : ¬ m+n-1 ≤ w (Sum.inr p.2) := by
      dsimp [w]
      have := p.2.isLt
      omega
    simp only [AlgHom.comp_apply, hf, map_mul, hcutX, hj, if_false, mul_zero, aeval_X, map_zero]
  have hie : I ≤ E := by
    apply Ideal.span_le.mpr
    intro b hb
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hb
    change cut (m+n-1) (f (L k)) = 0
    have hh := AlgHom.congr_fun hfinal (L k)
    change cut (m+n-1) (f (L k)) = (Algebra.ofId ℂ T) (aeval (fun _ : Fin m × Fin n => (0 : ℂ)) (L k)) at hh
    rw [hh]
    simp only [L, map_sum, map_mul, aeval_X, mul_zero, Finset.sum_const_zero, map_zero]
  by_contra h
  have hmin : E ∈ I.minimalPrimes := by
    refine ⟨⟨inferInstance, hie⟩, ?_⟩
    intro Q hQ hqe
    haveI : Q.IsPrime := hQ.1
    let J : Ideal S := Ideal.comap g.toRingHom Q
    haveI : J.IsPrime := Ideal.comap_isPrime _ Q
    have hz (z : Fin m × Fin n → ℂ) (hz : z ∈ zeroLocus ℂ J) : z = 0 := by
      by_contra hz0
      obtain ⟨p, hp⟩ := Function.ne_iff.mp hz0
      change z p ≠ 0 at hp
      let a := p.1
      let b := p.2
      have hab : z (a,b) ≠ 0 := hp
      have hr (i : Fin m) (j : Fin n) : z (i,b)*z (a,j) = z (i,j)*z (a,b) := by
        let r : S := X (i,b)*X (a,j)-X (i,j)*X (a,b)
        have hrj : r ∈ J := by
          change g r ∈ Q
          have hr0 : g r = 0 := by
            apply Subtype.ext
            change f r = 0
            simp only [r, map_sub, map_mul, hf]
            rw [sub_eq_zero]
            ac_rfl
          rw [hr0]
          exact Q.zero_mem
        have hh := hz r hrj
        simpa [r, sub_eq_zero] using hh
      let x : Fin n → ℂ := fun j => z (a,j) / z (a,b)
      let y : Fin m → ℂ := fun i => z (i,b)
      have hxy (i : Fin m) (j : Fin n) : y i * x j = z (i,j) := by
        dsimp [x,y]
        rw [← mul_div_assoc, hr, mul_div_cancel_right₀ _ hab]
      apply h
      refine ⟨x,y, ?_, ?_, ?_⟩
      · intro e
        have := congrFun e b
        simp [x, hab] at this
      · intro e
        exact hab (congrFun e a)
      · intro k
        have hl : L k ∈ J := hQ.2 (Ideal.subset_span (by simp))
        have hh := hz (L k) hl
        simp only [L, map_sum, map_mul, aeval_C, aeval_X, Algebra.algebraMap_self,
          RingHom.id_apply] at hh
        simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, ← hxy, mul_assoc, mul_left_comm, mul_comm] using hh
    intro u hu
    obtain ⟨v, rfl⟩ := hg u
    change cut (m+n-1) (f v) = 0 at hu
    have hv : aeval (0 : Fin m × Fin n → ℂ) v = 0 := by
      have hh := AlgHom.congr_fun hfinal v
      change cut (m+n-1) (f v) = (Algebra.ofId ℂ T) (aeval (fun _ : Fin m × Fin n => (0 : ℂ)) v) at hh
      rw [hu] at hh
      exact (map_eq_zero_iff (Algebra.ofId ℂ T) (RingHom.injective _)).mp hh.symm
    have hvj : v ∈ J := by
      rw [← (inferInstance : J.IsPrime).radical, ← vanishingIdeal_zeroLocus_eq_radical (K := ℂ) J]
      exact fun z hz' => hz z hz' ▸ hv
    exact hvj
  have hh := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
  have hc : (Finset.univ.image (fun k => g (L k))).card ≤ K :=
    (Finset.card_image_le).trans (by simp)
  have hbad : ((m+n-1 : ℕ) : ℕ∞) ≤ (K : ℕ∞) :=
    (hheight _ le_rfl).trans (hh.trans (by exact_mod_cast hc))
  exact (by omega : ¬ m+n-1 ≤ K) (by exact_mod_cast hbad)

end OMA.P_mo_295723

theorem OMA.solution : type_of% @OMA.S_mo_295723.main := by
  intro m n K hm hn hK A _ _ _ _
  exact OMA.P_mo_295723.bilinear m n K hm hn hK A
