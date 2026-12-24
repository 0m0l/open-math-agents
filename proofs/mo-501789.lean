import OMAStatements.S_mo_501789
import Mathlib

namespace OMA.S_mo_501789.Aux

open OMA.S_mo_501789

private lemma bNorm_mul (x y : Bioct) : bNorm (bMul x y) = bNorm x * bNorm y := by
  rcases x with ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩
  rcases y with ⟨⟨c0, c1, c2, c3⟩, ⟨d0, d1, d2, d3⟩⟩
  simp only [bNorm, bMul, cqNorm, cqMul, cqStar, Prod.mk_sub_mk, Prod.mk_add_mk]
  ring

private lemma bMul_alt_left (x y : Bioct) : bMul (bMul x x) y = bMul x (bMul x y) := by
  rcases x with ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩
  rcases y with ⟨⟨c0, c1, c2, c3⟩, ⟨d0, d1, d2, d3⟩⟩
  simp only [bMul, cqMul, cqStar, Prod.mk_sub_mk, Prod.mk_add_mk]
  refine Prod.ext
    (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))
    (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))

private lemma bMul_alt_right (x y : Bioct) : bMul (bMul y x) x = bMul y (bMul x x) := by
  rcases x with ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩
  rcases y with ⟨⟨c0, c1, c2, c3⟩, ⟨d0, d1, d2, d3⟩⟩
  simp only [bMul, cqMul, cqStar, Prod.mk_sub_mk, Prod.mk_add_mk]
  refine Prod.ext
    (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))
    (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))

private lemma bMul_trace_assoc (x y z : Bioct) :
    (bMul (bMul x y) z).1.1 = (bMul x (bMul y z)).1.1 := by
  rcases x with ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩
  rcases y with ⟨⟨c0, c1, c2, c3⟩, ⟨d0, d1, d2, d3⟩⟩
  rcases z with ⟨⟨e0, e1, e2, e3⟩, ⟨f0, f1, f2, f3⟩⟩
  simp only [bMul, cqMul, cqStar, Prod.mk_sub_mk, Prod.mk_add_mk]
  ring

private lemma real_bNorm_eq_zero {x : Bioct} (hr : isRealOct x) (hn : bNorm x = 0) : x = 0 := by
  rcases x with ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hr
  have hre := congrArg Complex.re hn
  simp only [bNorm, cqNorm, Complex.add_re, Complex.zero_re] at hre
  have hsq : ∀ z : ℂ, z.im = 0 → (z ^ 2).re = z.re ^ 2 := fun z hz => by
    rw [sq, Complex.mul_re, hz]; ring
  rw [hsq a0 h0, hsq a1 h1, hsq a2 h2, hsq a3 h3,
      hsq b0 h4, hsq b1 h5, hsq b2 h6, hsq b3 h7] at hre
  have hc : ∀ z : ℂ, z.im = 0 → z.re = 0 → z = 0 := fun z hi hr' => Complex.ext hr' hi
  have hs0 : 0 ≤ a0.re ^ 2 := sq_nonneg _
  have hs1 : 0 ≤ a1.re ^ 2 := sq_nonneg _
  have hs2 : 0 ≤ a2.re ^ 2 := sq_nonneg _
  have hs3 : 0 ≤ a3.re ^ 2 := sq_nonneg _
  have hs4 : 0 ≤ b0.re ^ 2 := sq_nonneg _
  have hs5 : 0 ≤ b1.re ^ 2 := sq_nonneg _
  have hs6 : 0 ≤ b2.re ^ 2 := sq_nonneg _
  have hs7 : 0 ≤ b3.re ^ 2 := sq_nonneg _
  have hr0 : a0.re = 0 := sq_eq_zero_iff.mp (by linarith)
  have hr1 : a1.re = 0 := sq_eq_zero_iff.mp (by linarith)
  have hr2 : a2.re = 0 := sq_eq_zero_iff.mp (by linarith)
  have hr3 : a3.re = 0 := sq_eq_zero_iff.mp (by linarith)
  have hr4 : b0.re = 0 := sq_eq_zero_iff.mp (by linarith)
  have hr5 : b1.re = 0 := sq_eq_zero_iff.mp (by linarith)
  have hr6 : b2.re = 0 := sq_eq_zero_iff.mp (by linarith)
  have hr7 : b3.re = 0 := sq_eq_zero_iff.mp (by linarith)
  refine Prod.ext
    (Prod.ext (hc a0 h0 hr0) (Prod.ext (hc a1 h1 hr1) (Prod.ext (hc a2 h2 hr2) (hc a3 h3 hr3))))
    (Prod.ext (hc b0 h4 hr4) (Prod.ext (hc b1 h5 hr5) (Prod.ext (hc b2 h6 hr6) (hc b3 h7 hr7))))

end OMA.S_mo_501789.Aux

open OMA.S_mo_501789 OMA.S_mo_501789.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_501789.main := by
  have he_ne1 : ePlus ≠ 0 := by
    intro h; have := congrArg (fun x : Bioct => x.1.1) h; simp [ePlus] at this
  have he_ne2 : eMinus ≠ 0 := by
    intro h; have := congrArg (fun x : Bioct => x.1.1) h; simp [eMinus] at this
  have he_sum : ePlus + eMinus = bOne := by
    simp only [ePlus, eMinus, bOne, Prod.mk_add_mk]
    refine Prod.ext
      (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))
      (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))
  have he_pp : bMul ePlus ePlus = ePlus := by
    simp only [ePlus, bMul, cqMul, cqStar, Prod.mk_sub_mk, Prod.mk_add_mk]
    refine Prod.ext
      (Prod.ext (by ring_nf; simp only [Complex.I_sq]; ring_nf; try norm_num)
        (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))
      (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))
  have he_mm : bMul eMinus eMinus = eMinus := by
    simp only [eMinus, bMul, cqMul, cqStar, Prod.mk_sub_mk, Prod.mk_add_mk]
    refine Prod.ext
      (Prod.ext (by ring_nf; simp only [Complex.I_sq]; ring_nf; try norm_num)
        (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))
      (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))
  have he_pm : bMul ePlus eMinus = 0 := by
    simp only [ePlus, eMinus, bMul, cqMul, cqStar, Prod.mk_sub_mk, Prod.mk_add_mk, Prod.zero_eq_mk]
    refine Prod.ext
      (Prod.ext (by ring_nf; simp only [Complex.I_sq]; ring_nf; try norm_num)
        (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))
      (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))
  have he_mp : bMul eMinus ePlus = 0 := by
    simp only [ePlus, eMinus, bMul, cqMul, cqStar, Prod.mk_sub_mk, Prod.mk_add_mk, Prod.zero_eq_mk]
    refine Prod.ext
      (Prod.ext (by ring_nf; simp only [Complex.I_sq]; ring_nf; try norm_num)
        (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))
      (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))
  have he_np : bNorm ePlus = 0 := by
    simp only [bNorm, cqNorm, ePlus]
    ring_nf; simp [Complex.I_sq]
  have he_nm : bNorm eMinus = 0 := by
    simp only [bNorm, cqNorm, eMinus]
    ring_nf; simp [Complex.I_sq]
  refine ⟨⟨by simp [Bioct, CQuat, Module.finrank_prod],
           by simp [Bioct, CQuat, Module.finrank_prod, Complex.finrank_real_complex]⟩,
    fun x y z => ⟨bNorm_mul x y, bMul_alt_left x y, bMul_alt_right x y, bMul_trace_assoc x y z⟩,
    ?_,
    ⟨he_ne1, he_ne2, he_sum, he_pp, he_mm, he_pm, he_mp, he_np, he_nm⟩,
    ?_, ?_, ?_, ?_⟩
  · refine ⟨((0, 1, 0, 0), (0, 0, 0, 0)), ((0, 0, 1, 0), (0, 0, 0, 0)), ((0, 0, 0, 0), (1, 0, 0, 0)), ?_⟩
    intro h
    have hc := congrArg (fun x : Bioct => x.2.2.2.2) h
    simp [bMul, cqMul, cqStar] at hc; norm_num at hc
  · refine ⟨bOne, bOne + eMinus, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have : eMinus = 0 := by
        have := congrArg (fun x => x - bOne) h
        simpa using this.symm
      exact he_ne2 this
    · intro h
      have hmem : (eMinus, eMinus) ∈ bLine bOne := by
        change eMinus = bMul bOne eMinus
        have hd : ∀ a b c : Bioct, bMul (a + b) c = bMul a c + bMul b c := fun a b c => by
          rcases a with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩; rcases b with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩
          rcases c with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩
          simp only [bMul, cqMul, cqStar, Prod.mk_add_mk, Prod.mk_sub_mk]
          exact Prod.ext (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))
            (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))
        rw [← he_sum, hd, he_pm, he_mm, zero_add]
      rw [h] at hmem
      simp only [bLine, Set.mem_ofPred_eq] at hmem
      have hadd : bMul (bOne + eMinus) eMinus = eMinus + eMinus := by
        have hd : ∀ a b c : Bioct, bMul (a + b) c = bMul a c + bMul b c := fun a b c => by
          rcases a with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩; rcases b with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩
          rcases c with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩
          simp only [bMul, cqMul, cqStar, Prod.mk_add_mk, Prod.mk_sub_mk]
          refine Prod.ext
            (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))
            (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))
        rw [hd, show bMul bOne eMinus = eMinus by
          simp [bOne, eMinus, bMul, cqMul, cqStar, Prod.zero_eq_mk], he_mm]
      rw [hadd] at hmem
      exact he_ne2 (by simpa using (congrArg (fun x => x - eMinus) hmem).symm)
    · simp [bLine, bMul, cqMul, cqStar, Prod.zero_eq_mk]
    · have h1 : bMul bOne ePlus = ePlus := by simp [bOne, ePlus, bMul, cqMul, cqStar, Prod.zero_eq_mk]
      have hd : bMul (bOne + eMinus) ePlus = bMul bOne ePlus + bMul eMinus ePlus := by
        simp only [bOne, eMinus, ePlus, bMul, cqMul, cqStar, Prod.mk_add_mk, Prod.mk_sub_mk]
        refine Prod.ext
          (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))
          (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))
      exact ⟨by simp [bLine, h1], by simp [bLine, hd, h1, he_mp]⟩
    · intro h; exact he_ne1 (congrArg Prod.fst h)
    · have hinj : Function.Injective (fun t : ℂ => (t • ePlus, t • ePlus)) := by
        intro s t h
        have h0 := congrArg (fun p : Bioct × Bioct => p.1.1.1) h
        simp [ePlus] at h0
        exact h0
      refine Set.infinite_of_injective_forall_mem hinj fun t => ?_
      have hs : ∀ c x : Bioct, bMul c (t • x) = t • bMul c x := fun c x => by
        rcases c with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩; rcases x with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩
        simp only [bMul, cqMul, cqStar, Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk, Prod.mk_add_mk]
        refine Prod.ext
          (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))
          (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))
      have h1 : bMul bOne ePlus = ePlus := by simp [bOne, ePlus, bMul, cqMul, cqStar, Prod.zero_eq_mk]
      have hd : bMul (bOne + eMinus) ePlus = ePlus := by
        have h2 : bMul (bOne + eMinus) ePlus = bMul bOne ePlus + bMul eMinus ePlus := by
          simp only [bOne, eMinus, ePlus, bMul, cqMul, cqStar, Prod.mk_add_mk, Prod.mk_sub_mk]
          refine Prod.ext
            (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))
            (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))
        rw [h2, h1, he_mp, add_zero]
      exact ⟨by simp [bLine, hs, h1], by simp [bLine, hs, hd]⟩
  · intro c₁ c₂ x hc1 hc2 hx hne heq
    have hsub : bMul (c₁ - c₂) x = 0 := by
      have hd : ∀ a b c : Bioct, bMul (a - b) c = bMul a c - bMul b c := fun a b c => by
        rcases a with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩; rcases b with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩
        rcases c with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩
        simp only [bMul, cqMul, cqStar, Prod.mk_sub_mk, Prod.mk_add_mk]
        refine Prod.ext
          (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))
          (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))
      rw [hd, heq, sub_self]
    have hnm : bNorm (c₁ - c₂) * bNorm x = 0 := by
      rw [← bNorm_mul, hsub]; simp [bNorm, cqNorm]
    have hd_real : isRealOct (c₁ - c₂) := by
      obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩ := hc1
      obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7⟩ := hc2
      simp [isRealOct, a0,a1,a2,a3,a4,a5,a6,a7,b0,b1,b2,b3,b4,b5,b6,b7]
    have hd_ne : bNorm (c₁ - c₂) ≠ 0 := fun h0 =>
      hne (sub_eq_zero.mp (real_bNorm_eq_zero hd_real h0))
    exact real_bNorm_eq_zero hx ((mul_eq_zero.mp hnm).resolve_left hd_ne)
  · simp [dimSpin]
  · refine ⟨?_, ?_⟩
    · refine Prod.ext ?_ ?_
      · change (Multiplicative.ofAdd (1 : ZMod 4)) ^ 4 = Multiplicative.ofAdd 0
        rw [← ofAdd_nsmul]; decide
      · change Complex.I ^ 4 = 1
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
    · intro h
      have h1 := congrArg Prod.snd h
      change Complex.I ^ 2 = 1 at h1
      rw [Complex.I_sq] at h1; norm_num at h1
