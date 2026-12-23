import OMAStatements.S_mo_378228

namespace OMA.S_mo_378228
open Set Finset
open scoped InnerProductSpace

private lemma exists_retraction : ∃ L : ℝ →ₗ[ℚ] ℝ,
    (∀ a : ℚ, L a = a) ∧ ∀ x, ∃ a : ℚ, L x = a := by
  let f := Algebra.linearMap ℚ ℝ
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (Rat.cast_injective (α:=ℝ)))
  refine ⟨f.comp g,fun a => ?_,fun x => ⟨g x,rfl⟩⟩
  have he := LinearMap.congr_fun hg a
  exact congrArg f he

private noncomputable def coordMap {n : ℕ} (L : ℝ →ₗ[ℚ] ℝ) : E n →ₗ[ℚ] E n where
  toFun x := WithLp.toLp 2 (fun j => L (x j))
  map_add' x y := by ext j; exact L.map_add _ _
  map_smul' t x := by ext j; exact L.map_smul t _

private lemma mixed_mul (L : ℝ →ₗ[ℚ] ℝ) (x : ℝ) (t : ℚ) :
    L (x*(t:ℝ)) = L x*(t:ℝ) := by
  simpa [Algebra.smul_def,mul_comm] using L.map_smul t x

private lemma map_atom {n : ℕ} (L : ℝ →ₗ[ℚ] ℝ) (a : ℝ) (p : Fin n → ℚ) :
    coordMap L (a • embed p) = L a • embed p := by
  ext j
  exact mixed_mul L a (p j)
private lemma fix_atom {n : ℕ} (L : ℝ →ₗ[ℚ] ℝ) (h : ∀ a : ℚ, L a = a) (p : Fin n → ℚ) :
    coordMap L (embed p) = embed p := by ext j; exact h (p j)
private lemma map_dot {n : ℕ} (L : ℝ →ₗ[ℚ] ℝ) (x : E n) (p : Fin n → ℚ) :
    L ⟪x,embed p⟫_ℝ = ⟪coordMap L x,embed p⟫_ℝ := by
  simp only [PiLp.inner_apply,Real.inner_apply,map_sum]
  exact Finset.sum_congr rfl fun j _ => mixed_mul L (x j) (p j)
end OMA.S_mo_378228

namespace OMA.S_mo_378228
open Set Finset
open scoped InnerProductSpace

private lemma rational_active {n : ℕ} {ι : Type} [Fintype ι] (p : ι → Fin n → ℚ)
    (q : Fin n → ℚ) (w : ι → ℝ) (hw : ∀ i, 0≤w i) (hw1 : ∑ i,w i=1)
    (x : E n) (hx : ∑ i,w i • embed (p i)=x)
    (hgrad : ∀ i, 0 ≤ ⟪x-embed q,embed (p i)-x⟫_ℝ) : ∃ r : Fin n → ℚ, embed r=x := by
  classical
  let t := ⟪x-embed q,x⟫_ℝ
  have hav : ∑ i, w i * ⟪x-embed q,embed (p i)-x⟫_ℝ = 0 := by
    simp only [inner_sub_right,mul_sub,Finset.sum_sub_distrib]
    rw [← Finset.sum_mul,hw1,one_mul]
    simp only [← real_inner_smul_right,← inner_sum,hx,sub_self]
  have hc (i) (hi : w i ≠ 0) : ⟪x-embed q,embed (p i)⟫_ℝ = t := by
    have hu := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hw i) (hgrad i))).mp
      hav i (Finset.mem_univ _)
    have hi' := (mul_eq_zero.mp hu).resolve_left hi
    rw [inner_sub_right] at hi'
    exact sub_eq_zero.mp hi'
  obtain ⟨L,hL,hrat⟩ := exists_retraction
  let z := coordMap L x
  have hz : ∑ i,L (w i) • embed (p i)=z := by
    have he := congrArg (coordMap L) hx
    simpa only [map_sum,map_atom] using he
  have hlw : ∑ i,L (w i)=1 := by
    rw [← map_sum,hw1]
    simpa using hL 1
  have hdot (i) (hi : w i ≠ 0) : ⟪x-z,embed (p i)⟫_ℝ = t-L t := by
    have hh := congrArg L (hc i hi)
    rw [map_dot,map_sub,fix_atom L hL] at hh
    rw [show x-z = (x-embed q)-(z-embed q) by abel,inner_sub_left,hc i hi,hh]
  have hs (u : ι → ℝ) (hu : ∑ i,u i=1) (hzero : ∀ i, w i=0 → u i=0) :
      ⟪x-z,∑ i,u i • embed (p i)⟫_ℝ = t-L t := by
    simp only [inner_sum,real_inner_smul_right]
    calc
      _ = ∑ i, u i * (t-L t) := Finset.sum_congr rfl fun i _ => by
        by_cases h : w i=0
        · simp [hzero i h]
        · rw [hdot i h]
      _ = _ := by rw [← Finset.sum_mul,hu,one_mul]
  have h1 := hs w hw1 (fun _ h => h)
  have h2 := hs (fun i => L (w i)) hlw (fun i h => by simp [h])
  rw [hx] at h1
  rw [hz] at h2
  have eq : x=z := sub_eq_zero.mp (inner_self_eq_zero.mp (show ⟪x-z,x-z⟫_ℝ=0 by
    rw [inner_sub_right,h1,h2,sub_self]))
  choose r hr using fun j : Fin n => hrat (x j)
  refine ⟨r,?_⟩
  calc
    embed r = z := by ext j; exact (hr j).symm
    _ = x := eq.symm
end OMA.S_mo_378228

open OMA.S_mo_378228 Set Finset
open scoped InnerProductSpace
theorem OMA.solution : type_of% @OMA.S_mo_378228.main := by
  classical
  intro n k hk V q
  let C := poly V
  have hc : Convex ℝ C := convex_convexHull ℝ _
  have hcp : IsCompact C := (finite_range (fun i => embed (V i))).isCompact_convexHull ℝ
  have hne : C.Nonempty := ⟨embed (V ⟨0,hk⟩),subset_convexHull ℝ _ ⟨_,rfl⟩⟩
  obtain ⟨x,hx,hm⟩ := exists_norm_eq_iInf_of_complete_convex hne hcp.isComplete hc (embed q)
  have hvari := (norm_eq_iInf_iff_real_inner_le_zero hc hx).mp hm
  have hpos (y) (hy : y ∈ C) : 0 ≤ ⟪x-embed q,y-x⟫_ℝ := by
    have hh := hvari y hy
    rw [← neg_sub (embed q) x,inner_neg_left]
    exact neg_nonneg.mpr hh
  obtain ⟨ι,_,w,u,hw,hw1,hu,hxsum⟩ := mem_convexHull_iff_exists_fintype.mp hx
  choose a ha using hu
  have hv (i : ι) : embed (V (a i)) ∈ C := subset_convexHull ℝ _ ⟨a i,rfl⟩
  have he : ∑ i,w i • embed (V (a i)) = x := by simpa only [ha] using hxsum
  obtain ⟨r,hr⟩ := rational_active (fun i => V (a i)) q w hw hw1 x he (fun i => hpos _ (hv i))
  refine ⟨r,hr ▸ hx,?_,?_⟩
  · rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
    push_cast
    exact Finset.sum_congr rfl fun j _ => by
      simp [embed,pow_two]
  · rw [hr]
    intro y hy
    have hh := hvari y hy
    rw [show embed q - y = (embed q-x)-(y-x) by abel,norm_sub_sq_real (embed q-x) (y-x)]
    linarith
