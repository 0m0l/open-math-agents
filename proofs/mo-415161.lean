import OMAStatements.S_mo_415161

open OMA.S_mo_415161
open scoped ComplexStarModule InnerProductSpace

namespace OMA.P_mo_415161
variable {G H : Type} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H]
variable (ρ : G →* unitary (H →L[ℂ] H))

noncomputable abbrev u (g : G) : H →L[ℂ] H := (ρ g : H →L[ℂ] H)

lemma u_star (g : G) : star (u ρ g) = u ρ g⁻¹ := by
  rw [u, u, map_inv, ← Unitary.star_eq_inv, Unitary.coe_star]

lemma schur
    (h : ∀ K : Submodule ℂ H, IsClosed (K : Set H) →
      (∀ g : G, ∀ v ∈ K, u ρ g v ∈ K) → K = ⊥ ∨ K = ⊤)
    (A : H →L[ℂ] H) (hc : ∀ g, Commute A (u ρ g)) :
    ∃ c : ℂ, A = c • (1 : H →L[ℂ] H) := by
  have inj (B : H →L[ℂ] H) (hb : ∀ g, Commute B (u ρ g)) (hn : B ≠ 0) :
      Function.Injective B := by
    rcases h B.ker B.isClosed_ker (fun g v hv => by
      change B (u ρ g v) = 0
      change B v = 0 at hv
      have hh := congrArg (fun f : H →L[ℂ] H => f v) (hb g).eq
      change B (u ρ g v) = u ρ g (B v) at hh
      rw [hh, hv, map_zero]) with hbot | htop
    · exact LinearMap.ker_eq_bot.mp hbot
    · exfalso
      apply hn
      ext v
      have hv : v ∈ B.ker := htop.symm ▸ Submodule.mem_top
      exact hv
  have sa (B : H →L[ℂ] H) (hb : IsSelfAdjoint B) (hbc : ∀ g, Commute B (u ρ g)) :
      ∃ c : ℂ, B = c • (1 : H →L[ℂ] H) := by
    obtain ⟨r, hr⟩ := ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) B hb
    have hs : spectrum ℝ B ⊆ {r} := by
      intro s hs
      by_contra hn
      have hne : s ≠ r := hn
      let m := (r + s) / 2
      let f : ℝ → ℝ := fun x => max (x - m) 0
      let k : ℝ → ℝ := fun x => max (m - x) 0
      have hf : Continuous f := by dsimp [f]; fun_prop
      have hk : Continuous k := by dsimp [k]; fun_prop
      have hz : cfc f B * cfc k B = 0 := by
        rw [← cfc_mul f k B hf.continuousOn hk.continuousOn, ← cfc_const_zero (R := ℝ) (a := B)]
        apply cfc_congr
        intro x hx
        dsimp [f, k]
        rcases le_total x m with hh | hh
        · rw [max_eq_right (by linarith : x - m ≤ 0), zero_mul]
        · rw [max_eq_right (by linarith : m - x ≤ 0), mul_zero]
      have nf : cfc f B ≠ 0 := by
        intro he
        have he' := eqOn_of_cfc_eq_cfc (a := B) (g := fun _ : ℝ => 0)
          (he.trans (cfc_const_zero (R := ℝ) (a := B)).symm) hf.continuousOn continuous_const.continuousOn hb
        have h1 := he' hr
        have h2 := he' hs
        dsimp [f, m] at h1 h2
        have h1' := le_max_left (r - (r+s)/2) 0
        have h2' := le_max_left (s - (r+s)/2) 0
        rw [h1] at h1'
        rw [h2] at h2'
        exact hne (by linarith)
      have nk : cfc k B ≠ 0 := by
        intro he
        have he' := eqOn_of_cfc_eq_cfc (a := B) (g := fun _ : ℝ => 0)
          (he.trans (cfc_const_zero (R := ℝ) (a := B)).symm) hk.continuousOn continuous_const.continuousOn hb
        have h1 := he' hr
        have h2 := he' hs
        dsimp [k, m] at h1 h2
        have h1' := le_max_left ((r+s)/2-r) 0
        have h2' := le_max_left ((r+s)/2-s) 0
        rw [h1] at h1'
        rw [h2] at h2'
        exact hne (by linarith)
      apply nk
      ext x
      apply inj (cfc f B) (fun g => (hbc g).cfc_real f) nf
      have hv := congrArg (fun a : H →L[ℂ] H => a x) hz
      change cfc f B (cfc k B x) = 0 at hv
      simpa using hv
    refine ⟨r, ?_⟩
    rw [CFC.eq_algebraMap_of_spectrum_subset_singleton B r hs hb, Algebra.algebraMap_eq_smul_one]
    exact (Complex.coe_smul r (1 : H →L[ℂ] H)).symm
  have hc' (g : G) : Commute (star A) (u ρ g) := by
    rw [← inv_inv g, ← u_star ρ g⁻¹]
    exact commute_star_star.mpr (hc g⁻¹)
  obtain ⟨c, hc₁⟩ := sa (realPart A) (realPart A).property (fun g => by
    rw [realPart_apply_coe]
    exact ((hc g).add_left (hc' g)).smul_left _)
  obtain ⟨d, hd₁⟩ := sa (imaginaryPart A) (imaginaryPart A).property (fun g => by
    rw [imaginaryPart_apply_coe]
    exact (((hc g).sub_left (hc' g)).smul_left _).smul_left _)
  refine ⟨c + Complex.I * d, ?_⟩
  rw [← realPart_add_I_smul_imaginaryPart A, hc₁, hd₁, smul_smul, add_smul]

end OMA.P_mo_415161

open OMA.P_mo_415161

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_415161.main := by
  intro G _ H _ _ _ _ ρ h T n ξ ε hε
  classical
  let E := PiLp 2 (fun _ : Fin n => H)
  let e := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => H))
  let D (a : H →L[ℂ] H) : E →L[ℂ] E :=
    e.symm.toContinuousLinearMap.comp ((ContinuousLinearMap.piMap fun _ : Fin n => a).comp e.toContinuousLinearMap)
  have dapply (a : H →L[ℂ] H) (x : E) (i : Fin n) : D a x i = a (x i) := rfl
  let L : (H →L[ℂ] H) →ₗ[ℂ] E :=
    (e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun i => ContinuousLinearMap.apply ℂ H (ξ i))).toLinearMap
  have lapply (a : H →L[ℂ] H) (i : Fin n) : L a i = a (ξ i) := rfl
  let S := Submodule.span ℂ (Set.range (u ρ))
  let M := S.map L
  let K := M.topologicalClosure
  have inv (g : G) : Set.MapsTo (D (u ρ g)) (K : Set E) K := by
    have hi : Set.MapsTo (D (u ρ g)) (M : Set E) M := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hx
      have hm : u ρ g * a ∈ S := by
        clear hx
        induction ha using Submodule.span_induction with
        | mem a ha =>
          obtain ⟨j, rfl⟩ := ha
          apply Submodule.subset_span
          exact ⟨g*j, by simp [u, map_mul]⟩
        | zero => simp
        | add a b ha hb ia ib => simpa [mul_add] using S.add_mem ia ib
        | smul c a ha ia => simpa [mul_smul_comm] using S.smul_mem c ia
      exact Submodule.mem_map.mpr ⟨_, hm, by ext i; rfl⟩
    exact hi.closure (D (u ρ g)).continuous
  letI : CompleteSpace K := M.isClosed_topologicalClosure.completeSpace_coe
  let P := K.starProjection
  have hp (g : G) (x : E) : P (D (u ρ g) x) = D (u ρ g) (P x) := by
    apply K.eq_starProjection_of_mem_of_inner_eq_zero (inv g (K.starProjection_apply_mem x))
    intro w hw
    rw [← map_sub]
    have hh (v w : E) : inner ℂ (D (u ρ g) v) w = inner ℂ v (D (u ρ g⁻¹) w) := by
      change (∑ i : Fin n, inner ℂ (D (u ρ g) v i) (w i)) =
        ∑ i : Fin n, inner ℂ (v i) (D (u ρ g⁻¹) w i)
      simp only [dapply, ← u_star ρ g, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    rw [hh]
    exact K.starProjection_inner_eq_zero x _ (inv g⁻¹ hw)
  let J (j : Fin n) : H →L[ℂ] E := e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.single ℂ (fun _ : Fin n => H) j)
  have japply (j : Fin n) (v : H) : J j v = PiLp.single 2 j v := rfl
  have dj (g : G) (j : Fin n) (x : H) : J j (u ρ g x) = D (u ρ g) (J j x) := by
    ext i
    simp only [japply, dapply]
    by_cases hi : i = j <;> simp [hi]
  have hentry (i j : Fin n) : ∃ c : ℂ, ∀ x : H, P (J j x) i = c • x := by
    let B := (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin n => H) i).comp (P.comp (J j))
    obtain ⟨c, hc⟩ := schur ρ h B (fun g => by
      ext x
      change P (J j (u ρ g x)) i = u ρ g (P (J j x) i)
      rw [dj, hp, dapply])
    exact ⟨c, fun x => by
      have hh := congrArg (fun a : H →L[ℂ] H => a x) hc
      exact hh⟩
  have sumapply (f : Fin n → E) (i : Fin n) : (∑ j, f j) i = ∑ j, f j i :=
    map_sum (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin n => H) i) f Finset.univ
  have hj (x : E) : ∑ j, J j (x j) = x := by
    ext i
    rw [sumapply]
    simp [japply, PiLp.single_apply]
  have hcomm (x : E) : P (D T x) = D T (P x) := by
    conv_lhs => rw [← hj x, map_sum, map_sum]
    conv_rhs => rw [← hj x, map_sum, map_sum]
    have hd (j : Fin n) : D T (J j (x j)) = J j (T (x j)) := by
      ext i
      simp only [japply, dapply]
      by_cases hi : i = j <;> simp [hi]
    simp_rw [hd]
    ext i
    simp only [sumapply, dapply]
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨c, hc⟩ := hentry i j
    rw [hc, hc, map_smul]
  have hξ : L 1 ∈ K := Submodule.le_topologicalClosure M
    (Submodule.mem_map.mpr ⟨1, Submodule.subset_span ⟨1, by simp [u]⟩, rfl⟩)
  have hl : D T (L 1) = L T := by ext i; simp [dapply, lapply]
  have ht : L T ∈ K := by
    apply K.starProjection_eq_self_iff.mp
    rw [← hl, hcomm, K.starProjection_eq_self_iff.mpr hξ]
  obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp ht ε hε
  obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hy
  refine ⟨a, ha, fun i => ?_⟩
  rw [dist_comm, dist_eq_norm] at hdist
  exact (PiLp.norm_apply_le (L a - L T) i).trans_lt hdist
