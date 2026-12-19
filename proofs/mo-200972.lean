import OMAStatements.S_mo_200972
import Mathlib
open OMA.S_mo_200972
private lemma splitCyclic {K M : Type} [Ring K] [AddCommGroup M] [Module K M] (m : M) (e : K) (hs : Function.Surjective (LinearMap.toSpanSingleton K M m)) (he : e • m = m) (hk : ∀ r : K, r • m = 0 → r * e = 0) : Module.Projective K M := by
  let p := LinearMap.toSpanSingleton K M m
  let f := LinearMap.toSpanSingleton K K e
  let l := p.ker.liftQ f (show p.ker ≤ f.ker from fun r hr => hk r hr)
  let E := p.quotKerEquivOfSurjective hs
  apply Module.Projective.of_split (l ∘ₗ E.symm.toLinearMap) p
  ext s
  obtain ⟨r,rfl⟩ := hs s
  change p (l (E.symm (E (Submodule.Quotient.mk r)))) = r • m
  rw [E.symm_apply_apply]
  change (r * e) • m = r • m
  rw [mul_smul, he]
theorem OMA.solution : type_of% @OMA.S_mo_200972.main := by
  classical
  intro X A R _ _ _ _ _ F _ _ B S _ _ _ _ _
  letI := IsSimpleModule.nontrivial R S
  obtain ⟨m, hm⟩ := exists_ne (0 : S)
  let p := LinearMap.toSpanSingleton R S m
  have hp := IsSimpleModule.toSpanSingleton_surjective R hm
  have forward (h : Module.Projective R S) : ∃ x : X, IsOpen ({x} : Set X) ∧ ∀ r : R, B.ev x r = 0 → ∀ s : S, r • s = 0 := by
    obtain ⟨i, hi⟩ := Module.projective_lifting_property p LinearMap.id hp
    have hin : Function.Injective i := Function.LeftInverse.injective (show Function.LeftInverse p i from fun s => DFunLike.congr_fun hi s)
    have hex : ∃ x, B.ev x (i m) ≠ 0 := by
      by_contra! H
      exact hm (hin (by rw [map_zero]; apply B.faithful; funext x; simpa using H x))
    obtain ⟨x,hx⟩ := hex
    have hy (y : X) (hne : y ≠ x) : B.ev y (i m) = 0 := by
      obtain ⟨a,ha,hb⟩ := B.separate x y hne.symm
      let t := algebraMap A R a • m
      have ht (z : X) : B.ev z (i t) = algebraMap ℝ (F z) (B.scalar a z) * B.ev z (i m) := by simp only [t,map_smul,smul_eq_mul,map_mul,B.compat]
      have htn : t ≠ 0 := by intro H; apply hx; simpa [H,ha] using (ht x).symm
      obtain ⟨r,hr⟩ := IsSimpleModule.toSpanSingleton_surjective R htn m
      change r • t = m at hr
      rw [← hr,map_smul,smul_eq_mul,map_mul,ht,hb,map_zero,zero_mul,mul_zero]
    refine ⟨x, ?_, ?_⟩
    · convert B.openSupp (i m) using 1
      ext y; change y = x ↔ _
      by_cases h : y = x
      · subst y; exact iff_of_true rfl hx
      · exact iff_of_false h (not_not_intro (hy y h))
    · intro r hr s
      obtain ⟨q,rfl⟩ := hp s
      apply hin
      apply B.faithful
      funext y
      change B.ev y (i (r • (q • m))) = B.ev y (i 0)
      simp only [map_smul,smul_eq_mul,map_mul,map_zero]
      by_cases h : y = x
      · subst y; simp [hr]
      · simp [hy y h]
  suffices back : ∀ x : X, IsOpen ({x} : Set X) → (∀ r : R, B.ev x r = 0 → ∀ s : S, r • s = 0) → Module.Projective R S ∧ Module.Projective A S by
    exact ⟨⟨fun h => forward h.2, fun ⟨x,h,k⟩ => ⟨inferInstance,(back x h k).1⟩⟩, fun h => (forward h).elim fun x ⟨a,b⟩ => (back x a b).2⟩
  intro x ho H
  obtain ⟨d,hd,hd'⟩ := B.delta x ho
  let c := B.isolatedFiber x ho
  let lift (t : ℝ) := algebraMap A R (algebraMap ℝ A t)
  have hl (t : ℝ) : c (B.ev x (lift t)) = t := by simp [lift,B.compat,AlgHom.commutes]
  have act (r q : R) (he : c (B.ev x r) = c (B.ev x q)) : r • m = q • m := by
    apply sub_eq_zero.mp
    rw [← sub_smul]; apply H; rw [map_sub, c.injective he,sub_self]
  have ker (r : R) (hr : r • m = 0) : B.ev x r = 0 := by
    by_contra hn
    have hn' : c (B.ev x r) ≠ 0 := by simpa using hn
    let q := lift (c (B.ev x r))⁻¹
    have he := act (q*r) 1 (by simp [q,hl,hn'])
    exact hm (by simpa [mul_smul,hr] using he.symm)
  let e := algebraMap A R d
  have em : e • m = m := by simpa using act e 1 (by simp [e,B.compat,hd])
  constructor
  · apply splitCyclic m e hp em
    intro r hr; apply B.faithful; funext y
    change B.ev y (r*e) = B.ev y 0
    by_cases h : y = x
    · subst y; simp [ker r hr]
    · simp [e,B.compat,hd' y h]
  · apply splitCyclic m d
    · intro s; obtain ⟨r,rfl⟩ := hp s
      refine ⟨algebraMap ℝ A (c (B.ev x r)), ?_⟩
      change (algebraMap ℝ A _) • m = r • m
      rw [← IsScalarTower.algebraMap_smul R]; apply act; apply hl
    · simpa only [e,IsScalarTower.algebraMap_smul] using em
    · intro a ha; apply B.scalarFaithful; funext y
      have k := ker (algebraMap A R a) (by simpa only [IsScalarTower.algebraMap_smul] using ha)
      have k' : B.scalar a x = 0 := by simpa only [B.compat,c.commutes,Algebra.algebraMap_self_apply,map_zero] using congrArg c k
      by_cases h : y = x
      · subst y; simp [k']
      · simp [hd' y h]
