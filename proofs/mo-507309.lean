import OMAStatements.S_mo_507309

-- Problem: mo-507309
-- Upstream: https://mathoverflow.net/questions/507309
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)
-- Shorter proof: Iliya Ravesh (@iliyaaa7), assisted by OpenAI Codex.
-- Adapted from #267414. Weak approximation collapses the class cokernel
-- under finite nonsplitting. A common support argument handles the quotients.

open OMA.S_mo_507309
namespace OMA.P_mo_507309
theorem collapse {E : NormData} (P : E.Principal)
    (ha : P.WeakApproximation) (ho : E.OpenNormCosets)
    (hf : E.nonsplit.Finite) (q : P.ClassCokernel) : q = 0 := by
  classical
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ q
  apply (QuotientAddGroup.eq_zero_iff x).2
  obtain ⟨p,hp⟩ := ha hf.toFinset (fun v => {b | x.val v - b ∈ (E.norm v).range})
    (fun v _ => ho v _) (fun v _ => ⟨x.val v, 0, by simp⟩)
  let z := x - p.val
  have hz : {v | z.val v ∉ E.lowerUnit v}.Finite := z.property
  have lift (v : E.Place) : ∃ y, E.norm v y = z.val v ∧
      (v ∉ E.nonsplit → z.val v ∈ E.lowerUnit v → y ∈ E.upperUnit v) := by
    by_cases h : v ∈ E.nonsplit
    · obtain ⟨y,hy⟩ := hp v (hf.mem_toFinset.mpr h)
      exact ⟨y,hy,fun hn => (hn h).elim⟩
    have a : v ∉ E.ramified := fun hv => h (Or.inl hv)
    have b : E.residueDegree v = 1 := by by_contra hn; exact h (Or.inr hn)
    by_cases u : z.val v ∈ E.lowerUnit v
    · obtain ⟨y,hy,he⟩ := E.unitNorm_split v a b _ u
      exact ⟨y,he,fun _ _ => hy⟩
    obtain ⟨y,hy⟩ := E.localNorm_split v a b (z.val v)
    exact ⟨y,hy,fun _ hu => (u hu).elim⟩
  choose y hy hu using lift
  have fin : {v | y v ∉ E.upperUnit v}.Finite := by
    apply (hf.union hz).subset
    intro v hv
    by_contra hn
    exact hv (hu v (fun h => hn (Or.inl h)) (by by_contra h; exact hn (Or.inr h)))
  exact AddSubgroup.mem_sup.mpr ⟨p.val,p.property,z,⟨⟨y,fin⟩,Subtype.ext (funext hy)⟩,
    add_sub_cancel _ _⟩

theorem reps {A : Type} [AddCommGroup A] (H : AddSubgroup A)
    [Finite (A ⧸ H)] : ∃ s : Set A, s.Finite ∧ ∀ x : A, ∃ a ∈ s, x - a ∈ H := by
  choose f hf using QuotientAddGroup.mk'_surjective H
  refine ⟨Set.range f,Set.finite_range _,fun x => ⟨_,⟨(x : A ⧸ H),rfl⟩,?_⟩⟩
  rw [sub_eq_neg_add]
  exact QuotientAddGroup.eq.mp (hf _)

theorem large (E : NormData) (h : E.nonsplit.Infinite)
    {A : Type} [AddCommGroup A] (H : AddSubgroup A) (v : A →+ Divisor E.Place)
    (hit : ∀ i, ∃ x, (v x).val i = 1)
    (dvd : ∀ x ∈ H, ∀ i, (E.residueDegree i : ℤ) ∣ (v x).val i) :
    Infinite (A ⧸ H) := by
  classical
  constructor
  intro hf
  obtain ⟨s,hs,ha⟩ := reps H
  have hs' := hs.biUnion (t := fun a => {i | (v a).val i ∉ (⊥ : AddSubgroup ℤ)})
    (fun a _ => (v a).property)
  apply h
  apply (E.ramified_finite.union hs').subset
  intro i hi
  rcases hi with hr|hne
  · exact Or.inl hr
  obtain ⟨x,hx⟩ := hit i
  obtain ⟨a,has,he⟩ := ha x
  right
  apply Set.mem_biUnion has
  intro hz
  change (v a).val i = 0 at hz
  have d := dvd _ he i
  rw [map_sub] at d
  change (E.residueDegree i : ℤ) ∣ (v x).val i - (v a).val i at d
  rw [hx,hz,sub_zero] at d
  exact hne (Int.ofNat_inj.mp (Int.eq_one_of_dvd_one (Int.natCast_nonneg _) d))

theorem principalLarge (E : NormData) (P : E.Principal)
    [Finite P.ClassCokernel] [Infinite E.IdeleCokernel] :
    Infinite P.PrincipalCokernel := by
  constructor
  intro hf
  obtain ⟨s,hs,ha⟩ := reps (P.lower ⊔ E.ideleNorm.range)
  obtain ⟨t,ht,hb⟩ := reps P.principalNorm.range
  let q := QuotientAddGroup.mk' E.ideleNorm.range
  apply (Set.infinite_univ (α := E.IdeleCokernel))
  apply ((hs.prod ht).image (fun p => q (p.1 + p.2.val))).subset
  intro z _
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ z
  obtain ⟨a,ha',h⟩ := ha x
  obtain ⟨b,hb',_,⟨c,rfl⟩,he⟩ := AddSubgroup.mem_sup.mp h
  obtain ⟨d,hd,u,hd'⟩ := hb ⟨b,hb'⟩
  have hu : E.ideleNorm u.val = b - d.val := congrArg Subtype.val hd'
  refine ⟨(a,d),⟨ha',hd⟩,?_⟩
  apply QuotientAddGroup.eq.mpr
  refine ⟨c + u.val,?_⟩
  rw [map_add,hu]
  have hc := eq_sub_of_add_eq' he
  rw [hc]
  abel
end OMA.P_mo_507309
open OMA.P_mo_507309
theorem OMA.solution : type_of% @OMA.S_mo_507309.main := by
  classical
  intro G _ _ _ E P M hf he
  have hin : E.nonsplit.Infinite := by
    intro fin
    obtain ⟨g,hg⟩ := exists_ne (1 : G)
    let D := M g
    have hd : D.extension.nonsplit.Finite :=
      (fin.preimage' (fun v _ => D.finite_fiber v)).subset D.nonsplit_below
    obtain ⟨e⟩ := he g
    have hz := collapse D.principal D.approximation D.open_norm hd
    let a : Subgroup.zpowers g := ⟨g,Subgroup.mem_zpowers g⟩
    exact hg (congrArg Subtype.val (e.symm.injective ((hz (e.symm a)).trans
      (hz (e.symm 1)).symm)))
  have hi : Infinite E.IdeleCokernel := by
    apply large E hin E.ideleNorm.range E.lowerDivisor
    · intro i
      obtain ⟨x,hx⟩ := E.lowerVal_surjective i 1
      let y : ∀ j, E.Lower j := Function.update 0 i x
      have hy : {j | y j ∉ E.lowerUnit j}.Finite := by
        apply (Set.finite_singleton i).subset
        intro j hj
        by_contra hn
        have ne : j ≠ i := hn
        exact hj (by simp [y,ne])
      exact ⟨⟨y,hy⟩,show E.lowerVal i (y i) = 1 by simp [y,hx]⟩
    · rintro _ ⟨x,rfl⟩ i
      exact ⟨_, E.norm_valuation i (x.val i)⟩
  refine ⟨hin,?_,hi,principalLarge E P⟩
  apply large E hin (divisorNorm E.residueDegree).range (AddMonoidHom.id _)
  · intro i
    let y : E.Place → ℤ := Function.update 0 i 1
    have hy : {j | y j ∉ (⊥ : AddSubgroup ℤ)}.Finite := by
      apply (Set.finite_singleton i).subset
      intro j hj
      by_contra hn
      have ne : j ≠ i := hn
      exact hj (by simp [y,ne])
    exact ⟨⟨y,hy⟩,show y i = 1 by simp [y]⟩
  · rintro _ ⟨x,rfl⟩ i
    exact ⟨x.val i,rfl⟩
