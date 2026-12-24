import OMAStatements.S_mo_233537

/-!
For fixed nonconstant coefficients, every expression is analytic
off a countable exceptional set. If an expression solves the equation
at uncountably many right sides, composing with p agrees with the
identity at uncountably many points, hence everywhere off a countable
set. But there are regular values outside the image of that exceptional
set, with as many distinct inverse images as the degree of p.
-/

namespace Branches
open Set Filter Topology Polynomial OMA.S_mo_233537

private def Regular (f : ℂ → ℂ) : Prop := {z | AnalyticAt ℂ f z}ᶜ.Countable

private lemma entire {f : ℂ → ℂ} (h : Differentiable ℂ f) : Regular f := by
  unfold Regular
  simp [h.analyticAt]

private lemma equal_or_small {f g : ℂ → ℂ} (hf : Regular f)
    (hg : Differentiable ℂ g) :
    EqOn f g {z | AnalyticAt ℂ f z} ∨ {z | f z = g z}.Countable := by
  let U := {z | AnalyticAt ℂ f z}
  have hu : Uᶜ.Countable := hf
  have hc : IsPreconnected U := by
    have hr : 1 < Module.rank ℝ ℂ := by
      rw [← Module.finrank_eq_rank,Complex.finrank_real_complex]
      norm_num
    simpa using (hu.isConnected_compl_of_one_lt_rank hr).isPreconnected
  have ha : AnalyticOnNhd ℂ f U := fun _ h => h
  rcases ha.eqOn_or_eventually_ne_of_preconnected (fun x _ => hg.analyticAt x) hc with h|h
  · exact Or.inl h
  right
  have he : ({z | f z = g z} ∩ U).Countable := by
    apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    exact isDiscrete_of_codiscreteWithin h
  exact (he.union hu).mono (by grind)

private lemma compose {g f : ℂ → ℂ} (hg : Regular g) (hf : Regular f) :
    Regular (fun z => g (f z)) := by
  let U := {z | AnalyticAt ℂ f z}
  have hu : Uᶜ.Countable := hf
  by_cases h : ∃ c : ℂ, EqOn f (fun _ => c) U
  · obtain ⟨c,hc⟩ := h
    apply hu.mono
    intro x hx hU
    apply hx
    apply (analyticAt_const (v := g c)).congr
    filter_upwards [(isOpen_analyticAt ℂ f).mem_nhds hU] with y hy
    exact congrArg g (hc hy).symm
  have hpre (c : ℂ) : {z | f z = c}.Countable :=
    (equal_or_small hf (differentiable_const c)).resolve_left fun he => h ⟨c,he⟩
  let V := {z | AnalyticAt ℂ g z}ᶜ
  have hv : V.Countable := hg
  have he : (⋃ c ∈ V, {z | f z = c}).Countable := hv.biUnion fun c _ => hpre c
  apply (hu.union he).mono
  intro x hx
  by_cases hy : x ∈ U
  · right
    have hc : f x ∈ V := fun hh => hx (AnalyticAt.comp (f := f) (g := g) hh hy)
    exact mem_biUnion hc rfl
  · exact Or.inl hy

private lemma inv_reg : Regular (fun z : ℂ => z⁻¹) := by
  apply (countable_singleton (0 : ℂ)).mono
  intro z hz
  by_contra hn
  exact hz (analyticAt_id.inv hn)

private lemma on_line (p : Polynomial ℂ) {g} (h : Formula g) :
    Regular (fun w => g (p - C w)) := by
  induction h with
  | coeff i =>
    simp only [coeff_sub,coeff_C]
    by_cases h : i = 0 <;> simp only [h,↓reduceIte] <;> apply entire <;> fun_prop
  | const z => exact entire (differentiable_const z)
  | @add f g _ _ hf hg =>
    unfold Regular at *
    exact (hf.union hg).mono (fun z hz => by
      by_contra! h
      simp only [mem_union,mem_compl_iff,not_or,not_not,mem_ofPred_eq] at h
      exact hz (h.1.add h.2))
  | @mul f g _ _ hf hg =>
    unfold Regular at *
    exact (hf.union hg).mono (fun z hz => by
      by_contra! h
      simp only [mem_union,mem_compl_iff,not_or,not_not,mem_ofPred_eq] at h
      exact hz (h.1.mul h.2))
  | inv _ h => exact compose inv_reg h
  | apply g hg _ h => exact compose hg.countable_compl_analyticAt h

private lemma no_injection (p : Polynomial ℂ) (hp : 2 ≤ p.natDegree)
    {s : Set ℂ} (hs : s.Countable) : ¬ InjOn p.eval sᶜ := by
  classical
  intro hi
  let T := s ∪ (↑p.derivative.roots.toFinset : Set ℂ)
  have hc : (p.eval '' T).Countable :=
    (hs.union (Finset.countable_toSet _)).image _
  obtain ⟨w,hw⟩ : ∃ w, w ∉ p.eval '' T := by
    by_contra! h
    have sub : (univ : Set ℝ) ⊆ Complex.re '' (p.eval '' T) := by
      intro r _
      exact ⟨(r : ℂ),h r,Complex.ofReal_re r⟩
    exact not_countable_univ ((hc.image Complex.re).mono sub)
  let q := p - C w
  have hd : q.natDegree = p.natDegree :=
    natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C]; omega)
  have hn : q ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hd
    omega
  have root {x : ℂ} (hx : q.IsRoot x) : p.eval x = w ∧ x ∉ T := by
    have e : p.eval x = w := by simpa [q, IsRoot.def, sub_eq_zero] using hx
    exact ⟨e,fun ht => hw ⟨x,ht,e⟩⟩
  have hnd : q.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro x
    rw [count_roots]
    by_contra! hm
    obtain ⟨hx,hx'⟩ := (one_lt_rootMultiplicity_iff_isRoot hn).mp hm
    apply (root hx).2
    right
    have hpd : p.derivative ≠ 0 := by rw [Ne, derivative_eq_zero]; omega
    rw [Finset.mem_coe, Multiset.mem_toFinset,mem_roots hpd]
    simpa [q] using hx'
  have hb : q.roots.toFinset.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    rw [Multiset.mem_toFinset,mem_roots hn] at hx hy
    exact hi (fun h => (root hx).2 (Or.inl h)) (fun h => (root hy).2 (Or.inl h))
      ((root hx).1.trans (root hy).1.symm)
  rw [Multiset.toFinset_card_of_nodup hnd, ← (IsAlgClosed.splits q).natDegree_eq_card_roots] at hb
  omega

private lemma one_term (p : Polynomial ℂ) (hp : 2 ≤ p.natDegree) {g} (h : Formula g) :
    {w : ℂ | (p - C w).IsRoot (g (p - C w))}.Countable := by
  let F := fun x => g (p - C (p.eval x))
  have hf : Regular F := compose (on_line p h) (entire p.differentiable)
  rcases equal_or_small hf differentiable_id with he|he
  · exfalso
    apply no_injection p hp hf
    intro x hx y hy hxy
    change p.eval x = p.eval y at hxy
    rw [compl_compl] at hx hy
    calc
      x = F x := (he hx).symm
      _ = F y := by unfold F; rw [hxy]
      _ = y := he hy
  apply (he.image p.eval).mono
  intro w hw
  have hw' : p.eval (g (p - C w)) = w := by
    simpa [IsRoot.def,sub_eq_zero] using hw
  exact ⟨_,show F (g (p - C w)) = g (p - C w) by unfold F; rw [hw'],hw'⟩

end Branches

theorem OMA.solution : type_of% @OMA.S_mo_233537.main := by
  intro p hp f hf
  simp only [Set.ofPred_exists]
  exact Set.countable_iUnion fun i => Branches.one_term p hp (hf i)
