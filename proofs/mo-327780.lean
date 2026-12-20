import OMAStatements.S_mo_327780
import Mathlib

/-!
Proof. Credit: the second MO answer to question 327780 (an expert's reply relayed by the asker)
answers question 3 positively (oui il y a convergence quand epsilon tend vers 0); the third
answer (Jie Wang) also states that the regularised problem recovers the original one as the
regularisation parameter goes to zero.

Argument. For a coupling `π` of `P, Q ∈ 𝒫ₙ` every entry lies in `[0,1]`, and on `[0,1]`
`-1 ≤ x (log x - 1) ≤ 0`. Hence `W - ε n² ≤ Wε ≤ W`, so
`{W ≤ c} ⊆ {Wε ≤ c} ⊆ {W ≤ c + ε n²}`. The infima are attained (couplings form a compact set and
the costs are continuous), so each feasible set is the image of a compact set of plans under the
row-sum map and is compact. Minimisers exist by continuity of `f`. The compact sets
`H δ = {W ≤ c + δ} ∩ {f ≤ v₀ + δ}` decrease to the original argmin as `δ → 0⁺`, so they eventually
lie in any open neighbourhood of it, and every regularised minimiser lies in `H (ε n²)`.
-/

open Filter Topology OMA.S_mo_327780

private noncomputable def Cf {n : ℕ} (p ε : ℝ) (π : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, (cost p i j * π i j + ε * (π i j * (Real.log (π i j) - 1)))

private def Fr {n : ℕ} (p ε c' : ℝ) (Q : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {P | P ∈ simplex n ∧ Wreg p ε P Q ≤ c'}

private def Hs {n : ℕ} (p c : ℝ) (Q : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) (v δ : ℝ) :
    Set (Fin n → ℝ) :=
  Fr p 0 (c + δ) Q ∩ f ⁻¹' Set.Iic (v + δ)

private def Amin {n : ℕ} (p c : ℝ) (Q : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) : Set (Fin n → ℝ) :=
  {P | P ∈ feasible p c Q ∧ IsMinOn f (feasible p c Q) P}

private theorem Wreg_eq {n : ℕ} (p ε : ℝ) (P Q : Fin n → ℝ) :
    Wreg p ε P Q = sInf (Cf p ε '' couplings P Q) := rfl

private theorem W_eq {n : ℕ} (p : ℝ) (P Q : Fin n → ℝ) : W p P Q = Wreg p 0 P Q := by
  unfold W Wreg
  simp only [zero_mul, add_zero]

private theorem entry_le_one {n : ℕ} {Q : Fin n → ℝ} (hQ : Q ∈ simplex n)
    {π : Fin n → Fin n → ℝ} (h0 : ∀ i j, 0 ≤ π i j) (hc : ∀ j, ∑ i, π i j = Q j) (i j : Fin n) :
    π i j ≤ 1 := by
  have h1 : π i j ≤ ∑ k, π k j :=
    Finset.single_le_sum (f := fun k => π k j) (fun k _ => h0 k j) (Finset.mem_univ i)
  have h2 : Q j ≤ ∑ k, Q k :=
    Finset.single_le_sum (f := Q) (fun k _ => hQ.1 k) (Finset.mem_univ j)
  rw [hc j] at h1
  linarith [hQ.2]

private theorem cont_e : Continuous (fun x : ℝ => x * (Real.log x - 1)) := by
  have h : (fun x : ℝ => x * (Real.log x - 1)) = fun x => x * Real.log x - x := by
    funext x
    ring
  rw [h]
  exact Real.continuous_mul_log.sub continuous_id

private theorem cont_Cf {n : ℕ} (p ε : ℝ) : Continuous (Cf (n := n) p ε) := by
  show Continuous fun π : Fin n → Fin n → ℝ =>
    ∑ i, ∑ j, (cost p i j * π i j + ε * (π i j * (Real.log (π i j) - 1)))
  refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_
  have hij : Continuous fun π : Fin n → Fin n → ℝ => π i j :=
    (continuous_apply j).comp (continuous_apply i)
  exact (continuous_const.mul hij).add (continuous_const.mul (cont_e.comp hij))

private theorem e_nonpos {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x * (Real.log x - 1) ≤ 0 := by
  rcases h0.eq_or_lt with h | h
  · rw [← h]
    norm_num
  · have h2 := Real.log_le_sub_one_of_pos h
    nlinarith [mul_nonneg h.le (sub_nonneg.mpr h2), mul_nonneg h.le (sub_nonneg.mpr h1)]

private theorem e_ge {x : ℝ} (h0 : 0 ≤ x) : -1 ≤ x * (Real.log x - 1) := by
  rcases h0.eq_or_lt with h | h
  · rw [← h]
    norm_num
  · have h1 := Real.one_sub_inv_le_log_of_pos h
    have h2 : x * x⁻¹ = 1 := mul_inv_cancel₀ h.ne'
    nlinarith [mul_le_mul_of_nonneg_left h1 h.le]

/-- Nonnegative plans with column sums `Q` form a compact set. -/
private theorem S_compact {n : ℕ} {Q : Fin n → ℝ} (hQ : Q ∈ simplex n) :
    IsCompact {π : Fin n → Fin n → ℝ | (∀ i j, 0 ≤ π i j) ∧ ∀ j, ∑ i, π i j = Q j} := by
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Fin n → Fin n → ℝ)) (b := 1))
  · have hset : {π : Fin n → Fin n → ℝ | (∀ i j, 0 ≤ π i j) ∧ ∀ j, ∑ i, π i j = Q j} =
        (⋂ i, ⋂ j, {π : Fin n → Fin n → ℝ | 0 ≤ π i j}) ∩
          ⋂ j, {π : Fin n → Fin n → ℝ | ∑ i, π i j = Q j} := by
      ext π
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [hset]
    refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
      (isClosed_iInter fun j => ?_)
    · exact isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))
    · exact isClosed_eq
        (continuous_finset_sum _ fun i _ => (continuous_apply j).comp (continuous_apply i))
        continuous_const
  · rintro π ⟨h0, hc⟩
    exact ⟨fun i j => h0 i j, fun i j => entry_le_one hQ h0 hc i j⟩

private theorem coup_compact {n : ℕ} {P Q : Fin n → ℝ} (hQ : Q ∈ simplex n) :
    IsCompact (couplings P Q) := by
  have hset : couplings P Q =
      {π : Fin n → Fin n → ℝ | (∀ i j, 0 ≤ π i j) ∧ ∀ j, ∑ i, π i j = Q j} ∩
        ⋂ i, {π : Fin n → Fin n → ℝ | ∑ j, π i j = P i} := by
    ext π
    simp only [couplings, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    tauto
  rw [hset]
  exact (S_compact hQ).inter_right (isClosed_iInter fun i => isClosed_eq
    (continuous_finset_sum _ fun j _ => (continuous_apply j).comp (continuous_apply i))
    continuous_const)

private theorem coup_nonempty {n : ℕ} {P Q : Fin n → ℝ} (hP : P ∈ simplex n)
    (hQ : Q ∈ simplex n) : (couplings P Q).Nonempty := by
  refine ⟨fun i j => P i * Q j, fun i j => mul_nonneg (hP.1 i) (hQ.1 j), fun i => ?_, fun j => ?_⟩
  · show ∑ j, P i * Q j = P i
    rw [← Finset.mul_sum, hQ.2, mul_one]
  · show ∑ i, P i * Q j = Q j
    rw [← Finset.sum_mul, hP.2, one_mul]

/-- The infimum defining `Wreg` is attained. -/
private theorem key {n : ℕ} (p ε : ℝ) {P Q : Fin n → ℝ} (hP : P ∈ simplex n)
    (hQ : Q ∈ simplex n) (c' : ℝ) :
    Wreg p ε P Q ≤ c' ↔ ∃ π ∈ couplings P Q, Cf p ε π ≤ c' := by
  have hK : IsCompact (Cf p ε '' couplings P Q) := (coup_compact hQ).image (cont_Cf p ε)
  rw [Wreg_eq]
  constructor
  · intro h
    obtain ⟨π, hπ, he⟩ := hK.sInf_mem ((coup_nonempty hP hQ).image _)
    exact ⟨π, hπ, by rw [he]; exact h⟩
  · rintro ⟨π, hπ, h⟩
    exact (csInf_le hK.bddBelow (Set.mem_image_of_mem _ hπ)).trans h

private theorem Fr_eq {n : ℕ} (p ε c' : ℝ) {Q : Fin n → ℝ} (hQ : Q ∈ simplex n) :
    Fr p ε c' Q = (fun π : Fin n → Fin n → ℝ => fun i => ∑ j, π i j) ''
      ({π : Fin n → Fin n → ℝ | (∀ i j, 0 ≤ π i j) ∧ ∀ j, ∑ i, π i j = Q j} ∩
        {π | Cf p ε π ≤ c'}) := by
  ext P
  constructor
  · rintro ⟨hP, h⟩
    obtain ⟨π, ⟨h0, hr, hc⟩, hle⟩ := (key p ε hP hQ c').1 h
    exact ⟨π, ⟨⟨h0, hc⟩, hle⟩, funext hr⟩
  · rintro ⟨π, ⟨⟨h0, hc⟩, hle⟩, rfl⟩
    have hP : (fun i => ∑ j, π i j) ∈ simplex n := by
      refine ⟨fun i => Finset.sum_nonneg fun j _ => h0 i j, ?_⟩
      show ∑ i, ∑ j, π i j = 1
      rw [Finset.sum_comm]
      simp only [hc]
      exact hQ.2
    exact ⟨hP, (key p ε hP hQ c').2 ⟨π, ⟨h0, fun i => rfl, hc⟩, hle⟩⟩

private theorem Fr_compact {n : ℕ} (p ε c' : ℝ) {Q : Fin n → ℝ} (hQ : Q ∈ simplex n) :
    IsCompact (Fr p ε c' Q) := by
  rw [Fr_eq p ε c' hQ]
  exact IsCompact.image ((S_compact hQ).inter_right (isClosed_le (cont_Cf p ε) continuous_const))
    (continuous_pi fun i =>
      continuous_finset_sum _ fun j _ => (continuous_apply j).comp (continuous_apply i))

private theorem Fr_sub_simplex {n : ℕ} {p ε c' : ℝ} {Q : Fin n → ℝ} :
    Fr p ε c' Q ⊆ simplex n := fun _ h => h.1

private theorem Fr_mono {n : ℕ} {p ε c' c'' : ℝ} {Q : Fin n → ℝ} (h : c' ≤ c'') :
    Fr p ε c' Q ⊆ Fr p ε c'' Q := fun _ hP => ⟨hP.1, hP.2.trans h⟩

private theorem Cf_le {n : ℕ} {p ε : ℝ} {P Q : Fin n → ℝ} (hQ : Q ∈ simplex n) (hε : 0 ≤ ε)
    {π : Fin n → Fin n → ℝ} (hπ : π ∈ couplings P Q) : Cf p ε π ≤ Cf p 0 π := by
  obtain ⟨h0, _, hc⟩ := hπ
  unfold Cf
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have he := e_nonpos (h0 i j) (entry_le_one hQ h0 hc i j)
  simp only [zero_mul, add_zero]
  nlinarith [mul_nonneg hε (sub_nonneg.mpr he)]

private theorem Cf_ge {n : ℕ} {p ε : ℝ} {P Q : Fin n → ℝ} (hε : 0 ≤ ε)
    {π : Fin n → Fin n → ℝ} (hπ : π ∈ couplings P Q) :
    Cf p 0 π ≤ Cf p ε π + ε * ((n : ℝ) * n) := by
  obtain ⟨h0, _, _⟩ := hπ
  have h1 : Cf p 0 π ≤
      ∑ i, ∑ j, ((cost p i j * π i j + ε * (π i j * (Real.log (π i j) - 1))) + ε) := by
    unfold Cf
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have he := e_ge (h0 i j)
    have hm := mul_nonneg hε (show (0 : ℝ) ≤ π i j * (Real.log (π i j) - 1) + 1 by linarith)
    simp only [zero_mul, add_zero]
    nlinarith [hm]
  have h2 : ∑ i, ∑ j, ((cost p i j * π i j + ε * (π i j * (Real.log (π i j) - 1))) + ε) =
      Cf p ε π + ε * ((n : ℝ) * n) := by
    unfold Cf
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  linarith

private theorem Fr0_sub {n : ℕ} {p ε c' : ℝ} {Q : Fin n → ℝ} (hε : 0 ≤ ε)
    (hQ : Q ∈ simplex n) : Fr p 0 c' Q ⊆ Fr p ε c' Q := by
  rintro P ⟨hP, h⟩
  obtain ⟨π, hπ, hle⟩ := (key p 0 hP hQ c').1 h
  exact ⟨hP, (key p ε hP hQ c').2 ⟨π, hπ, (Cf_le hQ hε hπ).trans hle⟩⟩

private theorem Fr_sub0 {n : ℕ} {p ε c' : ℝ} {Q : Fin n → ℝ} (hε : 0 ≤ ε)
    (hQ : Q ∈ simplex n) : Fr p ε c' Q ⊆ Fr p 0 (c' + ε * ((n : ℝ) * n)) Q := by
  rintro P ⟨hP, h⟩
  obtain ⟨π, hπ, hle⟩ := (key p ε hP hQ c').1 h
  refine ⟨hP, (key p 0 hP hQ _).2 ⟨π, hπ, ?_⟩⟩
  have := Cf_ge (p := p) hε hπ
  linarith

/-- `Q` itself is feasible: the diagonal plan costs nothing. -/
private theorem Q_mem {n : ℕ} {p c' : ℝ} (hp : 1 ≤ p) (hc : 0 ≤ c') {Q : Fin n → ℝ}
    (hQ : Q ∈ simplex n) : Q ∈ Fr p 0 c' Q := by
  have hp0 : 0 < p := by linarith
  refine ⟨hQ, (key p 0 hQ hQ c').2 ⟨fun i j => if i = j then Q i else 0, ⟨fun i j => ?_,
    fun i => ?_, fun j => ?_⟩, ?_⟩⟩
  · show 0 ≤ if i = j then Q i else 0
    split_ifs
    · exact hQ.1 i
    · exact le_rfl
  · simp
  · simp
  · have hz : Cf p 0 (fun i j : Fin n => if i = j then Q i else 0) = 0 := by
      unfold Cf
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases h : i = j
      · subst h
        simp [cost, Real.zero_rpow hp0.ne']
      · simp [h]
    rw [hz]
    exact hc

private theorem isLeast_of_min {α : Type*} {f : α → ℝ} {s : Set α} {x : α} (hx : x ∈ s)
    (hmin : IsMinOn f s x) : IsLeast (f '' s) (f x) :=
  ⟨Set.mem_image_of_mem f hx, by
    rintro _ ⟨y, hy, rfl⟩
    exact isMinOn_iff.mp hmin y hy⟩

/-- Compact sets decreasing as `δ ↓ 0` eventually lie in any open set containing their
intersection. -/
private theorem tube {X : Type*} [TopologicalSpace X] [T2Space X] (H : ℝ → Set X)
    (hc : ∀ δ, 0 < δ → IsCompact (H δ)) (hm : ∀ δ δ', δ ≤ δ' → H δ ⊆ H δ')
    {U : Set X} (hU : IsOpen U) (hsub : ∀ x, (∀ δ, 0 < δ → x ∈ H δ) → x ∈ U) :
    ∃ δ, 0 < δ ∧ H δ ⊆ U := by
  haveI : Nonempty {δ : ℝ // 0 < δ} := ⟨⟨1, one_pos⟩⟩
  obtain ⟨i, hi⟩ := (hc 1 one_pos).elim_directed_family_closed
    (fun i : {δ : ℝ // 0 < δ} => H i.1 ∩ Uᶜ)
    (fun i => (hc i.1 i.2).isClosed.inter hU.isClosed_compl)
    (Set.subset_empty_iff.mp fun x hx => by
      have h := Set.mem_iInter.mp hx.2
      exact absurd (hsub x fun δ hδ => (h ⟨δ, hδ⟩).1) (h ⟨1, one_pos⟩).2)
    (fun a b => ⟨⟨min a.1 b.1, lt_min a.2 b.2⟩,
      Set.inter_subset_inter_left _ (hm _ _ (min_le_left _ _)),
      Set.inter_subset_inter_left _ (hm _ _ (min_le_right _ _))⟩)
  refine ⟨min i.1 1, lt_min i.2 one_pos, fun x hx => ?_⟩
  by_contra hxU
  have hmem : x ∈ H 1 ∩ (H i.1 ∩ Uᶜ) :=
    ⟨hm _ _ (min_le_right _ _) hx, hm _ _ (min_le_left _ _) hx, hxU⟩
  have hempty : x ∈ (∅ : Set X) := by
    rw [← hi]
    exact hmem
  exact hempty

theorem OMA.solution : type_of% @OMA.S_mo_327780.main := by
  intro n _hn p hp c hc Q hQ f _hconv hf
  have hF0 : feasible p c Q = Fr p 0 c Q := by
    ext P
    simp only [feasible, Fr, Set.mem_setOf_eq, W_eq]
  have hmin : ∀ ε : ℝ, 0 ≤ ε → ∃ P ∈ Fr p ε c Q, IsMinOn f (Fr p ε c Q) P := fun ε hε =>
    (Fr_compact p ε c hQ).exists_isMinOn ⟨Q, Fr0_sub hε hQ (Q_mem hp hc.le hQ)⟩
      (hf.mono Fr_sub_simplex)
  obtain ⟨P0, hP0, hP0min⟩ := hmin 0 le_rfl
  have hv0 : sInf (f '' feasible p c Q) = f P0 := by
    rw [hF0]
    exact (isLeast_of_min hP0 hP0min).csInf_eq
  -- the shrinking compact sets
  have hHc : ∀ δ, 0 < δ → IsCompact (Hs p c Q f (f P0) δ) := by
    intro δ _
    show IsCompact (Fr p 0 (c + δ) Q ∩ f ⁻¹' Set.Iic (f P0 + δ))
    exact (Fr_compact p 0 (c + δ) hQ).of_isClosed_subset
      ((hf.mono Fr_sub_simplex).preimage_isClosed_of_isClosed
        (Fr_compact p 0 (c + δ) hQ).isClosed isClosed_Iic) Set.inter_subset_left
  have hHm : ∀ δ δ', δ ≤ δ' → Hs p c Q f (f P0) δ ⊆ Hs p c Q f (f P0) δ' := by
    intro δ δ' h P hP
    show P ∈ Fr p 0 (c + δ') Q ∩ f ⁻¹' Set.Iic (f P0 + δ')
    refine ⟨Fr_mono (by linarith) hP.1, ?_⟩
    have h2 : f P ≤ f P0 + δ := hP.2
    show f P ≤ f P0 + δ'
    linarith
  have hsubA : ∀ x, (∀ δ, 0 < δ → x ∈ Hs p c Q f (f P0) δ) → x ∈ Amin p c Q f := by
    intro x hx
    have hxs : x ∈ simplex n := (hx 1 one_pos).1.1
    have hW : Wreg p 0 x Q ≤ c := le_of_forall_pos_le_add fun δ hδ => (hx δ hδ).1.2
    have hfx : f x ≤ f P0 := le_of_forall_pos_le_add fun δ hδ => (hx δ hδ).2
    have hxF : x ∈ feasible p c Q := by
      rw [hF0]
      exact ⟨hxs, hW⟩
    refine ⟨hxF, isMinOn_iff.mpr fun y hy => hfx.trans (isMinOn_iff.mp hP0min y ?_)⟩
    rw [← hF0]
    exact hy
  have hAge : ∀ x ∈ Amin p c Q f, f P0 ≤ f x := by
    intro x hx
    apply isMinOn_iff.mp hP0min x
    rw [← hF0]
    exact hx.1
  -- every choice of regularised minimisers eventually enters any open set containing `A`
  have hev : ∀ U : Set (Fin n → ℝ), IsOpen U → Amin p c Q f ⊆ U → ∀ Pε : ℝ → (Fin n → ℝ),
      (∀ ε : ℝ, 0 < ε → Pε ε ∈ Fr p ε c Q ∧ IsMinOn f (Fr p ε c Q) (Pε ε)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), Pε ε ∈ U := by
    intro U hU hAU Pε hPε
    obtain ⟨δ, hδ, hHU⟩ := tube (Hs p c Q f (f P0)) hHc hHm hU (fun x hx => hAU (hsubA x hx))
    have hK : (0 : ℝ) < (n : ℝ) * n + 1 := by positivity
    filter_upwards [Ioo_mem_nhdsGT (div_pos hδ hK)] with ε hε
    obtain ⟨hε0, hε1⟩ := hε
    apply hHU
    show Pε ε ∈ Fr p 0 (c + δ) Q ∩ f ⁻¹' Set.Iic (f P0 + δ)
    have hmem := (hPε ε hε0).1
    have hlt : ε * ((n : ℝ) * n + 1) < δ := (lt_div_iff₀ hK).mp hε1
    refine ⟨Fr_mono ?_ (Fr_sub0 hε0.le hQ hmem), ?_⟩
    · nlinarith
    · have h1 : f (Pε ε) ≤ f P0 :=
        isMinOn_iff.mp (hPε ε hε0).2 P0 (Fr0_sub hε0.le hQ hP0)
      show f (Pε ε) ≤ f P0 + δ
      linarith
  refine ⟨fun ε hε => hmin ε hε.le, ?_, ?_⟩
  · -- convergence of the optimal values
    have hsel : ∀ ε : ℝ, ∃ P : Fin n → ℝ, 0 < ε → P ∈ Fr p ε c Q ∧ IsMinOn f (Fr p ε c Q) P := by
      intro ε
      by_cases h : 0 < ε
      · obtain ⟨P, hP, hPm⟩ := hmin ε h.le
        exact ⟨P, fun _ => ⟨hP, hPm⟩⟩
      · exact ⟨P0, fun h' => absurd h' h⟩
    choose Pm hPm using hsel
    have hV : ∀ ε : ℝ, 0 < ε → sInf (f '' feasibleReg p ε c Q) = f (Pm ε) := fun ε h =>
      (isLeast_of_min (hPm ε h).1 (hPm ε h).2).csInf_eq
    rw [hv0]
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨u, hu, hueq⟩ := continuousOn_iff'.mp hf (Set.Ioi a) isOpen_Ioi
      have hAu : Amin p c Q f ⊆ u := by
        intro x hx
        have hxs : x ∈ f ⁻¹' Set.Ioi a ∩ simplex n :=
          ⟨show a < f x from lt_of_lt_of_le ha (hAge x hx), hx.1.1⟩
        rw [hueq] at hxs
        exact hxs.1
      filter_upwards [hev u hu hAu Pm hPm, self_mem_nhdsWithin] with ε h1 h2
      have h2' : (0 : ℝ) < ε := h2
      have hs : Pm ε ∈ u ∩ simplex n := ⟨h1, ((hPm ε h2').1).1⟩
      rw [← hueq] at hs
      rw [hV ε h2']
      exact hs.1
    · filter_upwards [self_mem_nhdsWithin] with ε h2
      have h2' : (0 : ℝ) < ε := h2
      rw [hV ε h2']
      exact lt_of_le_of_lt (isMinOn_iff.mp (hPm ε h2').2 P0 (Fr0_sub h2'.le hQ hP0)) ha
  · intro Pε hPε
    have hdist : Tendsto (fun ε => Metric.infDist (Pε ε) (Amin p c Q f)) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
      · exact Eventually.of_forall fun ε => lt_of_lt_of_le ha Metric.infDist_nonneg
      · have hU : IsOpen {x : Fin n → ℝ | Metric.infDist x (Amin p c Q f) < a} :=
          isOpen_lt (Metric.continuous_infDist_pt _) continuous_const
        have hAU : Amin p c Q f ⊆ {x : Fin n → ℝ | Metric.infDist x (Amin p c Q f) < a} := by
          intro x hx
          show Metric.infDist x (Amin p c Q f) < a
          rw [Metric.infDist_zero_of_mem hx]
          exact ha
        exact hev _ hU hAU Pε hPε
    refine ⟨hdist, fun Pstar hstar => ?_⟩
    rw [tendsto_iff_dist_tendsto_zero]
    have hstar' : Amin p c Q f = {Pstar} := hstar
    rw [hstar'] at hdist
    simpa only [Metric.infDist_singleton] using hdist
