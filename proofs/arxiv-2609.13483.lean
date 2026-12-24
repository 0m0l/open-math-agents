import OMAStatements.S_arxiv_2609_13483
import Mathlib

open OMA.S_arxiv_2609_13483
open scoped Classical

namespace OMA2609Proof

private lemma ama_coeff_ne_zero {X : Type} [AddCommGroup X] {f : AddMonoidAlgebra ℤ X}
    (h : f ≠ 0) : f.coeff ≠ 0 :=
  fun h0 => h (AddMonoidAlgebra.coeff_inj.mp (by rw [h0]; rfl))

private lemma ama_mul_coeff {X : Type} [AddCommGroup X] (f g : AddMonoidAlgebra ℤ X) (ν : X) :
    (f * g).coeff ν =
      ∑ x ∈ f.coeff.support, ∑ y ∈ g.coeff.support,
        if x + y = ν then f.coeff x * g.coeff y else 0 := by
  exact AddMonoidAlgebra.coeff_mul f g ν

private lemma ama_coeff_sum {ι X : Type} [AddCommGroup X] (s : Finset ι)
    (g : ι → AddMonoidAlgebra ℤ X) (ν : X) :
    (∑ i ∈ s, g i).coeff ν = ∑ i ∈ s, (g i).coeff ν := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (g a).coeff ν + (∑ i ∈ s, g i).coeff ν = _
    rw [ih]

private lemma ama_coeff_single_eq_of_ne {X : Type} [AddCommGroup X] {μ ν : X} (c : ℤ)
    (h : μ ≠ ν) : (AddMonoidAlgebra.single μ c).coeff ν = 0 :=
  Finsupp.single_eq_of_ne h.symm

private lemma ama_coeff_single_self {X : Type} [AddCommGroup X] (μ : X) (c : ℤ) :
    (AddMonoidAlgebra.single μ c).coeff μ = c :=
  Finsupp.single_eq_same

private lemma truncSet_zero {X : Type} [AddCommGroup X] (S : Set X) :
    truncSet S 0 = 0 := by
  simp [truncSet]

private lemma truncSet_add {X : Type} [AddCommGroup X] (S : Set X)
    (f g : AddMonoidAlgebra ℤ X) :
    truncSet S (f + g) = truncSet S f + truncSet S g := by
  unfold truncSet
  change (f.coeff + g.coeff).sum _ = _
  rw [Finsupp.sum_add_index' (by intro _; simp) (by intro _ _ _; split_ifs <;> simp [AddMonoidAlgebra.single_add])]

private lemma truncSet_smul {X : Type} [AddCommGroup X] (S : Set X) (c : ℤ)
    (f : AddMonoidAlgebra ℤ X) :
    truncSet S (c • f) = c • truncSet S f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [truncSet_zero]
  | add a b ha hb => rw [smul_add, truncSet_add, ha, hb, truncSet_add, smul_add]
  | single ν d =>
    unfold truncSet
    rw [AddMonoidAlgebra.smul_single]
    change (Finsupp.single ν (c • d)).sum _ = c • (Finsupp.single ν d).sum _
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    split_ifs <;> simp [AddMonoidAlgebra.smul_single]

private lemma truncSet_sum {X : Type} [AddCommGroup X] (S : Set X) {ι : Type*}
    (s : Finset ι) (g : ι → AddMonoidAlgebra ℤ X) :
    truncSet S (∑ i ∈ s, g i) = ∑ i ∈ s, truncSet S (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [truncSet_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, truncSet_add, ih, Finset.sum_insert hi]

private lemma truncSet_single {X : Type} [AddCommGroup X] (S : Set X) (ν : X) (c : ℤ) :
    truncSet S (AddMonoidAlgebra.single ν c) =
      if ν ∈ S then AddMonoidAlgebra.single ν c else 0 := by
  unfold truncSet
  change (Finsupp.single ν c).sum _ = _
  rw [Finsupp.sum_single_index (by simp)]

private lemma truncSet_apply {X : Type} [AddCommGroup X] (S : Set X)
    (f : AddMonoidAlgebra ℤ X) (ν : X) :
    (truncSet S f).coeff ν = if ν ∈ S then f.coeff ν else 0 := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [truncSet_zero]
  | add a b ha hb =>
    rw [truncSet_add]; change (truncSet S a).coeff ν + (truncSet S b).coeff ν = _; rw [ha, hb]; change _ = if ν ∈ S then a.coeff ν + b.coeff ν else 0
    split_ifs <;> simp
  | single μ c =>
    rw [truncSet_single]
    by_cases hμ : μ ∈ S
    · rw [if_pos hμ]
      by_cases heq : μ = ν
      · subst heq; rw [if_pos hμ]
      · rw [ama_coeff_single_eq_of_ne _ heq]
        split_ifs <;> rfl
    · rw [if_neg hμ]
      by_cases heq : μ = ν
      · subst heq; rw [if_neg hμ]; rfl
      · rw [ama_coeff_single_eq_of_ne _ heq]
        split_ifs <;> rfl

/-- Right-cancellation of `D.chiJ` using `chiJ 0 = 1`, `chiJ_supp`, and `coneDelta_pos`. -/
private lemma mul_chiJ_cancel {X W : Type} [AddCommGroup X] [Group W] [Fintype W]
    (D : LeviData X W) {f : AddMonoidAlgebra ℤ X} (hf : f * D.chiJ = 0) : f = 0 := by
  by_contra hne
  have hsupp : f.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr (ama_coeff_ne_zero hne)
  -- Find a maximal element `ν ∈ f.coeff.support` under `x ≤ y ↔ y - x ∈ D.coneDelta`.
  have hmax : ∃ ν ∈ f.coeff.support, ∀ ν' ∈ f.coeff.support, ν' - ν ∈ D.coneDelta → ν' = ν := by
    have aux : ∀ s : Finset X, s.Nonempty →
        ∃ ν ∈ s, ∀ ν' ∈ s, ν' - ν ∈ D.coneDelta → ν' = ν := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro h; exact (Finset.not_nonempty_empty h).elim
      | insert a s ha ih =>
        intro _
        by_cases hs : s.Nonempty
        · rcases ih hs with ⟨b, hb, hbm⟩
          by_cases hab : a - b ∈ D.coneDelta
          · refine ⟨a, Finset.mem_insert_self a s, fun ν' hν' hdiff => ?_⟩
            rcases Finset.mem_insert.mp hν' with rfl | hν's
            · rfl
            · have hsum : ν' - b ∈ D.coneDelta := by
                have : ν' - b = (ν' - a) + (a - b) := by abel
                rw [this]; exact D.coneDelta.add_mem hdiff hab
              have hν'b : ν' = b := hbm ν' hν's hsum
              rw [hν'b] at hdiff ⊢
              have hz : a - b = 0 := D.coneDelta_pos (a - b) hab (b - a) hdiff (by abel)
              exact (sub_eq_zero.mp hz).symm
          · refine ⟨b, Finset.mem_insert_of_mem hb, fun ν' hν' hdiff => ?_⟩
            rcases Finset.mem_insert.mp hν' with rfl | hν's
            · exact (hab hdiff).elim
            · exact hbm ν' hν's hdiff
        · rw [Finset.not_nonempty_iff_eq_empty] at hs
          subst hs
          exact ⟨a, Finset.mem_singleton_self a, fun ν' hν' _ => Finset.mem_singleton.mp hν'⟩
    exact aux f.coeff.support hsupp
  rcases hmax with ⟨ν, hν, hνmax⟩
  have hcoeff : (f * D.chiJ).coeff ν = 0 := by rw [hf]; rfl
  rw [ama_mul_coeff] at hcoeff
  have hterm : ∀ x ∈ f.coeff.support, ∀ y ∈ D.chiJ.coeff.support,
      (if x + y = ν then f.coeff x * D.chiJ.coeff y else 0) = if x = ν ∧ y = 0 then f.coeff ν else 0 := by
    intro x hx y hy
    by_cases hsum : x + y = ν
    · have hsub : x - ν = -y := by
        have := eq_sub_of_add_eq hsum
        rw [this]; abel
      have hmem : x - ν ∈ D.coneDelta := hsub ▸ D.coneJ_le (D.chiJ_supp y hy)
      have hxν : x = ν := hνmax x hx hmem
      have hy0 : y = 0 := by rw [hxν] at hsum; exact left_eq_add.mp hsum.symm
      subst hxν; subst hy0
      simp [D.chiJ_nonzero]
    · have hnot : ¬ (x = ν ∧ y = 0) := by rintro ⟨rfl, rfl⟩; simp at hsum
      simp [hsum, hnot]
  have hsum_eq : (f * D.chiJ).coeff ν = f.coeff ν := by
    rw [ama_mul_coeff]
    calc ∑ x ∈ f.coeff.support, ∑ y ∈ D.chiJ.coeff.support, (if x + y = ν then f.coeff x * D.chiJ.coeff y else 0)
        = ∑ x ∈ f.coeff.support, ∑ y ∈ D.chiJ.coeff.support, (if x = ν ∧ y = 0 then f.coeff ν else 0) :=
          Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hterm x hx y hy
      _ = ∑ x ∈ f.coeff.support, (if x = ν then f.coeff ν else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hxν : x = ν
          · subst hxν
            have h0 : (0 : X) ∈ D.chiJ.coeff.support := by
              rw [Finsupp.mem_support_iff, D.chiJ_nonzero]; exact one_ne_zero
            simp [h0]
          · simp [hxν]
      _ = f.coeff ν := by simp [hν]
  rw [← ama_mul_coeff] at hcoeff
  exact Finsupp.mem_support_iff.mp hν (hsum_eq.symm.trans hcoeff)

/-- Key truncation identity: if `q` is supported on `la - coneDelta`, then
`truncSet (la - coneJ) (q * chiG) = truncSet (la - coneJ) q * chiJ`. -/
private lemma trunc_mul_chiG {X W : Type} [AddCommGroup X] [Group W] [Fintype W]
    (D : LeviData X W) (la : X) (q : AddMonoidAlgebra ℤ X)
    (hq : ∀ ν ∈ q.coeff.support, la - ν ∈ D.coneDelta) :
    truncSet { ν | la - ν ∈ D.coneJ } (q * D.chiG) =
      truncSet { ν | la - ν ∈ D.coneJ } q * D.chiJ := by
  have hchi_eq : q * D.chiG = (q * D.chiJ) * D.psi := by
    rw [D.chi_factor, mul_assoc]
  rw [hchi_eq]
  have hqchi_supp : ∀ μ ∈ (q * D.chiJ).coeff.support, la - μ ∈ D.coneDelta := by
    intro μ hμ
    have hne : (q * D.chiJ).coeff μ ≠ 0 := Finsupp.mem_support_iff.mp hμ
    rw [ama_mul_coeff] at hne
    rcases Finset.exists_ne_zero_of_sum_ne_zero hne with ⟨ν₁, hν₁, hinner⟩
    rcases Finset.exists_ne_zero_of_sum_ne_zero hinner with ⟨ν₂, hν₂, hprod⟩
    by_cases hsum : ν₁ + ν₂ = μ
    · have : la - μ = (la - ν₁) + (-ν₂) := by rw [← hsum]; abel
      rw [this]
      exact D.coneDelta.add_mem (hq ν₁ hν₁) (D.coneJ_le (D.chiJ_supp ν₂ hν₂))
    · simp [hsum] at hprod
  have hstep1 : truncSet { ν | la - ν ∈ D.coneJ } ((q * D.chiJ) * D.psi) =
      truncSet { ν | la - ν ∈ D.coneJ } (q * D.chiJ) := by
    apply AddMonoidAlgebra.coeff_inj.mp; ext ν
    rw [truncSet_apply, truncSet_apply]
    simp only [Set.mem_ofPred_eq]
    by_cases hν : la - ν ∈ D.coneJ
    · rw [if_pos hν, if_pos hν, ama_mul_coeff]
      calc ∑ x ∈ (q * D.chiJ).coeff.support, ∑ y ∈ D.psi.coeff.support,
              (if x + y = ν then (q * D.chiJ).coeff x * D.psi.coeff y else 0)
          = ∑ x ∈ (q * D.chiJ).coeff.support, ∑ y ∈ D.psi.coeff.support,
              (if x = ν ∧ y = 0 then (q * D.chiJ).coeff ν else 0) := by
            refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
            by_cases hsum : x + y = ν
            · rcases D.psi_supp y hy with rfl | ⟨hyD, hyJ⟩
              · have hxν : x = ν := by simpa using hsum
                subst hxν; simp [D.psi_zero]
              · have hbad : (la - x) + (-y) ∈ D.coneJ := by
                  have : (la - x) + (-y) = la - ν := by rw [← hsum]; abel
                  rw [this]; exact hν
                exact (hyJ (D.cone_face (la - x) (hqchi_supp x hx) (-y) hyD hbad).2).elim
            · have hnot : ¬ (x = ν ∧ y = 0) := by rintro ⟨rfl, rfl⟩; simp at hsum
              simp [hsum, hnot]
        _ = (q * D.chiJ).coeff ν := by
            have h0 : (0 : X) ∈ D.psi.coeff.support := by
              rw [Finsupp.mem_support_iff, D.psi_zero]; exact one_ne_zero
            by_cases hmem : ν ∈ (q * D.chiJ).coeff.support
            · calc ∑ x ∈ (q * D.chiJ).coeff.support, ∑ y ∈ D.psi.coeff.support,
                    (if x = ν ∧ y = 0 then (q * D.chiJ).coeff ν else 0)
                  = ∑ x ∈ (q * D.chiJ).coeff.support, (if x = ν then (q * D.chiJ).coeff ν else 0) :=
                    Finset.sum_congr rfl fun x _ => by
                      by_cases hxν : x = ν <;> simp [hxν, h0]
                _ = (q * D.chiJ).coeff ν := by simp [hmem]
            · have hz : (q * D.chiJ).coeff ν = 0 := Finsupp.notMem_support_iff.mp hmem
              simp [hz]
    · rw [if_neg hν, if_neg hν]
  have hstep2 : truncSet { ν | la - ν ∈ D.coneJ } (q * D.chiJ) =
      truncSet { ν | la - ν ∈ D.coneJ } q * D.chiJ := by
    apply AddMonoidAlgebra.coeff_inj.mp; ext ν
    rw [truncSet_apply, ama_mul_coeff, ama_mul_coeff]
    simp only [Set.mem_ofPred_eq]
    by_cases hν : la - ν ∈ D.coneJ
    · rw [if_pos hν]
      -- Restrict `x ∈ q.coeff.support` to `la - x ∈ coneJ`.
      have hsum_eq : ∑ x ∈ (truncSet { μ | la - μ ∈ D.coneJ } q).coeff.support,
          ∑ y ∈ D.chiJ.coeff.support,
            (if x + y = ν then (truncSet { μ | la - μ ∈ D.coneJ } q).coeff x * D.chiJ.coeff y else 0) =
          ∑ x ∈ q.coeff.support,
          ∑ y ∈ D.chiJ.coeff.support,
            (if x + y = ν then (truncSet { μ | la - μ ∈ D.coneJ } q).coeff x * D.chiJ.coeff y else 0) := by
        refine Finset.sum_subset ?_ ?_
        · intro x hx
          rw [Finsupp.mem_support_iff] at hx ⊢
          rw [truncSet_apply] at hx
          split_ifs at hx with h <;> [exact hx; exact (hx rfl).elim]
        · intro x _ hnot
          have hz : (truncSet { μ | la - μ ∈ D.coneJ } q).coeff x = 0 :=
            Finsupp.notMem_support_iff.mp hnot
          simp [hz]
      rw [hsum_eq]
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
      rw [truncSet_apply]
      by_cases hsum : x + y = ν
      · have hxJ : la - x ∈ D.coneJ := by
          have hadd : (la - x) + (-y) = la - ν := by rw [← hsum]; abel
          have h1 : (la - x) + (-y) ∈ D.coneJ := hadd ▸ hν
          exact (D.cone_face (la - x) (hq x hx) (-y) (D.coneJ_le (D.chiJ_supp y hy)) h1).1
        simp [hsum, hxJ]
      · simp [hsum]
    · rw [if_neg hν]
      symm
      refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
      have hxJ : la - x ∈ D.coneJ := by
        rw [Finsupp.mem_support_iff, truncSet_apply] at hx
        by_contra hnot
        exact hx (if_neg hnot)
      by_cases hsum : x + y = ν
      · exfalso
        have : la - ν = (la - x) + (-y) := by rw [← hsum]; abel
        exact hν (this ▸ D.coneJ.add_mem hxJ (D.chiJ_supp y hy))
      · simp [hsum]
  exact hstep1.trans hstep2

private lemma part1_redLevi {X W : Type} [AddCommGroup X] [Group W] [Fintype W]
    (D : LeviData X W) (la : X)
    (q t qJ tJ : AddMonoidAlgebra ℤ X)
    (a b aJ bJ : X → ℤ)
    (s sJ : X → AddMonoidAlgebra ℤ X)
    (hs : ∀ μ, s μ = ∑ ν ∈ ((Finset.univ : Finset W).image (fun w => D.act w μ)),
      AddMonoidAlgebra.single ν (1 : ℤ))
    (hsJ : ∀ μ, sJ μ = ∑ ν ∈ (((Finset.univ : Finset W).filter (fun w => w ∈ D.WJ)).image
      (fun w => D.act w μ)), AddMonoidAlgebra.single ν (1 : ℤ))
    (Sdom : Finset X) (hSdom : ∀ μ ∈ Sdom, μ ∈ D.dom ∧ la - μ ∈ D.coneDelta)
    (hq : q = ∑ μ ∈ Sdom, (a μ) • s μ)
    (ht : t = ∑ μ ∈ Sdom, (b μ) • s μ)
    (hqJ : qJ = ∑ μ ∈ Sdom.filter (fun μ => la - μ ∈ D.coneJ), (aJ μ) • sJ μ)
    (htJ : tJ = ∑ μ ∈ Sdom.filter (fun μ => la - μ ∈ D.coneJ), (bJ μ) • sJ μ)
    (hzero : ∀ μ ∈ D.dom, μ ∉ Sdom → a μ = 0 ∧ b μ = 0 ∧ aJ μ = 0 ∧ bJ μ = 0)
    (hzeroJ : ∀ μ, μ ∈ D.dom → la - μ ∉ D.coneJ → aJ μ = 0 ∧ bJ μ = 0)
    (hQLevi : truncSet { ν | la - ν ∈ D.coneJ } (q * D.chiG) = qJ * D.chiJ)
    (hTLevi : truncSet { ν | la - ν ∈ D.coneJ } (t * D.chiG) = tJ * D.chiJ)
    (hTMC : qJ = tJ) :
    ∀ μ ∈ D.dom, la - μ ∈ D.coneJ → a μ = aJ μ ∧ aJ μ = bJ μ ∧ bJ μ = b μ := by
  have _ := hzeroJ
  have htrunc_s : ∀ μ ∈ Sdom,
      truncSet { ν | la - ν ∈ D.coneJ } (s μ) =
        if la - μ ∈ D.coneJ then sJ μ else 0 := by
    intro μ hμ
    rcases hSdom μ hμ with ⟨hμdom, hμD⟩
    rw [hs μ, truncSet_sum]
    by_cases hμJ : la - μ ∈ D.coneJ
    · rw [if_pos hμJ, hsJ μ]
      have hfilt_eq : ((Finset.univ : Finset W).image (fun w => D.act w μ)).filter
          (fun ν => la - ν ∈ D.coneJ) =
          ((Finset.univ : Finset W).filter (fun w => w ∈ D.WJ)).image (fun w => D.act w μ) := by
        ext ν
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨w, rfl⟩, hνJ⟩
          have hadd : (la - μ) + (μ - D.act w μ) = la - D.act w μ := by abel
          have hsubJ : μ - D.act w μ ∈ D.coneJ :=
            (D.cone_face (la - μ) hμD (μ - D.act w μ) (D.orbit_le_dom μ hμdom w) (hadd.symm ▸ hνJ)).2
          rcases D.orbit_in_J μ hμdom w hsubJ with ⟨τ, hτ, heq⟩
          exact ⟨τ, hτ, heq.symm⟩
        · rintro ⟨τ, hτ, rfl⟩
          refine ⟨⟨τ, rfl⟩, ?_⟩
          have hadd : la - D.act τ μ = (la - μ) + (μ - D.act τ μ) := by abel
          rw [hadd]
          exact D.coneJ.add_mem hμJ (D.orbit_WJ_in_J μ hμdom τ hτ)
      rw [← hfilt_eq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ν _ => truncSet_single { x | la - x ∈ D.coneJ } ν 1
    · rw [if_neg hμJ]
      refine Finset.sum_eq_zero fun ν hν => ?_
      rcases Finset.mem_image.mp hν with ⟨w, _, rfl⟩
      rw [truncSet_single, if_neg]
      intro hbad
      have hadd : (la - μ) + (μ - D.act w μ) = la - D.act w μ := by abel
      exact hμJ (D.cone_face (la - μ) hμD (μ - D.act w μ) (D.orbit_le_dom μ hμdom w) (hadd.symm ▸ hbad)).1
  have hlin_indep : ∀ (c1 c2 : X → ℤ),
      ∑ μ ∈ Sdom.filter (fun μ => la - μ ∈ D.coneJ), c1 μ • sJ μ =
      ∑ μ ∈ Sdom.filter (fun μ => la - μ ∈ D.coneJ), c2 μ • sJ μ →
      ∀ μ ∈ Sdom.filter (fun μ => la - μ ∈ D.coneJ), c1 μ = c2 μ := by
    intro c1 c2 heq μ hμ
    have hcoeff_sJ : ∀ μ' ∈ Sdom.filter (fun μ => la - μ ∈ D.coneJ),
        (sJ μ').coeff μ = if μ' = μ then 1 else 0 := by
      intro μ' hμ'
      have hμdom := (hSdom μ (Finset.mem_filter.mp hμ).1).1
      have hμ'dom := (hSdom μ' (Finset.mem_filter.mp hμ').1).1
      rw [hsJ μ', ama_coeff_sum]
      by_cases hsame : μ' = μ
      · subst hsame
        have hmem_orb : μ' ∈ ((Finset.univ : Finset W).filter (fun w => w ∈ D.WJ)).image
            (fun w => D.act w μ') :=
          Finset.mem_image.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.WJ.one_mem⟩, by simp⟩
        rw [if_pos rfl]
        calc ∑ ν ∈ ((Finset.univ : Finset W).filter (fun w => w ∈ D.WJ)).image (fun w => D.act w μ'),
              (AddMonoidAlgebra.single ν (1 : ℤ)).coeff μ'
            = ∑ ν ∈ ((Finset.univ : Finset W).filter (fun w => w ∈ D.WJ)).image (fun w => D.act w μ'),
              (if ν = μ' then (1 : ℤ) else 0) :=
              Finset.sum_congr rfl fun ν _ => by
                by_cases hν : ν = μ'
                · subst hν; simp
                · simp [ama_coeff_single_eq_of_ne _ hν, hν]
          _ = 1 := by simp [hmem_orb]
      · rw [if_neg hsame]
        refine Finset.sum_eq_zero fun ν hν => ?_
        rcases Finset.mem_image.mp hν with ⟨w, _, rfl⟩
        have hne : D.act w μ' ≠ μ := fun h => hsame (D.dom_unique μ' hμ'dom μ hμdom w h)
        exact ama_coeff_single_eq_of_ne _ hne
    have h1 := congrArg (fun f : AddMonoidAlgebra ℤ X => f.coeff μ) heq
    simp only [ama_coeff_sum] at h1; change ∑ μ' ∈ _, c1 μ' * (sJ μ').coeff μ = ∑ μ' ∈ _, c2 μ' * (sJ μ').coeff μ at h1
    have hsimp : ∀ c : X → ℤ,
        ∑ μ' ∈ Sdom.filter (fun μ => la - μ ∈ D.coneJ), c μ' * (sJ μ').coeff μ = c μ := by
      intro c
      calc ∑ μ' ∈ Sdom.filter (fun μ => la - μ ∈ D.coneJ), c μ' * (sJ μ').coeff μ
          = ∑ μ' ∈ Sdom.filter (fun μ => la - μ ∈ D.coneJ),
              (if μ' = μ then c μ' else 0) :=
            Finset.sum_congr rfl fun μ' hμ' => by rw [hcoeff_sJ μ' hμ']; split_ifs <;> simp
        _ = c μ := by simp [hμ]
    rw [hsimp c1, hsimp c2] at h1
    exact h1
  have hsupp_of_exp : ∀ (f : AddMonoidAlgebra ℤ X) (c : X → ℤ),
      f = ∑ μ ∈ Sdom, c μ • s μ → ∀ ν ∈ f.coeff.support, la - ν ∈ D.coneDelta := by
    intro f c hf ν hν
    rw [hf] at hν
    have hne : (∑ μ ∈ Sdom, c μ • s μ).coeff ν ≠ 0 := Finsupp.mem_support_iff.mp hν
    rw [ama_coeff_sum] at hne
    rcases Finset.exists_ne_zero_of_sum_ne_zero hne with ⟨μ, hμ, hterm⟩
    change c μ * (s μ).coeff ν ≠ 0 at hterm
    have hsne : (s μ).coeff ν ≠ 0 := right_ne_zero_of_mul hterm
    rw [hs μ, ama_coeff_sum] at hsne
    rcases Finset.exists_ne_zero_of_sum_ne_zero hsne with ⟨ν', hν', hsn⟩
    have heq : ν' = ν := by
      by_contra hne'
      exact hsn (ama_coeff_single_eq_of_ne _ hne')
    subst heq
    rcases Finset.mem_image.mp hν' with ⟨w, _, rfl⟩
    have hadd : la - D.act w μ = (la - μ) + (μ - D.act w μ) := by abel
    rw [hadd]
    exact D.coneDelta.add_mem (hSdom μ hμ).2 (D.orbit_le_dom μ (hSdom μ hμ).1 w)
  have htrunc_exp : ∀ (f : AddMonoidAlgebra ℤ X) (c : X → ℤ),
      f = ∑ μ ∈ Sdom, c μ • s μ →
      truncSet { ν | la - ν ∈ D.coneJ } f =
        ∑ μ ∈ Sdom.filter (fun μ => la - μ ∈ D.coneJ), c μ • sJ μ := by
    intro f c hf
    rw [hf, truncSet_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [truncSet_smul, htrunc_s μ hμ]
    split_ifs <;> simp
  have ha_eq : ∀ μ ∈ Sdom.filter (fun μ => la - μ ∈ D.coneJ), a μ = aJ μ := by
    apply hlin_indep a aJ
    rw [← htrunc_exp q a hq, ← hqJ]
    apply sub_eq_zero.mp
    apply mul_chiJ_cancel D
    rw [sub_mul, ← trunc_mul_chiG D la q (hsupp_of_exp q a hq), hQLevi, sub_self]
  have hb_eq : ∀ μ ∈ Sdom.filter (fun μ => la - μ ∈ D.coneJ), b μ = bJ μ := by
    apply hlin_indep b bJ
    rw [← htrunc_exp t b ht, ← htJ]
    apply sub_eq_zero.mp
    apply mul_chiJ_cancel D
    rw [sub_mul, ← trunc_mul_chiG D la t (hsupp_of_exp t b ht), hTLevi, sub_self]
  have haJ_bJ : ∀ μ ∈ Sdom.filter (fun μ => la - μ ∈ D.coneJ), aJ μ = bJ μ :=
    hlin_indep aJ bJ (hqJ.symm.trans (hTMC.trans htJ))
  intro μ hμdom hμJ
  by_cases hμS : μ ∈ Sdom
  · have hμF : μ ∈ Sdom.filter (fun μ => la - μ ∈ D.coneJ) := Finset.mem_filter.mpr ⟨hμS, hμJ⟩
    exact ⟨ha_eq μ hμF, haJ_bJ μ hμF, (hb_eq μ hμF).symm⟩
  · rcases hzero μ hμdom hμS with ⟨h1, h2, h3, h4⟩
    exact ⟨by rw [h1, h3], by rw [h3, h4], by rw [h4, h2]⟩


/-- Helper: prefix sum `∑_{i ≤ k} v i` characterizes `coneOfSet n J` in type `A_n`! -/
private def prefixSum (n : ℕ) (k : Fin n) (v : Fin (n + 1) → ℤ) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.1 ≤ k.1), v i

private lemma prefixSum_add (n : ℕ) (k : Fin n) (u v : Fin (n + 1) → ℤ) :
    prefixSum n k (u + v) = prefixSum n k u + prefixSum n k v := by
  simp [prefixSum, Finset.sum_add_distrib]

private lemma prefixSum_zero (n : ℕ) (k : Fin n) : prefixSum n k 0 = 0 := by
  simp [prefixSum]

private lemma prefixSum_simpleRoot (n : ℕ) (k j : Fin n) :
    prefixSum n k (simpleRootA n j) = if k = j then 1 else 0 := by
  unfold prefixSum simpleRootA
  simp only [Pi.sub_apply, Finset.sum_sub_distrib]
  have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.1 ≤ k.1),
      (Pi.single j.castSucc (1 : ℤ) : Fin (n + 1) → ℤ) i = if j.1 ≤ k.1 then 1 else 0 := by
    rw [Finset.sum_filter]
    have : ∀ i : Fin (n + 1),
        (if i.1 ≤ k.1 then (Pi.single j.castSucc (1 : ℤ) : Fin (n + 1) → ℤ) i else 0) =
        if i = j.castSucc then (if j.1 ≤ k.1 then 1 else 0) else 0 := by
      intro i
      by_cases hi : i = j.castSucc
      · subst hi; simp
      · simp [Pi.single_eq_of_ne hi, hi]
    simp_rw [this]
    simp
  have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.1 ≤ k.1),
      (Pi.single j.succ (1 : ℤ) : Fin (n + 1) → ℤ) i = if j.1 + 1 ≤ k.1 then 1 else 0 := by
    rw [Finset.sum_filter]
    have : ∀ i : Fin (n + 1),
        (if i.1 ≤ k.1 then (Pi.single j.succ (1 : ℤ) : Fin (n + 1) → ℤ) i else 0) =
        if i = j.succ then (if j.1 + 1 ≤ k.1 then 1 else 0) else 0 := by
      intro i
      by_cases hi : i = j.succ
      · subst hi; simp
      · simp [Pi.single_eq_of_ne hi, hi]
    simp_rw [this]
    simp
  rw [h1, h2]
  by_cases hkj : k = j
  · subst hkj; simp
  · have hne : k.1 ≠ j.1 := fun h => hkj (Fin.ext h)
    by_cases hle : j.1 ≤ k.1
    · have hle' : j.1 + 1 ≤ k.1 := by omega
      simp [hle, hle', hkj]
    · have hle' : ¬ j.1 + 1 ≤ k.1 := by omega
      simp [hle, hle', hkj]

private lemma sum_simpleRoot (n : ℕ) (j : Fin n) :
    ∑ i : Fin (n + 1), simpleRootA n j i = 0 := by
  simp [simpleRootA, Finset.sum_sub_distrib]

private lemma mem_coneOfSet_iff (n : ℕ) (J : Set (Fin n)) (v : Fin (n + 1) → ℤ) :
    v ∈ coneOfSet n J ↔
      (∑ i : Fin (n + 1), v i = 0) ∧
      (∀ k : Fin n, 0 ≤ prefixSum n k v) ∧
      (∀ k : Fin n, k ∉ J → prefixSum n k v = 0) := by
  constructor
  · intro hv
    refine AddSubmonoid.closure_induction ?_ ?_ ?_ hv
    · rintro _ ⟨j, hj, rfl⟩
      refine ⟨sum_simpleRoot n j, fun k => ?_, fun k hk => ?_⟩
      · rw [prefixSum_simpleRoot]; split_ifs <;> omega
      · rw [prefixSum_simpleRoot, if_neg (fun heq => hk (by rwa [heq]))]
    · exact ⟨by simp, fun k => by simp [prefixSum_zero], fun k _ => prefixSum_zero n k⟩
    · intro x y _ _ hx hy
      refine ⟨by simp only [Pi.add_apply, Finset.sum_add_distrib, hx.1, hy.1, add_zero],
        fun k => by rw [prefixSum_add]; exact add_nonneg (hx.2.1 k) (hy.2.1 k),
        fun k hk => by rw [prefixSum_add, hx.2.2 k hk, hy.2.2 k hk, add_zero]⟩
  · rintro ⟨hsum, hnn, hzero⟩
    have hdecomp : v = ∑ k : Fin n, prefixSum n k v • simpleRootA n k := by
      ext i
      rw [Finset.sum_apply]
      have hterm : ∀ k : Fin n, (prefixSum n k v • simpleRootA n k) i =
          (if k.1 = i.1 then prefixSum n k v else 0) -
          (if k.1 + 1 = i.1 then prefixSum n k v else 0) := by
        intro k
        simp only [Pi.smul_apply, smul_eq_mul, simpleRootA, Pi.sub_apply]
        by_cases h1 : i = k.castSucc
        · subst h1
          have h2 : ¬ k.1 + 1 = k.1 := by omega
          have hne : k.succ ≠ k.castSucc := fun h => by
            have := congrArg Fin.val h; simp at this
          simp [Pi.single_eq_same, hne.symm]
        · have h1' : ¬ k.1 = i.1 := fun h => h1 (Fin.ext h.symm)
          by_cases h2 : i = k.succ
          · subst h2
            have hne : k.castSucc ≠ k.succ := fun h => by
              have := congrArg Fin.val h; simp at this
            simp [Pi.single_eq_same, hne.symm]
          · have h2' : ¬ k.1 + 1 = i.1 := fun h => h2 (Fin.ext h.symm)
            simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, h1', h2']
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib]
      have hfirst : ∑ k : Fin n, (if k.1 = i.1 then prefixSum n k v else 0) =
          if hi : i.1 < n then prefixSum n ⟨i.1, hi⟩ v else 0 := by
        by_cases hi : i.1 < n
        · rw [dif_pos hi]
          have : ∀ k : Fin n, (if k.1 = i.1 then prefixSum n k v else 0) =
              if k = ⟨i.1, hi⟩ then prefixSum n ⟨i.1, hi⟩ v else 0 := fun k => by
            by_cases hk : k = ⟨i.1, hi⟩
            · subst hk; simp
            · have : k.1 ≠ i.1 := fun h => hk (Fin.ext h)
              simp [hk, this]
          simp_rw [this]; simp
        · rw [dif_neg hi]
          refine Finset.sum_eq_zero fun k _ => if_neg (by omega)
      have hsecond : ∑ k : Fin n, (if k.1 + 1 = i.1 then prefixSum n k v else 0) =
          if hi : 0 < i.1 then prefixSum n ⟨i.1 - 1, by omega⟩ v else 0 := by
        by_cases hi : 0 < i.1
        · rw [dif_pos hi]
          have : ∀ k : Fin n, (if k.1 + 1 = i.1 then prefixSum n k v else 0) =
              if k = ⟨i.1 - 1, by omega⟩ then prefixSum n ⟨i.1 - 1, by omega⟩ v else 0 := fun k => by
            by_cases hk : k = ⟨i.1 - 1, by omega⟩
            · subst hk; simp [Nat.sub_add_cancel hi]
            · have : k.1 + 1 ≠ i.1 := fun h => hk (Fin.ext (by dsimp; omega))
              simp [hk, this]
          simp_rw [this]; simp
        · rw [dif_neg hi]
          refine Finset.sum_eq_zero fun k _ => if_neg (by omega)
      rw [hfirst, hsecond]
      by_cases hi0 : i.1 = 0
      · have hnotpos : ¬ 0 < i.1 := by omega
        rw [dif_neg hnotpos, sub_zero]
        by_cases hn : 0 < n
        · rw [dif_pos (by omega)]
          unfold prefixSum
          have : Finset.univ.filter (fun j : Fin (n + 1) => j.1 ≤ i.1) = {i} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => Fin.ext (by omega), fun h => by rw [h]⟩
          rw [this, Finset.sum_singleton]
        · rw [dif_neg (by omega)]
          have hfin : (Finset.univ : Finset (Fin (n + 1))) = {i} := by
            ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext; omega
          rw [hfin, Finset.sum_singleton] at hsum
          exact hsum
      · have hpos : 0 < i.1 := by omega
        rw [dif_pos hpos]
        by_cases hin : i.1 < n
        · rw [dif_pos hin]
          unfold prefixSum
          have hins : Finset.univ.filter (fun j : Fin (n + 1) => j.1 ≤ i.1) =
              insert i (Finset.univ.filter (fun j : Fin (n + 1) => j.1 ≤ i.1 - 1)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · intro h; by_cases hj : j = i
              · exact Or.inl hj
              · exact Or.inr (by have : j.1 ≠ i.1 := fun he => hj (Fin.ext he); omega)
            · rintro (rfl | h) <;> omega
          have hnot : i ∉ Finset.univ.filter (fun j : Fin (n + 1) => j.1 ≤ i.1 - 1) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [hins, Finset.sum_insert hnot]; ring
        · rw [dif_neg hin]
          have hi_eq : i.1 = n := by omega
          have htop : Finset.univ.filter (fun j : Fin (n + 1) => j.1 ≤ i.1 - 1) =
              Finset.univ.erase i := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
              and_true]
            constructor
            · intro h he; subst he; omega
            · intro hne; have : j.1 ≠ i.1 := fun he => hne (Fin.ext he); omega
          unfold prefixSum
          rw [htop]
          have := Finset.add_sum_erase Finset.univ v (Finset.mem_univ i)
          omega
    rw [hdecomp]
    refine (coneOfSet n J).sum_mem fun k _ => ?_
    by_cases hk : k ∈ J
    · have hmem : simpleRootA n k ∈ coneOfSet n J := AddSubmonoid.subset_closure ⟨k, hk, rfl⟩
      have hcast : prefixSum n k v • simpleRootA n k = (prefixSum n k v).toNat • simpleRootA n k := by
        have := Int.toNat_of_nonneg (hnn k)
        conv_lhs => rw [← this]
        exact natCast_zsmul _ _
      rw [hcast]
      exact (coneOfSet n J).nsmul_mem hmem _
    · rw [hzero k hk, zero_smul]
      exact (coneOfSet n J).zero_mem

/-- Characterization of `parabolicSubgroupA n J`: every permutation fixing the connected
components (blocks) of `J` lies in `parabolicSubgroupA n J`, and vice versa. -/
private lemma mem_parabolic_of_block (n : ℕ) (J : Set (Fin n))
    (σ : Equiv.Perm (Fin (n + 1)))
    (hblock : ∀ i : Fin (n + 1), ∀ k : Fin n, k ∉ J → (i.1 ≤ k.1 ↔ (σ i).1 ≤ k.1)) :
    σ ∈ parabolicSubgroupA n J := by
  -- Every block `[a, b]` is preserved by `σ`, and the symmetric group on `[a, b]`
  -- is generated by adjacent transpositions `swap k (k+1)` with `a ≤ k < b` (all in `J`).
  have hswap_in : ∀ a b : ℕ, (∀ k : Fin n, a ≤ k.1 → k.1 < b → k ∈ J) →
      ∀ (x y : Fin (n + 1)), a ≤ x.1 → x.1 ≤ b → a ≤ y.1 → y.1 ≤ b →
      Equiv.swap x y ∈ parabolicSubgroupA n J := by
    intro a b hJ x y hx1 hx2 hy1 hy2
    suffices hstep : ∀ d : ℕ, ∀ (u v : Fin (n + 1)),
        a ≤ u.1 → u.1 ≤ v.1 → v.1 ≤ b → v.1 - u.1 = d →
        Equiv.swap u v ∈ parabolicSubgroupA n J by
      rcases le_total x.1 y.1 with hxy | hyx
      · exact hstep (y.1 - x.1) x y hx1 hxy hy2 rfl
      · rw [Equiv.swap_comm]; exact hstep (x.1 - y.1) y x hy1 hyx hx2 rfl
    intro d
    induction d with
    | zero =>
      intro u v _ h1 _ h0
      have : u = v := Fin.ext (by omega)
      subst this; rw [Equiv.swap_self]; exact (parabolicSubgroupA n J).one_mem
    | succ d ih =>
      intro u v hu huv hv hd
      have hk : u.1 < n := by omega
      let k : Fin n := ⟨u.1, hk⟩
      have hkJ : k ∈ J := hJ k (by simp [k]; omega) (by simp [k]; omega)
      have hsw1 : Equiv.swap u k.succ ∈ parabolicSubgroupA n J := by
        have hu_eq : u = k.castSucc := Fin.ext rfl
        rw [hu_eq]
        exact Subgroup.subset_closure ⟨k, hkJ, rfl⟩
      by_cases h1 : d = 0
      · have hv_eq : v = k.succ := Fin.ext (by simp [k]; omega)
        rw [hv_eq]; exact hsw1
      · have hsw2 : Equiv.swap k.succ v ∈ parabolicSubgroupA n J :=
          ih k.succ v (by simp [k]; omega) (by simp [k]; omega) hv (by simp [k]; omega)
        have hne_uk : u ≠ k.succ := fun h => by
          have := congrArg Fin.val h; simp [k] at this
        have hne_uv : u ≠ v := fun h => by
          have := congrArg Fin.val h; omega
        have hne_kv : k.succ ≠ v := fun h => by
          have := congrArg Fin.val h; simp [k] at this; omega
        have hconj : Equiv.swap u v =
            Equiv.swap u k.succ * Equiv.swap k.succ v * Equiv.swap u k.succ := by
          ext z
          apply congrArg Fin.val
          simp only [Equiv.Perm.mul_apply]
          by_cases hzu : z = u
          · subst z
            rw [Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne hne_uv.symm hne_kv.symm]
          · by_cases hzk : z = k.succ
            · subst z
              rw [Equiv.swap_apply_of_ne_of_ne hne_uk.symm hne_kv, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne hne_uk hne_uv, Equiv.swap_apply_left]
            · by_cases hzv : z = v
              · subst z
                rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne_uv.symm hne_kv.symm,
                  Equiv.swap_apply_right, Equiv.swap_apply_right]
              · rw [Equiv.swap_apply_of_ne_of_ne hzu hzv, Equiv.swap_apply_of_ne_of_ne hzu hzk,
                  Equiv.swap_apply_of_ne_of_ne hzk hzv, Equiv.swap_apply_of_ne_of_ne hzu hzk]
        rw [hconj]
        exact (parabolicSubgroupA n J).mul_mem
          ((parabolicSubgroupA n J).mul_mem hsw1 hsw2) hsw1
  -- Construct `σ` by induction on the number of elements `i` with `σ i ≠ i` (or on `max {i | σ i ≠ i}`).
  have hsame_block : ∀ x y : Fin (n + 1), (∀ k : Fin n, k ∉ J → (x.1 ≤ k.1 ↔ y.1 ≤ k.1)) →
      Equiv.swap x y ∈ parabolicSubgroupA n J := by
    intro x y hxy
    have hlow : ∀ k : Fin n, min x.1 y.1 ≤ k.1 → k.1 < max x.1 y.1 → k ∈ J := by
      intro k h1 h2; by_contra hk
      have := hxy k hk
      omega
    exact hswap_in (min x.1 y.1) (max x.1 y.1) hlow x y
      (min_le_left _ _) (le_max_left _ _) (min_le_right _ _) (le_max_right _ _)
  have hind : ∀ m : ℕ, ∀ τ : Equiv.Perm (Fin (n + 1)),
      (∀ i : Fin (n + 1), ∀ k : Fin n, k ∉ J → (i.1 ≤ k.1 ↔ (τ i).1 ≤ k.1)) →
      (Finset.univ.filter (fun i : Fin (n + 1) => τ i ≠ i)).card ≤ m →
      τ ∈ parabolicSubgroupA n J := by
    intro m
    induction m with
    | zero =>
      intro τ _ hcard
      have h1 : τ = 1 := by
        ext i
        by_contra hne
        have hpos : 0 < (Finset.univ.filter (fun j : Fin (n + 1) => τ j ≠ j)).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hne (congrArg Fin.val h)⟩⟩
        omega
      rw [h1]; exact (parabolicSubgroupA n J).one_mem
    | succ m ih =>
      intro τ hτ hcard
      by_cases hall : ∀ i : Fin (n + 1), τ i = i
      · have h1 : τ = 1 := Equiv.ext hall
        rw [h1]; exact (parabolicSubgroupA n J).one_mem
      · push Not at hall
        rcases hall with ⟨i, hi⟩
        let s : Equiv.Perm (Fin (n + 1)) := Equiv.swap i (τ i)
        have hs_mem : s ∈ parabolicSubgroupA n J :=
          hsame_block i (τ i) (fun k hk => hτ i k hk)
        let τ' : Equiv.Perm (Fin (n + 1)) := s * τ
        have hτ'_blk : ∀ j : Fin (n + 1), ∀ k : Fin n, k ∉ J → (j.1 ≤ k.1 ↔ (τ' j).1 ≤ k.1) := by
          intro j k hk
          have h1 := hτ j k hk
          have h2 : ((τ j).1 ≤ k.1) ↔ (s (τ j)).1 ≤ k.1 := by
            by_cases ha : τ j = i
            · rw [ha, Equiv.swap_apply_left]; exact hτ i k hk
            · by_cases hb : τ j = τ i
              · rw [hb, Equiv.swap_apply_right]; exact (hτ i k hk).symm
              · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
          exact h1.trans h2
        have hsub : Finset.univ.filter (fun j : Fin (n + 1) => τ' j ≠ j) ⊂
            Finset.univ.filter (fun j : Fin (n + 1) => τ j ≠ j) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, ?_⟩
            change i ∉ Finset.univ.filter (fun j : Fin (n + 1) => τ' j ≠ j)
            rw [Finset.mem_filter]; rintro ⟨_, hne⟩
            exact hne (by change s (τ i) = i; exact Equiv.swap_apply_right i (τ i))
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            intro hfix
            apply hj
            change s (τ j) = j
            rw [hfix]
            have hji : j ≠ i := fun h => by subst h; exact hi hfix
            have hjti : j ≠ τ i := fun h => by
              subst h; exact hi (τ.injective hfix)
            exact Equiv.swap_apply_of_ne_of_ne hji hjti
        have hlt : (Finset.univ.filter (fun j : Fin (n + 1) => τ' j ≠ j)).card <
            (Finset.univ.filter (fun j : Fin (n + 1) => τ j ≠ j)).card :=
          Finset.card_lt_card hsub
        have hτ'_mem : τ' ∈ parabolicSubgroupA n J := ih τ' hτ'_blk (by omega)
        have hτ_eq : τ = s * τ' := by
          simp only [τ', s, ← mul_assoc, Equiv.swap_mul_self, one_mul]
        rw [hτ_eq]
        exact (parabolicSubgroupA n J).mul_mem hs_mem hτ'_mem
  exact hind (n + 1) σ hblock (by
    have := Finset.card_le_univ (Finset.univ.filter (fun i : Fin (n + 1) => σ i ≠ i))
    simpa using this)


/-- Converse: every `σ ∈ parabolicSubgroupA n J` preserves blocks cut by `k ∉ J`. -/
private lemma block_of_mem_parabolic (n : ℕ) (J : Set (Fin n))
    {σ : Equiv.Perm (Fin (n + 1))} (hσ : σ ∈ parabolicSubgroupA n J) :
    ∀ i : Fin (n + 1), ∀ k : Fin n, k ∉ J → (i.1 ≤ k.1 ↔ (σ i).1 ≤ k.1) := by
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hσ
  · rintro _ ⟨j, hj, rfl⟩ i k hk
    have hjk : j.1 ≠ k.1 := fun h => hk (Fin.ext h ▸ hj)
    by_cases h1 : i = j.castSucc
    · subst h1; rw [Equiv.swap_apply_left]; simp; omega
    · by_cases h2 : i = j.succ
      · subst h2; rw [Equiv.swap_apply_right]; simp; omega
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · intro i k _; simp
  · intro a b _ _ ha hb i k hk
    exact (hb i k hk).trans (ha (b i) k hk)
  · intro a _ ha i k hk
    have h := ha (a⁻¹ i) k hk
    simpa using h.symm

/-- Every `τ ∈ parabolicSubgroupA n J` satisfies `μ - τ·μ ∈ coneOfSet n J` for `μ ∈ domA n`. -/
private lemma orbit_WJ_in_J_A (n : ℕ) (J : Set (Fin n))
    {μ : Fin (n + 1) → ℤ} (hμ : Antitone μ)
    {τ : Equiv.Perm (Fin (n + 1))} (hτ : τ ∈ parabolicSubgroupA n J) :
    μ - typeAAct n τ μ ∈ coneOfSet n J := by
  rw [mem_coneOfSet_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    have hsum : ∑ i : Fin (n + 1), (typeAAct n τ μ) i = ∑ i : Fin (n + 1), μ i :=
      Fintype.sum_equiv τ⁻¹ _ _ fun _ => rfl
    rw [hsum, sub_self]
  · intro k
    unfold prefixSum
    simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    set S : Finset (Fin (n + 1)) := Finset.univ.filter (fun i : Fin (n + 1) => i.1 ≤ k.1)
    have himg : ∑ i ∈ S, μ (τ⁻¹ i) = ∑ j ∈ S.image (fun i => τ⁻¹ i), μ j :=
      (Finset.sum_image (f := μ) (s := S) (g := fun i => τ⁻¹ i) (fun _ _ _ _ h => τ⁻¹.injective h)).symm
    have hcard : (S.image (fun i => τ⁻¹ i)).card = S.card := Finset.card_image_of_injective S τ⁻¹.injective
    -- `∑_{j ∈ S} μ j - ∑_{j ∈ S.image (fun i => τ⁻¹ i)} μ j ≥ 0` because `S` consists of the smallest `|S|`
    -- indices and `μ` is antitone.
    have hle : ∑ j ∈ S.image (fun i => τ⁻¹ i), μ j ≤ ∑ j ∈ S, μ j := by
      let T := S.image (fun i => τ⁻¹ i)
      have hcard_eq : (S \ T).card = (T \ S).card := by
        have h1 := Finset.card_sdiff_add_card_inter S T
        have h2 := Finset.card_sdiff_add_card_inter T S
        rw [Finset.inter_comm T S] at h2
        have hST : T.card = S.card := hcard
        omega
      have hdiff : ∑ j ∈ S, μ j - ∑ j ∈ T, μ j = ∑ j ∈ S \ T, (μ j - μ k.castSucc) +
          ∑ j ∈ T \ S, (μ k.castSucc - μ j) := by
        have hS := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := S) (s₂ := T)) (f := μ)
        have hT := Finset.sum_sdiff (Finset.inter_subset_right (s₁ := S) (s₂ := T)) (f := μ)
        rw [Finset.sdiff_inter_self_left] at hS
        rw [Finset.sdiff_inter_self_right, Finset.inter_comm S T] at hT
        rw [Finset.inter_comm S T] at hS
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
          nsmul_eq_mul, nsmul_eq_mul, hcard_eq]
        linarith
      have h1 : 0 ≤ ∑ j ∈ S \ T, (μ j - μ k.castSucc) :=
        Finset.sum_nonneg fun j hj => by
          have hjS : j ∈ S := (Finset.mem_sdiff.mp hj).1
          have hle_j : j ≤ k.castSucc := (Finset.mem_filter.mp hjS).2
          linarith [hμ hle_j]
      have h2 : 0 ≤ ∑ j ∈ T \ S, (μ k.castSucc - μ j) :=
        Finset.sum_nonneg fun j hj => by
          have hjS : j ∉ S := (Finset.mem_sdiff.mp hj).2
          have hgt : k.castSucc ≤ j := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hjS
            exact le_of_lt (show k.castSucc < j from hjS)
          linarith [hμ hgt]
      change ∑ j ∈ T, μ j ≤ ∑ j ∈ S, μ j
      linarith
    change 0 ≤ ∑ i ∈ S, μ i - ∑ i ∈ S, μ (τ⁻¹ i)
    rw [himg]
    linarith
  · intro k hk
    have hblk := block_of_mem_parabolic n J ((parabolicSubgroupA n J).inv_mem hτ)
    unfold prefixSum
    simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    set S : Finset (Fin (n + 1)) := Finset.univ.filter (fun i : Fin (n + 1) => i.1 ≤ k.1)
    have hbij : ∑ i ∈ S, μ (τ⁻¹ i) = ∑ j ∈ S, μ j := by
      refine Finset.sum_bij (fun i _ => τ⁻¹ i) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact (hblk i k hk).mp hi
      · intro i1 _ i2 _ heq; exact τ⁻¹.injective heq
      · intro j hj
        refine ⟨τ j, ?_, by simp⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact (hblk (τ j) k hk).mpr (by simpa using hj)
      · intro _ _; rfl
    change ∑ i ∈ S, μ i - ∑ i ∈ S, μ (τ⁻¹ i) = 0
    rw [hbij, sub_self]

/-- Key parabolic orbit lemma for type `A_n`: if `μ` is antitone and `μ - w·μ ∈ coneOfSet n J`,
then there exists `τ ∈ parabolicSubgroupA n J` with `w·μ = τ·μ`. -/
private lemma orbit_in_J_A (n : ℕ) (J : Set (Fin n))
    {μ : Fin (n + 1) → ℤ} (hμ : Antitone μ)
    (w : Equiv.Perm (Fin (n + 1)))
    (hw : μ - typeAAct n w μ ∈ coneOfSet n J) :
    ∃ τ ∈ parabolicSubgroupA n J, typeAAct n w μ = typeAAct n τ μ := by
  have hzero := ((mem_coneOfSet_iff n J _).mp hw).2.2
  -- First, for every cut `k ∉ J`, the multisets `{μ j | j ≤ k}` and `{μ (w⁻¹ i) | i ≤ k}` coincide!
  have hcut_multiset : ∀ k : Fin n, k ∉ J →
      (Finset.univ.filter (fun i : Fin (n + 1) => i.1 ≤ k.1)).val.map (fun i => μ (w⁻¹ i)) =
      (Finset.univ.filter (fun i : Fin (n + 1) => i.1 ≤ k.1)).val.map μ := by
    intro k hk
    set S : Finset (Fin (n + 1)) := Finset.univ.filter (fun i : Fin (n + 1) => i.1 ≤ k.1)
    set T : Finset (Fin (n + 1)) := S.image (fun i => w⁻¹ i)
    have hmap_eq : S.val.map (fun i => μ (w⁻¹ i)) = T.val.map μ := by
      have : S.val.map (fun i => μ (w⁻¹ i)) = (S.val.map (fun i => w⁻¹ i)).map μ := (Multiset.map_map _ _ _).symm; rw [this]
      congr 1
      rw [show T = S.image (fun i => w⁻¹ i) from rfl, Finset.image_val_of_injOn (fun _ _ _ _ h => w⁻¹.injective h)]

    rw [hmap_eq]
    have hsum0 : ∑ i ∈ S, μ i - ∑ i ∈ S, μ (w⁻¹ i) = 0 := by
      have := hzero k hk
      unfold prefixSum at this
      simpa only [Pi.sub_apply, Finset.sum_sub_distrib, typeAAct, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk] using this
    have himg : ∑ i ∈ S, μ (w⁻¹ i) = ∑ j ∈ T, μ j :=
      (Finset.sum_image (f := μ) (s := S) (g := fun i => w⁻¹ i) (fun _ _ _ _ h => w⁻¹.injective h)).symm
    rw [himg] at hsum0
    have hcard_T : T.card = S.card := Finset.card_image_of_injective S w⁻¹.injective
    have hcard_eq : (S \ T).card = (T \ S).card := by
      have h1 := Finset.card_sdiff_add_card_inter S T
      have h2 := Finset.card_sdiff_add_card_inter T S
      rw [Finset.inter_comm T S] at h2
      omega
    have hdiff : ∑ j ∈ S \ T, (μ j - μ k.castSucc) +
        ∑ j ∈ T \ S, (μ k.castSucc - μ j) = 0 := by
      have hS := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := S) (s₂ := T)) (f := μ)
      have hT := Finset.sum_sdiff (Finset.inter_subset_right (s₁ := S) (s₂ := T)) (f := μ)
      rw [Finset.sdiff_inter_self_left] at hS
      rw [Finset.sdiff_inter_self_right, Finset.inter_comm S T] at hT
      rw [Finset.inter_comm S T] at hS
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul, hcard_eq]
      linarith
    have hnn1 : ∀ j ∈ S \ T, 0 ≤ μ j - μ k.castSucc := fun j hj => by
      have hjS : j ≤ k.castSucc := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2
      linarith [hμ hjS]
    have hnn2 : ∀ j ∈ T \ S, 0 ≤ μ k.castSucc - μ j := fun j hj => by
      have hjS : j ∉ S := (Finset.mem_sdiff.mp hj).2
      have hgt : k.castSucc ≤ j := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hjS
        exact le_of_lt (show k.castSucc < j from hjS)
      linarith [hμ hgt]
    have hsum1_nn : 0 ≤ ∑ j ∈ S \ T, (μ j - μ k.castSucc) := Finset.sum_nonneg hnn1
    have hsum2_nn : 0 ≤ ∑ j ∈ T \ S, (μ k.castSucc - μ j) := Finset.sum_nonneg hnn2
    have hz1 : ∀ j ∈ S \ T, μ j = μ k.castSucc := fun j hj => by
      have h0 : ∑ x ∈ S \ T, (μ x - μ k.castSucc) = 0 := by linarith
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn1).mp h0 j hj
      linarith
    have hz2 : ∀ j ∈ T \ S, μ j = μ k.castSucc := fun j hj => by
      have h0 : ∑ x ∈ T \ S, (μ k.castSucc - μ x) = 0 := by linarith
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn2).mp h0 j hj
      linarith
    have hmap_const : ∀ (U : Finset (Fin (n + 1))), (∀ j ∈ U, μ j = μ k.castSucc) →
        U.val.map μ = Multiset.replicate U.card (μ k.castSucc) := fun U hU => by
      calc U.val.map μ = U.val.map (fun _ => μ k.castSucc) := Multiset.map_congr rfl hU
        _ = Multiset.replicate U.card (μ k.castSucc) := by rw [Multiset.map_const', Finset.card_val]
    have hfin_split : ∀ (U V : Finset (Fin (n + 1))), U.val = (U \ V).val + (U ∩ V).val := by
      intro U V
      apply Multiset.ext.mpr; intro x
      rw [Multiset.count_add]
      have hc : ∀ (A : Finset (Fin (n + 1))), Multiset.count x A.val = if x ∈ A then 1 else 0 := fun A => by
        by_cases hx : x ∈ A
        · rw [if_pos hx]; exact Multiset.count_eq_one_of_mem A.nodup hx
        · rw [if_neg hx]; exact Multiset.count_eq_zero_of_notMem hx
      rw [hc U, hc (U \ V), hc (U ∩ V)]
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      by_cases h1 : x ∈ U <;> by_cases h2 : x ∈ V <;> simp [h1, h2]
    have hS_split : S.val = (S \ T).val + (S ∩ T).val := hfin_split S T
    have hT_split : T.val = (T \ S).val + (S ∩ T).val := by rw [Finset.inter_comm]; exact hfin_split T S
    rw [hT_split, hS_split, Multiset.map_add, Multiset.map_add,
      hmap_const (T \ S) hz2, hmap_const (S \ T) hz1, hcard_eq]
  -- Define block equivalence relation: `i ~ j` iff no cut `k ∉ J` lies between `i` and `j`.
  let sameBlk : Fin (n + 1) → Fin (n + 1) → Prop :=
    fun i j => ∀ k : Fin n, k ∉ J → (i.1 ≤ k.1 ↔ j.1 ≤ k.1)
  have hblk_multiset : ∀ a : Fin (n + 1),
      (Finset.univ.filter (sameBlk a)).val.map (fun i => μ (w⁻¹ i)) =
      (Finset.univ.filter (sameBlk a)).val.map μ := by
    intro a
    set B : Finset (Fin (n + 1)) := Finset.univ.filter (sameBlk a)
    -- `B` is the difference `S_hi \ S_lo` of two cut-prefix sets (or `univ` / prefix).
    -- Directly: let `lo` = max cut `< a`, `hi` = min cut `≥ a`.
    let cutsLo : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => k ∉ J ∧ k.1 < a.1)
    let cutsHi : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => k ∉ J ∧ a.1 ≤ k.1)
    have hS_hi : ∀ (f : Fin (n + 1) → ℤ),
        (∀ k : Fin n, k ∉ J →
          (Finset.univ.filter (fun i : Fin (n + 1) => i.1 ≤ k.1)).val.map f =
          (Finset.univ.filter (fun i : Fin (n + 1) => i.1 ≤ k.1)).val.map μ) →
        (Finset.univ.val.map f = Finset.univ.val.map μ) →
        ∀ (S_hi : Finset (Fin (n + 1))),
          (S_hi = Finset.univ ∨ ∃ k : Fin n, k ∉ J ∧ S_hi = Finset.univ.filter (fun i => i.1 ≤ k.1)) →
          S_hi.val.map f = S_hi.val.map μ := by
      intro f hf hfull S_hi h
      rcases h with rfl | ⟨k, hk, rfl⟩
      · exact hfull
      · exact hf k hk
    have hfull_map : (Finset.univ : Finset (Fin (n + 1))).val.map (fun i => μ (w⁻¹ i)) =
        (Finset.univ : Finset (Fin (n + 1))).val.map μ := by
      have : (Finset.univ : Finset (Fin (n + 1))).val.map (fun i : Fin (n + 1) => w⁻¹ i) = Finset.univ.val := by
        have h := Finset.image_val_of_injOn (s := (Finset.univ : Finset (Fin (n + 1))))
          (f := fun i : Fin (n + 1) => w⁻¹ i) (fun _ _ _ _ he => w⁻¹.injective he)
        have himg : Finset.univ.image (fun i : Fin (n + 1) => w⁻¹ i) = (Finset.univ : Finset (Fin (n + 1))) := by
          ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
          exact ⟨w j, by simp⟩
        rw [himg] at h; exact h.symm
      calc (Finset.univ : Finset (Fin (n + 1))).val.map (fun i => μ (w⁻¹ i))
          = ((Finset.univ : Finset (Fin (n + 1))).val.map (fun i : Fin (n + 1) => w⁻¹ i)).map μ :=
            (Multiset.map_map μ (fun i : Fin (n + 1) => w⁻¹ i) Finset.univ.val).symm
        _ = (Finset.univ : Finset (Fin (n + 1))).val.map μ := by rw [this]
    let S_hi : Finset (Fin (n + 1)) :=
      if h : cutsHi.Nonempty then
        let k := cutsHi.min' h
        Finset.univ.filter (fun i : Fin (n + 1) => i.1 ≤ k.1)
      else Finset.univ
    let S_lo : Finset (Fin (n + 1)) :=
      if h : cutsLo.Nonempty then
        let k := cutsLo.max' h
        Finset.univ.filter (fun i : Fin (n + 1) => i.1 ≤ k.1)
      else ∅
    have hsub : S_lo ⊆ S_hi := by
      intro i hi
      by_cases h1 : cutsHi.Nonempty
      · simp only [S_hi, h1, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h2 : cutsLo.Nonempty
        · simp only [S_lo, h2, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hk1 := (Finset.mem_filter.mp (Finset.min'_mem cutsHi h1)).2.2
          have hk2 := (Finset.mem_filter.mp (Finset.max'_mem cutsLo h2)).2.2
          omega
        · simp [S_lo, h2] at hi
      · simp [S_hi, h1]
    have hB_eq : B = S_hi \ S_lo := by
      ext i
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, sameBlk]
      constructor
      · intro hsame
        constructor
        · by_cases h1 : cutsHi.Nonempty
          · simp only [S_hi, h1, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
            have hmem := Finset.mem_filter.mp (Finset.min'_mem cutsHi h1)
            exact (hsame _ hmem.2.1).mp hmem.2.2
          · simp [S_hi, h1]
        · by_cases h2 : cutsLo.Nonempty
          · simp only [S_lo, h2, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
            have hmem := Finset.mem_filter.mp (Finset.max'_mem cutsLo h2)
            have hnot : ¬ a.1 ≤ (cutsLo.max' h2).1 := by omega
            have := (hsame _ hmem.2.1).not.mp hnot
            omega
          · simp [S_lo, h2]
      · rintro ⟨hhi, hlo⟩ k hk
        constructor
        · intro hak
          have hk_mem : k ∈ cutsHi := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hak⟩
          have h1 : cutsHi.Nonempty := ⟨k, hk_mem⟩
          simp only [S_hi, h1, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at hhi
          have hle : (cutsHi.min' h1).1 ≤ k.1 := Finset.min'_le cutsHi k hk_mem
          omega
        · intro hik
          by_contra hak
          have hk_mem : k ∈ cutsLo := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, by omega⟩
          have h2 : cutsLo.Nonempty := ⟨k, hk_mem⟩
          simp only [S_lo, h2, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hlo
          have hle : k.1 ≤ (cutsLo.max' h2).1 := Finset.le_max' cutsLo k hk_mem
          omega
    have hShi_map : S_hi.val.map (fun i => μ (w⁻¹ i)) = S_hi.val.map μ := by
      by_cases h1 : cutsHi.Nonempty
      · simp only [S_hi, h1, ↓reduceDIte]
        exact hcut_multiset _ (Finset.mem_filter.mp (Finset.min'_mem cutsHi h1)).2.1
      · simp only [S_hi, h1, ↓reduceDIte]; exact hfull_map
    have hSlo_map : S_lo.val.map (fun i => μ (w⁻¹ i)) = S_lo.val.map μ := by
      by_cases h2 : cutsLo.Nonempty
      · simp only [S_lo, h2, ↓reduceDIte]
        exact hcut_multiset _ (Finset.mem_filter.mp (Finset.max'_mem cutsLo h2)).2.1
      · simp only [S_lo, h2, ↓reduceDIte, Finset.empty_val, Multiset.map_zero]
    have hsplit : S_hi.val = B.val + S_lo.val := by
      apply Multiset.ext.mpr; intro x
      rw [Multiset.count_add]
      have hc : ∀ (A : Finset (Fin (n + 1))), Multiset.count x A.val = if x ∈ A then 1 else 0 := fun A => by
        by_cases hx : x ∈ A
        · rw [if_pos hx]; exact Multiset.count_eq_one_of_mem A.nodup hx
        · rw [if_neg hx]; exact Multiset.count_eq_zero_of_notMem hx
      simp only [hc, hB_eq, Finset.mem_sdiff]
      by_cases h1 : x ∈ S_lo
      · simp [h1, hsub h1]
      · by_cases h2 : x ∈ S_hi <;> simp [h1, h2]
    have hadd : B.val.map (fun i => μ (w⁻¹ i)) + S_lo.val.map (fun i => μ (w⁻¹ i)) =
        B.val.map μ + S_lo.val.map μ := by
      rw [← Multiset.map_add, ← Multiset.map_add, ← hsplit, hShi_map]
    rw [hSlo_map] at hadd
    exact add_right_cancel hadd
  -- From equal multisets on each block `B`, pick a permutation `π_B` of `B` matching values!
  have hblk_perm : ∀ a : Fin (n + 1),
      ∃ π : Fin (n + 1) → Fin (n + 1),
        (∀ i ∈ Finset.univ.filter (sameBlk a), π i ∈ Finset.univ.filter (sameBlk a)) ∧
        (∀ i ∈ Finset.univ.filter (sameBlk a), ∀ j ∈ Finset.univ.filter (sameBlk a),
          π i = π j → i = j) ∧
        (∀ i ∈ Finset.univ.filter (sameBlk a), μ (π i) = μ (w⁻¹ i)) := by
    intro a
    set B := Finset.univ.filter (sameBlk a)
    have hms := hblk_multiset a
    -- For every value `z : ℤ`, the fiber `{i ∈ B | μ (w⁻¹ i) = z}` and `{j ∈ B | μ j = z}` have equal card!
    have hfiber_card : ∀ z : ℤ,
        (B.filter (fun i => μ (w⁻¹ i) = z)).card = (B.filter (fun j => μ j = z)).card := by
      intro z
      have h1 := congrArg (Multiset.count z) hms
      rw [Multiset.count_map, Multiset.count_map] at h1
      rw [Finset.card_def, Finset.card_def, Finset.filter_val, Finset.filter_val]
      have h1' : (B.val.filter (fun x => z = μ (w⁻¹ x))).card = (B.val.filter (fun x => z = μ x)).card := h1
      convert h1' using 2 <;> (rw [Finset.filter_val]; exact Multiset.filter_congr (fun _ _ => eq_comm))
    have hfiber_eq : ∀ z : ℤ,
        ∃ e : (B.filter (fun i => μ (w⁻¹ i) = z)) ≃ (B.filter (fun j => μ j = z)), True := by
      intro z
      exact ⟨Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe]; exact hfiber_card z), trivial⟩
    choose e _ using hfiber_eq
    let π : Fin (n + 1) → Fin (n + 1) := fun i =>
      if hi : i ∈ B then
        (e (μ (w⁻¹ i)) ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩).1
      else i
    refine ⟨π, ?_, ?_, ?_⟩
    · intro i hi
      simp only [π, hi, ↓reduceDIte]
      exact (Finset.mem_filter.mp (e (μ (w⁻¹ i)) ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩).2).1
    · intro i hi j hj heq
      simp only [π, hi, hj, ↓reduceDIte] at heq
      have hμi : μ ((e (μ (w⁻¹ i)) ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩).1) = μ (w⁻¹ i) :=
        (Finset.mem_filter.mp (e (μ (w⁻¹ i)) ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩).2).2
      have hμj : μ ((e (μ (w⁻¹ j)) ⟨j, Finset.mem_filter.mpr ⟨hj, rfl⟩⟩).1) = μ (w⁻¹ j) :=
        (Finset.mem_filter.mp (e (μ (w⁻¹ j)) ⟨j, Finset.mem_filter.mpr ⟨hj, rfl⟩⟩).2).2
      have hz : μ (w⁻¹ i) = μ (w⁻¹ j) := by rw [← hμi, heq, hμj]
      have hinj_aux : ∀ (z1 z2 : ℤ) (hze : z1 = z2)
          (x1 : B.filter (fun x => μ (w⁻¹ x) = z1)) (x2 : B.filter (fun x => μ (w⁻¹ x) = z2)),
          (e z1 x1).1 = (e z2 x2).1 → x1.1 = x2.1 := by
        intro z1 z2 hze x1 x2 h
        subst hze
        exact congrArg Subtype.val ((e z1).injective (Subtype.ext h))
      exact hinj_aux _ _ hz ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩ ⟨j, Finset.mem_filter.mpr ⟨hj, rfl⟩⟩ heq
    · intro i hi
      simp only [π, hi, ↓reduceDIte]
      exact (Finset.mem_filter.mp (e (μ (w⁻¹ i)) ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩).2).2
  -- Actually simpler: assemble globally by applying `hfiber_card` on each block representative!
  -- Notice `sameBlk` is an equivalence relation, so `e_blk` maps `i` using the fiber of its own block!
  let blkOf : Fin (n + 1) → Finset (Fin (n + 1)) := fun i => Finset.univ.filter (sameBlk i)
  have hblk_eq : ∀ i j, sameBlk i j → blkOf i = blkOf j := by
    intro i j hij
    ext x
    simp only [blkOf, Finset.mem_filter, Finset.mem_univ, true_and, sameBlk]
    exact ⟨fun hx k hk => (hij k hk).symm.trans (hx k hk), fun hx k hk => (hij k hk).trans (hx k hk)⟩
  have hfiber_glob : ∀ (B : Finset (Fin (n + 1))) (z : ℤ),
      (∃ a, B = blkOf a) →
      ∃ e : (B.filter (fun i => μ (w⁻¹ i) = z)) ≃ (B.filter (fun j => μ j = z)), True := by
    rintro B z ⟨a, rfl⟩
    have h1 := congrArg (Multiset.count z) (hblk_multiset a)
    have hcard : (blkOf a |>.filter (fun i => μ (w⁻¹ i) = z)).card =
        (blkOf a |>.filter (fun j => μ j = z)).card := by
      rw [Multiset.count_map, Multiset.count_map] at h1
      rw [Finset.card_def, Finset.card_def, Finset.filter_val, Finset.filter_val]
      have h1' : ((blkOf a).val.filter (fun x => z = μ (w⁻¹ x))).card = ((blkOf a).val.filter (fun x => z = μ x)).card := h1
      convert h1' using 2 <;> (rw [Finset.filter_val]; exact Multiset.filter_congr (fun _ _ => eq_comm))
    exact ⟨Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe]; exact hcard), trivial⟩
  have hmem_blk_self : ∀ i, i ∈ blkOf i := fun i =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => Iff.rfl⟩
  let eOf : (B : Finset (Fin (n + 1))) → (z : ℤ) → (h : ∃ a, B = blkOf a) →
      (B.filter (fun i => μ (w⁻¹ i) = z)) ≃ (B.filter (fun j => μ j = z)) := fun B z h =>
    (hfiber_glob B z h).choose
  let fFun : Fin (n + 1) → Fin (n + 1) := fun i =>
    (eOf (blkOf i) (μ (w⁻¹ i)) ⟨i, rfl⟩ ⟨i, Finset.mem_filter.mpr ⟨hmem_blk_self i, rfl⟩⟩).1
  have hf_blk : ∀ i, sameBlk i (fFun i) := by
    intro i
    have hm := (Finset.mem_filter.mp
      (eOf (blkOf i) (μ (w⁻¹ i)) ⟨i, rfl⟩ ⟨i, Finset.mem_filter.mpr ⟨hmem_blk_self i, rfl⟩⟩).2).1
    exact (Finset.mem_filter.mp hm).2
  have hf_val : ∀ i, μ (fFun i) = μ (w⁻¹ i) := by
    intro i
    exact (Finset.mem_filter.mp
      (eOf (blkOf i) (μ (w⁻¹ i)) ⟨i, rfl⟩ ⟨i, Finset.mem_filter.mpr ⟨hmem_blk_self i, rfl⟩⟩).2).2
  have hf_inj : Function.Injective fFun := by
    intro i j hij
    have hbij : sameBlk i j := by
      intro k hk
      exact (hf_blk i k hk).trans (by rw [hij]; exact (hf_blk j k hk).symm)
    have hB : blkOf i = blkOf j := hblk_eq i j hbij
    have hz : μ (w⁻¹ i) = μ (w⁻¹ j) := by rw [← hf_val i, hij, hf_val j]
    have hcast : ∀ (B1 B2 : Finset (Fin (n + 1))) (z1 z2 : ℤ)
        (hb1 : ∃ a, B1 = blkOf a) (hb2 : ∃ a, B2 = blkOf a) (hBe : B1 = B2) (hze : z1 = z2)
        (x1 : B1.filter (fun x => μ (w⁻¹ x) = z1)) (x2 : B2.filter (fun x => μ (w⁻¹ x) = z2)),
        (eOf B1 z1 hb1 x1).1 = (eOf B2 z2 hb2 x2).1 → x1.1 = x2.1 := by
      intro B1 B2 z1 z2 hb1 hb2 hBe hze x1 x2 heq
      subst hBe; subst hze
      exact congrArg Subtype.val ((eOf B1 z1 hb1).injective (Subtype.ext heq))
    exact hcast _ _ _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ hB hz _ _ hij
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.ofBijective fFun (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨σ⁻¹, ?_, ?_⟩
  · refine mem_parabolic_of_block n J σ⁻¹ ?_
    intro i k hk
    have h := hf_blk (σ⁻¹ i) k hk
    have hσi : fFun (σ⁻¹ i) = i := σ.apply_symm_apply i
    rw [hσi] at h
    exact h.symm
  · ext i
    change μ (w⁻¹ i) = μ ((σ⁻¹)⁻¹ i)
    simp only [inv_inv]
    exact (hf_val i).symm


/-- Helper: `e_i - e_j` for `i < j` lies in `coneOfSet n Set.univ`, and lies in `coneOfSet n J`
iff `insideJ n J i j`. -/
private lemma posRoot_mem_cone (n : ℕ) (J : Set (Fin n)) {i j : Fin (n + 1)} (hij : i < j) :
    (Pi.single i (1 : ℤ) - Pi.single j (1 : ℤ) : Fin (n + 1) → ℤ) ∈ coneOfSet n J ↔
      insideJ n J i j := by
  rw [mem_coneOfSet_iff]
  have hsum : ∑ x : Fin (n + 1), (Pi.single i (1 : ℤ) - Pi.single j (1 : ℤ) : Fin (n + 1) → ℤ) x = 0 := by
    simp [Finset.sum_sub_distrib]
  have hpref : ∀ k : Fin n,
      prefixSum n k (Pi.single i (1 : ℤ) - Pi.single j (1 : ℤ) : Fin (n + 1) → ℤ) =
      if i.1 ≤ k.1 ∧ k.1 < j.1 then 1 else 0 := by
    intro k
    unfold prefixSum
    simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    have h1 : ∑ x ∈ Finset.univ.filter (fun x : Fin (n + 1) => x.1 ≤ k.1),
        (Pi.single i (1 : ℤ) : Fin (n + 1) → ℤ) x = if i.1 ≤ k.1 then 1 else 0 := by
      rw [Finset.sum_filter]
      have : ∀ x : Fin (n + 1),
          (if x.1 ≤ k.1 then (Pi.single i (1 : ℤ) : Fin (n + 1) → ℤ) x else 0) =
          if x = i then (if i.1 ≤ k.1 then 1 else 0) else 0 := fun x => by
        by_cases hx : x = i
        · subst hx; simp
        · simp [Pi.single_eq_of_ne hx, hx]
      simp_rw [this]; simp
    have h2 : ∑ x ∈ Finset.univ.filter (fun x : Fin (n + 1) => x.1 ≤ k.1),
        (Pi.single j (1 : ℤ) : Fin (n + 1) → ℤ) x = if j.1 ≤ k.1 then 1 else 0 := by
      rw [Finset.sum_filter]
      have : ∀ x : Fin (n + 1),
          (if x.1 ≤ k.1 then (Pi.single j (1 : ℤ) : Fin (n + 1) → ℤ) x else 0) =
          if x = j then (if j.1 ≤ k.1 then 1 else 0) else 0 := fun x => by
        by_cases hx : x = j
        · subst hx; simp
        · simp [Pi.single_eq_of_ne hx, hx]
      simp_rw [this]; simp
    rw [h1, h2]
    have : i.1 < j.1 := hij
    split_ifs <;> omega
  constructor
  · rintro ⟨_, _, hz⟩ k h1 h2
    by_contra hk
    have := hz k hk
    rw [hpref k, if_pos ⟨h1, h2⟩] at this
    exact one_ne_zero this
  · intro hin
    refine ⟨hsum, fun k => by rw [hpref k]; split_ifs <;> omega, fun k hk => ?_⟩
    rw [hpref k, if_neg]
    rintro ⟨h1, h2⟩
    exact hk (hin k h1 h2)

/-- Support and constant-term characterization of `steinbergCharA n p P`. -/
private lemma steinbergCharA_props (n p : ℕ) (hp : 1 ≤ p)
    (P : Fin (n + 1) → Fin (n + 1) → Prop)
    (C : AddSubmonoid (Fin (n + 1) → ℤ))
    (hpos : ∀ v ∈ C, ∀ w ∈ C, v + w = 0 → v = 0)
    (hroot : ∀ i j : Fin (n + 1), i < j → P i j →
      (Pi.single i (1 : ℤ) - Pi.single j (1 : ℤ) : Fin (n + 1) → ℤ) ∈ C) :
    (∀ ν ∈ (steinbergCharA n p P).coeff.support, -ν ∈ C) ∧
    (steinbergCharA n p P).coeff 0 = 1 := by
  have hprod : ∀ S : Finset (Fin (n + 1) × Fin (n + 1)),
      (∀ ij ∈ S, ij.1 < ij.2 ∧ P ij.1 ij.2) →
      let F := ∏ ij ∈ S, ∑ t ∈ Finset.range p,
        AddMonoidAlgebra.single (-(t : ℤ) • ((Pi.single ij.1 (1 : ℤ) : Fin (n + 1) → ℤ) - (Pi.single ij.2 (1 : ℤ) : Fin (n + 1) → ℤ))) (1 : ℤ)
      (∀ ν ∈ F.coeff.support, -ν ∈ C) ∧ F.coeff 0 = 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.prod_empty]
      constructor
      · intro ν hν
        have hν0 : ν = 0 := by
          by_contra hne
          exact Finsupp.mem_support_iff.mp hν (by
            change (AddMonoidAlgebra.single (0 : Fin (n + 1) → ℤ) (1 : ℤ)).coeff ν = 0
            exact ama_coeff_single_eq_of_ne (1 : ℤ) (Ne.symm hne))
        subst hν0; simpa using C.zero_mem
      · exact Finsupp.single_eq_same
    | insert ij S hij ih =>
      intro hS
      have hpair := hS ij (Finset.mem_insert_self ij S)
      have ⟨hsuppS, h0S⟩ := ih (fun xy hxy => hS xy (Finset.mem_insert_of_mem hxy))
      set α : Fin (n + 1) → ℤ := (Pi.single ij.1 (1 : ℤ) : Fin (n + 1) → ℤ) - (Pi.single ij.2 (1 : ℤ) : Fin (n + 1) → ℤ)
      have hαC : α ∈ C := hroot ij.1 ij.2 hpair.1 hpair.2
      have hα_ne : α ≠ 0 := by
        intro h
        have := congrArg (fun v : Fin (n + 1) → ℤ => v ij.1) h
        have hne : ij.1 ≠ ij.2 := ne_of_lt hpair.1
        simp [α, Pi.single_eq_of_ne hne] at this
      set fac := ∑ t ∈ Finset.range p, AddMonoidAlgebra.single (-(t : ℤ) • α) (1 : ℤ)
      have hfac_supp : ∀ ν ∈ fac.coeff.support, -ν ∈ C := by
        intro ν hν
        have hne := Finsupp.mem_support_iff.mp hν
        rw [ama_coeff_sum] at hne
        rcases Finset.exists_ne_zero_of_sum_ne_zero hne with ⟨t, _, ht⟩
        have heq : -(t : ℤ) • α = ν := by
          by_contra hne'; exact ht (ama_coeff_single_eq_of_ne _ hne')
        rw [← heq, neg_smul, neg_neg]
        exact C.nsmul_mem hαC t
      have hfac_0 : fac.coeff 0 = 1 := by
        rw [ama_coeff_sum]
        have h0mem : 0 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
        calc ∑ t ∈ Finset.range p, (AddMonoidAlgebra.single (-(t : ℤ) • α) (1 : ℤ)).coeff 0
            = ∑ t ∈ Finset.range p, (if t = 0 then (1 : ℤ) else 0) :=
              Finset.sum_congr rfl fun t _ => by
                by_cases ht : t = 0
                · subst ht; simp
                · rw [if_neg ht]
                  have hne0 : -(t : ℤ) • α ≠ 0 := by
                    intro hz
                    rw [neg_smul, neg_eq_zero] at hz
                    have h1 := congrArg (fun v : Fin (n + 1) → ℤ => v ij.1) hz
                    have hne12 : ij.1 ≠ ij.2 := ne_of_lt hpair.1
                    simp [α, Pi.single_eq_of_ne hne12] at h1
                    omega
                  exact ama_coeff_single_eq_of_ne _ hne0
          _ = 1 := by simp [h0mem]
      rw [Finset.prod_insert hij]
      constructor
      · intro ν hν
        have hne := Finsupp.mem_support_iff.mp hν
        rw [ama_mul_coeff] at hne
        rcases Finset.exists_ne_zero_of_sum_ne_zero hne with ⟨x, hx, hinner⟩
        rcases Finset.exists_ne_zero_of_sum_ne_zero hinner with ⟨y, hy, hp'⟩
        by_cases hsum : x + y = ν
        · have : -ν = (-x) + (-y) := by rw [← hsum]; abel
          rw [this]; exact C.add_mem (hfac_supp x hx) (hsuppS y hy)
        · simp [hsum] at hp'
      · rw [ama_mul_coeff]
        set FS : AddMonoidAlgebra ℤ (Fin (n + 1) → ℤ) :=
          ∏ xy ∈ S, ∑ t ∈ Finset.range p,
            AddMonoidAlgebra.single (-(t : ℤ) • (Pi.single xy.1 (1 : ℤ) - Pi.single xy.2 (1 : ℤ))) (1 : ℤ)
        have hsum_eq :
            ∑ x ∈ fac.coeff.support, ∑ y ∈ FS.coeff.support,
                (@ite ℤ (x + y = 0) (Classical.propDecidable _) (fac.coeff x * FS.coeff y) 0) =
            ∑ x ∈ fac.coeff.support, ∑ y ∈ FS.coeff.support,
                (if x + y = 0 then fac.coeff x * FS.coeff y else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by congr
        rw [show (∑ x ∈ (∑ t ∈ Finset.range p, AddMonoidAlgebra.single (-(t : ℤ) • ((Pi.single ij.1 (1 : ℤ) : Fin (n + 1) → ℤ) - (Pi.single ij.2 (1 : ℤ) : Fin (n + 1) → ℤ))) (1 : ℤ)).coeff.support,
            ∑ y ∈ FS.coeff.support,
              @ite ℤ (x + y = 0) (Classical.propDecidable _)
                ((∑ t ∈ Finset.range p, AddMonoidAlgebra.single (-(t : ℤ) • ((Pi.single ij.1 (1 : ℤ) : Fin (n + 1) → ℤ) - (Pi.single ij.2 (1 : ℤ) : Fin (n + 1) → ℤ))) (1 : ℤ)).coeff x * FS.coeff y) 0) =
            ∑ x ∈ fac.coeff.support, ∑ y ∈ FS.coeff.support,
              (if x + y = 0 then fac.coeff x * FS.coeff y else 0) from hsum_eq]
        calc ∑ x ∈ fac.coeff.support, ∑ y ∈ FS.coeff.support,
                (if x + y = 0 then fac.coeff x * FS.coeff y else 0)
            = ∑ x ∈ fac.coeff.support, ∑ y ∈ FS.coeff.support,
                (if x = 0 ∧ y = 0 then (1 : ℤ) else 0) :=
              Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by
                by_cases hsum : x + y = 0
                · have hx0 : -x = 0 := hpos (-x) (hfac_supp x hx) (-y) (hsuppS y hy) (by
                    have := congrArg Neg.neg hsum; simpa [add_comm] using this)
                  have hx' : x = 0 := neg_eq_zero.mp hx0
                  have hy' : y = 0 := by simpa [hx'] using hsum
                  subst hx'; subst hy'; simp [hfac_0, h0S]
                · have hnot : ¬ (x = 0 ∧ y = 0) := by rintro ⟨rfl, rfl⟩; simp at hsum
                  simp [hsum, hnot]
          _ = 1 := by
              have h0f : (0 : Fin (n + 1) → ℤ) ∈ fac.coeff.support := by
                rw [Finsupp.mem_support_iff, hfac_0]; exact one_ne_zero
              have h0s : (0 : Fin (n + 1) → ℤ) ∈ FS.coeff.support := by
                rw [Finsupp.mem_support_iff, h0S]; exact one_ne_zero
              calc ∑ x ∈ fac.coeff.support, ∑ y ∈ FS.coeff.support,
                    (if x = 0 ∧ y = 0 then (1 : ℤ) else 0)
                  = ∑ x ∈ fac.coeff.support, (if x = 0 then (1 : ℤ) else 0) :=
                    Finset.sum_congr rfl fun x _ => by by_cases hx : x = 0 <;> simp [hx, h0s]
                _ = 1 := by simp [h0f]
  exact hprod _ (fun _ h => (Finset.mem_filter.mp h).2)

private lemma typeA_leviData (n p : ℕ) (hp : 1 ≤ p) (J : Set (Fin n)) :
    ∃ D : LeviData (Fin (n + 1) → ℤ) (Equiv.Perm (Fin (n + 1))),
      D.act = typeAAct n ∧
      D.WJ = parabolicSubgroupA n J ∧
      D.dom = domA n ∧
      D.coneDelta = coneOfSet n Set.univ ∧
      D.coneJ = coneOfSet n J ∧
      D.chiG = steinbergCharA n p (fun _ _ => True) ∧
      D.chiJ = steinbergCharA n p (insideJ n J) := by
  have hposDelta : ∀ x ∈ coneOfSet n Set.univ, ∀ y ∈ coneOfSet n Set.univ, x + y = 0 → x = 0 := by
    intro x hx y hy hxy
    have hx' := (mem_coneOfSet_iff n Set.univ x).mp hx
    have hy' := (mem_coneOfSet_iff n Set.univ y).mp hy
    have hpref0 : ∀ k : Fin n, prefixSum n k x = 0 := by
      intro k
      have h1 := hx'.2.1 k
      have h2 := hy'.2.1 k
      have h3 : prefixSum n k x + prefixSum n k y = 0 := by
        rw [← prefixSum_add, hxy, prefixSum_zero]
      omega
    ext i
    have hsub : ∀ m : ℕ, (hm : m < n + 1) → ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.1 ≤ m), x j = 0 := by
      intro m hm
      by_cases hmn : m < n
      · exact hpref0 ⟨m, hmn⟩
      · have heq : m = n := by omega
        rw [heq]
        have : Finset.univ.filter (fun j : Fin (n + 1) => j.1 ≤ n) = Finset.univ := by
          ext j; simp; exact Nat.le_of_lt_succ j.2
        rw [this]; exact hx'.1
    by_cases hi0 : i.1 = 0
    · have := hsub 0 (by omega)
      have hf : Finset.univ.filter (fun j : Fin (n + 1) => j.1 ≤ 0) = {i} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => Fin.ext (by omega), fun h => by rw [h]; omega⟩
      rw [hf, Finset.sum_singleton] at this
      exact this
    · have h1 := hsub i.1 i.2
      have h2 := hsub (i.1 - 1) (by omega)
      have hf : Finset.univ.filter (fun j : Fin (n + 1) => j.1 ≤ i.1) =
          insert i (Finset.univ.filter (fun j : Fin (n + 1) => j.1 ≤ i.1 - 1)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro h; by_cases hj : j = i
          · exact Or.inl hj
          · exact Or.inr (by have : j.1 ≠ i.1 := fun he => hj (Fin.ext he); omega)
        · rintro (rfl | h) <;> omega
      have hnot : i ∉ Finset.univ.filter (fun j : Fin (n + 1) => j.1 ≤ i.1 - 1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hf, Finset.sum_insert hnot, h2, add_zero] at h1
      exact h1
  have hface : ∀ x ∈ coneOfSet n Set.univ, ∀ y ∈ coneOfSet n Set.univ,
      x + y ∈ coneOfSet n J → x ∈ coneOfSet n J ∧ y ∈ coneOfSet n J := by
    intro x hx y hy hxy
    have hx' := (mem_coneOfSet_iff n Set.univ x).mp hx
    have hy' := (mem_coneOfSet_iff n Set.univ y).mp hy
    have hxy' := (mem_coneOfSet_iff n J (x + y)).mp hxy
    constructor
    · exact (mem_coneOfSet_iff n J x).mpr ⟨hx'.1, hx'.2.1, fun k hk => by
        have := hxy'.2.2 k hk; rw [prefixSum_add] at this
        have := hx'.2.1 k; have := hy'.2.1 k; omega⟩
    · exact (mem_coneOfSet_iff n J y).mpr ⟨hy'.1, hy'.2.1, fun k hk => by
        have := hxy'.2.2 k hk; rw [prefixSum_add] at this
        have := hx'.2.1 k; have := hy'.2.1 k; omega⟩
  have hdom_uniq : ∀ μ₁ ∈ domA n, ∀ μ₂ ∈ domA n, ∀ w : Equiv.Perm (Fin (n + 1)),
      typeAAct n w μ₁ = μ₂ → μ₁ = μ₂ := by
    intro μ₁ hμ₁ μ₂ hμ₂ w hw
    -- For every `z : ℤ`, `|{i | μ₁ i ≥ z}| = |{i | μ₂ i ≥ z}|`!
    have hcard : ∀ z : ℤ,
        (Finset.univ.filter (fun i : Fin (n + 1) => z ≤ μ₁ i)).card =
        (Finset.univ.filter (fun i : Fin (n + 1) => z ≤ μ₂ i)).card := by
      intro z
      refine Finset.card_bij (fun i _ => w i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rw [← hw]; change z ≤ μ₁ (w⁻¹ (w i)); simpa using hi
      · intro i1 _ i2 _ heq; exact w.injective heq
      · intro j hj
        refine ⟨w⁻¹ j, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rw [← hw] at hj; exact hj
    ext k
    have hle_iff : ∀ z : ℤ, z ≤ μ₁ k ↔ z ≤ μ₂ k := by
      intro z
      have hc := hcard z
      have hseg : ∀ (μ : Fin (n + 1) → ℤ), Antitone μ →
          (z ≤ μ k ↔ k.1 < (Finset.univ.filter (fun i : Fin (n + 1) => z ≤ μ i)).card) := by
        intro μ hμ
        constructor
        · intro hk
          have hsub : Finset.univ.filter (fun i : Fin (n + 1) => i.1 ≤ k.1) ⊆
              Finset.univ.filter (fun i : Fin (n + 1) => z ≤ μ i) := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact le_trans hk (hμ hi)
          have hcard_pre : (Finset.univ.filter (fun i : Fin (n + 1) => i.1 ≤ k.1)).card = k.1 + 1 := by
            have := Finset.card_bij (s := Finset.univ.filter (fun i : Fin (n + 1) => i.1 ≤ k.1))
              (t := Finset.range (k.1 + 1))
              (fun (i : Fin (n + 1)) _ => i.1)
              (fun i hi => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; omega))
              (fun _ _ _ _ heq => Fin.ext heq)
              (fun m hm => ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := Finset.mem_range.mp hm; omega⟩, rfl⟩)
            rw [this, Finset.card_range]
          have := Finset.card_le_card hsub
          omega
        · intro hlt
          by_contra hnot
          have hsub : Finset.univ.filter (fun i : Fin (n + 1) => z ≤ μ i) ⊆
              Finset.univ.filter (fun i : Fin (n + 1) => i.1 < k.1) := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            by_contra hge
            have hki : k ≤ i := Nat.le_of_not_lt hge
            exact hnot (le_trans hi (hμ hki))
          have hcard_pre : (Finset.univ.filter (fun i : Fin (n + 1) => i.1 < k.1)).card = k.1 := by
            have := Finset.card_bij (fun (i : Fin (n + 1)) _ => i.1)
              (t := Finset.range k.1)
              (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
              (fun _ _ _ _ heq => Fin.ext heq)
              (fun m hm => ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
            rw [this, Finset.card_range]
          have := Finset.card_le_card hsub
          omega
      rw [hseg μ₁ hμ₁, hseg μ₂ hμ₂, hc]
    exact le_antisymm ((hle_iff (μ₁ k)).mp le_rfl) ((hle_iff (μ₂ k)).mpr le_rfl)
  -- Steinberg factorization `chiG = chiJ * psi`
  let psi := steinbergCharA n p (fun i j => ¬ insideJ n J i j)
  have hfactor : steinbergCharA n p (fun _ _ => True) = steinbergCharA n p (insideJ n J) * psi := by
    unfold steinbergCharA psi
    have hunion :
        (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter (fun ij => ij.1 < ij.2 ∧ True) =
        (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter (fun ij => ij.1 < ij.2 ∧ insideJ n J ij.1 ij.2) ∪
        (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter (fun ij => ij.1 < ij.2 ∧ ¬ insideJ n J ij.1 ij.2) := by
      ext ij; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, and_true]; tauto
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter (fun ij => ij.1 < ij.2 ∧ insideJ n J ij.1 ij.2))
        ((Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter (fun ij => ij.1 < ij.2 ∧ ¬ insideJ n J ij.1 ij.2)) := by
      rw [Finset.disjoint_filter]; intro ij _ h1 h2; exact h2.2 h1.2
    have hprod_eq : (∏ ij ∈ (Finset.univ.filter fun ij : Fin (n + 1) × Fin (n + 1) => ij.1 < ij.2 ∧ (fun _ _ => True) ij.1 ij.2),
        ∑ t ∈ Finset.range p, AddMonoidAlgebra.single (-(t : ℤ) • ((Pi.single ij.1 (1 : ℤ) : Fin (n + 1) → ℤ) - Pi.single ij.2 (1 : ℤ))) (1 : ℤ)) =
        ∏ ij ∈ ((Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter (fun ij => ij.1 < ij.2 ∧ insideJ n J ij.1 ij.2) ∪
          (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter (fun ij => ij.1 < ij.2 ∧ ¬ insideJ n J ij.1 ij.2)),
        ∑ t ∈ Finset.range p, AddMonoidAlgebra.single (-(t : ℤ) • ((Pi.single ij.1 (1 : ℤ) : Fin (n + 1) → ℤ) - (Pi.single ij.2 (1 : ℤ) : Fin (n + 1) → ℤ))) (1 : ℤ) := by
      refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext ij; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, and_true]; tauto
    have hrhs1 :
        (∏ x ∈ (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter (fun ij => ij.1 < ij.2 ∧ insideJ n J ij.1 ij.2),
          ∑ t ∈ Finset.range p, AddMonoidAlgebra.single (-(t : ℤ) • ((Pi.single x.1 (1 : ℤ) : Fin (n + 1) → ℤ) - (Pi.single x.2 (1 : ℤ) : Fin (n + 1) → ℤ))) (1 : ℤ)) =
        steinbergCharA n p (insideJ n J) := by
      unfold steinbergCharA
      refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext ij; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hrhs2 :
        (∏ x ∈ (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter (fun ij => ij.1 < ij.2 ∧ ¬ insideJ n J ij.1 ij.2),
          ∑ t ∈ Finset.range p, AddMonoidAlgebra.single (-(t : ℤ) • ((Pi.single x.1 (1 : ℤ) : Fin (n + 1) → ℤ) - (Pi.single x.2 (1 : ℤ) : Fin (n + 1) → ℤ))) (1 : ℤ)) =
        steinbergCharA n p (fun i j => ¬ insideJ n J i j) := by
      unfold steinbergCharA
      refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext ij; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hgoal_eq := hprod_eq.trans (Finset.prod_union hdisj)
    rw [hrhs2] at hgoal_eq
    refine (Finset.prod_congr (by ext ij; simp only [Finset.mem_filter, Finset.mem_univ, true_and]) (fun _ _ => rfl)).trans (hgoal_eq.trans ?_)
    exact congrArg (· * _) (Finset.prod_congr (by ext ij; simp only [Finset.mem_filter, Finset.mem_univ, true_and]) (fun _ _ => rfl))
  have hchiJ := steinbergCharA_props n p hp (insideJ n J) (coneOfSet n J)
    (fun x hx y hy h => hposDelta x (AddSubmonoid.closure_mono (Set.image_mono (Set.subset_univ J)) hx)
      y (AddSubmonoid.closure_mono (Set.image_mono (Set.subset_univ J)) hy) h)
    (fun i j hij hin => (posRoot_mem_cone n J hij).mpr hin)
  have hpsi_supp : ∀ ν ∈ psi.coeff.support, ν = 0 ∨ (-ν ∈ coneOfSet n Set.univ ∧ -ν ∉ coneOfSet n J) := by
    have hprod : ∀ S : Finset (Fin (n + 1) × Fin (n + 1)),
        (∀ ij ∈ S, ij.1 < ij.2 ∧ ¬ insideJ n J ij.1 ij.2) →
        let F := ∏ ij ∈ S, ∑ t ∈ Finset.range p,
          AddMonoidAlgebra.single (-(t : ℤ) • ((Pi.single ij.1 (1 : ℤ) : Fin (n + 1) → ℤ) - (Pi.single ij.2 (1 : ℤ) : Fin (n + 1) → ℤ))) (1 : ℤ)
        ∀ ν ∈ F.coeff.support, ν = 0 ∨ (-ν ∈ coneOfSet n Set.univ ∧ -ν ∉ coneOfSet n J) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        dsimp only
        intro ν hν
        left
        by_contra hne
        exact Finsupp.mem_support_iff.mp hν (by
          change (AddMonoidAlgebra.single (0 : Fin (n + 1) → ℤ) (1 : ℤ)).coeff ν = 0
          exact ama_coeff_single_eq_of_ne (1 : ℤ) (Ne.symm hne))
      | insert ij S hij ih =>
        intro hS
        have hpair := hS ij (Finset.mem_insert_self ij S)
        have hih := ih (fun xy hxy => hS xy (Finset.mem_insert_of_mem hxy))
        set α : Fin (n + 1) → ℤ := (Pi.single ij.1 (1 : ℤ) : Fin (n + 1) → ℤ) - (Pi.single ij.2 (1 : ℤ) : Fin (n + 1) → ℤ)
        have hαD : α ∈ coneOfSet n Set.univ := (posRoot_mem_cone n Set.univ hpair.1).mpr (fun _ _ _ => trivial)
        have hα_notJ : α ∉ coneOfSet n J := fun h => hpair.2 ((posRoot_mem_cone n J hpair.1).mp h)
        set fac := ∑ t ∈ Finset.range p, AddMonoidAlgebra.single (-(t : ℤ) • α) (1 : ℤ)
        have hfac : ∀ ν ∈ fac.coeff.support, ν = 0 ∨ (-ν ∈ coneOfSet n Set.univ ∧ -ν ∉ coneOfSet n J) := by
          intro ν hν
          have hne := Finsupp.mem_support_iff.mp hν
          rw [ama_coeff_sum] at hne
          rcases Finset.exists_ne_zero_of_sum_ne_zero hne with ⟨t, _, ht⟩
          have heq : -(t : ℤ) • α = ν := by
            by_contra hne'; exact ht (ama_coeff_single_eq_of_ne _ hne')
          by_cases ht0 : t = 0
          · left; rw [← heq, ht0]; simp
          · right
            have hneg : -ν = t • α := by rw [← heq, neg_smul, neg_neg]; exact natCast_zsmul α t
            rw [hneg]
            refine ⟨(coneOfSet n Set.univ).nsmul_mem hαD t, ?_⟩
            intro hmemJ
            rcases (by
              have : ∃ k : Fin n, ij.1.1 ≤ k.1 ∧ k.1 < ij.2.1 ∧ k ∉ J := by
                have := hpair.2; unfold insideJ at this; push Not at this; exact this
              exact this) with ⟨k, hk1, hk2, hkJ⟩
            have hz := ((mem_coneOfSet_iff n J _).mp hmemJ).2.2 k hkJ
            have hps : prefixSum n k (t • α) = (t : ℤ) := by
              unfold prefixSum
              have hsc : ∀ x : Fin (n + 1), (t • α) x = (t : ℤ) * α x := fun x => rfl
              simp_rw [hsc, ← Finset.mul_sum]
              have hpa : prefixSum n k α = 1 := by
                have hsub := ((mem_coneOfSet_iff n Set.univ α).mp hαD)
                unfold prefixSum
                simp only [α, Pi.sub_apply, Finset.sum_sub_distrib]
                have h1 : ∑ x ∈ Finset.univ.filter (fun x : Fin (n + 1) => x.1 ≤ k.1),
                    (Pi.single ij.1 (1 : ℤ) : Fin (n + 1) → ℤ) x = 1 := by
                  rw [Finset.sum_filter]
                  have : ∀ x, (if x.1 ≤ k.1 then (Pi.single ij.1 (1 : ℤ) : Fin (n + 1) → ℤ) x else 0) =
                      if x = ij.1 then 1 else 0 := fun x => by
                    by_cases hx : x = ij.1
                    · subst hx; simp [hk1]
                    · simp [Pi.single_eq_of_ne hx, hx]
                  simp_rw [this]; simp
                have h2 : ∑ x ∈ Finset.univ.filter (fun x : Fin (n + 1) => x.1 ≤ k.1),
                    (Pi.single ij.2 (1 : ℤ) : Fin (n + 1) → ℤ) x = 0 := by
                  rw [Finset.sum_filter]
                  refine Finset.sum_eq_zero fun x _ => ?_
                  by_cases hx : x = ij.2
                  · subst hx; simp; omega
                  · simp [Pi.single_eq_of_ne hx]
                rw [h1, h2, sub_zero]
              change (t : ℤ) * prefixSum n k α = (t : ℤ)
              rw [hpa, mul_one]
            rw [hps] at hz
            omega
        dsimp only
        intro ν hν
        rw [Finset.prod_insert hij] at hν
        have hne := Finsupp.mem_support_iff.mp hν
        rw [ama_mul_coeff] at hne
        rcases Finset.exists_ne_zero_of_sum_ne_zero hne with ⟨x, hx, hinner⟩
        rcases Finset.exists_ne_zero_of_sum_ne_zero hinner with ⟨y, hy, hp'⟩
        by_cases hsum : x + y = ν
        · have hneg : -ν = (-x) + (-y) := by rw [← hsum]; abel
          rcases hfac x hx with rfl | ⟨hxD, hxJ⟩
          · simpa [hsum.symm] using hih y hy
          · rcases hih y hy with rfl | ⟨hyD, _⟩
            · right; simpa [hsum.symm] using ⟨hxD, hxJ⟩
            · right
              rw [hneg]
              refine ⟨(coneOfSet n Set.univ).add_mem hxD hyD, fun hmem => ?_⟩
              exact hxJ (hface (-x) hxD (-y) hyD hmem).1
        · simp [hsum] at hp'
    unfold psi steinbergCharA; convert hprod _ (fun _ h => (Finset.mem_filter.mp h).2)
  have hpsi_0 : psi.coeff 0 = 1 := by
    have h0 := (steinbergCharA_props n p hp (fun i j => ¬ insideJ n J i j) (coneOfSet n Set.univ)
      hposDelta (fun i j hij _ => (posRoot_mem_cone n Set.univ hij).mpr (fun _ _ _ => trivial))).2
    have heq : psi = steinbergCharA n p (fun i j => ¬ insideJ n J i j) := by
      unfold psi steinbergCharA; refine Finset.prod_congr ?_ (fun _ _ => rfl); ext ij; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [heq]
    convert h0
  refine ⟨{
    act := typeAAct n
    act_add := fun _ _ _ => rfl
    WJ := parabolicSubgroupA n J
    dom := domA n
    coneDelta := coneOfSet n Set.univ
    coneJ := coneOfSet n J
    coneJ_le := AddSubmonoid.closure_mono (Set.image_mono (Set.subset_univ J))
    cone_face := hface
    coneDelta_pos := hposDelta
    orbit_le_dom := fun μ hμ w => by
      have hmem := orbit_WJ_in_J_A n Set.univ hμ (by
        refine mem_parabolic_of_block n Set.univ w ?_
        intro _ k hk; exact (hk trivial).elim)
      exact hmem
    orbit_in_J := fun μ hμ w hw => orbit_in_J_A n J hμ w hw
    orbit_WJ_in_J := fun μ hμ τ hτ => orbit_WJ_in_J_A n J hμ hτ
    dom_unique := hdom_uniq
    chiG := steinbergCharA n p (fun _ _ => True)
    chiJ := steinbergCharA n p (insideJ n J)
    psi := psi
    chi_factor := hfactor
    chiJ_supp := hchiJ.1
    chiJ_nonzero := hchiJ.2
    psi_supp := hpsi_supp
    psi_zero := hpsi_0 }, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma part3_sharpness :
    ∃ (a aJ : ℚ),
      a * ((Finset.univ : Finset (Equiv.Perm (Fin 3))).card : ℚ) = 1 ∧
      aJ * (((Finset.univ : Finset (Equiv.Perm (Fin 3))).filter
        (fun σ => σ ∈ parabolicSubgroupA 2 ({0} : Set (Fin 2)))).card : ℚ) = 1 ∧
      a ≠ aJ := by
  have hcardG : (Finset.univ : Finset (Equiv.Perm (Fin 3))).card = 6 := by decide
  have hcardJ : ((Finset.univ : Finset (Equiv.Perm (Fin 3))).filter
      (fun σ => σ ∈ parabolicSubgroupA 2 ({0} : Set (Fin 2)))).card = 2 := by
    have hmem : ∀ σ : Equiv.Perm (Fin 3),
        σ ∈ parabolicSubgroupA 2 ({0} : Set (Fin 2)) ↔ σ 2 = 2 := by
      intro σ
      constructor
      · intro hσ
        have hb := block_of_mem_parabolic 2 ({0} : Set (Fin 2)) hσ 2 1 (by simp)
        have hnot : ¬ (2 : Fin 3).1 ≤ (1 : Fin 2).1 := by decide
        have : ¬ (σ 2).1 ≤ (1 : Fin 2).1 := hb.not.mp hnot
        have hlt := (σ 2).2
        exact Fin.ext (by dsimp; omega)
      · intro h2
        refine mem_parabolic_of_block 2 ({0} : Set (Fin 2)) σ ?_
        intro i k hk
        have hk1 : k = 1 := by fin_cases k <;> [exact (hk (by simp)).elim; rfl]
        subst hk1
        fin_cases i
        · have hne : σ 0 ≠ 2 := fun h => by have := σ.injective (h.trans h2.symm); exact absurd this (by decide)
          have := (σ 0).2; simp; omega
        · have hne : σ 1 ≠ 2 := fun h => by have := σ.injective (h.trans h2.symm); exact absurd this (by decide)
          have := (σ 1).2; simp; omega
        · simp [h2]
    have heq : (Finset.univ : Finset (Equiv.Perm (Fin 3))).filter
        (fun σ => σ ∈ parabolicSubgroupA 2 ({0} : Set (Fin 2))) =
        (Finset.univ : Finset (Equiv.Perm (Fin 3))).filter (fun σ => σ 2 = 2) := by
      ext σ; simp [hmem σ]
    rw [heq]
    decide
  refine ⟨1 / 6, 1 / 2, ?_, ?_, by norm_num⟩
  · rw [hcardG]; norm_num
  · rw [hcardJ]; norm_num

end OMA2609Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_13483.main :=
  ⟨fun _ _ _ _ _ D la q t qJ tJ a b aJ bJ s sJ hs hsJ ⟨Sdom, hS, hq, ht, hqJ, htJ, hz⟩ hzJ hQL hTL hTMC =>
     OMA2609Proof.part1_redLevi D la q t qJ tJ a b aJ bJ s sJ hs hsJ Sdom hS hq ht hqJ htJ hz hzJ hQL hTL hTMC,
   fun n p hp J => OMA2609Proof.typeA_leviData n p hp J,
   OMA2609Proof.part3_sharpness⟩

