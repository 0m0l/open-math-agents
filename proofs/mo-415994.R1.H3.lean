import OMAReductions.R_mo_415994_R1
import Mathlib

/-!
# Polynomial-time matrix-tree cofactor sum prepended to a TM2 transducer

This file proves `OMA.R_mo_415994_R1.H3` by combining Kirchhoff's matrix-tree theorem,
the division-free Samuelson-Berkowitz determinant algorithm over `ℤ`, a verified
multi-stack TM2 compiler, and polynomial-time TM2 composition.
-/
namespace OMA.P_mo_415994_R1_H3
open OMA.S_mo_415994 SimpleGraph Matrix Finset
section Kirchhoff
private def lapMinor {k : ℕ} (G : SimpleGraph (Fin (k + 1))) [DecidableRel G.Adj] :
    Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j =>
    if i = j then (G.degree i.castSucc : ℤ)
    else if G.Adj i.castSucc j.castSucc then -1 else 0
private def orientedEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2
private def incEntry {k : ℕ} (i : Fin k) (e : Fin (k + 1) × Fin (k + 1)) : ℤ :=
  (if i.castSucc = e.1 then (1 : ℤ) else 0) - (if i.castSucc = e.2 then (1 : ℤ) else 0)
private lemma incEntry_mul_self {k : ℕ} (i : Fin k) (e : Fin (k + 1) × Fin (k + 1))
    (hlt : e.1 < e.2) :
    incEntry i e * incEntry i e = if i.castSucc = e.1 ∨ i.castSucc = e.2 then 1 else 0 := by
  unfold incEntry
  have h12 : e.1 ≠ e.2 := ne_of_lt hlt
  by_cases h1 : i.castSucc = e.1
  · simp [h1, h12]
  · by_cases h2 : i.castSucc = e.2
    · simp [h2, h12.symm]
    · simp [h1, h2]
private lemma incEntry_mul_ne {k : ℕ} {i j : Fin k} (hij : i ≠ j)
    (e : Fin (k + 1) × Fin (k + 1)) (hlt : e.1 < e.2) :
    incEntry i e * incEntry j e =
      if (i.castSucc = e.1 ∧ j.castSucc = e.2) ∨ (i.castSucc = e.2 ∧ j.castSucc = e.1)
      then -1 else 0 := by
  unfold incEntry
  have h12 : e.1 ≠ e.2 := ne_of_lt hlt
  have hne : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_injective k h)
  by_cases hi1 : i.castSucc = e.1
  · by_cases hj2 : j.castSucc = e.2
    · simp [hi1, hj2, h12, h12.symm]
    · have hj1 : j.castSucc ≠ e.1 := by rw [← hi1]; exact hne.symm
      simp [hi1, hj1, hj2, h12]
  · by_cases hi2 : i.castSucc = e.2
    · by_cases hj1 : j.castSucc = e.1
      · simp [hi2, hj1, h12, h12.symm]
      · have hj2 : j.castSucc ≠ e.2 := by rw [← hi2]; exact hne.symm
        simp [hi2, hj1, hj2, h12.symm]
    · simp [hi1, hi2]
private lemma lapMinor_eq_inc_mul_transpose {k : ℕ} (G : SimpleGraph (Fin (k + 1)))
    [DecidableRel G.Adj] {m : ℕ} (enum : Fin m ≃ orientedEdges G) :
    let B : Matrix (Fin k) (Fin m) ℤ := Matrix.of fun i e => incEntry i (enum e).1
    lapMinor G = B * Bᵀ := by
  intro B
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, B]
  rw [Equiv.sum_comp enum (fun e : orientedEdges G => incEntry i e.1 * incEntry j e.1)]
  rw [Finset.sum_coe_sort (orientedEdges G) (fun e => incEntry i e * incEntry j e)]
  unfold lapMinor
  simp only [Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    have hsum : ∑ e ∈ orientedEdges G, incEntry i e * incEntry i e =
        ∑ e ∈ orientedEdges G, if i.castSucc = e.1 ∨ i.castSucc = e.2 then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun e he => ?_
      exact incEntry_mul_self i e (Finset.mem_filter.mp he).2.1
    rw [hsum, Finset.sum_boole]
    norm_cast
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset]
    symm
    refine Finset.card_bij
      (fun e _ => if i.castSucc = e.1 then e.2 else e.1) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, orientedEdges, Finset.mem_univ, true_and] at he
      simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet]
      rcases he.2 with h1 | h2
      · rw [if_pos h1, h1]; exact he.1.2
      · have hne : i.castSucc ≠ e.1 := by rw [h2]; exact ne_of_gt he.1.1
        rw [if_neg hne, h2]; exact he.1.2.symm
    · intro e₁ he₁ e₂ he₂ heq
      simp only [Finset.mem_filter, orientedEdges, Finset.mem_univ, true_and] at he₁ he₂
      rcases he₁.2 with h1 | h1 <;> rcases he₂.2 with h2 | h2
      · rw [if_pos h1, if_pos h2] at heq
        exact Prod.ext (h1.symm.trans h2) heq
      · have hne2 : i.castSucc ≠ e₂.1 := by rw [h2]; exact ne_of_gt he₂.1.1
        rw [if_pos h1, if_neg hne2] at heq
        have hlt1 : e₁.1 < e₁.2 := he₁.1.1
        have hlt2 : e₂.1 < e₂.2 := he₂.1.1
        have hlt3 : e₁.1 < e₂.2 := lt_trans (heq ▸ hlt1) hlt2
        rw [← h1, ← h2] at hlt3
        exact absurd hlt3 (lt_irrefl _)
      · have hne1 : i.castSucc ≠ e₁.1 := by rw [h1]; exact ne_of_gt he₁.1.1
        rw [if_neg hne1, if_pos h2] at heq
        have hlt1 : e₁.1 < e₁.2 := he₁.1.1
        have hlt2 : e₂.1 < e₂.2 := he₂.1.1
        have hlt3 : e₂.1 < e₁.2 := lt_trans (heq.symm ▸ hlt2) hlt1
        rw [← h1, ← h2] at hlt3
        exact absurd hlt3 (lt_irrefl _)
      · have hne1 : i.castSucc ≠ e₁.1 := by rw [h1]; exact ne_of_gt he₁.1.1
        have hne2 : i.castSucc ≠ e₂.1 := by rw [h2]; exact ne_of_gt he₂.1.1
        rw [if_neg hne1, if_neg hne2] at heq
        exact Prod.ext heq (h1.symm.trans h2)
    · intro v hv
      simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet] at hv
      rcases lt_trichotomy i.castSucc v with hlt | heq | hgt
      · refine ⟨(i.castSucc, v), ?_, by simp⟩
        simp [orientedEdges, hlt, hv]
      · exact absurd heq (G.ne_of_adj hv)
      · refine ⟨(v, i.castSucc), ?_, by simp [ne_of_gt hgt]⟩
        simp [orientedEdges, hgt, hv.symm]
  · simp only [hij, ite_false]
    have hsum : ∑ e ∈ orientedEdges G, incEntry i e * incEntry j e =
        ∑ e ∈ orientedEdges G,
          if (i.castSucc = e.1 ∧ j.castSucc = e.2) ∨ (i.castSucc = e.2 ∧ j.castSucc = e.1)
          then (-1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun e he => ?_
      exact incEntry_mul_ne hij e (Finset.mem_filter.mp he).2.1
    rw [hsum]
    have hne : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_injective k h)
    by_cases hadj : G.Adj i.castSucc j.castSucc
    · simp only [hadj, ite_true]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmem : (i.castSucc, j.castSucc) ∈ orientedEdges G := by
          simp [orientedEdges, hlt, hadj]
        symm
        rw [Finset.sum_eq_single (i.castSucc, j.castSucc)]
        · simp
        · intro e he hne'
          simp only [ite_eq_right_iff]
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact absurd (Prod.ext h1.symm h2.symm) hne'
          · have he1 := (Finset.mem_filter.mp he).2.1
            rw [← h1, ← h2] at he1
            exact absurd (lt_trans hlt he1) (lt_irrefl _)
        · intro h; exact absurd hmem h
      · have hmem : (j.castSucc, i.castSucc) ∈ orientedEdges G := by
          simp [orientedEdges, hgt, hadj.symm]
        symm
        rw [Finset.sum_eq_single (j.castSucc, i.castSucc)]
        · simp
        · intro e he hne'
          simp only [ite_eq_right_iff]
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · have he1 := (Finset.mem_filter.mp he).2.1
            rw [← h1, ← h2] at he1
            exact absurd (lt_trans hgt he1) (lt_irrefl _)
          · exact absurd (Prod.ext h2.symm h1.symm) hne'
        · intro h; exact absurd hmem h
    · simp only [hadj, ite_false]
      symm
      refine Finset.sum_eq_zero fun e he => ?_
      simp only [ite_eq_right_iff]
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact absurd (h1.symm ▸ h2.symm ▸ (Finset.mem_filter.mp he).2.2) hadj
      · exact absurd (h1.symm ▸ h2.symm ▸ (Finset.mem_filter.mp he).2.2.symm) hadj
private lemma det_mul_transpose_eq_sum_powersetCard {k m : ℕ} (B : Matrix (Fin k) (Fin m) ℤ) :
    (B * Bᵀ).det =
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        (if hS : S.card = k then (B.submatrix id (S.orderEmbOfFin hS)).det ^ 2 else 0) := by
  classical
  have h1 : (B * Bᵀ).det = ∑ f : Fin k → Fin m, (∏ i, B i (f i)) * (B.submatrix id f).det := by
    rw [Matrix.det_apply]
    have hexp : ∀ σ : Equiv.Perm (Fin k),
        ∏ i : Fin k, (B * Bᵀ) (σ i) i =
          ∑ f : Fin k → Fin m, (∏ i, B i (f i)) * (∏ i, B (σ i) (f i)) := by
      intro σ
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => mul_comm _ _
    simp_rw [hexp, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
    simp only [Matrix.submatrix_apply, id_eq]
    ring
  rw [h1]
  have h2 : ∑ f : Fin k → Fin m, (∏ i, B i (f i)) * (B.submatrix id f).det =
      ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin m => Function.Injective f),
        (∏ i, B i (f i)) * (B.submatrix id f).det := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ hf => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    unfold Function.Injective at hf
    push Not at hf
    obtain ⟨i, j, hij, hne⟩ := hf
    have hdet : (B.submatrix id f).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun r => by
        change B r (f i) = B r (f j)
        rw [hij])
    rw [hdet, mul_zero]
  rw [h2]
  have hfib : ∀ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
      ∑ f ∈ (Finset.univ.filter (fun f : Fin k → Fin m => Function.Injective f)).filter
          (fun f => Finset.univ.image f = S),
        (∏ i, B i (f i)) * (B.submatrix id f).det =
      if hS : S.card = k then (B.submatrix id (S.orderEmbOfFin hS)).det ^ 2 else 0 := by
    intro S hSmem
    have hS : S.card = k := (Finset.mem_powersetCard.mp hSmem).2
    rw [dif_pos hS]
    let g : Fin k ↪o Fin m := S.orderEmbOfFin hS
    have hg_img : Finset.univ.image g = S := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem S hS i
      · intro hx
        obtain ⟨i, hi⟩ := (Finset.orderIsoOfFin S hS).surjective ⟨x, hx⟩
        exact ⟨i, congrArg Subtype.val hi⟩
    have hbij : ∑ f ∈ (Finset.univ.filter (fun f : Fin k → Fin m => Function.Injective f)).filter
          (fun f => Finset.univ.image f = S),
        (∏ i, B i (f i)) * (B.submatrix id f).det =
        ∑ τ : Equiv.Perm (Fin k),
          (∏ i, B i (g (τ i))) * (B.submatrix id (g ∘ τ)).det := by
      refine Finset.sum_bij (fun f hf => ?_) ?_ ?_ ?_ ?_
      · exact (Equiv.ofBijective (fun i : Fin k => (Finset.orderIsoOfFin S hS).symm ⟨f i, by
            have := (Finset.mem_filter.mp hf).2
            rw [← this]
            exact Finset.mem_image_of_mem f (Finset.mem_univ i)⟩) (by
            have hinj : Function.Injective f := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
            rw [Fintype.bijective_iff_injective_and_card]
            refine ⟨fun a b hab => ?_, rfl⟩
            exact hinj (congrArg Subtype.val ((Finset.orderIsoOfFin S hS).symm.injective hab))))
      · intro _ _; exact Finset.mem_univ _
      · intro f₁ hf₁ f₂ hf₂ heq
        funext i
        have h := Equiv.congr_fun heq i
        simp only [Equiv.ofBijective_apply] at h
        exact congrArg Subtype.val ((Finset.orderIsoOfFin S hS).symm.injective h)
      · intro τ _
        refine ⟨g ∘ τ, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨g.injective.comp τ.injective, ?_⟩
          rw [← hg_img]
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
          exact ⟨fun ⟨i, hi⟩ => ⟨τ i, hi⟩, fun ⟨j, hj⟩ => ⟨τ.symm j, by simpa using hj⟩⟩
        · ext i
          simp only [Equiv.ofBijective_apply, Function.comp_apply]
          have h1 : (⟨g (τ i), by
              rw [← hg_img]
              exact Finset.mem_image_of_mem g (Finset.mem_univ (τ i))⟩ : S) =
              Finset.orderIsoOfFin S hS (τ i) := rfl
          rw [h1, OrderIso.symm_apply_apply]
      · intro f hf
        have hpt : ∀ i, g ((Equiv.ofBijective (fun i : Fin k => (Finset.orderIsoOfFin S hS).symm ⟨f i, by
            have := (Finset.mem_filter.mp hf).2
            rw [← this]
            exact Finset.mem_image_of_mem f (Finset.mem_univ i)⟩) (by
            have hinj : Function.Injective f := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
            rw [Fintype.bijective_iff_injective_and_card]
            refine ⟨fun a b hab => ?_, rfl⟩
            exact hinj (congrArg Subtype.val ((Finset.orderIsoOfFin S hS).symm.injective hab)))) i) = f i := by
          intro i
          simp only [Equiv.ofBijective_apply]
          change ((Finset.orderIsoOfFin S hS) ((Finset.orderIsoOfFin S hS).symm ⟨f i, _⟩)).1 = f i
          rw [OrderIso.apply_symm_apply]
        have hcomp : g ∘ (Equiv.ofBijective (fun i : Fin k => (Finset.orderIsoOfFin S hS).symm ⟨f i, by
            have := (Finset.mem_filter.mp hf).2
            rw [← this]
            exact Finset.mem_image_of_mem f (Finset.mem_univ i)⟩) (by
            have hinj : Function.Injective f := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
            rw [Fintype.bijective_iff_injective_and_card]
            refine ⟨fun a b hab => ?_, rfl⟩
            exact hinj (congrArg Subtype.val ((Finset.orderIsoOfFin S hS).symm.injective hab)))) = f :=
          funext hpt
        rw [hcomp]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hpt i]
    rw [hbij]
    have hperm : ∀ τ : Equiv.Perm (Fin k),
        (B.submatrix id (g ∘ τ)).det = (Equiv.Perm.sign τ : ℤ) * (B.submatrix id g).det := by
      intro τ
      have hsub : B.submatrix id (g ∘ τ) = (B.submatrix id g).submatrix id τ := rfl
      rw [hsub, Matrix.det_permute']
      rfl
    simp_rw [hperm]
    have hfactor : ∑ τ : Equiv.Perm (Fin k),
        (∏ i, B i (g (τ i))) * ((Equiv.Perm.sign τ : ℤ) * (B.submatrix id g).det) =
        (∑ τ : Equiv.Perm (Fin k), (Equiv.Perm.sign τ : ℤ) * ∏ i, B i (g (τ i))) *
          (B.submatrix id g).det := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun τ _ => by ring
    rw [hfactor]
    have hdet_g : ∑ τ : Equiv.Perm (Fin k), (Equiv.Perm.sign τ : ℤ) * ∏ i, B i (g (τ i)) =
        (B.submatrix id g).det := by
      rw [← Matrix.det_transpose, Matrix.det_apply]
      refine Finset.sum_congr rfl fun τ _ => by
        change (Equiv.Perm.sign τ : ℤ) * ∏ i, B i (g (τ i)) =
          (Equiv.Perm.sign τ : ℤ) • ∏ i, (B.submatrix id g)ᵀ (τ i) i
        simp
    rw [hdet_g, sq]
  rw [← Finset.sum_congr rfl hfib]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun f : Fin k → Fin m => Finset.univ.image f)
    (t := (Finset.univ : Finset (Fin m)).powersetCard k)]
  intro f hf
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
  rw [Finset.mem_powersetCard]
  exact ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ hf, Finset.card_fin]⟩
private def graphOfOriented {n : ℕ} (S : Finset (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ S ∨ (v, u) ∈ S)
  symm := ⟨fun (_ _ : Fin n) h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun (_ : Fin n) h => h.1 rfl⟩
private lemma graphOfOriented_edgeFinset_card {n : ℕ} (S : Finset (Fin n × Fin n))
    (hlt : ∀ p ∈ S, p.1 < p.2) [Fintype (graphOfOriented S).edgeSet] :
    (graphOfOriented S).edgeFinset.card = S.card := by
  symm
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact ⟨ne_of_lt (hlt p hp), Or.inl hp⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · have hlt1 := hlt p₁ hp₁
      have hlt2 := hlt p₂ hp₂
      rw [h1, h2] at hlt1
      exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      rcases he.2 with huv | hvu
      · exact ⟨(u, v), huv, rfl⟩
      · exact ⟨(v, u), hvu, Sym2.eq_swap⟩
private lemma tree_inc_det_sq {k : ℕ} :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
      (r : V) (_hcard : Fintype.card V = k + 1) (_hT : T.IsTree)
      (edges : Fin k → V × V)
      (_hmem : ∀ j, T.Adj (edges j).1 (edges j).2)
      (_hinj : ∀ j₁ j₂, s((edges j₁).1, (edges j₁).2) = s((edges j₂).1, (edges j₂).2) → j₁ = j₂)
      (vEnum : Fin k ≃ {v : V // v ≠ r}),
      (Matrix.of fun i j : Fin k =>
        (if (vEnum i).1 = (edges j).1 then (1 : ℤ) else 0) -
        (if (vEnum i).1 = (edges j).2 then (1 : ℤ) else 0)).det ^ 2 = 1 := by
  induction k with
  | zero =>
    intro V _ _ T _ r _ _ _ _ _ _
    rw [Matrix.det_isEmpty, one_pow]
  | succ k ih =>
    intro V _ _ T _ r hcard hT edges hmem hinj vEnum
    have hedge_card : T.edgeFinset.card = k + 1 := by
      have := hT.card_edgeFinset
      omega
    have hdeg_pos : ∀ v : V, 1 ≤ T.degree v := by
      intro v
      have hne : ∃ w : V, w ≠ v := by
        by_contra hall
        push Not at hall
        have hle : Fintype.card V ≤ 1 := by
          have : Subsingleton V := ⟨fun a b => (hall a).trans (hall b).symm⟩
          exact Fintype.card_le_one_iff_subsingleton.mpr this
        omega
      obtain ⟨w, hw⟩ := hne
      obtain ⟨p⟩ := hT.1 v w
      cases p with
      | nil => exact absurd rfl hw
      | @cons _ x _ hadj _ =>
        exact Finset.card_pos.mpr ⟨x, by simp [SimpleGraph.neighborFinset, hadj]⟩
    have hleaf : ∃ u : V, u ≠ r ∧ T.degree u = 1 := by
      by_contra hno
      push Not at hno
      have hge2 : ∀ v : V, v ≠ r → 2 ≤ T.degree v := fun v hvr => by
        have h1 := hdeg_pos v
        have hne := hno v hvr
        omega
      have hsum_ge : 1 + 2 * (k + 1) ≤ ∑ v : V, T.degree v := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
        have hr1 : 1 ≤ T.degree r := hdeg_pos r
        have hrest : 2 * (k + 1) ≤ ∑ v ∈ Finset.univ.erase r, T.degree v := by
          calc 2 * (k + 1) = ∑ _v ∈ Finset.univ.erase r, 2 := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r),
                  Finset.card_univ, hcard]; simp; omega
            _ ≤ ∑ v ∈ Finset.univ.erase r, T.degree v :=
                Finset.sum_le_sum fun v hv => hge2 v (Finset.mem_erase.mp hv).1
        omega
      have hhand := T.sum_degrees_eq_twice_card_edges
      omega
    obtain ⟨u, hur, hdu⟩ := hleaf
    obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp (by rw [T.card_neighborFinset_eq_degree, hdu]; omega : 0 < (T.neighborFinset u).card)
    have huw : T.Adj u w := by simpa [SimpleGraph.neighborFinset] using hw_mem
    have hu_uniq : ∀ x, T.Adj u x → x = w := by
      intro x hx
      have hx_mem : x ∈ T.neighborFinset u := by simp [SimpleGraph.neighborFinset, hx]
      exact Finset.card_le_one_iff.mp (by rw [T.card_neighborFinset_eq_degree, hdu]) hx_mem hw_mem
    have hsurj : ∀ e ∈ T.edgeFinset, ∃ j : Fin (k + 1), s((edges j).1, (edges j).2) = e := by
      let f : Fin (k + 1) → T.edgeFinset := fun j =>
        ⟨s((edges j).1, (edges j).2), SimpleGraph.mem_edgeFinset.mpr (hmem j)⟩
      have hfinj : Function.Injective f := fun j₁ j₂ h => hinj j₁ j₂ (congrArg Subtype.val h)
      have hfbij : Function.Bijective f :=
        (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by
          rw [Fintype.card_fin, Fintype.card_coe, hedge_card]⟩
      intro e he
      obtain ⟨j, hj⟩ := hfbij.2 ⟨e, he⟩
      exact ⟨j, congrArg Subtype.val hj⟩
    obtain ⟨j₀, hj₀⟩ := hsurj s(u, w) (SimpleGraph.mem_edgeFinset.mpr huw)
    let i₀ : Fin (k + 1) := vEnum.symm ⟨u, hur⟩
    have hi₀ : (vEnum i₀).1 = u := congrArg Subtype.val (vEnum.apply_symm_apply ⟨u, hur⟩)
    set M := Matrix.of fun i j : Fin (k + 1) =>
      (if (vEnum i).1 = (edges j).1 then (1 : ℤ) else 0) -
      (if (vEnum i).1 = (edges j).2 then (1 : ℤ) else 0)
    have hrow_zero : ∀ j : Fin (k + 1), j ≠ j₀ → M i₀ j = 0 := by
      intro j hne
      simp only [M, Matrix.of_apply, hi₀]
      have h1 : u ≠ (edges j).1 := by
        intro heq
        have hadj : T.Adj u (edges j).2 := heq ▸ hmem j
        have h2 : (edges j).2 = w := hu_uniq _ hadj
        have hsym : s((edges j).1, (edges j).2) = s((edges j₀).1, (edges j₀).2) := by
          rw [← heq, h2, hj₀]
        exact hne (hinj j j₀ hsym)
      have h2 : u ≠ (edges j).2 := by
        intro heq
        have hadj : T.Adj u (edges j).1 := heq ▸ (hmem j).symm
        have h1' : (edges j).1 = w := hu_uniq _ hadj
        have hsym : s((edges j).1, (edges j).2) = s((edges j₀).1, (edges j₀).2) := by
          rw [h1', ← heq, Sym2.eq_swap, hj₀]
        exact hne (hinj j j₀ hsym)
      simp [h1, h2]
    have hrow_j₀ : (M i₀ j₀) ^ 2 = 1 := by
      simp only [M, Matrix.of_apply, hi₀]
      have hne12 : (edges j₀).1 ≠ (edges j₀).2 := T.ne_of_adj (hmem j₀)
      rcases Sym2.eq_iff.mp hj₀ with ⟨h1, _⟩ | ⟨_, h2⟩
      · rw [← h1]; simp [hne12]
      · rw [← h2]; simp [hne12.symm]
    rw [Matrix.det_succ_row M i₀]
    rw [Finset.sum_eq_single j₀]
    swap
    · intro j _ hne; rw [hrow_zero j hne, mul_zero, zero_mul]
    swap
    · intro h; exact absurd (Finset.mem_univ j₀) h
    let V' := {v : V // v ≠ u}
    let T' : SimpleGraph V' := T.induce {v : V | v ≠ u}
    have hV'card : Fintype.card V' = k + 1 := by
      have h1 : Fintype.card {v : V // v ≠ u} = Fintype.card V - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      change Fintype.card {v : V // v ≠ u} = k + 1
      omega
    have hT'_edge : ∀ j : Fin k, (edges (j₀.succAbove j)).1 ≠ u ∧ (edges (j₀.succAbove j)).2 ≠ u := by
      intro j
      have hne : j₀.succAbove j ≠ j₀ := Fin.succAbove_ne j₀ j
      constructor
      · intro h1
        have h2 := hu_uniq _ (h1 ▸ hmem (j₀.succAbove j))
        exact hne (hinj _ _ (by rw [h1, h2, hj₀]))
      · intro h2
        have h1 := hu_uniq _ (h2 ▸ (hmem (j₀.succAbove j)).symm)
        exact hne (hinj _ _ (by rw [h1, h2, Sym2.eq_swap, hj₀]))
    have hT'_tree : T'.IsTree := by
      rw [SimpleGraph.isTree_iff_connected_and_card]
      constructor
      · have : Nonempty V' := ⟨⟨r, hur.symm⟩⟩
        refine SimpleGraph.Connected.mk fun a b => ?_
        obtain ⟨p⟩ := hT.1 a.1 b.1
        let q := p.bypass
        have hq_not_u : ∀ {x y : V} (q : T.Walk x y), q.support.Nodup → x ≠ u → y ≠ u →
            ∀ z ∈ q.support, z ≠ u := by
          intro x y q
          induction q with
          | nil =>
            intro _ hx _ z hz
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
            exact hz ▸ hx
          | @cons x₁ x₂ x₃ hadj rest ihw =>
            intro hnodup hx₁ hx₃ z hz
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons, List.nodup_cons] at hz hnodup
            rcases hz with rfl | hzrest
            · exact hx₁
            · by_cases hx2 : x₂ = u
              · subst hx2
                cases rest with
                | nil => exact absurd rfl hx₃
                | @cons _ x₄ _ hadj2 rest2 =>
                  have hw1 : x₁ = w := hu_uniq x₁ hadj.symm
                  have hw4 : x₄ = w := hu_uniq x₄ hadj2
                  have hmem : x₁ ∈ (SimpleGraph.Walk.cons hadj2 rest2).support := by
                    simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
                    exact Or.inr (by rw [hw1, ← hw4]; exact rest2.start_mem_support)
                  exact absurd hmem hnodup.1
              · exact ihw hnodup.2 hx2 hx₃ z hzrest
        have lift : ∀ {x y : V} (w : T.Walk x y), (∀ z ∈ w.support, z ≠ u) →
            ∀ (hx : x ≠ u) (hy : y ≠ u), T'.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
          intro x y w
          induction w with
          | nil => intro _ hx hy; exact SimpleGraph.Reachable.refl _
          | @cons x₁ x₂ x₃ hadj rest ihw =>
            intro hsupp hx₁ hx₃
            have hx₂ : x₂ ≠ u := hsupp x₂ (by simp)
            have hstep : T'.Adj ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ := hadj
            exact hstep.reachable.trans (ihw (fun z hz => hsupp z (by simp [hz])) hx₂ hx₃)
        exact lift q (hq_not_u q p.bypass_isPath.support_nodup a.2 b.2) a.2 b.2
      · -- Count edges of T': biject with Fin k via j₀.succAbove
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hV'card]
        have hcard_e : Fintype.card T'.edgeSet = k := by
          have hb := Fintype.card_of_bijective (f := fun j : Fin k =>
            (⟨s(⟨(edges (j₀.succAbove j)).1, (hT'_edge j).1⟩,
                ⟨(edges (j₀.succAbove j)).2, (hT'_edge j).2⟩),
              hmem (j₀.succAbove j)⟩ : T'.edgeSet)) ⟨?_, ?_⟩
          · rw [← hb, Fintype.card_fin]
          · intro j₁ j₂ heq
            have h1 := congrArg Subtype.val heq
            have h2 : s((edges (j₀.succAbove j₁)).1, (edges (j₀.succAbove j₁)).2) =
                s((edges (j₀.succAbove j₂)).1, (edges (j₀.succAbove j₂)).2) := by
              rcases Sym2.eq_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val ha, congrArg Subtype.val hb⟩)
              · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val ha, congrArg Subtype.val hb⟩)
            exact Fin.succAbove_right_injective (hinj _ _ h2)
          · rintro ⟨e, he⟩
            induction e using Sym2.ind with
            | _ a b =>
              have hab : T.Adj a.1 b.1 := he
              obtain ⟨j, hj⟩ := hsurj s(a.1, b.1) (SimpleGraph.mem_edgeFinset.mpr hab)
              have hne : j ≠ j₀ := by
                intro hjj
                rw [hjj, hj₀] at hj
                rcases Sym2.eq_iff.mp hj with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact a.2 h1.symm
                · exact b.2 h1.symm
              obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hne
              refine ⟨j', Subtype.ext ?_⟩
              rcases Sym2.eq_iff.mp hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
              · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)
        rw [hcard_e]
    let vEnum' : Fin k ≃ {v : V' // v ≠ ⟨r, hur.symm⟩} :=
      { toFun := fun i =>
          have hne_u : (vEnum (i₀.succAbove i)).1 ≠ u := by
            intro h
            have h1 : vEnum (i₀.succAbove i) = ⟨u, hur⟩ := Subtype.ext h
            have h2 : i₀.succAbove i = i₀ := by
              apply vEnum.injective
              rw [h1, vEnum.apply_symm_apply]
            exact Fin.succAbove_ne i₀ i h2
          ⟨⟨(vEnum (i₀.succAbove i)).1, hne_u⟩, fun h => (vEnum (i₀.succAbove i)).2 (congrArg Subtype.val h)⟩
        invFun := fun x =>
          let j : Fin (k + 1) := vEnum.symm ⟨x.1.1, fun h => x.2 (Subtype.ext h)⟩
          have hne : j ≠ i₀ := by
            intro h
            have h1 := congrArg (fun t => (vEnum t).1) h
            simp only [j, hi₀, Equiv.apply_symm_apply] at h1
            exact x.1.2 h1
          (Fin.exists_succAbove_eq hne).choose
        left_inv := fun i => by
          dsimp only
          have hne : vEnum.symm ⟨(vEnum (i₀.succAbove i)).1, (vEnum (i₀.succAbove i)).2⟩ ≠ i₀ := by
            rw [Subtype.coe_eta, Equiv.symm_apply_apply]
            exact Fin.succAbove_ne i₀ i
          have hspec := (Fin.exists_succAbove_eq hne).choose_spec
          have hsimp : vEnum.symm ⟨(vEnum (i₀.succAbove i)).1, (vEnum (i₀.succAbove i)).2⟩ = i₀.succAbove i := by
            rw [Subtype.coe_eta, Equiv.symm_apply_apply]
          exact Fin.succAbove_right_injective (hspec.trans hsimp)
        right_inv := fun x => by
          dsimp only
          have hne : vEnum.symm ⟨x.1.1, fun h => x.2 (Subtype.ext h)⟩ ≠ i₀ := by
            intro h
            have h1 := congrArg (fun t => (vEnum t).1) h
            simp only [hi₀, Equiv.apply_symm_apply] at h1
            exact x.1.2 h1
          have hspec := (Fin.exists_succAbove_eq hne).choose_spec
          apply Subtype.ext
          apply Subtype.ext
          dsimp only
          rw [hspec]
          simp }
    let edges' : Fin k → V' × V' := fun j =>
      (⟨(edges (j₀.succAbove j)).1, (hT'_edge j).1⟩, ⟨(edges (j₀.succAbove j)).2, (hT'_edge j).2⟩)
    have hsub_eq : M.submatrix i₀.succAbove j₀.succAbove =
        Matrix.of fun i j : Fin k =>
          (if (vEnum' i).1 = (edges' j).1 then (1 : ℤ) else 0) -
          (if (vEnum' i).1 = (edges' j).2 then (1 : ℤ) else 0) := by
      ext i j
      simp only [Matrix.submatrix_apply, M, Matrix.of_apply, vEnum', edges', Equiv.coe_fn_mk]
      congr 1 <;> exact if_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩ rfl rfl
    have hih := ih T' ⟨r, hur.symm⟩ hV'card hT'_tree edges'
      (fun j => hmem (j₀.succAbove j))
      (fun j₁ j₂ h => by
        have h2 : s((edges (j₀.succAbove j₁)).1, (edges (j₀.succAbove j₁)).2) =
            s((edges (j₀.succAbove j₂)).1, (edges (j₀.succAbove j₂)).2) := by
          rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val ha, congrArg Subtype.val hb⟩)
          · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val ha, congrArg Subtype.val hb⟩)
        exact Fin.succAbove_right_injective (hinj _ _ h2))
      vEnum'
    rw [← hsub_eq] at hih
    have hsign_sq : ((-1 : ℤ) ^ (i₀.val + j₀.val)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    calc
      ((-1 : ℤ) ^ (i₀.val + j₀.val) * M i₀ j₀ * (M.submatrix i₀.succAbove j₀.succAbove).det) ^ 2
        = ((-1 : ℤ) ^ (i₀.val + j₀.val)) ^ 2 * (M i₀ j₀) ^ 2 *
            (M.submatrix i₀.succAbove j₀.succAbove).det ^ 2 := by ring
      _ = 1 * 1 * 1 := by rw [hsign_sq, hrow_j₀, hih]
      _ = 1 := by ring
private lemma nontree_inc_det_zero {k : ℕ} (S : Finset (Fin (k + 1) × Fin (k + 1)))
    (hlt : ∀ p ∈ S, p.1 < p.2) (hcard : S.card = k)
    (hnot : ¬ (graphOfOriented S).IsTree) (f : Fin k → Fin (k + 1) × Fin (k + 1))
    (hf : ∀ j, f j ∈ S) :
    (Matrix.of fun i j : Fin k => incEntry i (f j)).det = 0 := by
  classical
  have hnotconn : ¬ (graphOfOriented S).Connected := by
    intro hconn
    apply hnot
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hc := graphOfOriented_edgeFinset_card S hlt
    have hc2 : Fintype.card (graphOfOriented S).edgeSet = (graphOfOriented S).edgeFinset.card :=
      (Set.toFinset_card _).symm
    omega
  have hex : ∃ v : Fin (k + 1), ¬ (graphOfOriented S).Reachable (Fin.last k) v := by
    by_contra hall
    push Not at hall
    apply hnotconn
    exact SimpleGraph.Connected.mk fun u v => (hall u).symm.trans (hall v)
  obtain ⟨v₀, hv₀⟩ := hex
  have hv₀_ne : v₀ ≠ Fin.last k := fun h => hv₀ (h ▸ SimpleGraph.Reachable.refl _)
  let w : Fin k → ℤ := fun i => if (graphOfOriented S).Reachable (Fin.last k) i.castSucc then 0 else 1
  have hw_ne : w ≠ 0 := by
    intro h
    let i₀ : Fin k := ⟨v₀.val, by have := v₀.isLt; have : v₀.val ≠ k := fun he => hv₀_ne (Fin.ext he); omega⟩
    have hval := congrFun h i₀
    have hcast : i₀.castSucc = v₀ := Fin.ext rfl
    simp [w, hcast, hv₀] at hval
  set M := Matrix.of fun i j : Fin k => incEntry i (f j)
  have hmul : Mᵀ.mulVec w = 0 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply, Pi.zero_apply]
    have hfj : f j ∈ S := hf j
    have hadj : (graphOfOriented S).Adj (f j).1 (f j).2 := ⟨ne_of_lt (hlt _ hfj), Or.inl hfj⟩
    have hiff : (graphOfOriented S).Reachable (Fin.last k) (f j).1 ↔
        (graphOfOriented S).Reachable (Fin.last k) (f j).2 :=
      ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
    have hsum : ∀ u : Fin (k + 1),
        (∑ i : Fin k, (if i.castSucc = u then (1 : ℤ) else 0) * w i) =
        if (graphOfOriented S).Reachable (Fin.last k) u then 0 else 1 := by
      intro u
      by_cases hu : u = Fin.last k
      · subst hu
        have hzero : ∀ i : Fin k, i.castSucc ≠ Fin.last k := fun i => Fin.castSucc_ne_last i
        simp [hzero]
      · let i₀ : Fin k := ⟨u.val, by have := u.isLt; have : u.val ≠ k := fun he => hu (Fin.ext he); omega⟩
        have hi₀ : i₀.castSucc = u := Fin.ext rfl
        rw [Finset.sum_eq_single i₀]
        · simp [hi₀, w]
        · intro i _ hne
          have : i.castSucc ≠ u := fun h => hne (Fin.castSucc_injective k (h.trans hi₀.symm))
          simp [this]
        · intro h; exact absurd (Finset.mem_univ i₀) h
    have hexp : ∑ i : Fin k, incEntry i (f j) * w i =
        (∑ i : Fin k, (if i.castSucc = (f j).1 then (1 : ℤ) else 0) * w i) -
        (∑ i : Fin k, (if i.castSucc = (f j).2 then (1 : ℤ) else 0) * w i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by unfold incEntry; ring
    rw [hexp, hsum, hsum]
    by_cases hr : (graphOfOriented S).Reachable (Fin.last k) (f j).1
    · simp [hr, hiff.mp hr]
    · simp [hr, mt hiff.mpr hr]
  have hdetT : Mᵀ.det = 0 := by
    by_contra hne
    have h0 := Matrix.eq_zero_of_mulVec_eq_zero hne hmul
    exact hw_ne h0
  rwa [Matrix.det_transpose] at hdetT
private theorem spanningTrees_fin0 (G : SimpleGraph (Fin 0)) : spanningTrees G = 0 := by
  classical
  have hempty : IsEmpty {H : SimpleGraph (Fin 0) // H ≤ G ∧ H.IsTree} :=
    ⟨fun ⟨_, _, hT⟩ => IsEmpty.elim inferInstance hT.1.nonempty.some⟩
  rw [spanningTrees, Nat.card_eq_fintype_card, Fintype.card_eq_zero]
private theorem spanningTrees_eq_cofactorDet {k : ℕ} (G : SimpleGraph (Fin (k + 1)))
    [DecidableRel G.Adj] :
    (spanningTrees G : ℤ) = (lapMinor G).det := by
  classical
  let OE := orientedEdges G
  let m := OE.card
  let enum : Fin m ≃ OE := (Fintype.equivFinOfCardEq (Fintype.card_coe OE)).symm
  let B : Matrix (Fin k) (Fin m) ℤ := Matrix.of fun i e => incEntry i (enum e).1
  rw [lapMinor_eq_inc_mul_transpose G enum, det_mul_transpose_eq_sum_powersetCard B]
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
      (if hS : S.card = k then (B.submatrix id (S.orderEmbOfFin hS)).det ^ 2 else 0) =
      if (graphOfOriented (S.image fun e => (enum e).1)).IsTree then (1 : ℤ) else 0 := by
    intro S hSmem
    have hS : S.card = k := (Finset.mem_powersetCard.mp hSmem).2
    rw [dif_pos hS]
    set Tset : Finset (Fin (k + 1) × Fin (k + 1)) := S.image fun e => (enum e).1
    have hinj_enum : Function.Injective (fun e : Fin m => (enum e).1) :=
      Subtype.val_injective.comp enum.injective
    have hTset_card : Tset.card = k := by
      rw [Finset.card_image_of_injective _ hinj_enum, hS]
    have hTset_lt : ∀ p ∈ Tset, p.1 < p.2 := by
      intro p hp
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hp
      exact (Finset.mem_filter.mp (enum e).2).2.1
    by_cases hT : (graphOfOriented Tset).IsTree
    · rw [if_pos hT]
      let edges : Fin k → Fin (k + 1) × Fin (k + 1) := fun j => (enum (S.orderEmbOfFin hS j)).1
      let vEnum : Fin k ≃ {v : Fin (k + 1) // v ≠ Fin.last k} :=
        { toFun := fun i => ⟨i.castSucc, Fin.castSucc_ne_last i⟩
          invFun := fun v => ⟨v.1.val, by have := v.1.isLt; have : v.1.val ≠ k := fun h => v.2 (Fin.ext h); omega⟩
          left_inv := fun i => Fin.ext rfl
          right_inv := fun v => Subtype.ext (Fin.ext rfl) }
      have hmat : B.submatrix id (S.orderEmbOfFin hS) =
          Matrix.of fun i j : Fin k =>
            (if (vEnum i).1 = (edges j).1 then (1 : ℤ) else 0) -
            (if (vEnum i).1 = (edges j).2 then (1 : ℤ) else 0) := by
        ext i j; rfl
      rw [hmat]
      refine tree_inc_det_sq (graphOfOriented Tset) (Fin.last k) (Fintype.card_fin _) hT edges
        (fun j => ?_) (fun j₁ j₂ heq => ?_) vEnum
      · have hm : edges j ∈ Tset := Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem S hS j)
        exact ⟨ne_of_lt (hTset_lt _ hm), Or.inl hm⟩
      · have hm1 : edges j₁ ∈ Tset := Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem S hS j₁)
        have hm2 : edges j₂ ∈ Tset := Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem S hS j₂)
        have hp : edges j₁ = edges j₂ := by
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Prod.ext h1 h2
          · have hlt1 := hTset_lt _ hm1
            have hlt2 := hTset_lt _ hm2
            rw [h1, h2] at hlt1
            exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)
        exact (S.orderEmbOfFin hS).injective (hinj_enum hp)
    · rw [if_neg hT]
      have h0 := nontree_inc_det_zero Tset hTset_lt hTset_card hT
        (fun j => (enum (S.orderEmbOfFin hS j)).1)
        (fun j => Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem S hS j))
      have hmat : B.submatrix id (S.orderEmbOfFin hS) =
          Matrix.of fun i j : Fin k => incEntry i (enum (S.orderEmbOfFin hS j)).1 := by
        ext i j; rfl
      rw [hmat, h0, zero_pow (by decide : 2 ≠ 0)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
  norm_cast
  unfold spanningTrees
  rw [Nat.card_eq_fintype_card]
  let Trees := ((Finset.univ : Finset (Fin m)).powersetCard k).filter
    fun S => (graphOfOriented (S.image fun e => (enum e).1)).IsTree
  change Fintype.card {H : SimpleGraph (Fin (k + 1)) // H ≤ G ∧ H.IsTree} = Trees.card
  rw [← Fintype.card_coe Trees]
  symm
  refine Fintype.card_of_bijective (f := fun S : Trees =>
    (⟨graphOfOriented (S.1.image fun e => (enum e).1), ?_, (Finset.mem_filter.mp S.2).2⟩ :
      {H : SimpleGraph (Fin (k + 1)) // H ≤ G ∧ H.IsTree})) ⟨?_, ?_⟩
  · intro u v huv
    rcases huv.2 with h | h
    · obtain ⟨e, _, he⟩ := Finset.mem_image.mp h
      have hmem := (Finset.mem_filter.mp (enum e).2).2.2
      rw [he] at hmem; exact hmem
    · obtain ⟨e, _, he⟩ := Finset.mem_image.mp h
      have hmem := (Finset.mem_filter.mp (enum e).2).2.2
      rw [he] at hmem; exact hmem.symm
  · intro S₁ S₂ heq
    have hG : graphOfOriented (S₁.1.image fun e => (enum e).1) =
        graphOfOriented (S₂.1.image fun e => (enum e).1) := congrArg Subtype.val heq
    apply Subtype.ext
    ext e
    have hlt : (enum e).1.1 < (enum e).1.2 := (Finset.mem_filter.mp (enum e).2).2.1
    have hiff : e ∈ S₁.1 ↔ (graphOfOriented (S₁.1.image fun e => (enum e).1)).Adj (enum e).1.1 (enum e).1.2 := by
      constructor
      · intro he
        exact ⟨ne_of_lt hlt, Or.inl (Finset.mem_image_of_mem _ he)⟩
      · rintro ⟨_, h | h⟩
        · obtain ⟨e', he', hval⟩ := Finset.mem_image.mp h
          have : e' = e := enum.injective (Subtype.ext hval)
          exact this ▸ he'
        · obtain ⟨e', _, hval⟩ := Finset.mem_image.mp h
          have hlt' := (Finset.mem_filter.mp (enum e').2).2.1
          have h1 : (enum e').1.1 = (enum e).1.2 := congrArg Prod.fst hval
          have h2 : (enum e').1.2 = (enum e).1.1 := congrArg Prod.snd hval
          rw [h1, h2] at hlt'
          exact absurd (lt_trans hlt hlt') (lt_irrefl _)
    have hiff2 : e ∈ S₂.1 ↔ (graphOfOriented (S₂.1.image fun e => (enum e).1)).Adj (enum e).1.1 (enum e).1.2 := by
      constructor
      · intro he
        exact ⟨ne_of_lt hlt, Or.inl (Finset.mem_image_of_mem _ he)⟩
      · rintro ⟨_, h | h⟩
        · obtain ⟨e', he', hval⟩ := Finset.mem_image.mp h
          have : e' = e := enum.injective (Subtype.ext hval)
          exact this ▸ he'
        · obtain ⟨e', _, hval⟩ := Finset.mem_image.mp h
          have hlt' := (Finset.mem_filter.mp (enum e').2).2.1
          have h1 : (enum e').1.1 = (enum e).1.2 := congrArg Prod.fst hval
          have h2 : (enum e').1.2 = (enum e).1.1 := congrArg Prod.snd hval
          rw [h1, h2] at hlt'
          exact absurd (lt_trans hlt hlt') (lt_irrefl _)
    rw [hiff, hG, ← hiff2]
  · rintro ⟨H, hHG, hHT⟩
    let S : Finset (Fin m) := Finset.univ.filter fun e => H.Adj (enum e).1.1 (enum e).1.2
    have himg_eq : graphOfOriented (S.image fun e => (enum e).1) = H := by
      ext u v
      constructor
      · rintro ⟨_, h | h⟩
        · obtain ⟨e, he, hval⟩ := Finset.mem_image.mp h
          have hadj := (Finset.mem_filter.mp he).2
          rw [hval] at hadj; exact hadj
        · obtain ⟨e, he, hval⟩ := Finset.mem_image.mp h
          have hadj := (Finset.mem_filter.mp he).2
          rw [hval] at hadj; exact hadj.symm
      · intro huv
        rcases lt_trichotomy u v with hlt | heq | hgt
        · have hmem : (u, v) ∈ OE := by simp [OE, orientedEdges, hlt, hHG huv]
          let e := enum.symm ⟨(u, v), hmem⟩
          have heval : (enum e).1 = (u, v) := congrArg Subtype.val (enum.apply_symm_apply _)
          refine ⟨ne_of_lt hlt, Or.inl (Finset.mem_image.mpr ⟨e, ?_, heval⟩)⟩
          simp [S, heval, huv]
        · exact absurd heq (H.ne_of_adj huv)
        · have hmem : (v, u) ∈ OE := by simp [OE, orientedEdges, hgt, hHG huv.symm]
          let e := enum.symm ⟨(v, u), hmem⟩
          have heval : (enum e).1 = (v, u) := congrArg Subtype.val (enum.apply_symm_apply _)
          refine ⟨ne_of_gt hgt, Or.inr (Finset.mem_image.mpr ⟨e, ?_, heval⟩)⟩
          simp [S, heval, huv.symm]
    have hScard : S.card = k := by
      have hTlt : ∀ p ∈ S.image (fun e => (enum e).1), p.1 < p.2 := by
        intro p hp
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hp
        exact (Finset.mem_filter.mp (enum e).2).2.1
      have hc1 := graphOfOriented_edgeFinset_card (S.image fun e => (enum e).1) hTlt
      rw [himg_eq] at hc1
      have hc2 := hHT.card_edgeFinset
      rw [Fintype.card_fin] at hc2
      have hc3 : (S.image fun e => (enum e).1).card = S.card :=
        Finset.card_image_of_injective _ (Subtype.val_injective.comp enum.injective)
      omega
    refine ⟨⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩,
      himg_eq.symm ▸ hHT⟩⟩, Subtype.ext himg_eq⟩
end Kirchhoff
section Berkowitz
private def trailSub {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) (s : ℕ) (hs : s ≤ r) :
    Matrix (Fin s) (Fin s) ℤ :=
  Matrix.of fun i j => M ⟨r - s + i.val, by omega⟩ ⟨r - s + j.val, by omega⟩
private def bSV {s : ℕ} (a : ℤ) (R C : Fin s → ℤ) (Ms : Matrix (Fin s) (Fin s) ℤ) :
    ℕ → ℤ
  | 0 => 1
  | 1 => -a
  | k + 2 => - ∑ j : Fin s, R j * ((Ms ^ k).mulVec C) j
private def bCf {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) :
    (s : ℕ) → s ≤ r → ℕ → ℤ
  | 0, _, d => if d = 0 then 1 else 0
  | s + 1, hs, d =>
    let idx : Fin r := ⟨r - (s + 1), by omega⟩
    let a : ℤ := M idx idx
    let R : Fin s → ℤ := fun j => M idx ⟨r - s + j.val, by omega⟩
    let C : Fin s → ℤ := fun i => M ⟨r - s + i.val, by omega⟩ idx
    let Ms := trailSub M s (by omega)
    let c := bSV a R C Ms
    let prev := bCf M s (by omega)
    ∑ j ∈ Finset.range (d + 1), c j * prev (d - j)
private noncomputable def psMat {s : ℕ} (M : Matrix (Fin s) (Fin s) ℤ) :
    Matrix (Fin s) (Fin s) (PowerSeries ℤ) :=
  1 - (PowerSeries.X : PowerSeries ℤ) • M.map PowerSeries.C
private noncomputable def geomSeriesMat {s : ℕ} (M : Matrix (Fin s) (Fin s) ℤ) :
    Matrix (Fin s) (Fin s) (PowerSeries ℤ) :=
  Matrix.of fun i j => PowerSeries.mk fun k => (M ^ k) i j
private lemma psMat_mul_geomSeriesMat {s : ℕ} (M : Matrix (Fin s) (Fin s) ℤ) :
    psMat M * geomSeriesMat M = 1 := by
  rw [psMat, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  ext i j k
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply,
    geomSeriesMat, Matrix.of_apply, map_sub, smul_eq_mul]
  cases k with
  | zero =>
    simp only [PowerSeries.coeff_zero_X_mul, sub_zero, PowerSeries.coeff_mk, pow_zero]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  | succ k =>
    have h1 : PowerSeries.coeff (k + 1) ((PowerSeries.X : PowerSeries ℤ) *
        ∑ l : Fin s, PowerSeries.C (M i l) * PowerSeries.mk (fun n => (M ^ n) l j)) =
        ∑ l : Fin s, M i l * (M ^ k) l j := by
      rw [PowerSeries.coeff_succ_X_mul, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    have h2 : ∑ l : Fin s, M i l * (M ^ k) l j = (M ^ (k + 1)) i j := by
      rw [pow_succ', Matrix.mul_apply]
    have h3 : (PowerSeries.coeff (k + 1)) ((1 : Matrix (Fin s) (Fin s) (PowerSeries ℤ)) i j) = 0 := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij, PowerSeries.coeff_one]
    rw [PowerSeries.coeff_mk, h1, h2, sub_self, h3]
private lemma berkStep_powerSeries {s : ℕ} (a : ℤ) (R C : Fin s → ℤ)
    (Ms : Matrix (Fin s) (Fin s) ℤ) :
    let Mbig : Matrix (Fin 1 ⊕ Fin s) (Fin 1 ⊕ Fin s) ℤ :=
      Matrix.fromBlocks (Matrix.of fun _ _ => a) (Matrix.of fun _ j => R j)
        (Matrix.of fun i _ => C i) Ms
    (1 - (PowerSeries.X : PowerSeries ℤ) • Mbig.map PowerSeries.C).det =
      (PowerSeries.mk (bSV a R C Ms)) * (psMat Ms).det := by
  intro Mbig
  let Q := geomSeriesMat Ms
  let Cmat : Matrix (Fin s) (Fin 1) (PowerSeries ℤ) :=
    Matrix.of fun i _ => PowerSeries.X * PowerSeries.C (C i)
  let Rmat : Matrix (Fin 1) (Fin s) (PowerSeries ℤ) :=
    Matrix.of fun _ j => PowerSeries.X * PowerSeries.C (R j)
  let Amat : Matrix (Fin 1) (Fin 1) (PowerSeries ℤ) :=
    Matrix.of fun _ _ => 1 - PowerSeries.X * PowerSeries.C a
  have hLHS : 1 - (PowerSeries.X : PowerSeries ℤ) • Mbig.map PowerSeries.C =
      Matrix.fromBlocks Amat (-Rmat) (-Cmat) (psMat Ms) := by
    ext (i | i) (j | j)
    · fin_cases i; fin_cases j
      simp [Mbig, Amat]
    · simp [Mbig, Rmat]
    · simp [Mbig, Cmat]
    · simp [Mbig, psMat, Matrix.one_apply]
  let U : Matrix (Fin 1 ⊕ Fin s) (Fin 1 ⊕ Fin s) (PowerSeries ℤ) :=
    Matrix.fromBlocks 1 0 (Q * Cmat) 1
  have hdetU : U.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  have hmul : (1 - (PowerSeries.X : PowerSeries ℤ) • Mbig.map PowerSeries.C) * U =
      Matrix.fromBlocks (Amat - Rmat * (Q * Cmat)) (-Rmat) 0 (psMat Ms) := by
    rw [hLHS]
    simp only [U, Matrix.fromBlocks_multiply]
    congr 1
    · simp [sub_eq_add_neg]
    · simp
    · simp only [Matrix.mul_one, ← Matrix.mul_assoc]
      change -Cmat + (psMat Ms * geomSeriesMat Ms) * Cmat = 0
      rw [psMat_mul_geomSeriesMat, Matrix.one_mul, neg_add_cancel]
    · simp
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, hdetU, mul_one, Matrix.det_fromBlocks_zero₂₁] at hdet
  rw [hdet]
  congr 1
  rw [Matrix.det_unique]
  apply PowerSeries.ext
  intro k
  simp only [Amat, Rmat, Cmat, Q, geomSeriesMat, Matrix.sub_apply, Matrix.of_apply,
    Matrix.mul_apply, PowerSeries.coeff_mk, map_sub]
  cases k with
  | zero =>
    simp [bSV, PowerSeries.coeff_one, PowerSeries.coeff_zero_X_mul]
  | succ k =>
    cases k with
    | zero =>
      simp only [bSV, PowerSeries.coeff_one, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_C, ite_true]
      have hsum0 : PowerSeries.coeff 1
          (∑ j : Fin s, (PowerSeries.X : PowerSeries ℤ) * PowerSeries.C (R j) *
            ∑ l : Fin s, PowerSeries.mk (fun n => (Ms ^ n) j l) * (PowerSeries.X * PowerSeries.C (C l))) = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hmulX : (PowerSeries.X : PowerSeries ℤ) * PowerSeries.C (R j) *
            (∑ l : Fin s, PowerSeries.mk (fun n => (Ms ^ n) j l) * (PowerSeries.X * PowerSeries.C (C l))) =
            PowerSeries.X * (PowerSeries.X *
              ∑ l : Fin s, PowerSeries.C (R j) * PowerSeries.mk (fun n => (Ms ^ n) j l) * PowerSeries.C (C l)) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
        rw [hmulX, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
      rw [hsum0]
      simp
    | succ k =>
      have h1 : PowerSeries.coeff (k + 2) (1 : PowerSeries ℤ) = 0 := by
        simp [PowerSeries.coeff_one]
      have h2 : PowerSeries.coeff (k + 2) ((PowerSeries.X : PowerSeries ℤ) * PowerSeries.C a) = 0 := by
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C]
        simp
      change PowerSeries.coeff (k + 2) (1 : PowerSeries ℤ) -
          PowerSeries.coeff (k + 2) ((PowerSeries.X : PowerSeries ℤ) * PowerSeries.C a) -
          PowerSeries.coeff (k + 2)
            (∑ j : Fin s, (PowerSeries.X : PowerSeries ℤ) * PowerSeries.C (R j) *
              ∑ l : Fin s, PowerSeries.mk (fun n => (Ms ^ n) j l) * (PowerSeries.X * PowerSeries.C (C l))) =
          bSV a R C Ms (k + 2)
      rw [h1, h2, sub_zero, zero_sub]
      simp only [bSV]
      congr 1
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmulX : (PowerSeries.X : PowerSeries ℤ) * PowerSeries.C (R j) *
          (∑ l : Fin s, PowerSeries.mk (fun n => (Ms ^ n) j l) * (PowerSeries.X * PowerSeries.C (C l))) =
          PowerSeries.X * (PowerSeries.X *
            ∑ l : Fin s, PowerSeries.C (R j) * PowerSeries.mk (fun n => (Ms ^ n) j l) * PowerSeries.C (C l)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hmulX, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, map_sum, Matrix.mulVec,
        dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_comm (PowerSeries.C (R j) * _), PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_mk]
      ring
private lemma coeff_psMat_det_eq_berkCoeffs {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ)
    (s : ℕ) (hs : s ≤ r) (d : ℕ) :
    PowerSeries.coeff d (psMat (trailSub M s hs)).det = bCf M s hs d := by
  induction s generalizing d with
  | zero =>
    have hdet : (psMat (trailSub M 0 hs)).det = 1 := Matrix.det_isEmpty
    rw [hdet, bCf]
    by_cases hd : d = 0 <;> simp [PowerSeries.coeff_one, hd]
  | succ s ih =>
    let idx : Fin r := ⟨r - (s + 1), by omega⟩
    let a : ℤ := M idx idx
    let R : Fin s → ℤ := fun j => M idx ⟨r - s + j.val, by omega⟩
    let C : Fin s → ℤ := fun i => M ⟨r - s + i.val, by omega⟩ idx
    let Ms := trailSub M s (by omega)
    let Mbig : Matrix (Fin 1 ⊕ Fin s) (Fin 1 ⊕ Fin s) ℤ :=
      Matrix.fromBlocks (Matrix.of fun _ _ => a) (Matrix.of fun _ j => R j)
        (Matrix.of fun i _ => C i) Ms
    let e : Fin 1 ⊕ Fin s ≃ Fin (s + 1) :=
      { toFun := Sum.elim (fun _ => 0) Fin.succ
        invFun := fun i => if h : i.val = 0 then Sum.inl 0 else Sum.inr ⟨i.val - 1, by omega⟩
        left_inv := by
          rintro (i | i)
          · fin_cases i; rfl
          · simp
        right_inv := by
          intro i
          by_cases h : i.val = 0
          · simp [h, Fin.ext_iff]
          · simp [h, Fin.ext_iff]; omega }
    have hreidx : (psMat (trailSub M (s + 1) hs)).submatrix e e =
        1 - (PowerSeries.X : PowerSeries ℤ) • Mbig.map PowerSeries.C := by
      ext (i | i) (j | j)
      · fin_cases i; fin_cases j
        simp [psMat, trailSub, Mbig, e, a, idx]
      · fin_cases i
        have hne : (0 : Fin (s + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
        have hidx : (⟨r - (s + 1) + j.succ.val, by omega⟩ : Fin r) = ⟨r - s + j.val, by omega⟩ := by
          ext; simp only [Fin.val_succ]; omega
        simp only [Matrix.submatrix_apply, psMat, Matrix.sub_apply, Matrix.one_apply,
          Matrix.smul_apply, Matrix.map_apply, trailSub, Matrix.of_apply, e, Equiv.coe_fn_mk,
          Sum.elim_inl, Sum.elim_inr, hne, ite_false, Mbig, Matrix.fromBlocks_apply₁₂, R, idx]
        simp only [Fin.val_zero, add_zero, hidx]
        simp
      · fin_cases j
        have hne : i.succ ≠ (0 : Fin (s + 1)) := Fin.succ_ne_zero i
        have hidx : (⟨r - (s + 1) + i.succ.val, by omega⟩ : Fin r) = ⟨r - s + i.val, by omega⟩ := by
          ext; simp only [Fin.val_succ]; omega
        simp only [Matrix.submatrix_apply, psMat, Matrix.sub_apply, Matrix.one_apply,
          Matrix.smul_apply, Matrix.map_apply, trailSub, Matrix.of_apply, e, Equiv.coe_fn_mk,
          Sum.elim_inl, Sum.elim_inr, hne, ite_false, Mbig, Matrix.fromBlocks_apply₂₁, C, idx]
        simp only [Fin.val_zero, add_zero, hidx]
        simp
      · have hidx1 : (⟨r - (s + 1) + i.succ.val, by omega⟩ : Fin r) = ⟨r - s + i.val, by omega⟩ := by
          ext; simp only [Fin.val_succ]; omega
        have hidx2 : (⟨r - (s + 1) + j.succ.val, by omega⟩ : Fin r) = ⟨r - s + j.val, by omega⟩ := by
          ext; simp only [Fin.val_succ]; omega
        simp only [Matrix.submatrix_apply, psMat, Matrix.sub_apply, Matrix.one_apply,
          Matrix.smul_apply, Matrix.map_apply, trailSub, Matrix.of_apply, e, Equiv.coe_fn_mk,
          Sum.elim_inr, Fin.succ_inj, Mbig, Matrix.fromBlocks_apply₂₂, Ms, hidx1, hidx2]
        by_cases hij : i = j <;> simp [hij]
    have hdet_eq : (psMat (trailSub M (s + 1) hs)).det =
        (PowerSeries.mk (bSV a R C Ms)) * (psMat Ms).det := by
      have hr : (Matrix.reindex e.symm e.symm (psMat (trailSub M (s + 1) hs))).det =
          (psMat (trailSub M (s + 1) hs)).det := Matrix.det_reindex_self e.symm _
      rw [← hr]
      change ((psMat (trailSub M (s + 1) hs)).submatrix e e).det = _
      rw [hreidx]
      exact berkStep_powerSeries a R C Ms
    rw [hdet_eq, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a₁ a₂ => PowerSeries.coeff a₁ (PowerSeries.mk (bSV a R C Ms)) *
          PowerSeries.coeff a₂ (psMat Ms).det)]
    simp only [bCf, PowerSeries.coeff_mk]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih (by omega) (d - j)]
private lemma coeff_top_psMat_det {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) :
    PowerSeries.coeff r (psMat M).det = (-1 : ℤ) ^ r * M.det := by
  have hprod : ∀ (f g : Fin r → ℤ),
      PowerSeries.coeff r (∏ i : Fin r, (PowerSeries.C (f i) - PowerSeries.X * PowerSeries.C (g i))) =
        (-1 : ℤ) ^ r * ∏ i : Fin r, g i := by
    intro f g
    have hgen : ∀ (n : ℕ) (f g : Fin n → ℤ),
        (∀ d, n < d → PowerSeries.coeff d
          (∏ i : Fin n, (PowerSeries.C (f i) - PowerSeries.X * PowerSeries.C (g i))) = 0) ∧
        PowerSeries.coeff n
          (∏ i : Fin n, (PowerSeries.C (f i) - PowerSeries.X * PowerSeries.C (g i))) =
          (-1 : ℤ) ^ n * ∏ i : Fin n, g i := by
      intro n
      induction n with
      | zero =>
        intro f g
        refine ⟨fun d hd => ?_, by simp [PowerSeries.coeff_one]⟩
        simp [PowerSeries.coeff_one, Nat.ne_of_gt hd]
      | succ n ih =>
        intro f g
        obtain ⟨hgt, htop⟩ := ih (fun i => f i.castSucc) (fun i => g i.castSucc)
        set P := ∏ i : Fin n, (PowerSeries.C (f i.castSucc) - PowerSeries.X * PowerSeries.C (g i.castSucc))
        have hfac : (∏ i : Fin (n + 1), (PowerSeries.C (f i) - PowerSeries.X * PowerSeries.C (g i))) =
            P * (PowerSeries.C (f (Fin.last n)) - PowerSeries.X * PowerSeries.C (g (Fin.last n))) :=
          Fin.prod_univ_castSucc _
        rw [hfac, mul_sub]
        constructor
        · intro d hd
          rw [map_sub]
          have hd1 : n < d := by omega
          have h1 : PowerSeries.coeff d (P * PowerSeries.C (f (Fin.last n))) = 0 := by
            rw [mul_comm, PowerSeries.coeff_C_mul, hgt d hd1, mul_zero]
          have h2 : PowerSeries.coeff d (P * (PowerSeries.X * PowerSeries.C (g (Fin.last n)))) = 0 := by
            rcases d with _ | d
            · omega
            · rw [← mul_assoc, mul_comm P PowerSeries.X, mul_assoc, PowerSeries.coeff_succ_X_mul,
                mul_comm, PowerSeries.coeff_C_mul, hgt d (by omega), mul_zero]
          rw [h1, h2, sub_zero]
        · rw [map_sub]
          have h1 : PowerSeries.coeff (n + 1) (P * PowerSeries.C (f (Fin.last n))) = 0 := by
            rw [mul_comm, PowerSeries.coeff_C_mul, hgt (n + 1) (Nat.lt_succ_self n), mul_zero]
          have h2 : PowerSeries.coeff (n + 1) (P * (PowerSeries.X * PowerSeries.C (g (Fin.last n)))) =
              g (Fin.last n) * ((-1 : ℤ) ^ n * ∏ i : Fin n, g i.castSucc) := by
            rw [← mul_assoc, mul_comm P PowerSeries.X, mul_assoc, PowerSeries.coeff_succ_X_mul,
              mul_comm, PowerSeries.coeff_C_mul, htop]
          rw [h1, h2, Fin.prod_univ_castSucc, pow_succ]
          ring
    exact (hgen r f g).2
  rw [Matrix.det_apply, map_sum, Matrix.det_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
  have hcast : ((Equiv.Perm.sign σ : ℤ) : PowerSeries ℤ) = PowerSeries.C (Equiv.Perm.sign σ : ℤ) := by
    simp
  rw [hcast, PowerSeries.coeff_C_mul]
  have heq : (∏ i : Fin r, psMat M (σ i) i) =
      ∏ i : Fin r, (PowerSeries.C (if σ i = i then (1 : ℤ) else 0) -
        PowerSeries.X * PowerSeries.C (M (σ i) i)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h : σ i = i <;> simp [psMat, h]
  rw [heq, hprod]
  change (Equiv.Perm.sign σ : ℤ) * ((-1 : ℤ) ^ r * ∏ i : Fin r, M (σ i) i) =
    (-1 : ℤ) ^ r * ((Equiv.Perm.sign σ : ℤ) * ∏ i : Fin r, M (σ i) i)
  ring
private lemma det_eq_berkCoeffs {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) :
    M.det = (-1 : ℤ) ^ r * bCf M r le_rfl r := by
  have hsub : trailSub M r le_rfl = M := by
    ext i j
    simp [trailSub]
  have h1 := coeff_psMat_det_eq_berkCoeffs M r le_rfl r
  rw [hsub, coeff_top_psMat_det] at h1
  have hsq : ((-1 : ℤ) ^ r) * ((-1 : ℤ) ^ r) = 1 := by
    rw [← sq, ← pow_mul, mul_comm, pow_mul]; norm_num
  rw [← h1, ← mul_assoc, hsq, one_mul]
private def leadSub {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) (s : ℕ) (hs : s ≤ r) :
    Matrix (Fin s) (Fin s) ℤ :=
  Matrix.of fun i j => M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
private def lBC {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) :
    (s : ℕ) → s ≤ r → ℕ → ℤ
  | 0, _, d => if d = 0 then 1 else 0
  | s + 1, hs, d =>
    let idx : Fin r := ⟨s, by omega⟩
    let a : ℤ := M idx idx
    let R : Fin s → ℤ := fun j => M idx ⟨j.val, by omega⟩
    let C : Fin s → ℤ := fun i => M ⟨i.val, by omega⟩ idx
    let Ms := leadSub M s (by omega)
    let c := bSV a R C Ms
    let prev := lBC M s (by omega)
    ∑ j ∈ Finset.range (d + 1), c j * prev (d - j)
private lemma coeff_psMat_leadSub_eq_leadBerk {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ)
    (s : ℕ) (hs : s ≤ r) (d : ℕ) :
    PowerSeries.coeff d (psMat (leadSub M s hs)).det = lBC M s hs d := by
  induction s generalizing d with
  | zero =>
    have hdet : (psMat (leadSub M 0 hs)).det = 1 := Matrix.det_isEmpty
    rw [hdet, lBC]
    by_cases hd : d = 0 <;> simp [PowerSeries.coeff_one, hd]
  | succ s ih =>
    let idx : Fin r := ⟨s, by omega⟩
    let a : ℤ := M idx idx
    let R : Fin s → ℤ := fun j => M idx ⟨j.val, by omega⟩
    let C : Fin s → ℤ := fun i => M ⟨i.val, by omega⟩ idx
    let Ms := leadSub M s (by omega)
    let Mbig : Matrix (Fin 1 ⊕ Fin s) (Fin 1 ⊕ Fin s) ℤ :=
      Matrix.fromBlocks (Matrix.of fun _ _ => a) (Matrix.of fun _ j => R j)
        (Matrix.of fun i _ => C i) Ms
    let e : Fin 1 ⊕ Fin s ≃ Fin (s + 1) :=
      { toFun := Sum.elim (fun _ => Fin.last s) Fin.castSucc
        invFun := fun i => if h : i.val = s then Sum.inl 0 else Sum.inr ⟨i.val, by omega⟩
        left_inv := by
          rintro (i | i)
          · fin_cases i; simp
          · have hlt : i.val ≠ s := Nat.ne_of_lt i.isLt
            simp [hlt]
        right_inv := by
          intro i
          by_cases h : i.val = s
          · simp [h, Fin.ext_iff]
          · simp [h] }
    have hreidx : (psMat (leadSub M (s + 1) hs)).submatrix e e =
        1 - (PowerSeries.X : PowerSeries ℤ) • Mbig.map PowerSeries.C := by
      ext (i | i) (j | j)
      · fin_cases i; fin_cases j
        simp [psMat, leadSub, Mbig, e, a, idx]
      · fin_cases i
        have hne : Fin.last s ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
        simp only [Matrix.submatrix_apply, psMat, Matrix.sub_apply, Matrix.one_apply,
          Matrix.smul_apply, Matrix.map_apply, leadSub, Matrix.of_apply, e, Equiv.coe_fn_mk,
          Sum.elim_inl, Sum.elim_inr, hne, ite_false, Mbig, Matrix.fromBlocks_apply₁₂, R, idx,
          Fin.val_last, Fin.val_castSucc]
        simp
      · fin_cases j
        have hne : i.castSucc ≠ Fin.last s := Fin.castSucc_ne_last i
        simp only [Matrix.submatrix_apply, psMat, Matrix.sub_apply, Matrix.one_apply,
          Matrix.smul_apply, Matrix.map_apply, leadSub, Matrix.of_apply, e, Equiv.coe_fn_mk,
          Sum.elim_inl, Sum.elim_inr, hne, ite_false, Mbig, Matrix.fromBlocks_apply₂₁, C, idx,
          Fin.val_last, Fin.val_castSucc]
        simp
      · simp only [Matrix.submatrix_apply, psMat, Matrix.sub_apply, Matrix.one_apply,
          Matrix.smul_apply, Matrix.map_apply, leadSub, Matrix.of_apply, e, Equiv.coe_fn_mk,
          Sum.elim_inr, Fin.castSucc_inj, Mbig, Matrix.fromBlocks_apply₂₂, Ms, Fin.val_castSucc]
        by_cases hij : i = j <;> simp [hij]
    have hdet_eq : (psMat (leadSub M (s + 1) hs)).det =
        (PowerSeries.mk (bSV a R C Ms)) * (psMat Ms).det := by
      have hr : (Matrix.reindex e.symm e.symm (psMat (leadSub M (s + 1) hs))).det =
          (psMat (leadSub M (s + 1) hs)).det := Matrix.det_reindex_self e.symm _
      rw [← hr]
      change ((psMat (leadSub M (s + 1) hs)).submatrix e e).det = _
      rw [hreidx]
      exact berkStep_powerSeries a R C Ms
    rw [hdet_eq, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a₁ a₂ => PowerSeries.coeff a₁ (PowerSeries.mk (bSV a R C Ms)) *
          PowerSeries.coeff a₂ (psMat Ms).det)]
    simp only [lBC, PowerSeries.coeff_mk]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih (by omega) (d - j)]
private lemma det_eq_leadBerk {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) :
    M.det = (-1 : ℤ) ^ r * lBC M r le_rfl r := by
  have hsub : leadSub M r le_rfl = M := by
    ext i j; simp [leadSub]
  have h1 := coeff_psMat_leadSub_eq_leadBerk M r le_rfl r
  rw [hsub, coeff_top_psMat_det] at h1
  have hsq : ((-1 : ℤ) ^ r) * ((-1 : ℤ) ^ r) = 1 := by
    rw [← sq, ← pow_mul, mul_comm, pow_mul]; norm_num
  rw [← h1, ← mul_assoc, hsq, one_mul]
end Berkowitz
section TM2Compiler
open Turing StateTransition
private inductive Prog (K : Type) (Γ : K → Type) (σ : Type) where
  | nop
  | seq (p q : Prog K Γ σ)
  | push (k : K) (f : σ → Γ k)
  | pop (k : K) (f : σ → Option (Γ k) → σ)
  | peek (k : K) (f : σ → Option (Γ k) → σ)
  | load (f : σ → σ)
  | ite (c : σ → Bool) (p q : Prog K Γ σ)
  | while (c : σ → Bool) (body : Prog K Γ σ)
private def Prog.Label {K : Type} {Γ : K → Type} {σ : Type} : Prog K Γ σ → Type
  | .nop => Empty
  | .seq p q => p.Label ⊕ q.Label
  | .push _ _ => Unit
  | .pop _ _ => Unit
  | .peek _ _ => Unit
  | .load _ => Unit
  | .ite _ p q => Unit ⊕ p.Label ⊕ q.Label
  | .while _ body => Unit ⊕ body.Label
private local instance Prog.labelFintype {K : Type} {Γ : K → Type} {σ : Type} :
    (p : Prog K Γ σ) → Fintype p.Label
  | .nop => inferInstanceAs (Fintype Empty)
  | .seq p q => @instFintypeSum _ _ p.labelFintype q.labelFintype
  | .push _ _ => inferInstanceAs (Fintype Unit)
  | .pop _ _ => inferInstanceAs (Fintype Unit)
  | .peek _ _ => inferInstanceAs (Fintype Unit)
  | .load _ => inferInstanceAs (Fintype Unit)
  | .ite _ p q =>
      @instFintypeSum _ _ (inferInstanceAs (Fintype Unit))
        (@instFintypeSum _ _ p.labelFintype q.labelFintype)
  | .while _ body =>
      @instFintypeSum _ _ (inferInstanceAs (Fintype Unit)) body.labelFintype
private def jumpStmt {K : Type} {Γ : K → Type} {Λ σ : Type} (next : Option Λ) :
    TM2.Stmt Γ Λ σ :=
  match next with
  | none => .halt
  | some l => .goto (fun _ => l)
private lemma stepAux_jumpStmt {K : Type} {Γ : K → Type} {Λ σ : Type} [DecidableEq K]
    (next : Option Λ) (v : σ) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (jumpStmt next) v S = ⟨next, v, S⟩ := by
  cases next <;> rfl
private def Prog.entry {K : Type} {Γ : K → Type} {σ Λ : Type} :
    (p : Prog K Γ σ) → (p.Label → Λ) → Option Λ → Option Λ
  | .nop, _, next => next
  | .seq p q, emb, next => p.entry (emb ∘ Sum.inl) (q.entry (emb ∘ Sum.inr) next)
  | .push _ _, emb, _ => some (emb ())
  | .pop _ _, emb, _ => some (emb ())
  | .peek _ _, emb, _ => some (emb ())
  | .load _, emb, _ => some (emb ())
  | .ite _ _ _, emb, _ => some (emb (Sum.inl ()))
  | .while _ _, emb, _ => some (emb (Sum.inl ()))
private def Prog.emit {K : Type} {Γ : K → Type} {σ Λ : Type} :
    (p : Prog K Γ σ) → (p.Label → Λ) → Option Λ → p.Label → TM2.Stmt Γ Λ σ
  | .nop, _, _, l => Empty.elim l
  | .seq p q, emb, next, Sum.inl l =>
      p.emit (emb ∘ Sum.inl) (q.entry (emb ∘ Sum.inr) next) l
  | .seq _ q, emb, next, Sum.inr l =>
      q.emit (emb ∘ Sum.inr) next l
  | .push k f, _, next, () => .push k f (jumpStmt next)
  | .pop k f, _, next, () => .pop k f (jumpStmt next)
  | .peek k f, _, next, () => .peek k f (jumpStmt next)
  | .load f, _, next, () => .load f (jumpStmt next)
  | .ite c p q, emb, next, Sum.inl () =>
      .branch c
        (jumpStmt (p.entry (emb ∘ Sum.inr ∘ Sum.inl) next))
        (jumpStmt (q.entry (emb ∘ Sum.inr ∘ Sum.inr) next))
  | .ite _ p _, emb, next, Sum.inr (Sum.inl l) =>
      p.emit (emb ∘ Sum.inr ∘ Sum.inl) next l
  | .ite _ _ q, emb, next, Sum.inr (Sum.inr l) =>
      q.emit (emb ∘ Sum.inr ∘ Sum.inr) next l
  | .while c body, emb, next, Sum.inl () =>
      .branch c
        (jumpStmt (body.entry (emb ∘ Sum.inr) (some (emb (Sum.inl ())))))
        (jumpStmt next)
  | .while _ body, emb, _, Sum.inr l =>
      body.emit (emb ∘ Sum.inr) (some (emb (Sum.inl ()))) l
private def Reaches {K : Type} {Γ : K → Type} {Λ σ : Type} [DecidableEq K]
    (M : Λ → TM2.Stmt Γ Λ σ) (c₁ : TM2.Cfg Γ Λ σ) (t : ℕ) (c₂ : TM2.Cfg Γ Λ σ) : Prop :=
  (flip bind (TM2.step M))^[t] (some c₁) = some c₂
private lemma reaches_zero {K : Type} {Γ : K → Type} {Λ σ : Type} [DecidableEq K]
    (M : Λ → TM2.Stmt Γ Λ σ) (c : TM2.Cfg Γ Λ σ) : Reaches M c 0 c := rfl
private lemma reaches_step {K : Type} {Γ : K → Type} {Λ σ : Type} [DecidableEq K]
    {M : Λ → TM2.Stmt Γ Λ σ} {c₁ c₂ : TM2.Cfg Γ Λ σ}
    (h : TM2.step M c₁ = some c₂) : Reaches M c₁ 1 c₂ := by
  simp [Reaches, flip, h]
private lemma reaches_trans {K : Type} {Γ : K → Type} {Λ σ : Type} [DecidableEq K]
    {M : Λ → TM2.Stmt Γ Λ σ} {c₁ c₂ c₃ : TM2.Cfg Γ Λ σ} {t₁ t₂ : ℕ}
    (h1 : Reaches M c₁ t₁ c₂) (h2 : Reaches M c₂ t₂ c₃) :
    Reaches M c₁ (t₁ + t₂) c₃ := by
  unfold Reaches at *
  rw [Nat.add_comm, Function.iterate_add_apply, h1, h2]
private inductive Exec {K : Type} {Γ : K → Type} {σ : Type} [DecidableEq K] :
    Prog K Γ σ → σ × (∀ k, List (Γ k)) → ℕ → σ × (∀ k, List (Γ k)) → Prop
  | nop (v : σ) (S : ∀ k, List (Γ k)) :
      Exec .nop (v, S) 0 (v, S)
  | push (k : K) (f : σ → Γ k) (v : σ) (S : ∀ k, List (Γ k)) :
      Exec (.push k f) (v, S) 1 (v, Function.update S k (f v :: S k))
  | pop (k : K) (f : σ → Option (Γ k) → σ) (v : σ) (S : ∀ k, List (Γ k)) :
      Exec (.pop k f) (v, S) 1 (f v (S k).head?, Function.update S k (S k).tail)
  | peek (k : K) (f : σ → Option (Γ k) → σ) (v : σ) (S : ∀ k, List (Γ k)) :
      Exec (.peek k f) (v, S) 1 (f v (S k).head?, S)
  | load (f : σ → σ) (v : σ) (S : ∀ k, List (Γ k)) :
      Exec (.load f) (v, S) 1 (f v, S)
  | seq {p q : Prog K Γ σ} {s₀ s₁ s₂ : σ × (∀ k, List (Γ k))} {t₁ t₂ : ℕ}
      (hp : Exec p s₀ t₁ s₁) (hq : Exec q s₁ t₂ s₂) :
      Exec (.seq p q) s₀ (t₁ + t₂) s₂
  | ite_true {c : σ → Bool} {p q : Prog K Γ σ} {v : σ} {S : ∀ k, List (Γ k)} {t : ℕ}
      {s' : σ × (∀ k, List (Γ k))}
      (hc : c v = true) (hp : Exec p (v, S) t s') :
      Exec (.ite c p q) (v, S) (1 + t) s'
  | ite_false {c : σ → Bool} {p q : Prog K Γ σ} {v : σ} {S : ∀ k, List (Γ k)} {t : ℕ}
      {s' : σ × (∀ k, List (Γ k))}
      (hc : c v = false) (hq : Exec q (v, S) t s') :
      Exec (.ite c p q) (v, S) (1 + t) s'
  | while_false {c : σ → Bool} {body : Prog K Γ σ} {v : σ} {S : ∀ k, List (Γ k)}
      (hc : c v = false) :
      Exec (.while c body) (v, S) 1 (v, S)
  | while_true {c : σ → Bool} {body : Prog K Γ σ} {v : σ} {S : ∀ k, List (Γ k)}
      {s₁ s₂ : σ × (∀ k, List (Γ k))} {t₁ t₂ : ℕ}
      (hc : c v = true) (hb : Exec body (v, S) t₁ s₁) (hw : Exec (.while c body) s₁ t₂ s₂) :
      Exec (.while c body) (v, S) (1 + t₁ + t₂) s₂
private def EB {K : Type} {Γ : K → Type} {σ : Type} [DecidableEq K]
    (p : Prog K Γ σ) (s₀ : σ × (∀ k, List (Γ k))) (B : ℕ)
    (s₁ : σ × (∀ k, List (Γ k))) : Prop :=
  ∃ t, t ≤ B ∧ Exec p s₀ t s₁
private lemma eM {K : Type} {Γ : K → Type} {σ : Type} [DecidableEq K]
    {p : Prog K Γ σ} {s₀ s₁ : σ × (∀ k, List (Γ k))} {B₁ B₂ : ℕ}
    (h : EB p s₀ B₁ s₁) (hle : B₁ ≤ B₂) : EB p s₀ B₂ s₁ :=
  let ⟨t, ht, hex⟩ := h; ⟨t, ht.trans hle, hex⟩
private lemma eNp {K : Type} {Γ : K → Type} {σ : Type} [DecidableEq K]
    (v : σ) (S : ∀ k, List (Γ k)) :
    EB (.nop : Prog K Γ σ) (v, S) 0 (v, S) := ⟨0, le_rfl, .nop v S⟩
private lemma ePu {K : Type} {Γ : K → Type} {σ : Type} [DecidableEq K]
    (k : K) (f : σ → Γ k) (v : σ) (S : ∀ k, List (Γ k)) :
    EB (.push k f) (v, S) 1 (v, Function.update S k (f v :: S k)) :=
  ⟨1, le_rfl, .push k f v S⟩
private lemma ePo {K : Type} {Γ : K → Type} {σ : Type} [DecidableEq K]
    (k : K) (f : σ → Option (Γ k) → σ) (v : σ) (S : ∀ k, List (Γ k)) :
    EB (.pop k f) (v, S) 1 (f v (S k).head?, Function.update S k (S k).tail) :=
  ⟨1, le_rfl, .pop k f v S⟩
private lemma ePk {K : Type} {Γ : K → Type} {σ : Type} [DecidableEq K]
    (k : K) (f : σ → Option (Γ k) → σ) (v : σ) (S : ∀ k, List (Γ k)) :
    EB (.peek k f) (v, S) 1 (f v (S k).head?, S) :=
  ⟨1, le_rfl, .peek k f v S⟩
private lemma eLd {K : Type} {Γ : K → Type} {σ : Type} [DecidableEq K]
    (f : σ → σ) (v : σ) (S : ∀ k, List (Γ k)) :
    EB (.load f) (v, S) 1 (f v, S) :=
  ⟨1, le_rfl, .load f v S⟩
private lemma eS {K : Type} {Γ : K → Type} {σ : Type} [DecidableEq K]
    {p q : Prog K Γ σ} {s₀ s₁ s₂ : σ × (∀ k, List (Γ k))} {B₁ B₂ : ℕ}
    (hp : EB p s₀ B₁ s₁) (hq : EB q s₁ B₂ s₂) :
    EB (.seq p q) s₀ (B₁ + B₂) s₂ := by
  obtain ⟨t₁, h₁, e₁⟩ := hp; obtain ⟨t₂, h₂, e₂⟩ := hq
  exact ⟨t₁ + t₂, Nat.add_le_add h₁ h₂, .seq e₁ e₂⟩
private lemma eIT {K : Type} {Γ : K → Type} {σ : Type} [DecidableEq K]
    {c : σ → Bool} {p q : Prog K Γ σ} {v : σ} {S : ∀ k, List (Γ k)} {B : ℕ}
    {s' : σ × (∀ k, List (Γ k))} (hc : c v = true) (hp : EB p (v, S) B s') :
    EB (.ite c p q) (v, S) (1 + B) s' := by
  obtain ⟨t, ht, hex⟩ := hp; exact ⟨1 + t, Nat.add_le_add_left ht 1, .ite_true hc hex⟩
private lemma eIF {K : Type} {Γ : K → Type} {σ : Type} [DecidableEq K]
    {c : σ → Bool} {p q : Prog K Γ σ} {v : σ} {S : ∀ k, List (Γ k)} {B : ℕ}
    {s' : σ × (∀ k, List (Γ k))} (hc : c v = false) (hq : EB q (v, S) B s') :
    EB (.ite c p q) (v, S) (1 + B) s' := by
  obtain ⟨t, ht, hex⟩ := hq; exact ⟨1 + t, Nat.add_le_add_left ht 1, .ite_false hc hex⟩
private lemma eb_while_false {K : Type} {Γ : K → Type} {σ : Type} [DecidableEq K]
    {c : σ → Bool} {body : Prog K Γ σ} {v : σ} {S : ∀ k, List (Γ k)} (hc : c v = false) :
    EB (.while c body) (v, S) 1 (v, S) :=
  ⟨1, le_rfl, .while_false hc⟩
private lemma eb_while_true {K : Type} {Γ : K → Type} {σ : Type} [DecidableEq K]
    {c : σ → Bool} {body : Prog K Γ σ} {v : σ} {S : ∀ k, List (Γ k)}
    {s₁ s₂ : σ × (∀ k, List (Γ k))} {B₁ B₂ : ℕ}
    (hc : c v = true) (hb : EB body (v, S) B₁ s₁)
    (hw : EB (.while c body) s₁ B₂ s₂) :
    EB (.while c body) (v, S) (1 + B₁ + B₂) s₂ := by
  obtain ⟨t₁, h₁, e₁⟩ := hb; obtain ⟨t₂, h₂, e₂⟩ := hw
  exact ⟨1 + t₁ + t₂, by omega, .while_true hc e₁ e₂⟩
private lemma exec_emit_sound {K : Type} {Γ : K → Type} {σ Λ : Type} [DecidableEq K]
    {p : Prog K Γ σ} {s₁ s₂ : σ × (∀ k, List (Γ k))} {t : ℕ}
    (hex : Exec p s₁ t s₂) :
    ∀ (M : Λ → TM2.Stmt Γ Λ σ) (emb : p.Label → Λ) (next : Option Λ),
      (∀ l : p.Label, M (emb l) = p.emit emb next l) →
      Reaches M ⟨p.entry emb next, s₁.1, s₁.2⟩ t ⟨next, s₂.1, s₂.2⟩ := by
  induction hex with
  | nop v S =>
    intro M emb next _; exact reaches_zero M _
  | push k f v S =>
    intro M emb next hM
    refine reaches_step ?_
    simp only [Prog.entry, TM2.step, hM (), Prog.emit, TM2.stepAux, stepAux_jumpStmt]
  | pop k f v S =>
    intro M emb next hM
    refine reaches_step ?_
    simp only [Prog.entry, TM2.step, hM (), Prog.emit, TM2.stepAux, stepAux_jumpStmt]
  | peek k f v S =>
    intro M emb next hM
    refine reaches_step ?_
    simp only [Prog.entry, TM2.step, hM (), Prog.emit, TM2.stepAux, stepAux_jumpStmt]
  | load f v S =>
    intro M emb next hM
    refine reaches_step ?_
    simp only [Prog.entry, TM2.step, hM (), Prog.emit, TM2.stepAux, stepAux_jumpStmt]
  | @seq p q s₀ s₁ s₂ t₁ t₂ _ _ ihp ihq =>
    intro M emb next hM
    have h1 := ihp M (emb ∘ Sum.inl) (q.entry (emb ∘ Sum.inr) next) (fun l => hM (Sum.inl l))
    have h2 := ihq M (emb ∘ Sum.inr) next (fun l => hM (Sum.inr l))
    exact reaches_trans h1 h2
  | @ite_true c p q v S t s' hc _ ihp =>
    intro M emb next hM
    have h0 : Reaches M ⟨some (emb (Sum.inl ())), v, S⟩ 1
        ⟨p.entry (emb ∘ Sum.inr ∘ Sum.inl) next, v, S⟩ := by
      refine reaches_step ?_
      simp only [TM2.step, hM (Sum.inl ()), Prog.emit, TM2.stepAux, hc, cond_true, stepAux_jumpStmt]
    have h1 := ihp M (emb ∘ Sum.inr ∘ Sum.inl) next (fun l => hM (Sum.inr (Sum.inl l)))
    exact reaches_trans h0 h1
  | @ite_false c p q v S t s' hc _ ihq =>
    intro M emb next hM
    have h0 : Reaches M ⟨some (emb (Sum.inl ())), v, S⟩ 1
        ⟨q.entry (emb ∘ Sum.inr ∘ Sum.inr) next, v, S⟩ := by
      refine reaches_step ?_
      simp only [TM2.step, hM (Sum.inl ()), Prog.emit, TM2.stepAux, hc, cond_false, stepAux_jumpStmt]
    have h1 := ihq M (emb ∘ Sum.inr ∘ Sum.inr) next (fun l => hM (Sum.inr (Sum.inr l)))
    exact reaches_trans h0 h1
  | @while_false c body v S hc =>
    intro M emb next hM
    refine reaches_step ?_
    simp only [Prog.entry, TM2.step, hM (Sum.inl ()), Prog.emit, TM2.stepAux, hc, cond_false,
      stepAux_jumpStmt]
  | @while_true c body v S s₁ s₂ t₁ t₂ hc _ _ ihb ihw =>
    intro M emb next hM
    have h0 : Reaches M ⟨some (emb (Sum.inl ())), v, S⟩ 1
        ⟨body.entry (emb ∘ Sum.inr) (some (emb (Sum.inl ()))), v, S⟩ := by
      refine reaches_step ?_
      simp only [TM2.step, hM (Sum.inl ()), Prog.emit, TM2.stepAux, hc, cond_true, stepAux_jumpStmt]
    have h1 := ihb M (emb ∘ Sum.inr) (some (emb (Sum.inl ()))) (fun l => hM (Sum.inr l))
    have h2 := ihw M emb next hM
    exact reaches_trans (reaches_trans h0 h1) h2
private def compileProg {K : Type} [DecidableEq K] [Fintype K]
    (Γ : K → Type) (k₀ k₁ : K) [Fintype (Γ k₀)]
    {σ : Type} [Fintype σ] (v₀ : σ) (p : Prog K Γ σ) : FinTM2 where
  K := K
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := k₀
  k₁ := k₁
  Γ := Γ
  Λ := Unit ⊕ p.Label
  main := Sum.inl ()
  ΛFin := @instFintypeSum _ _ (inferInstanceAs (Fintype Unit)) p.labelFintype
  σ := σ
  initialState := v₀
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m := fun l => match l with
    | Sum.inl () => jumpStmt (p.entry Sum.inr none)
    | Sum.inr lp => p.emit Sum.inr none lp
private lemma compileProg_outputs {K : Type} [DecidableEq K] [Fintype K]
    (Γ : K → Type) (k₀ k₁ : K) [Fintype (Γ k₀)]
    {σ : Type} [Fintype σ] (v₀ : σ) (p : Prog K Γ σ)
    (inp : List (Γ k₀)) (out : List (Γ k₁)) (t bound : ℕ)
    (ht : t + 1 ≤ bound)
    (hex : Exec p (v₀, Function.update (fun _ => []) k₀ inp) t
                  (v₀, Function.update (fun _ => []) k₁ out)) :
    Nonempty (TM2OutputsInTime (compileProg Γ k₀ k₁ v₀ p) inp (some out) bound) := by
  let tm := compileProg Γ k₀ k₁ v₀ p
  have hinit : initList tm inp = ⟨some (Sum.inl ()), v₀, Function.update (fun _ => []) k₀ inp⟩ := by
    unfold initList
    congr 1
    funext (k : K)
    simp only [tm, compileProg, Function.update]
    by_cases hk : k = k₀
    · subst hk; simp; rfl
    · simp [hk]
  have hhalt : haltList tm out = ⟨none, v₀, Function.update (fun _ => []) k₁ out⟩ := by
    unfold haltList
    congr 1
    funext (k : K)
    simp only [tm, compileProg, Function.update]
    by_cases hk : k = k₁
    · subst hk; simp; rfl
    · simp [hk]
  have h0 : Reaches tm.m (initList tm inp) 1
      ⟨p.entry Sum.inr none, v₀, Function.update (fun _ => []) k₀ inp⟩ := by
    rw [hinit]
    refine reaches_step ?_
    change some (TM2.stepAux (jumpStmt (p.entry Sum.inr none)) v₀
      (Function.update (fun _ => []) k₀ inp)) = _
    rw [stepAux_jumpStmt]
    rfl
  have h1 : Reaches tm.m ⟨p.entry Sum.inr none, v₀, Function.update (fun _ => []) k₀ inp⟩ t
      (haltList tm out) := by
    rw [hhalt]
    exact exec_emit_sound hex tm.m Sum.inr none (fun _ => rfl)
  have htot : Reaches tm.m (initList tm inp) (1 + t) (haltList tm out) := reaches_trans h0 h1
  exact ⟨⟨⟨1 + t, htot⟩, by dsimp only; omega⟩⟩
end TM2Compiler
section TM2Comp
open Turing StateTransition
private def stmtPushes {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtPushes q
  | .pop _ _ q => stmtPushes q
  | .peek _ _ q => stmtPushes q
  | .load _ q => stmtPushes q
  | .branch _ q₁ q₂ => max (stmtPushes q₁) (stmtPushes q₂)
  | .goto _ => 0
  | .halt => 0
private lemma stepAux_length_le {K : Type} {Γ : K → Type} {Λ σ : Type} [DecidableEq K]
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k₁ : K) :
    ((TM2.stepAux q v S).stk k₁).length ≤ (S k₁).length + stmtPushes q := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih v (Function.update S k (f v :: S k))
    have h2 : (Function.update S k (f v :: S k) k₁).length ≤ (S k₁).length + 1 := by
      by_cases hk : k₁ = k
      · subst hk; simp
      · simp [Function.update_of_ne hk]
    omega
  | pop k f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih (f v (S k).head?) (Function.update S k (S k).tail)
    have h2 : (Function.update S k (S k).tail k₁).length ≤ (S k₁).length := by
      by_cases hk : k₁ = k
      · subst hk; simp
      · simp [Function.update_of_ne hk]
    omega
  | peek k f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | load f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushes]
    cases c v
    · exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto _ => simp [TM2.stepAux, stmtPushes]
  | halt => simp [TM2.stepAux, stmtPushes]
private def maxPushes (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup (fun lbl : tm.Λ => stmtPushes (tm.m lbl))
private lemma initList_stk_eq_update (tm : FinTM2) (l : List (tm.Γ tm.k₀)) :
    (initList tm l).stk = @Function.update _ _ tm.kDecidableEq (fun _ => []) tm.k₀ l := by
  let := tm.kDecidableEq
  funext k
  unfold initList
  dsimp only
  by_cases hk : k = tm.k₀
  · subst hk; simp
  · simp [hk]
private lemma haltList_stk_eq_update (tm : FinTM2) (l : List (tm.Γ tm.k₁)) :
    (haltList tm l).stk = @Function.update _ _ tm.kDecidableEq (fun _ => []) tm.k₁ l := by
  let := tm.kDecidableEq
  funext k
  unfold haltList
  dsimp only
  by_cases hk : k = tm.k₁
  · subst hk; simp
  · simp [hk]
private lemma eval_length_le (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (c : TM2.Cfg tm.Γ tm.Λ tm.σ)
    (t : ℕ) (h : Reaches tm.m (initList tm l) t c) :
    (c.stk tm.k₁).length ≤ l.length + maxPushes tm * t := by
  let := tm.ΛFin
  let := tm.kDecidableEq
  have hgen : ∀ (t : ℕ) (c₀ c : TM2.Cfg tm.Γ tm.Λ tm.σ),
      Reaches tm.m c₀ t c → (c.stk tm.k₁).length ≤ (c₀.stk tm.k₁).length + maxPushes tm * t := by
    intro t
    induction t with
    | zero =>
      intro c₀ c h
      simp only [Reaches, Function.iterate_zero, id_eq, Option.some.injEq] at h
      subst h; simp
    | succ t ih =>
      intro c₀ c h
      unfold Reaches at h
      rw [Function.iterate_succ_apply'] at h
      cases hmid : (flip bind (TM2.step tm.m))^[t] (some c₀) with
      | none =>
        rw [hmid] at h
        simp [flip] at h
      | some cm =>
        rw [hmid] at h
        have hstep : TM2.step tm.m cm = some c := h
        have h1 := ih c₀ cm hmid
        cases cm with
        | mk lblopt v stk =>
          cases lblopt with
          | none => simp [TM2.step] at hstep
          | some lbl =>
            simp only [TM2.step, Option.some.injEq] at hstep
            have h2 : (c.stk tm.k₁).length ≤ (stk tm.k₁).length + stmtPushes (tm.m lbl) := by
              rw [← hstep]
              exact stepAux_length_le (tm.m lbl) v stk tm.k₁
            have hD : stmtPushes (tm.m lbl) ≤ maxPushes tm :=
              Finset.le_sup (f := fun lbl : tm.Λ => stmtPushes (tm.m lbl)) (Finset.mem_univ lbl)
            dsimp only at h1
            rw [Nat.mul_succ]; omega
  have hinit : ((initList tm l).stk tm.k₁).length ≤ l.length := by
    rw [initList_stk_eq_update]
    by_cases hk : tm.k₁ = tm.k₀
    · simp only [Function.update, dif_pos hk]
      have hlen : ∀ {α β : Type} (h : α = β) (xs : List α), (h ▸ xs).length = xs.length := by
        intro α β h xs; subst h; rfl
      have hcast : ∀ {k₁ k₂ : tm.K} (h : k₁ = k₂) (xs : List (tm.Γ k₂)),
          (Eq.ndrec (motive := fun k => List (tm.Γ k)) xs h.symm).length = xs.length := by
        intro k₁ k₂ h xs; subst h; rfl
      exact (hcast hk l).le
    · simp [Function.update, hk]
  have h2 := hgen t (initList tm l) c h
  omega
private lemma poly_eval_mono (P : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    P.eval a ≤ P.eval b := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add ihp ihq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)
section WithTwo
variable (tm1 tm2 : FinTM2)
private local instance : DecidableEq tm1.K := tm1.kDecidableEq
private local instance : DecidableEq tm2.K := tm2.kDecidableEq
private local instance : Fintype tm1.K := tm1.kFin
private local instance : Fintype tm2.K := tm2.kFin
private local instance : Fintype tm1.Λ := tm1.ΛFin
private local instance : Fintype tm2.Λ := tm2.ΛFin
private local instance : Fintype tm1.σ := tm1.σFin
private local instance : Fintype tm2.σ := tm2.σFin
private abbrev compK : Type := tm1.K ⊕ tm2.K ⊕ Unit
private abbrev compΓ : compK tm1 tm2 → Type
  | Sum.inl k => tm1.Γ k
  | Sum.inr (Sum.inl k) => tm2.Γ k
  | Sum.inr (Sum.inr ()) => Bool
private abbrev compΛ : Type := tm1.Λ ⊕ Fin 4 ⊕ tm2.Λ
private abbrev compσ : Type := tm1.σ × tm2.σ × Option Bool
private def liftStmt1 :
    TM2.Stmt tm1.Γ tm1.Λ tm1.σ → TM2.Stmt (compΓ tm1 tm2) (compΛ tm1 tm2) (compσ tm1 tm2)
  | .push k f q => .push (Sum.inl k) (fun s => f s.1) (liftStmt1 q)
  | .pop k f q => .pop (Sum.inl k) (fun s o => (f s.1 o, s.2)) (liftStmt1 q)
  | .peek k f q => .peek (Sum.inl k) (fun s o => (f s.1 o, s.2)) (liftStmt1 q)
  | .load f q => .load (fun s => (f s.1, s.2)) (liftStmt1 q)
  | .branch c q₁ q₂ => .branch (fun s => c s.1) (liftStmt1 q₁) (liftStmt1 q₂)
  | .goto f => .goto (fun s => Sum.inl (f s.1))
  | .halt => .goto (fun _ => Sum.inr (Sum.inl 0))
private def liftStmt2 :
    TM2.Stmt tm2.Γ tm2.Λ tm2.σ → TM2.Stmt (compΓ tm1 tm2) (compΛ tm1 tm2) (compσ tm1 tm2)
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun s => f s.2.1) (liftStmt2 q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (liftStmt2 q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (liftStmt2 q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (liftStmt2 q)
  | .branch c q₁ q₂ => .branch (fun s => c s.2.1) (liftStmt2 q₁) (liftStmt2 q₂)
  | .goto f => .goto (fun s => Sum.inr (Sum.inr (f s.2.1)))
  | .halt => .halt
private abbrev compFinTM2
    (e1_out : Bool ≃ tm1.Γ tm1.k₁) (e2_in : Bool ≃ tm2.Γ tm2.k₀) : FinTM2 where
  K := compK tm1 tm2
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := Sum.inl tm1.k₀
  k₁ := Sum.inr (Sum.inl tm2.k₁)
  Γ := compΓ tm1 tm2
  Λ := compΛ tm1 tm2
  main := Sum.inl tm1.main
  ΛFin := inferInstance
  σ := compσ tm1 tm2
  initialState := (tm1.initialState, tm2.initialState, none)
  σFin := inferInstance
  Γk₀Fin := tm1.Γk₀Fin
  m := fun
    | Sum.inl l => liftStmt1 tm1 tm2 (tm1.m l)
    | Sum.inr (Sum.inl 0) =>
        .pop (Sum.inl tm1.k₁) (fun s o => (s.1, s.2.1, o.map e1_out.symm))
          (.branch (fun s => s.2.2.isSome)
            (.goto (fun _ => Sum.inr (Sum.inl 1)))
            (.goto (fun _ => Sum.inr (Sum.inl 2))))
    | Sum.inr (Sum.inl 1) =>
        .push (Sum.inr (Sum.inr ())) (fun s => s.2.2.getD false)
          (.goto (fun _ => Sum.inr (Sum.inl 0)))
    | Sum.inr (Sum.inl 2) =>
        .pop (Sum.inr (Sum.inr ())) (fun s o => (s.1, s.2.1, o))
          (.branch (fun s => s.2.2.isSome)
            (.goto (fun _ => Sum.inr (Sum.inl 3)))
            (.goto (fun _ => Sum.inr (Sum.inr tm2.main))))
    | Sum.inr (Sum.inl 3) =>
        .push (Sum.inr (Sum.inl tm2.k₀)) (fun s => e2_in (s.2.2.getD false))
          (.goto (fun _ => Sum.inr (Sum.inl 2)))
    | Sum.inr (Sum.inr l) => liftStmt2 tm1 tm2 (tm2.m l)
private def mergeStks (S1 : ∀ k, List (tm1.Γ k))
    (S2 : ∀ k, List (tm2.Γ k)) (tmp : List Bool) : ∀ k, List (compΓ tm1 tm2 k)
  | Sum.inl k => S1 k
  | Sum.inr (Sum.inl k) => S2 k
  | Sum.inr (Sum.inr ()) => tmp
private lemma update_mergeStks_inl
    (S1 : ∀ k, List (tm1.Γ k)) (S2 : ∀ k, List (tm2.Γ k)) (tmp : List Bool)
    (k : tm1.K) (val : List (tm1.Γ k)) :
    Function.update (mergeStks tm1 tm2 S1 S2 tmp) (Sum.inl k) val =
      mergeStks tm1 tm2 (Function.update S1 k val) S2 tmp := by
  funext x
  cases x with
  | inl k' =>
    simp only [Function.update, mergeStks]
    by_cases hk : k' = k
    · subst hk; simp
    · simp [hk]
  | inr y =>
    cases y with
    | inl k' => simp [Function.update, mergeStks]
    | inr u => cases u; simp [Function.update, mergeStks]
private lemma update_mergeStks_inr_inl
    (S1 : ∀ k, List (tm1.Γ k)) (S2 : ∀ k, List (tm2.Γ k)) (tmp : List Bool)
    (k : tm2.K) (val : List (tm2.Γ k)) :
    Function.update (mergeStks tm1 tm2 S1 S2 tmp) (Sum.inr (Sum.inl k)) val =
      mergeStks tm1 tm2 S1 (Function.update S2 k val) tmp := by
  funext x
  cases x with
  | inl k' => simp [Function.update, mergeStks]
  | inr y =>
    cases y with
    | inl k' =>
      simp only [Function.update, mergeStks]
      by_cases hk : k' = k
      · subst hk; simp
      · simp [hk]
    | inr u => cases u; simp [Function.update, mergeStks]
private lemma update_mergeStks_tmp
    (S1 : ∀ k, List (tm1.Γ k)) (S2 : ∀ k, List (tm2.Γ k)) (tmp val : List Bool) :
    Function.update (mergeStks tm1 tm2 S1 S2 tmp) (Sum.inr (Sum.inr ())) val =
      mergeStks tm1 tm2 S1 S2 val := by
  funext x
  cases x with
  | inl k' => simp [Function.update, mergeStks]
  | inr y =>
    cases y with
    | inl k' => simp [Function.update, mergeStks]
    | inr u => cases u; simp [Function.update, mergeStks]
private lemma liftStmt1_stepAux (q : TM2.Stmt tm1.Γ tm1.Λ tm1.σ)
    (v1 : tm1.σ) (v2 : tm2.σ) (ob : Option Bool)
    (S1 : ∀ k, List (tm1.Γ k)) (S2 : ∀ k, List (tm2.Γ k)) (tmp : List Bool) :
    let c := TM2.stepAux q v1 S1
    TM2.stepAux (liftStmt1 tm1 tm2 q) (v1, v2, ob) (mergeStks tm1 tm2 S1 S2 tmp) =
      ⟨match c.l with | some l => some (Sum.inl l) | none => some (Sum.inr (Sum.inl 0)),
       (c.var, v2, ob), mergeStks tm1 tm2 c.stk S2 tmp⟩ := by
  induction q generalizing v1 S1 with
  | push k f q ih =>
    simp only [liftStmt1, TM2.stepAux, mergeStks]
    rw [update_mergeStks_inl]
    exact ih v1 (Function.update S1 k (f v1 :: S1 k))
  | pop k f q ih =>
    simp only [liftStmt1, TM2.stepAux, mergeStks]
    rw [update_mergeStks_inl]
    exact ih (f v1 (S1 k).head?) (Function.update S1 k (S1 k).tail)
  | peek k f q ih =>
    simp only [liftStmt1, TM2.stepAux, mergeStks]
    exact ih (f v1 (S1 k).head?) S1
  | load f q ih =>
    simp only [liftStmt1, TM2.stepAux]
    exact ih (f v1) S1
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt1, TM2.stepAux]
    cases c v1
    · exact ih₂ v1 S1
    · exact ih₁ v1 S1
  | goto f => rfl
  | halt => rfl
private lemma liftStmt2_stepAux (q : TM2.Stmt tm2.Γ tm2.Λ tm2.σ)
    (v1 : tm1.σ) (v2 : tm2.σ) (ob : Option Bool)
    (S1 : ∀ k, List (tm1.Γ k)) (S2 : ∀ k, List (tm2.Γ k)) (tmp : List Bool) :
    let c := TM2.stepAux q v2 S2
    TM2.stepAux (liftStmt2 tm1 tm2 q) (v1, v2, ob) (mergeStks tm1 tm2 S1 S2 tmp) =
      ⟨c.l.map (Sum.inr ∘ Sum.inr), (v1, c.var, ob), mergeStks tm1 tm2 S1 c.stk tmp⟩ := by
  induction q generalizing v2 S2 with
  | push k f q ih =>
    simp only [liftStmt2, TM2.stepAux, mergeStks]
    rw [update_mergeStks_inr_inl]
    exact ih v2 (Function.update S2 k (f v2 :: S2 k))
  | pop k f q ih =>
    simp only [liftStmt2, TM2.stepAux, mergeStks]
    rw [update_mergeStks_inr_inl]
    exact ih (f v2 (S2 k).head?) (Function.update S2 k (S2 k).tail)
  | peek k f q ih =>
    simp only [liftStmt2, TM2.stepAux, mergeStks]
    exact ih (f v2 (S2 k).head?) S2
  | load f q ih =>
    simp only [liftStmt2, TM2.stepAux]
    exact ih (f v2) S2
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt2, TM2.stepAux]
    cases c v2
    · exact ih₂ v2 S2
    · exact ih₁ v2 S2
  | goto f => rfl
  | halt => rfl
private lemma sim_phase1
    (e1_out : Bool ≃ tm1.Γ tm1.k₁) (e2_in : Bool ≃ tm2.Γ tm2.k₀)
    (v2 : tm2.σ) (ob : Option Bool) (S2 : ∀ k, List (tm2.Γ k)) (tmp : List Bool)
    (t : ℕ) (c₀ c₁ : TM2.Cfg tm1.Γ tm1.Λ tm1.σ)
    (h : Reaches tm1.m c₀ t c₁) (hl0 : c₀.l.isSome) :
    Reaches (compFinTM2 tm1 tm2 e1_out e2_in).m
      ⟨c₀.l.map Sum.inl, (c₀.var, v2, ob), mergeStks tm1 tm2 c₀.stk S2 tmp⟩ t
      ⟨match c₁.l with | some l => some (Sum.inl l) | none => some (Sum.inr (Sum.inl 0)),
       (c₁.var, v2, ob), mergeStks tm1 tm2 c₁.stk S2 tmp⟩ := by
  induction t generalizing c₀ with
  | zero =>
    simp only [Reaches, Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h
    cases c₀ with
    | mk lopt v stk =>
      cases lopt with
      | none => simp at hl0
      | some l => exact reaches_zero _ _
  | succ t ih =>
    unfold Reaches at h
    rw [Function.iterate_succ_apply] at h
    cases c₀ with
    | mk lopt v stk =>
      cases lopt with
      | none => simp at hl0
      | some lbl =>
        set cm := TM2.stepAux (tm1.m lbl) v stk
        have h' : Reaches tm1.m cm t c₁ := h
        have hstepM : TM2.step (compFinTM2 tm1 tm2 e1_out e2_in).m
            ⟨some (Sum.inl lbl), (v, v2, ob), mergeStks tm1 tm2 stk S2 tmp⟩ =
            some ⟨match cm.l with | some l => some (Sum.inl l) | none => some (Sum.inr (Sum.inl 0)),
                  (cm.var, v2, ob), mergeStks tm1 tm2 cm.stk S2 tmp⟩ := by
          change some (TM2.stepAux (liftStmt1 tm1 tm2 (tm1.m lbl)) (v, v2, ob)
            (mergeStks tm1 tm2 stk S2 tmp)) = _
          rw [liftStmt1_stepAux]
        cases hml : cm.l with
        | none =>
          cases t with
          | zero =>
            simp only [Reaches, Function.iterate_zero, id_eq, Option.some.injEq] at h'
            subst h'
            have h1 := reaches_step hstepM
            simp only [hml] at h1 ⊢
            exact h1
          | succ t' =>
            unfold Reaches at h'
            rw [Function.iterate_succ_apply] at h'
            cases hcm : cm with
            | mk cm_l cm_v cm_stk =>
              rw [hcm] at hml h'
              have hml' : cm_l = none := hml
              subst hml'
              have hiter : ∀ k, (flip bind (TM2.step tm1.m))^[k] none = none := by
                intro k; induction k with
                | zero => rfl
                | succ k ihk => rw [Function.iterate_succ_apply', ihk]; rfl
              change (flip bind (TM2.step tm1.m))^[t'] none = some c₁ at h'
              rw [hiter] at h'; cases h'
        | some lbl' =>
          have h1 : Reaches (compFinTM2 tm1 tm2 e1_out e2_in).m
              ⟨some (Sum.inl lbl), (v, v2, ob), mergeStks tm1 tm2 stk S2 tmp⟩ 1
              ⟨cm.l.map Sum.inl, (cm.var, v2, ob), mergeStks tm1 tm2 cm.stk S2 tmp⟩ := by
            have hs := reaches_step hstepM
            simp only [hml] at hs ⊢
            exact hs
          have h2 := ih cm h' (by simp [hml])
          have htot := reaches_trans h1 h2
          rwa [Nat.add_comm] at htot
private lemma sim_phase3
    (e1_out : Bool ≃ tm1.Γ tm1.k₁) (e2_in : Bool ≃ tm2.Γ tm2.k₀)
    (v1 : tm1.σ) (ob : Option Bool) (S1 : ∀ k, List (tm1.Γ k)) (tmp : List Bool)
    (t : ℕ) (c₀ c₁ : TM2.Cfg tm2.Γ tm2.Λ tm2.σ)
    (h : Reaches tm2.m c₀ t c₁) :
    Reaches (compFinTM2 tm1 tm2 e1_out e2_in).m
      ⟨c₀.l.map (Sum.inr ∘ Sum.inr), (v1, c₀.var, ob), mergeStks tm1 tm2 S1 c₀.stk tmp⟩ t
      ⟨c₁.l.map (Sum.inr ∘ Sum.inr), (v1, c₁.var, ob), mergeStks tm1 tm2 S1 c₁.stk tmp⟩ := by
  induction t generalizing c₀ with
  | zero =>
    simp only [Reaches, Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h; exact reaches_zero _ _
  | succ t ih =>
    unfold Reaches at h
    rw [Function.iterate_succ_apply] at h
    cases c₀ with
    | mk lopt v stk =>
      cases lopt with
      | none =>
        have hiter : ∀ k, (flip bind (TM2.step tm2.m))^[k] none = none := by
          intro k; induction k with
          | zero => rfl
          | succ k ihk => rw [Function.iterate_succ_apply', ihk]; rfl
        change (flip bind (TM2.step tm2.m))^[t] none = some c₁ at h
        rw [hiter] at h; cases h
      | some lbl =>
        set cm := TM2.stepAux (tm2.m lbl) v stk
        have h' : Reaches tm2.m cm t c₁ := h
        have hstepM : TM2.step (compFinTM2 tm1 tm2 e1_out e2_in).m
            ⟨some (Sum.inr (Sum.inr lbl)), (v1, v, ob), mergeStks tm1 tm2 S1 stk tmp⟩ =
            some ⟨cm.l.map (Sum.inr ∘ Sum.inr), (v1, cm.var, ob), mergeStks tm1 tm2 S1 cm.stk tmp⟩ := by
          change some (TM2.stepAux (liftStmt2 tm1 tm2 (tm2.m lbl)) (v1, v, ob)
            (mergeStks tm1 tm2 S1 stk tmp)) = _
          rw [liftStmt2_stepAux]
        have h1 : Reaches (compFinTM2 tm1 tm2 e1_out e2_in).m
            ⟨some (Sum.inr (Sum.inr lbl)), (v1, v, ob), mergeStks tm1 tm2 S1 stk tmp⟩ 1
            ⟨cm.l.map (Sum.inr ∘ Sum.inr), (v1, cm.var, ob), mergeStks tm1 tm2 S1 cm.stk tmp⟩ :=
          reaches_step hstepM
        have h2 := ih cm h'
        have htot := reaches_trans h1 h2
        rwa [Nat.add_comm] at htot
private lemma sim_transfer1
    (e1_out : Bool ≃ tm1.Γ tm1.k₁) (e2_in : Bool ≃ tm2.Γ tm2.k₀)
    (v1 : tm1.σ) (v2 : tm2.σ) (S1 : ∀ k, List (tm1.Γ k)) (S2 : ∀ k, List (tm2.Γ k))
    (bs : List Bool) (tmp : List Bool) (ob : Option Bool)
    (hS1 : S1 tm1.k₁ = bs.map e1_out) :
    Reaches (compFinTM2 tm1 tm2 e1_out e2_in).m
      ⟨some (Sum.inr (Sum.inl 0)), (v1, v2, ob), mergeStks tm1 tm2 S1 S2 tmp⟩
      (2 * bs.length + 1)
      ⟨some (Sum.inr (Sum.inl 2)), (v1, v2, none),
       mergeStks tm1 tm2 (Function.update S1 tm1.k₁ []) S2 (bs.reverse ++ tmp)⟩ := by
  induction bs generalizing S1 tmp ob with
  | nil =>
    refine reaches_step ?_
    change some (TM2.stepAux ((compFinTM2 tm1 tm2 e1_out e2_in).m (Sum.inr (Sum.inl 0))) (v1, v2, ob)
      (mergeStks tm1 tm2 S1 S2 tmp)) = _
    dsimp only [compFinTM2, TM2.stepAux, mergeStks]
    rw [hS1]
    simp only [List.map_nil, List.head?_nil, Option.map_none, Option.isSome_none, cond_false,
      List.tail_nil, List.reverse_nil, List.nil_append, Option.some.injEq]
    rw [update_mergeStks_inl]
  | cons b bs ih =>
    have hstep0 : Reaches (compFinTM2 tm1 tm2 e1_out e2_in).m
        ⟨some (Sum.inr (Sum.inl 0)), (v1, v2, ob), mergeStks tm1 tm2 S1 S2 tmp⟩ 1
        ⟨some (Sum.inr (Sum.inl 1)), (v1, v2, some b),
         mergeStks tm1 tm2 (Function.update S1 tm1.k₁ (bs.map e1_out)) S2 tmp⟩ := by
      refine reaches_step ?_
      change some (TM2.stepAux ((compFinTM2 tm1 tm2 e1_out e2_in).m (Sum.inr (Sum.inl 0))) (v1, v2, ob)
        (mergeStks tm1 tm2 S1 S2 tmp)) = _
      dsimp only [compFinTM2, TM2.stepAux, mergeStks]
      rw [hS1]
      simp only [List.map_cons, List.head?_cons, Option.map_some, Equiv.symm_apply_apply,
        Option.isSome_some, cond_true, List.tail_cons, Option.some.injEq]
      rw [update_mergeStks_inl]
    have hstep1 : Reaches (compFinTM2 tm1 tm2 e1_out e2_in).m
        ⟨some (Sum.inr (Sum.inl 1)), (v1, v2, some b),
         mergeStks tm1 tm2 (Function.update S1 tm1.k₁ (bs.map e1_out)) S2 tmp⟩ 1
        ⟨some (Sum.inr (Sum.inl 0)), (v1, v2, some b),
         mergeStks tm1 tm2 (Function.update S1 tm1.k₁ (bs.map e1_out)) S2 (b :: tmp)⟩ := by
      refine reaches_step ?_
      change some (TM2.stepAux ((compFinTM2 tm1 tm2 e1_out e2_in).m (Sum.inr (Sum.inl 1))) (v1, v2, some b)
        (mergeStks tm1 tm2 (Function.update S1 tm1.k₁ (bs.map e1_out)) S2 tmp)) = _
      dsimp only [compFinTM2, TM2.stepAux, mergeStks]
      simp only [Option.getD_some, Option.some.injEq]
      rw [update_mergeStks_tmp]
    have hrest := ih (Function.update S1 tm1.k₁ (bs.map e1_out)) (b :: tmp) (some b) (by simp)
    have hupd : Function.update (Function.update S1 tm1.k₁ (bs.map e1_out)) tm1.k₁ [] =
        Function.update S1 tm1.k₁ [] := Function.update_idem ..
    rw [hupd, show bs.reverse ++ b :: tmp = (b :: bs).reverse ++ tmp by simp] at hrest
    have htot := reaches_trans (reaches_trans hstep0 hstep1) hrest
    have hlen : 1 + 1 + (2 * bs.length + 1) = 2 * (b :: bs).length + 1 := by simp; omega
    rwa [hlen] at htot
private lemma sim_transfer2
    (e1_out : Bool ≃ tm1.Γ tm1.k₁) (e2_in : Bool ≃ tm2.Γ tm2.k₀)
    (v1 : tm1.σ) (v2 : tm2.σ) (S1 : ∀ k, List (tm1.Γ k)) (S2 : ∀ k, List (tm2.Γ k))
    (bs : List Bool) (acc : List Bool) (ob : Option Bool)
    (hS2 : S2 tm2.k₀ = acc.map e2_in) :
    Reaches (compFinTM2 tm1 tm2 e1_out e2_in).m
      ⟨some (Sum.inr (Sum.inl 2)), (v1, v2, ob), mergeStks tm1 tm2 S1 S2 bs⟩
      (2 * bs.length + 1)
      ⟨some (Sum.inr (Sum.inr tm2.main)), (v1, v2, none),
       mergeStks tm1 tm2 S1 (Function.update S2 tm2.k₀ ((bs.reverse ++ acc).map e2_in)) []⟩ := by
  induction bs generalizing S2 acc ob with
  | nil =>
    refine reaches_step ?_
    change some (TM2.stepAux ((compFinTM2 tm1 tm2 e1_out e2_in).m (Sum.inr (Sum.inl 2))) (v1, v2, ob)
      (mergeStks tm1 tm2 S1 S2 [])) = _
    dsimp only [compFinTM2, TM2.stepAux, mergeStks]
    simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq]
    rw [update_mergeStks_tmp]
    have hS2' : Function.update S2 tm2.k₀ (acc.map e2_in) = S2 := by
      rw [← hS2, Function.update_eq_self]
    rw [hS2']
  | cons b bs ih =>
    have hstep2 : Reaches (compFinTM2 tm1 tm2 e1_out e2_in).m
        ⟨some (Sum.inr (Sum.inl 2)), (v1, v2, ob), mergeStks tm1 tm2 S1 S2 (b :: bs)⟩ 1
        ⟨some (Sum.inr (Sum.inl 3)), (v1, v2, some b), mergeStks tm1 tm2 S1 S2 bs⟩ := by
      refine reaches_step ?_
      change some (TM2.stepAux ((compFinTM2 tm1 tm2 e1_out e2_in).m (Sum.inr (Sum.inl 2))) (v1, v2, ob)
        (mergeStks tm1 tm2 S1 S2 (b :: bs))) = _
      dsimp only [compFinTM2, TM2.stepAux, mergeStks]
      simp only [List.head?_cons, Option.isSome_some, cond_true, List.tail_cons, Option.some.injEq]
      rw [update_mergeStks_tmp]
    have hstep3 : Reaches (compFinTM2 tm1 tm2 e1_out e2_in).m
        ⟨some (Sum.inr (Sum.inl 3)), (v1, v2, some b), mergeStks tm1 tm2 S1 S2 bs⟩ 1
        ⟨some (Sum.inr (Sum.inl 2)), (v1, v2, some b),
         mergeStks tm1 tm2 S1 (Function.update S2 tm2.k₀ ((b :: acc).map e2_in)) bs⟩ := by
      refine reaches_step ?_
      change some (TM2.stepAux ((compFinTM2 tm1 tm2 e1_out e2_in).m (Sum.inr (Sum.inl 3))) (v1, v2, some b)
        (mergeStks tm1 tm2 S1 S2 bs)) = _
      dsimp only [compFinTM2, TM2.stepAux, mergeStks]
      rw [hS2]
      simp only [Option.getD_some, List.map_cons, Option.some.injEq]
      rw [update_mergeStks_inr_inl]
    have hrest := ih (Function.update S2 tm2.k₀ ((b :: acc).map e2_in)) (b :: acc) (some b) (by simp)
    have hupd : Function.update (Function.update S2 tm2.k₀ ((b :: acc).map e2_in)) tm2.k₀
          ((bs.reverse ++ b :: acc).map e2_in) =
        Function.update S2 tm2.k₀ (((b :: bs).reverse ++ acc).map e2_in) := by
      rw [Function.update_idem]; simp
    rw [hupd] at hrest
    have htot := reaches_trans (reaches_trans hstep2 hstep3) hrest
    have hlen : 1 + 1 + (2 * bs.length + 1) = 2 * (b :: bs).length + 1 := by simp; omega
    rwa [hlen] at htot
end WithTwo
private noncomputable def compPolyTM2 {f g : List Bool → List Bool}
    (M1 : TM2ComputableInPolyTime id id f)
    (M2 : TM2ComputableInPolyTime id id g) :
    TM2ComputableInPolyTime id id (g ∘ f) := by
  let tm1 := M1.tm
  let tm2 := M2.tm
  letI : DecidableEq tm1.K := tm1.kDecidableEq
  letI : DecidableEq tm2.K := tm2.kDecidableEq
  let e1_out : Bool ≃ tm1.Γ tm1.k₁ := M1.outputAlphabet.symm
  let e2_in : Bool ≃ tm2.Γ tm2.k₀ := M2.inputAlphabet.symm
  let D := maxPushes tm1
  let Q : Polynomial ℕ := Polynomial.X + Polynomial.C D * M1.time
  let T : Polynomial ℕ :=
    M1.time + Polynomial.C 4 * Q + Polynomial.C 2 + M2.time.comp Q
  refine
    { tm := compFinTM2 tm1 tm2 e1_out e2_in
      inputAlphabet := M1.inputAlphabet
      outputAlphabet := M2.outputAlphabet
      time := T
      outputsFun := fun a => ?_ }
  let out1 := M1.outputsFun a
  let out2 := M2.outputsFun (f a)
  obtain ⟨⟨t1, h1⟩, ht1⟩ := out1
  obtain ⟨⟨t2, h2⟩, ht2⟩ := out2
  have h1' : Reaches tm1.m (initList tm1 (a.map M1.inputAlphabet.invFun)) t1
      (haltList tm1 ((f a).map M1.outputAlphabet.invFun)) := h1
  have h2' : Reaches tm2.m (initList tm2 ((f a).map M2.inputAlphabet.invFun)) t2
      (haltList tm2 ((g (f a)).map M2.outputAlphabet.invFun)) := h2
  have hlen_fa : (f a).length ≤ Q.eval a.length := by
    have hle := eval_length_le tm1 (a.map M1.inputAlphabet.invFun)
      (haltList tm1 ((f a).map M1.outputAlphabet.invFun)) t1 h1'
    have hstk : ((haltList tm1 ((f a).map M1.outputAlphabet.invFun)).stk tm1.k₁).length = (f a).length := by
      simp [haltList]
    have hinp : (a.map M1.inputAlphabet.invFun).length = a.length := List.length_map _
    rw [hstk, hinp] at hle
    have hmul : maxPushes tm1 * t1 ≤ maxPushes tm1 * M1.time.eval a.length :=
      Nat.mul_le_mul_left _ ht1
    simp only [Q, D, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
    omega
  let empty1 : ∀ k, List (tm1.Γ k) := fun _ => []
  let empty2 : ∀ k, List (tm2.Γ k) := fun _ => []
  have hemp : (fun _ : compK tm1 tm2 => ([] : List (compΓ tm1 tm2 _))) =
      mergeStks tm1 tm2 empty1 empty2 [] := by
    funext x; rcases x with _ | (_ | u) <;> rfl
  have hinitM : initList (compFinTM2 tm1 tm2 e1_out e2_in) (a.map M1.inputAlphabet.invFun) =
      ⟨(initList tm1 (a.map M1.inputAlphabet.invFun)).l.map Sum.inl,
       ((initList tm1 (a.map M1.inputAlphabet.invFun)).var, tm2.initialState, none),
       mergeStks tm1 tm2 (initList tm1 (a.map M1.inputAlphabet.invFun)).stk empty2 []⟩ := by
    have h1s := initList_stk_eq_update (compFinTM2 tm1 tm2 e1_out e2_in) (a.map M1.inputAlphabet.invFun)
    have h2s := initList_stk_eq_update tm1 (a.map M1.inputAlphabet.invFun)
    cases hM : initList (compFinTM2 tm1 tm2 e1_out e2_in) (a.map M1.inputAlphabet.invFun) with
    | mk lM vM sM =>
      have hl : lM = some (Sum.inl tm1.main) := (congrArg TM2.Cfg.l hM).symm
      have hv : vM = (tm1.initialState, tm2.initialState, none) := (congrArg TM2.Cfg.var hM).symm
      have hs : sM = Function.update (fun _ : compK tm1 tm2 => ([] : List (compΓ tm1 tm2 _)))
          (Sum.inl tm1.k₀) (a.map M1.inputAlphabet.invFun) :=
        (congrArg TM2.Cfg.stk hM).symm.trans h1s
      subst hl; subst hv; subst hs
      have hstk_eq : Function.update (fun _ : compK tm1 tm2 => ([] : List (compΓ tm1 tm2 _)))
          (Sum.inl tm1.k₀) (a.map M1.inputAlphabet.invFun) =
          mergeStks tm1 tm2 (initList tm1 (a.map M1.inputAlphabet.invFun)).stk empty2 [] := by
        rw [h2s, hemp]
        exact update_mergeStks_inl tm1 tm2 empty1 empty2 [] tm1.k₀ (a.map M1.inputAlphabet.invFun)
      rw [hstk_eq]; rfl
  have hp1 := sim_phase1 tm1 tm2 e1_out e2_in tm2.initialState none empty2 [] t1 _ _ h1' (by simp [initList])
  rw [haltList_stk_eq_update tm1 ((f a).map M1.outputAlphabet.invFun)] at hp1
  have htr1 := sim_transfer1 tm1 tm2 e1_out e2_in tm1.initialState tm2.initialState
    (Function.update empty1 tm1.k₁ ((f a).map M1.outputAlphabet.invFun))
    empty2 (f a) [] none (by simp [e1_out, Equiv.invFun_as_coe])
  have hS1_empty : Function.update (Function.update empty1 tm1.k₁ ((f a).map M1.outputAlphabet.invFun)) tm1.k₁ [] =
      empty1 := by
    rw [Function.update_idem]
    exact Function.update_eq_self tm1.k₁ empty1
  rw [hS1_empty, List.append_nil] at htr1
  have htr2 := sim_transfer2 tm1 tm2 e1_out e2_in tm1.initialState tm2.initialState
    empty1 empty2 (f a).reverse [] none (by simp [empty2])
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at htr2
  have hS2_init : Function.update empty2 tm2.k₀ ((f a).map e2_in) =
      (initList tm2 ((f a).map M2.inputAlphabet.invFun)).stk := by
    rw [initList_stk_eq_update]; rfl
  rw [hS2_init] at htr2
  have hp3 := sim_phase3 tm1 tm2 e1_out e2_in tm1.initialState none empty1 [] t2 _ _ h2'
  have hhaltM : ⟨(haltList tm2 ((g (f a)).map M2.outputAlphabet.invFun)).l.map (Sum.inr ∘ Sum.inr),
      (tm1.initialState, (haltList tm2 ((g (f a)).map M2.outputAlphabet.invFun)).var, none),
      mergeStks tm1 tm2 empty1 (haltList tm2 ((g (f a)).map M2.outputAlphabet.invFun)).stk []⟩ =
      haltList (compFinTM2 tm1 tm2 e1_out e2_in) ((g (f a)).map M2.outputAlphabet.invFun) := by
    have h1s := haltList_stk_eq_update (compFinTM2 tm1 tm2 e1_out e2_in) ((g (f a)).map M2.outputAlphabet.invFun)
    have h2s := haltList_stk_eq_update tm2 ((g (f a)).map M2.outputAlphabet.invFun)
    cases hM : haltList (compFinTM2 tm1 tm2 e1_out e2_in) ((g (f a)).map M2.outputAlphabet.invFun) with
    | mk lM vM sM =>
      have hl : lM = none := (congrArg TM2.Cfg.l hM).symm
      have hv : vM = (tm1.initialState, tm2.initialState, none) := (congrArg TM2.Cfg.var hM).symm
      have hs : sM = Function.update (fun _ : compK tm1 tm2 => ([] : List (compΓ tm1 tm2 _)))
          (Sum.inr (Sum.inl tm2.k₁)) ((g (f a)).map M2.outputAlphabet.invFun) :=
        (congrArg TM2.Cfg.stk hM).symm.trans h1s
      subst hl; subst hv; subst hs
      have hstk_eq : mergeStks tm1 tm2 empty1 (haltList tm2 ((g (f a)).map M2.outputAlphabet.invFun)).stk [] =
          Function.update (fun _ : compK tm1 tm2 => ([] : List (compΓ tm1 tm2 _)))
            (Sum.inr (Sum.inl tm2.k₁)) ((g (f a)).map M2.outputAlphabet.invFun) := by
        rw [h2s, hemp]
        exact (update_mergeStks_inr_inl tm1 tm2 empty1 empty2 [] tm2.k₁ ((g (f a)).map M2.outputAlphabet.invFun)).symm
      rw [hstk_eq]; rfl
  rw [hhaltM] at hp3
  have hp1' : Reaches (compFinTM2 tm1 tm2 e1_out e2_in).m
      ⟨(initList tm1 (a.map M1.inputAlphabet.invFun)).l.map Sum.inl,
       ((initList tm1 (a.map M1.inputAlphabet.invFun)).var, tm2.initialState, none),
       mergeStks tm1 tm2 (initList tm1 (a.map M1.inputAlphabet.invFun)).stk empty2 []⟩
      t1
      ⟨some (Sum.inr (Sum.inl 0)), (tm1.initialState, tm2.initialState, none),
       mergeStks tm1 tm2 (Function.update empty1 tm1.k₁ ((f a).map M1.outputAlphabet.invFun)) empty2 []⟩ :=
    hp1
  have htot := reaches_trans (reaches_trans (reaches_trans hp1' htr1) htr2) hp3
  rw [← hinitM] at htot
  refine ⟨⟨t1 + (2 * (f a).length + 1) + (2 * (f a).length + 1) + t2, htot⟩, ?_⟩
  have ht2_bound : t2 ≤ (M2.time.comp Q).eval a.length := by
    rw [Polynomial.eval_comp]
    exact ht2.trans (poly_eval_mono M2.time hlen_fa)
  simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  change t1 + (2 * (f a).length + 1) + (2 * (f a).length + 1) + t2 ≤
    M1.time.eval a.length + 4 * Q.eval a.length + 2 + (M2.time.comp Q).eval a.length
  dsimp only [id_eq] at ht1
  omega
end TM2Comp
section CofactorTM2
private lemma D {p : Prop} [Decidable p] (h : decide p = true := by decide) : p := of_decide_eq_true h
open Turing StateTransition Function
private inductive Tok where
  | b0
  | b1
  | sep
  deriving DecidableEq
private local instance : Fintype Tok :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun i => match i.val with | 0 => .b0 | 1 => .b1 | _ => .sep
      invFun := fun t => match t with | .b0 => 0 | .b1 => 1 | .sep => 2
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by intro t; cases t <;> rfl }
private def Tok.ofBool : Bool → Tok
  | false => .b0
  | true => .b1
private def Tok.toBool : Tok → Bool
  | .b1 => true
  | _ => false
private def Tok.flip : Tok → Tok
  | .b0 => .b1
  | .b1 => .b0
  | .sep => .sep
private lemma Tok.toBool_ofBool (b : Bool) : (Tok.ofBool b).toBool = b := by
  cases b <;> rfl
private lemma Tok.flip_ofBool (b : Bool) : (Tok.ofBool b).flip = Tok.ofBool (!b) := by
  cases b <;> rfl
private lemma Tok.ofBool_ne_sep (b : Bool) : Tok.ofBool b ≠ .sep := by
  cases b <;> decide
private abbrev WK := Fin 44
private abbrev w0    : WK := 0
private abbrev w1      : WK := 1
private abbrev w2      : WK := 2
private abbrev w3    : WK := 3
private abbrev w4   : WK := 4
private abbrev w5   : WK := 5
private abbrev w6 : WK := 6
private abbrev w7  : WK := 7
private abbrev w8    : WK := 8
private abbrev w9    : WK := 9
private abbrev w10 : WK := 10
private abbrev w11  : WK := 11
private abbrev w12   : WK := 12
private abbrev w13   : WK := 13
private abbrev w14     : WK := 14
private abbrev w15    : WK := 15
private abbrev w16    : WK := 16
private abbrev w17   : WK := 17
private abbrev w18    : WK := 18
private abbrev w19   : WK := 19
private abbrev w20   : WK := 20
private abbrev w21    : WK := 21
private abbrev w22   : WK := 22
private abbrev w23  : WK := 23
private abbrev w24 : WK := 24
private abbrev w25    : WK := 25
private abbrev w26   : WK := 26
private abbrev w27    : WK := 27
private abbrev w28   : WK := 28
private abbrev w29   : WK := 29
private abbrev w30     : WK := 30
private abbrev w31    : WK := 31
private abbrev w32    : WK := 32
private abbrev w33    : WK := 33
private abbrev w34    : WK := 34
private abbrev w35   : WK := 35
private abbrev w36    : WK := 36
private abbrev w37   : WK := 37
private abbrev w38  : WK := 38
private abbrev w39 : WK := 39
private abbrev w40  : WK := 40
private abbrev w41 : WK := 41
private abbrev w42    : WK := 42
private abbrev w43   : WK := 43
private inductive CK where
  | inp
  | out
  | wk (w : WK)
  deriving DecidableEq
private lemma wi {a b : WK} : CK.wk a = CK.wk b → a = b := CK.wk.inj
private local instance : Fintype CK :=
  Fintype.ofEquiv (Unit ⊕ Unit ⊕ WK)
    { toFun := fun x => match x with
        | Sum.inl () => .inp
        | Sum.inr (Sum.inl ()) => .out
        | Sum.inr (Sum.inr w) => .wk w
      invFun := fun k => match k with
        | .inp => Sum.inl ()
        | .out => Sum.inr (Sum.inl ())
        | .wk w => Sum.inr (Sum.inr w)
      left_inv := by
        intro x
        rcases x with u | (u | w)
        · cases u; rfl
        · cases u; rfl
        · rfl
      right_inv := by rintro (_ | _ | w) <;> rfl }
private abbrev CΓ : CK → Type
  | .inp => Bool
  | .out => Bool
  | .wk _ => Tok
private structure Reg where
  tok : Option Tok
  bit : Bool
  bit2 : Bool
  flag : Bool
  carry : Bool
  s1 : Bool
  s2 : Bool
  cmp : Fin 3
  ok : Bool
  odd : Bool
  deriving DecidableEq
private def Reg.init : Reg :=
  ⟨none, false, false, false, false, false, false, 0, false, false⟩
private local instance : Fintype Reg :=
  Fintype.ofEquiv
    (Option Tok × Bool × Bool × Bool × Bool × Bool × Bool × Fin 3 × Bool × Bool)
    { toFun := fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j⟩
      invFun := fun r => ⟨r.tok, r.bit, r.bit2, r.flag, r.carry, r.s1, r.s2, r.cmp, r.ok, r.odd⟩
      left_inv := by rintro ⟨a, b, c, d, e, f, g, h, i, j⟩; rfl
      right_inv := by rintro ⟨a, b, c, d, e, f, g, h, i, j⟩; rfl }
private abbrev CProg := Prog CK CΓ Reg
private abbrev Stks := ∀ k : CK, List (CΓ k)
private def KC (v' v : Reg) : Prop :=
  v'.s1 = v.s1 ∧ v'.s2 = v.s2 ∧ v'.ok = v.ok ∧ v'.odd = v.odd
private lemma KC.refl (v : Reg) : KC v v := ⟨rfl, rfl, rfl, rfl⟩
private lemma KC.trans {a b c : Reg} (h1 : KC a b) (h2 : KC b c) :
    KC a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩
private def vMg : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * vMg bs
private lemma evalMag_append (a b : List Bool) :
    vMg (a ++ b) = vMg a + 2 ^ a.length * vMg b := by
  induction a with
  | nil => simp [vMg]
  | cons x xs ih =>
    simp only [List.cons_append, vMg, List.length_cons, ih, pow_succ]
    ring
private lemma evalMag_lt_pow (bs : List Bool) : vMg bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [vMg]
  | cons b bs ih =>
    simp only [vMg, List.length_cons, pow_succ]
    cases b <;> simp <;> omega
private def dLF : List Bool → List Bool
  | [] => []
  | false :: bs => dLF bs
  | true :: bs => true :: bs
private lemma evalMag_dropLeadingFalse_rev (bs : List Bool) :
    vMg (dLF bs).reverse = vMg bs.reverse := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · simp only [dLF, List.reverse_cons, evalMag_append, vMg,
        Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
      exact ih
    · rfl
private lemma dropLeadingFalse_head (bs : List Bool) :
    dLF bs = [] ∨ ∃ rest, dLF bs = true :: rest := by
  induction bs with
  | nil => left; rfl
  | cons b bs ih =>
    cases b
    · exact ih
    · right; exact ⟨bs, rfl⟩
private lemma dropLeadingFalse_eq_bits (bs : List Bool) :
    (dLF bs).reverse = (vMg bs.reverse).bits := by
  rw [← evalMag_dropLeadingFalse_rev]
  have hhead := dropLeadingFalse_head bs
  generalize dLF bs = ms at hhead ⊢
  rcases hhead with rfl | ⟨rest, rfl⟩
  · simp [vMg]
  · induction rest using List.reverseRecOn with
    | nil =>
      simp [vMg]
    | append_singleton xs b ih =>
      have hpos : 0 < vMg (true :: xs).reverse := by
        have h1 : (true :: xs).reverse = xs.reverse ++ [true] := List.reverse_cons
        rw [h1, evalMag_append]
        simp only [vMg, ↓reduceIte, mul_zero, add_zero, mul_one]
        have hp : 0 < 2 ^ xs.reverse.length := Nat.two_pow_pos _
        omega
      have hrev : (true :: (xs ++ [b])).reverse = b :: (true :: xs).reverse := by
        simp [List.reverse_cons, List.reverse_append]
      rw [hrev, vMg]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        have hbit : 2 * vMg (true :: xs).reverse =
            Nat.bit false (vMg (true :: xs).reverse) := by
          simp [Nat.bit]
        rw [hbit, Nat.bits_append_bit _ false (fun h0 => absurd h0 (by omega))]
        exact congrArg (false :: ·) ih
      · simp only [↓reduceIte]
        have hbit : 1 + 2 * vMg (true :: xs).reverse =
            Nat.bit true (vMg (true :: xs).reverse) := by
          simp [Nat.bit]; omega
        rw [hbit, Nat.bits_append_bit _ true (fun _ => rfl)]
        exact congrArg (true :: ·) ih
private def vZ (z : Bool × List Bool) : ℤ :=
  if z.1 then -(vMg z.2 : ℤ) else (vMg z.2 : ℤ)
private lemma evalMag_eq_of_evalZ_nat {z : Bool × List Bool} {n : ℕ}
    (h : vZ z = (n : ℤ)) : vMg z.2 = n := by
  unfold vZ at h
  cases hs : z.1 <;> simp [hs] at h
  · exact h
  · omega
private def eMg (bs : List Bool) : List Tok := bs.map Tok.ofBool
private def eZ (z : Bool × List Bool) : List Tok :=
  Tok.ofBool z.1 :: eMg z.2
private def eZL (zs : List (Bool × List Bool)) : List Tok :=
  zs.flatMap (fun z => eZ z ++ [.sep])
private lemma encodeZList_nil : eZL [] = [] := rfl
private lemma encodeZList_cons (z : Bool × List Bool) (zs : List (Bool × List Bool)) :
    eZL (z :: zs) = eZ z ++ [.sep] ++ eZL zs := by
  simp [eZL, List.append_assoc]
private lemma encodeZList_append (xs ys : List (Bool × List Bool)) :
    eZL (xs ++ ys) = eZL xs ++ eZL ys :=
  List.flatMap_append
private lemma encodeMag_noSep (bs : List Bool) : ∀ t ∈ eMg bs, t ≠ .sep := by
  intro t ht
  simp only [eMg, List.mem_map] at ht
  rcases ht with ⟨b, _, rfl⟩
  exact Tok.ofBool_ne_sep b
private lemma encodeZ_noSep (z : Bool × List Bool) : ∀ t ∈ eZ z, t ≠ .sep := by
  intro t ht
  simp only [eZ, List.mem_cons] at ht
  rcases ht with rfl | ht
  · exact Tok.ofBool_ne_sep z.1
  · exact encodeMag_noSep z.2 t ht
private lemma encodeZ_length (z : Bool × List Bool) : (eZ z).length = z.2.length + 1 := by
  simp [eZ, eMg]
private lemma encodeMag_length (bs : List Bool) : (eMg bs).length = bs.length :=
  List.length_map _
private lemma encodeZ_nonempty (z : Bool × List Bool) : eZ z ≠ [] := by
  simp [eZ]
private lemma encodeZList_cons_ne_nil (z : Bool × List Bool) (zs : List (Bool × List Bool)) :
    eZL (z :: zs) ≠ [] := by
  simp [eZL, eZ]
private def pkNE (w : WK) : CProg :=
  .peek (.wk w) (fun v o => { v with flag := o.isSome })
private def clrT (w : WK) : CProg :=
  .seq (pkNE w)
    (.while (fun v => v.flag)
      (.seq (.pop (.wk w) (fun v _ => v)) (pkNE w)))
private lemma clrTs (w : WK) :
    ∀ (ts : List Tok) (v : Reg) (S : Stks),
      S (.wk w) = ts →
      ∃ v' S', EB (clrT w) (v, S) (2 + 3 * ts.length) (v', S') ∧
        KC v' v ∧
        S' (.wk w) = [] ∧ (∀ k, k ≠ .wk w → S' k = S k) := by
  have hloop : ∀ (ts : List Tok) (v : Reg) (S : Stks),
      S (.wk w) = ts → v.flag = ts.isEmpty.not →
      ∃ v' S',
        EB (.while (fun v => v.flag) (.seq (.pop (.wk w) (fun v _ => v)) (pkNE w)))
          (v, S) (1 + 3 * ts.length) (v', S') ∧
        KC v' v ∧
        S' (.wk w) = [] ∧ (∀ k, k ≠ .wk w → S' k = S k) := by
    intro ts
    induction ts with
    | nil =>
      intro v S hS hfl
      refine ⟨v, S, eb_while_false (by simpa using hfl), KC.refl v, hS, fun _ _ => rfl⟩
    | cons t ts ih =>
      intro v S hS hfl
      have hfl' : v.flag = true := by simpa using hfl
      have hpop := ePo (K := CK) (Γ := CΓ) (.wk w) (fun v _ => v) v S
      have hS1 : update S (.wk w) (S (.wk w)).tail (.wk w) = ts := by
        simp [hS]
      have hpeek := ePk (K := CK) (Γ := CΓ) (.wk w)
        (fun v o => { v with flag := o.isSome }) v (update S (.wk w) (S (.wk w)).tail)
      have hfl1 : (({ v with flag := (update S (.wk w) (S (.wk w)).tail (.wk w)).head?.isSome } : Reg)).flag =
          ts.isEmpty.not := by
        rw [hS1]; cases ts <;> rfl
      obtain ⟨v', S', hrest, hkc, hSw', hfr⟩ := ih _ _ hS1 hfl1
      refine ⟨v', S', eM (eb_while_true hfl' (eS hpop hpeek) hrest) (by simp; omega),
        hkc, hSw', fun k hk => ?_⟩
      rw [hfr k hk, update_of_ne hk]
  intro ts v S hS
  have hp0 := ePk (K := CK) (Γ := CΓ) (.wk w) (fun v o => { v with flag := o.isSome }) v S
  have hfl0 : (({ v with flag := (S (.wk w)).head?.isSome } : Reg)).flag = ts.isEmpty.not := by
    rw [hS]; cases ts <;> rfl
  obtain ⟨v', S', hw, hkc, hSw', hfr⟩ := hloop ts _ S hS hfl0
  exact ⟨v', S', eM (eS hp0 hw) (by omega), hkc, hSw', hfr⟩
private def rvT (src dst : WK) : CProg :=
  .seq (pkNE src)
    (.while (fun v => v.flag)
      (.seq (.pop (.wk src) (fun v o => { v with tok := o }))
      (.seq (.push (.wk dst) (fun v => v.tok.getD .b0))
            (pkNE src))))
private lemma rvTs (src dst : WK) (hne : src ≠ dst) :
    ∀ (ts d0 : List Tok) (v : Reg) (S : Stks),
      S (.wk src) = ts → S (.wk dst) = d0 →
      ∃ v' S', EB (rvT src dst) (v, S) (2 + 4 * ts.length) (v', S') ∧
        KC v' v ∧ v'.cmp = v.cmp ∧
        S' (.wk src) = [] ∧ S' (.wk dst) = ts.reverse ++ d0 ∧
        (∀ k, k ≠ .wk src → k ≠ .wk dst → S' k = S k) := by
  have hneK : (CK.wk src) ≠ CK.wk dst := fun h => hne (wi h)
  have hloop : ∀ (ts d0 : List Tok) (v : Reg) (S : Stks),
      S (.wk src) = ts → S (.wk dst) = d0 → v.flag = ts.isEmpty.not →
      ∃ v' S',
        EB
          (.while (fun v => v.flag)
            (.seq (.pop (.wk src) (fun v o => { v with tok := o }))
            (.seq (.push (.wk dst) (fun v => v.tok.getD .b0))
                  (pkNE src))))
          (v, S) (1 + 4 * ts.length) (v', S') ∧
        KC v' v ∧ v'.cmp = v.cmp ∧
        S' (.wk src) = [] ∧ S' (.wk dst) = ts.reverse ++ d0 ∧
        (∀ k, k ≠ .wk src → k ≠ .wk dst → S' k = S k) := by
    intro ts
    induction ts with
    | nil =>
      intro d0 v S hS hD hfl
      exact ⟨v, S, eb_while_false (by simpa using hfl), KC.refl v, rfl, hS,
        by simpa using hD, fun _ _ _ => rfl⟩
    | cons t ts ih =>
      intro d0 v S hS hD hfl
      have hfl' : v.flag = true := by simpa using hfl
      have hpop := ePo (K := CK) (Γ := CΓ) (.wk src) (fun v o => { v with tok := o }) v S
      set v1 : Reg := { v with tok := (S (.wk src)).head? }
      set S1 : Stks := update S (.wk src) (S (.wk src)).tail
      have hv1 : v1.tok = some t := by simp [v1, hS]
      have hpush := ePu (K := CK) (Γ := CΓ) (.wk dst) (fun v => v.tok.getD .b0) v1 S1
      set S2 : Stks := update S1 (.wk dst) (v1.tok.getD .b0 :: S1 (.wk dst))
      have hS2src : S2 (.wk src) = ts := by
        simp [S2, S1, hneK, hS]
      have hS2dst : S2 (.wk dst) = t :: d0 := by
        simp [S2, S1, hneK.symm, hD, hv1]
      have hpeek := ePk (K := CK) (Γ := CΓ) (.wk src)
        (fun v o => { v with flag := o.isSome }) v1 S2
      have hfl2 : (({ v1 with flag := (S2 (.wk src)).head?.isSome } : Reg)).flag = ts.isEmpty.not := by
        rw [hS2src]; cases ts <;> rfl
      obtain ⟨v', S', hrest, hkc, hcmp, hSr', hSd', hfr⟩ := ih (t :: d0) _ S2 hS2src hS2dst hfl2
      refine ⟨v', S',
        eM (eb_while_true hfl' (eS hpop (eS hpush hpeek)) hrest) (by simp; omega),
        hkc, hcmp, hSr', by simpa [List.reverse_cons, List.append_assoc] using hSd',
        fun k hk1 hk2 => ?_⟩
      rw [hfr k hk1 hk2]
      simp [S2, S1, hk1, hk2]
  intro ts d0 v S hS hD
  have hp0 := ePk (K := CK) (Γ := CΓ) (.wk src) (fun v o => { v with flag := o.isSome }) v S
  have hfl0 : (({ v with flag := (S (.wk src)).head?.isSome } : Reg)).flag = ts.isEmpty.not := by
    rw [hS]; cases ts <;> rfl
  obtain ⟨v', S', hw, hkc, hcmp, hSr', hSd', hfr⟩ := hloop ts d0 _ S hS hD hfl0
  exact ⟨v', S', eM (eS hp0 hw) (by omega), hkc, hcmp, hSr', hSd', hfr⟩
private def rvT2 (src dst1 dst2 : WK) : CProg :=
  .seq (pkNE src)
    (.while (fun v => v.flag)
      (.seq (.pop (.wk src) (fun v o => { v with tok := o }))
      (.seq (.push (.wk dst1) (fun v => v.tok.getD .b0))
      (.seq (.push (.wk dst2) (fun v => v.tok.getD .b0))
            (pkNE src)))))
private lemma rvT2s (src dst1 dst2 : WK)
    (h1 : src ≠ dst1) (h2 : src ≠ dst2) (h12 : dst1 ≠ dst2) :
    ∀ (ts d1 d2 : List Tok) (v : Reg) (S : Stks),
      S (.wk src) = ts → S (.wk dst1) = d1 → S (.wk dst2) = d2 →
      ∃ v' S', EB (rvT2 src dst1 dst2) (v, S) (2 + 5 * ts.length) (v', S') ∧
        KC v' v ∧
        S' (.wk src) = [] ∧ S' (.wk dst1) = ts.reverse ++ d1 ∧ S' (.wk dst2) = ts.reverse ++ d2 ∧
        (∀ k, k ≠ .wk src → k ≠ .wk dst1 → k ≠ .wk dst2 → S' k = S k) := by
  have hk1 : (CK.wk src) ≠ CK.wk dst1 := fun h => h1 (wi h)
  have hk2 : (CK.wk src) ≠ CK.wk dst2 := fun h => h2 (wi h)
  have hk12 : (CK.wk dst1) ≠ CK.wk dst2 := fun h => h12 (wi h)
  have hloop : ∀ (ts d1 d2 : List Tok) (v : Reg) (S : Stks),
      S (.wk src) = ts → S (.wk dst1) = d1 → S (.wk dst2) = d2 → v.flag = ts.isEmpty.not →
      ∃ v' S',
        EB
          (.while (fun v => v.flag)
            (.seq (.pop (.wk src) (fun v o => { v with tok := o }))
            (.seq (.push (.wk dst1) (fun v => v.tok.getD .b0))
            (.seq (.push (.wk dst2) (fun v => v.tok.getD .b0))
                  (pkNE src)))))
          (v, S) (1 + 5 * ts.length) (v', S') ∧
        KC v' v ∧
        S' (.wk src) = [] ∧ S' (.wk dst1) = ts.reverse ++ d1 ∧ S' (.wk dst2) = ts.reverse ++ d2 ∧
        (∀ k, k ≠ .wk src → k ≠ .wk dst1 → k ≠ .wk dst2 → S' k = S k) := by
    intro ts
    induction ts with
    | nil =>
      intro d1 d2 v S hS hD1 hD2 hfl
      exact ⟨v, S, eb_while_false (by simpa using hfl), KC.refl v, hS,
        by simpa using hD1, by simpa using hD2, fun _ _ _ _ => rfl⟩
    | cons t ts ih =>
      intro d1 d2 v S hS hD1 hD2 hfl
      have hfl' : v.flag = true := by simpa using hfl
      have hpop := ePo (K := CK) (Γ := CΓ) (.wk src) (fun v o => { v with tok := o }) v S
      set v1 : Reg := { v with tok := (S (.wk src)).head? }
      set S1 : Stks := update S (.wk src) (S (.wk src)).tail
      have hv1 : v1.tok = some t := by simp [v1, hS]
      have hpush1 := ePu (K := CK) (Γ := CΓ) (.wk dst1) (fun v => v.tok.getD .b0) v1 S1
      set S2 : Stks := update S1 (.wk dst1) (v1.tok.getD .b0 :: S1 (.wk dst1))
      have hpush2 := ePu (K := CK) (Γ := CΓ) (.wk dst2) (fun v => v.tok.getD .b0) v1 S2
      set S3 : Stks := update S2 (.wk dst2) (v1.tok.getD .b0 :: S2 (.wk dst2))
      have hS3src : S3 (.wk src) = ts := by simp [S3, S2, S1, hk1, hk2, hS]
      have hS3d1 : S3 (.wk dst1) = t :: d1 := by simp [S3, S2, S1, hk1.symm, hk12, hD1, hv1]
      have hS3d2 : S3 (.wk dst2) = t :: d2 := by simp [S3, S2, S1, hk2.symm, hk12.symm, hD2, hv1]
      have hpeek := ePk (K := CK) (Γ := CΓ) (.wk src)
        (fun v o => { v with flag := o.isSome }) v1 S3
      have hfl3 : (({ v1 with flag := (S3 (.wk src)).head?.isSome } : Reg)).flag = ts.isEmpty.not := by
        rw [hS3src]; cases ts <;> rfl
      obtain ⟨v', S', hrest, hkc, hSr', hSd1', hSd2', hfr⟩ :=
        ih (t :: d1) (t :: d2) _ S3 hS3src hS3d1 hS3d2 hfl3
      refine ⟨v', S',
        eM (eb_while_true hfl' (eS hpop (eS hpush1 (eS hpush2 hpeek))) hrest)
          (by simp; omega),
        hkc, hSr',
        by simpa [List.reverse_cons, List.append_assoc] using hSd1',
        by simpa [List.reverse_cons, List.append_assoc] using hSd2',
        fun k ha hb hc => ?_⟩
      rw [hfr k ha hb hc]
      simp [S3, S2, S1, ha, hb, hc]
  intro ts d1 d2 v S hS hD1 hD2
  have hp0 := ePk (K := CK) (Γ := CΓ) (.wk src) (fun v o => { v with flag := o.isSome }) v S
  have hfl0 : (({ v with flag := (S (.wk src)).head?.isSome } : Reg)).flag = ts.isEmpty.not := by
    rw [hS]; cases ts <;> rfl
  obtain ⟨v', S', hw, hkc, hSr', hSd1', hSd2', hfr⟩ := hloop ts d1 d2 _ S hS hD1 hD2 hfl0
  exact ⟨v', S', eM (eS hp0 hw) (by omega), hkc, hSr', hSd1', hSd2', hfr⟩
private def cpT (src dst aux : WK) : CProg :=
  .seq (rvT src aux) (rvT2 aux src dst)
private lemma cpTs (src dst aux : WK)
    (h1 : src ≠ dst) (h2 : src ≠ aux) (h3 : dst ≠ aux) :
    ∀ (ts d0 : List Tok) (v : Reg) (S : Stks),
      S (.wk src) = ts → S (.wk dst) = d0 → S (.wk aux) = [] →
      ∃ v' S', EB (cpT src dst aux) (v, S) (4 + 9 * ts.length) (v', S') ∧
        KC v' v ∧
        S' (.wk src) = ts ∧ S' (.wk dst) = ts ++ d0 ∧ S' (.wk aux) = [] ∧
        (∀ k, k ≠ .wk src → k ≠ .wk dst → k ≠ .wk aux → S' k = S k) := by
  intro ts d0 v S hS hD hA
  obtain ⟨v1, S1, hstep1, hkc1, _, hS1s, hS1a, hfr1⟩ := rvTs src aux h2 ts [] v S hS hA
  have hS1d : S1 (.wk dst) = d0 := by
    rw [hfr1 (.wk dst) (fun h => h1 (wi h).symm) (fun h => h3 (wi h)), hD]
  rw [List.append_nil] at hS1a
  obtain ⟨v2, S2, hstep2, hkc2, hS2a, hS2s, hS2d, hfr2⟩ :=
    rvT2s aux src dst h2.symm h3.symm h1 ts.reverse [] d0 v1 S1 hS1a hS1s hS1d
  rw [List.reverse_reverse, List.append_nil] at hS2s
  rw [List.reverse_reverse] at hS2d
  refine ⟨v2, S2, eM (eS hstep1 hstep2) (by simp; omega),
    hkc2.trans hkc1, hS2s, hS2d, hS2a, fun k ha hb hc => ?_⟩
  rw [hfr2 k hc ha hb, hfr1 k ha hc]
private def pCSF (v : Reg) (o : Option Tok) : Reg :=
  match o with
  | some .b0 => { v with tok := some .b0, flag := true }
  | some .b1 => { v with tok := some .b1, flag := true }
  | _ => { v with tok := none, flag := false }
private lemma popCheckSepFn_kc (v : Reg) (o : Option Tok) : KC (pCSF v o) v := by
  cases o with
  | none => exact KC.refl v
  | some t => cases t <;> exact KC.refl v
private def popCheckSep (src : WK) : CProg :=
  .pop (.wk src) pCSF
private def pUS (src dst : WK) : CProg :=
  .seq (popCheckSep src)
    (.while (fun v => v.flag)
      (.seq (.push (.wk dst) (fun v => v.tok.getD .b0))
            (popCheckSep src)))
private lemma pUSs (src dst : WK) (hne : src ≠ dst) :
    ∀ (ts rest d0 : List Tok) (v : Reg) (S : Stks),
      (∀ t ∈ ts, t ≠ .sep) →
      S (.wk src) = ts ++ [.sep] ++ rest → S (.wk dst) = d0 →
      ∃ v' S', EB (pUS src dst) (v, S) (2 + 3 * ts.length) (v', S') ∧
        KC v' v ∧
        S' (.wk src) = rest ∧ S' (.wk dst) = ts.reverse ++ d0 ∧
        (∀ k, k ≠ .wk src → k ≠ .wk dst → S' k = S k) := by
  have hneK : (CK.wk src) ≠ CK.wk dst := fun h => hne (wi h)
  have hloop : ∀ (ts rest d0 : List Tok) (v : Reg) (S : Stks),
      (∀ t ∈ ts, t ≠ .sep) →
      (match ts with
      | [] => S (.wk src) = rest ∧ S (.wk dst) = d0 ∧ v.flag = false
      | t :: ts' => S (.wk src) = ts' ++ [.sep] ++ rest ∧ S (.wk dst) = d0 ∧
          v.tok = some t ∧ v.flag = true) →
      ∃ v' S',
        EB
          (.while (fun v => v.flag)
            (.seq (.push (.wk dst) (fun v => v.tok.getD .b0)) (popCheckSep src)))
          (v, S) (1 + 3 * ts.length) (v', S') ∧
        KC v' v ∧
        S' (.wk src) = rest ∧ S' (.wk dst) = ts.reverse ++ d0 ∧
        (∀ k, k ≠ .wk src → k ≠ .wk dst → S' k = S k) := by
    intro ts
    induction ts with
    | nil =>
      intro rest d0 v S _ ⟨hS, hD, hfl⟩
      exact ⟨v, S, eb_while_false hfl, KC.refl v, hS, by simpa using hD, fun _ _ _ => rfl⟩
    | cons t ts' ih =>
      intro rest d0 v S hno ⟨hS, hD, htok, hfl⟩
      have hpush := ePu (K := CK) (Γ := CΓ) (.wk dst) (fun v => v.tok.getD .b0) v S
      set S1 : Stks := update S (.wk dst) (v.tok.getD .b0 :: S (.wk dst))
      have hS1src : S1 (.wk src) = ts' ++ [.sep] ++ rest := by simp [S1, hneK, hS]
      have hS1dst : S1 (.wk dst) = t :: d0 := by simp [S1, hD, htok]
      have hpop := ePo (K := CK) (Γ := CΓ) (.wk src) pCSF v S1
      set S2 : Stks := update S1 (.wk src) (S1 (.wk src)).tail
      have hno' : ∀ x ∈ ts', x ≠ .sep := fun x hx => hno x (List.mem_cons_of_mem t hx)
      cases ts' with
      | nil =>
        have hS1src' : S1 (.wk src) = .sep :: rest := by simpa using hS1src
        have hS2src : S2 (.wk src) = rest := by simp [S2, hS1src']
        have hS2dst : S2 (.wk dst) = t :: d0 := by simp [S2, hneK.symm, hS1dst]
        have hcond : S2 (.wk src) = rest ∧ S2 (.wk dst) = t :: d0 ∧
            (pCSF v (S1 (.wk src)).head?).flag = false := by
          refine ⟨hS2src, hS2dst, ?_⟩
          simp [pCSF, hS1src']
        obtain ⟨v', S', hrest, hkc, hSr', hSd', hfr⟩ := ih rest (t :: d0) _ S2 hno' hcond
        refine ⟨v', S', eM (eb_while_true hfl (eS hpush hpop) hrest) (by simp),
          hkc.trans (popCheckSepFn_kc v _), hSr', by simpa using hSd', fun k ha hb => ?_⟩
        rw [hfr k ha hb]; simp [S2, S1, ha, hb]
      | cons t2 ts2 =>
        have ht2ne : t2 ≠ .sep := hno' t2 (List.mem_cons_self ..)
        have hS1src' : S1 (.wk src) = t2 :: (ts2 ++ [.sep] ++ rest) := by
          simp [hS1src, List.cons_append]
        have hS2src : S2 (.wk src) = ts2 ++ [.sep] ++ rest := by simp [S2, hS1src']
        have hS2dst : S2 (.wk dst) = t :: d0 := by simp [S2, hneK.symm, hS1dst]
        have hv2 : (pCSF v (S1 (.wk src)).head?).tok = some t2 ∧
            (pCSF v (S1 (.wk src)).head?).flag = true := by
          rw [hS1src']; cases t2 with
          | b0 => simp [pCSF]
          | b1 => simp [pCSF]
          | sep => exact absurd rfl ht2ne
        obtain ⟨v', S', hrest, hkc, hSr', hSd', hfr⟩ :=
          ih rest (t :: d0) _ S2 hno' ⟨hS2src, hS2dst, hv2.1, hv2.2⟩
        refine ⟨v', S', eM (eb_while_true hfl (eS hpush hpop) hrest) (by simp; omega),
          hkc.trans (popCheckSepFn_kc v _), hSr',
          by simpa [List.reverse_cons, List.append_assoc] using hSd', fun k ha hb => ?_⟩
        rw [hfr k ha hb]; simp [S2, S1, ha, hb]
  intro ts rest d0 v S hno hS hD
  have hpop0 := ePo (K := CK) (Γ := CΓ) (.wk src) pCSF v S
  set S1 : Stks := update S (.wk src) (S (.wk src)).tail
  cases ts with
  | nil =>
    have hS' : S (.wk src) = .sep :: rest := by simpa using hS
    have hS1s : S1 (.wk src) = rest := by simp [S1, hS']
    have hS1d : S1 (.wk dst) = d0 := by simp [S1, hneK.symm, hD]
    have hfl0 : (pCSF v (S (.wk src)).head?).flag = false := by
      simp [pCSF, hS']
    obtain ⟨v', S', hw, hkc, hSr', hSd', hfr⟩ := hloop [] rest d0 _ S1 hno ⟨hS1s, hS1d, hfl0⟩
    refine ⟨v', S', eM (eS hpop0 hw) (by simp), hkc.trans (popCheckSepFn_kc v _),
      hSr', hSd', fun k ha hb => ?_⟩
    rw [hfr k ha hb]; simp [S1, ha]
  | cons t ts' =>
    have htne : t ≠ .sep := hno t (List.mem_cons_self ..)
    have hS' : S (.wk src) = t :: (ts' ++ [.sep] ++ rest) := by simp [hS, List.cons_append]
    have hS1s : S1 (.wk src) = ts' ++ [.sep] ++ rest := by simp [S1, hS']
    have hS1d : S1 (.wk dst) = d0 := by simp [S1, hneK.symm, hD]
    have hv1 : (pCSF v (S (.wk src)).head?).tok = some t ∧
      (pCSF v (S (.wk src)).head?).flag = true := by
      rw [hS']; cases t with
      | b0 => simp [pCSF]
      | b1 => simp [pCSF]
      | sep => exact absurd rfl htne
    obtain ⟨v', S', hw, hkc, hSr', hSd', hfr⟩ :=
      hloop (t :: ts') rest d0 _ S1 hno ⟨hS1s, hS1d, hv1.1, hv1.2⟩
    refine ⟨v', S', eM (eS hpop0 hw) (by simp; omega), hkc.trans (popCheckSepFn_kc v _),
      hSr', hSd', fun k ha hb => ?_⟩
    rw [hfr k ha hb]; simp [S1, ha]
private def pUS2 (src dst1 dst2 : WK) : CProg :=
  .seq (popCheckSep src)
    (.while (fun v => v.flag)
      (.seq (.push (.wk dst1) (fun v => v.tok.getD .b0))
      (.seq (.push (.wk dst2) (fun v => v.tok.getD .b0))
            (popCheckSep src))))
private lemma pUS2s (src dst1 dst2 : WK)
    (h1 : src ≠ dst1) (h2 : src ≠ dst2) (h12 : dst1 ≠ dst2) :
    ∀ (ts rest d1 d2 : List Tok) (v : Reg) (S : Stks),
      (∀ t ∈ ts, t ≠ .sep) →
      S (.wk src) = ts ++ [.sep] ++ rest → S (.wk dst1) = d1 → S (.wk dst2) = d2 →
      ∃ v' S', EB (pUS2 src dst1 dst2) (v, S) (2 + 4 * ts.length) (v', S') ∧
        KC v' v ∧
        S' (.wk src) = rest ∧ S' (.wk dst1) = ts.reverse ++ d1 ∧ S' (.wk dst2) = ts.reverse ++ d2 ∧
        (∀ k, k ≠ .wk src → k ≠ .wk dst1 → k ≠ .wk dst2 → S' k = S k) := by
  have hk1 : (CK.wk src) ≠ CK.wk dst1 := fun h => h1 (wi h)
  have hk2 : (CK.wk src) ≠ CK.wk dst2 := fun h => h2 (wi h)
  have hk12 : (CK.wk dst1) ≠ CK.wk dst2 := fun h => h12 (wi h)
  have hloop : ∀ (ts rest d1 d2 : List Tok) (v : Reg) (S : Stks),
      (∀ t ∈ ts, t ≠ .sep) →
      (match ts with
      | [] => S (.wk src) = rest ∧ S (.wk dst1) = d1 ∧ S (.wk dst2) = d2 ∧ v.flag = false
      | t :: ts' => S (.wk src) = ts' ++ [.sep] ++ rest ∧ S (.wk dst1) = d1 ∧ S (.wk dst2) = d2 ∧
          v.tok = some t ∧ v.flag = true) →
      ∃ v' S',
        EB
          (.while (fun v => v.flag)
            (.seq (.push (.wk dst1) (fun v => v.tok.getD .b0))
            (.seq (.push (.wk dst2) (fun v => v.tok.getD .b0)) (popCheckSep src))))
          (v, S) (1 + 4 * ts.length) (v', S') ∧
        KC v' v ∧
        S' (.wk src) = rest ∧ S' (.wk dst1) = ts.reverse ++ d1 ∧ S' (.wk dst2) = ts.reverse ++ d2 ∧
        (∀ k, k ≠ .wk src → k ≠ .wk dst1 → k ≠ .wk dst2 → S' k = S k) := by
    intro ts
    induction ts with
    | nil =>
      intro rest d1 d2 v S _ ⟨hS, hD1, hD2, hfl⟩
      exact ⟨v, S, eb_while_false hfl, KC.refl v, hS, by simpa using hD1,
        by simpa using hD2, fun _ _ _ _ => rfl⟩
    | cons t ts' ih =>
      intro rest d1 d2 v S hno ⟨hS, hD1, hD2, htok, hfl⟩
      have hpush1 := ePu (K := CK) (Γ := CΓ) (.wk dst1) (fun v => v.tok.getD .b0) v S
      set S1 : Stks := update S (.wk dst1) (v.tok.getD .b0 :: S (.wk dst1))
      have hpush2 := ePu (K := CK) (Γ := CΓ) (.wk dst2) (fun v => v.tok.getD .b0) v S1
      set S2 : Stks := update S1 (.wk dst2) (v.tok.getD .b0 :: S1 (.wk dst2))
      have hS2src : S2 (.wk src) = ts' ++ [.sep] ++ rest := by simp [S2, S1, hk1, hk2, hS]
      have hS2d1 : S2 (.wk dst1) = t :: d1 := by simp [S2, S1, hk12, hD1, htok]
      have hS2d2 : S2 (.wk dst2) = t :: d2 := by simp [S2, S1, hk12.symm, hD2, htok]
      have hpop := ePo (K := CK) (Γ := CΓ) (.wk src) pCSF v S2
      set S3 : Stks := update S2 (.wk src) (S2 (.wk src)).tail
      have hno' : ∀ x ∈ ts', x ≠ .sep := fun x hx => hno x (List.mem_cons_of_mem t hx)
      cases ts' with
      | nil =>
        have hS2src' : S2 (.wk src) = .sep :: rest := by simpa using hS2src
        have hS3src : S3 (.wk src) = rest := by simp [S3, hS2src']
        have hS3d1 : S3 (.wk dst1) = t :: d1 := by simp [S3, hk1.symm, hS2d1]
        have hS3d2 : S3 (.wk dst2) = t :: d2 := by simp [S3, hk2.symm, hS2d2]
        have hfl3 : (pCSF v (S2 (.wk src)).head?).flag = false := by
          simp [pCSF, hS2src']
        obtain ⟨v', S', hrest, hkc, hSr', hSd1', hSd2', hfr⟩ :=
          ih rest (t :: d1) (t :: d2) _ S3 hno' ⟨hS3src, hS3d1, hS3d2, hfl3⟩
        refine ⟨v', S',
          eM (eb_while_true hfl (eS hpush1 (eS hpush2 hpop)) hrest) (by simp),
          hkc.trans (popCheckSepFn_kc v _), hSr', by simpa using hSd1', by simpa using hSd2',
          fun k ha hb hc => ?_⟩
        rw [hfr k ha hb hc]; simp [S3, S2, S1, ha, hb, hc]
      | cons t2 ts2 =>
        have ht2ne : t2 ≠ .sep := hno' t2 (List.mem_cons_self ..)
        have hS2src' : S2 (.wk src) = t2 :: (ts2 ++ [.sep] ++ rest) := by
          simp [hS2src, List.cons_append]
        have hS3src : S3 (.wk src) = ts2 ++ [.sep] ++ rest := by simp [S3, hS2src']
        have hS3d1 : S3 (.wk dst1) = t :: d1 := by simp [S3, hk1.symm, hS2d1]
        have hS3d2 : S3 (.wk dst2) = t :: d2 := by simp [S3, hk2.symm, hS2d2]
        have hv3 : (pCSF v (S2 (.wk src)).head?).tok = some t2 ∧
          (pCSF v (S2 (.wk src)).head?).flag = true := by
          rw [hS2src']; cases t2 with
          | b0 => simp [pCSF]
          | b1 => simp [pCSF]
          | sep => exact absurd rfl ht2ne
        obtain ⟨v', S', hrest, hkc, hSr', hSd1', hSd2', hfr⟩ :=
          ih rest (t :: d1) (t :: d2) _ S3 hno' ⟨hS3src, hS3d1, hS3d2, hv3.1, hv3.2⟩
        refine ⟨v', S',
          eM (eb_while_true hfl (eS hpush1 (eS hpush2 hpop)) hrest) (by simp; omega),
          hkc.trans (popCheckSepFn_kc v _), hSr',
          by simpa [List.reverse_cons, List.append_assoc] using hSd1',
          by simpa [List.reverse_cons, List.append_assoc] using hSd2',
          fun k ha hb hc => ?_⟩
        rw [hfr k ha hb hc]; simp [S3, S2, S1, ha, hb, hc]
  intro ts rest d1 d2 v S hno hS hD1 hD2
  have hpop0 := ePo (K := CK) (Γ := CΓ) (.wk src) pCSF v S
  set S1 : Stks := update S (.wk src) (S (.wk src)).tail
  cases ts with
  | nil =>
    have hS' : S (.wk src) = .sep :: rest := by simpa using hS
    have hS1s : S1 (.wk src) = rest := by simp [S1, hS']
    have hS1d1 : S1 (.wk dst1) = d1 := by simp [S1, hk1.symm, hD1]
    have hS1d2 : S1 (.wk dst2) = d2 := by simp [S1, hk2.symm, hD2]
    have hfl0 : (pCSF v (S (.wk src)).head?).flag = false := by
      simp [pCSF, hS']
    obtain ⟨v', S', hw, hkc, hSr', hSd1', hSd2', hfr⟩ :=
      hloop [] rest d1 d2 _ S1 hno ⟨hS1s, hS1d1, hS1d2, hfl0⟩
    refine ⟨v', S', eM (eS hpop0 hw) (by simp), hkc.trans (popCheckSepFn_kc v _),
      hSr', hSd1', hSd2', fun k ha hb hc => ?_⟩
    rw [hfr k ha hb hc]; simp [S1, ha]
  | cons t ts' =>
    have htne : t ≠ .sep := hno t (List.mem_cons_self ..)
    have hS' : S (.wk src) = t :: (ts' ++ [.sep] ++ rest) := by simp [hS, List.cons_append]
    have hS1s : S1 (.wk src) = ts' ++ [.sep] ++ rest := by simp [S1, hS']
    have hS1d1 : S1 (.wk dst1) = d1 := by simp [S1, hk1.symm, hD1]
    have hS1d2 : S1 (.wk dst2) = d2 := by simp [S1, hk2.symm, hD2]
    have hv1 : (pCSF v (S (.wk src)).head?).tok = some t ∧
      (pCSF v (S (.wk src)).head?).flag = true := by
      rw [hS']; cases t with
      | b0 => simp [pCSF]
      | b1 => simp [pCSF]
      | sep => exact absurd rfl htne
    obtain ⟨v', S', hw, hkc, hSr', hSd1', hSd2', hfr⟩ :=
      hloop (t :: ts') rest d1 d2 _ S1 hno ⟨hS1s, hS1d1, hS1d2, hv1.1, hv1.2⟩
    refine ⟨v', S', eM (eS hpop0 hw) (by simp; omega),
      hkc.trans (popCheckSepFn_kc v _),
      hSr', hSd1', hSd2', fun k ha hb hc => ?_⟩
    rw [hfr k ha hb hc]; simp [S1, ha]
private def mvZ1 (src dst : WK) : CProg :=
  .seq (.push (.wk w0) (fun _ => .sep))
  (.seq (pUS src w0)
  (.seq (.push (.wk dst) (fun _ => .sep))
        (pUS w0 dst)))
private lemma mvZ1s (src dst : WK)
    (hsd : src ≠ dst) (hsa : src ≠ w0) (hda : dst ≠ w0) :
    ∀ (z : Bool × List Bool) (rest d0 : List Tok) (v : Reg) (S : Stks),
      S (.wk src) = eZ z ++ [.sep] ++ rest → S (.wk dst) = d0 →
      ∃ v' S', EB (mvZ1 src dst) (v, S) (12 + 6 * z.2.length) (v', S') ∧
        KC v' v ∧
        S' (.wk src) = rest ∧ S' (.wk dst) = eZ z ++ [.sep] ++ d0 ∧
        (∀ k, k ≠ .wk src → k ≠ .wk dst → S' k = S k) := by
  intro z rest d0 v S hS hD
  have hksd : (CK.wk src) ≠ CK.wk dst := fun h => hsd (wi h)
  have hksa : (CK.wk src) ≠ CK.wk w0 := fun h => hsa (wi h)
  have hkda : (CK.wk dst) ≠ CK.wk w0 := fun h => hda (wi h)
  set a0 := S (.wk w0)
  have h1 := ePu (K := CK) (Γ := CΓ) (.wk w0) (fun _ => Tok.sep) v S
  set S1 : Stks := update S (.wk w0) (.sep :: a0)
  have hS1s : S1 (.wk src) = eZ z ++ [.sep] ++ rest := by simp [S1, hksa, hS]
  have hS1a : S1 (.wk w0) = .sep :: a0 := by simp [S1]
  have hS1d : S1 (.wk dst) = d0 := by simp [S1, hkda, hD]
  obtain ⟨v2, S2, h2, hkc2, hS2s, hS2a, hfr2⟩ :=
    pUSs src w0 hsa (eZ z) rest (.sep :: a0) v S1
      (encodeZ_noSep z) hS1s hS1a
  have hS2d : S2 (.wk dst) = d0 := by rw [hfr2 (.wk dst) hksd.symm hkda, hS1d]
  have h3 := ePu (K := CK) (Γ := CΓ) (.wk dst) (fun _ => Tok.sep) v2 S2
  set S3 : Stks := update S2 (.wk dst) (.sep :: S2 (.wk dst))
  have hS3a : S3 (.wk w0) = (eZ z).reverse ++ [.sep] ++ a0 := by
    simp [S3, hkda.symm, hS2a, List.append_assoc]
  have hS3d : S3 (.wk dst) = .sep :: d0 := by simp [S3, hS2d]
  have hnoRev : ∀ t ∈ (eZ z).reverse, t ≠ .sep := by
    intro t ht; exact encodeZ_noSep z t (List.mem_reverse.mp ht)
  obtain ⟨v4, S4, h4, hkc4, hS4a, hS4d, hfr4⟩ :=
    pUSs w0 dst hda.symm (eZ z).reverse a0 (.sep :: d0) v2 S3
      hnoRev hS3a hS3d
  rw [List.reverse_reverse] at hS4d
  have hS4s : S4 (.wk src) = rest := by
    rw [hfr4 (.wk src) hksa hksd]; simp [S3, hksd, hS2s]
  refine ⟨v4, S4,
    eM (eS h1 (eS h2 (eS h3 h4))) (by simp [encodeZ_length]; omega),
    hkc4.trans hkc2, hS4s, by simpa [List.append_assoc] using hS4d, fun k hk1 hk2 => ?_⟩
  by_cases hka : k = .wk w0
  · subst hka; exact hS4a
  · rw [hfr4 k hka hk2]
    simp only [S3, update_of_ne hk2]
    rw [hfr2 k hk1 hka]
    simp [S1, hka]
private def cpZ1 (src dst1 dst2 : WK) : CProg :=
  .seq (.push (.wk w0) (fun _ => .sep))
  (.seq (pUS src w0)
  (.seq (.push (.wk dst1) (fun _ => .sep))
  (.seq (.push (.wk dst2) (fun _ => .sep))
        (pUS2 w0 dst1 dst2))))
private lemma cpZ1s (src dst1 dst2 : WK)
    (h1 : src ≠ dst1) (h2 : src ≠ dst2) (h12 : dst1 ≠ dst2)
    (hsa : src ≠ w0) (h1a : dst1 ≠ w0) (h2a : dst2 ≠ w0) :
    ∀ (z : Bool × List Bool) (rest d1 d2 : List Tok) (v : Reg) (S : Stks),
      S (.wk src) = eZ z ++ [.sep] ++ rest → S (.wk dst1) = d1 → S (.wk dst2) = d2 →
      ∃ v' S', EB (cpZ1 src dst1 dst2) (v, S) (14 + 7 * z.2.length) (v', S') ∧
        KC v' v ∧
        S' (.wk src) = rest ∧
        S' (.wk dst1) = eZ z ++ [.sep] ++ d1 ∧
        S' (.wk dst2) = eZ z ++ [.sep] ++ d2 ∧
        (∀ k, k ≠ .wk src → k ≠ .wk dst1 → k ≠ .wk dst2 → S' k = S k) := by
  intro z rest d1 d2 v S hS hD1 hD2
  have hk1 : (CK.wk src) ≠ CK.wk dst1 := fun h => h1 (wi h)
  have hk2 : (CK.wk src) ≠ CK.wk dst2 := fun h => h2 (wi h)
  have hk12 : (CK.wk dst1) ≠ CK.wk dst2 := fun h => h12 (wi h)
  have hksa : (CK.wk src) ≠ CK.wk w0 := fun h => hsa (wi h)
  have hk1a : (CK.wk dst1) ≠ CK.wk w0 := fun h => h1a (wi h)
  have hk2a : (CK.wk dst2) ≠ CK.wk w0 := fun h => h2a (wi h)
  set a0 := S (.wk w0)
  have hstep1 := ePu (K := CK) (Γ := CΓ) (.wk w0) (fun _ => Tok.sep) v S
  set S1 : Stks := update S (.wk w0) (.sep :: a0)
  have hS1s : S1 (.wk src) = eZ z ++ [.sep] ++ rest := by simp [S1, hksa, hS]
  have hS1a : S1 (.wk w0) = .sep :: a0 := by simp [S1]
  have hS1d1 : S1 (.wk dst1) = d1 := by simp [S1, hk1a, hD1]
  have hS1d2 : S1 (.wk dst2) = d2 := by simp [S1, hk2a, hD2]
  obtain ⟨v2, S2, hstep2, hkc2, hS2s, hS2a, hfr2⟩ :=
    pUSs src w0 hsa (eZ z) rest (.sep :: a0) v S1
      (encodeZ_noSep z) hS1s hS1a
  have hS2d1 : S2 (.wk dst1) = d1 := by rw [hfr2 (.wk dst1) hk1.symm hk1a, hS1d1]
  have hS2d2 : S2 (.wk dst2) = d2 := by rw [hfr2 (.wk dst2) hk2.symm hk2a, hS1d2]
  have hstep3 := ePu (K := CK) (Γ := CΓ) (.wk dst1) (fun _ => Tok.sep) v2 S2
  set S3 : Stks := update S2 (.wk dst1) (.sep :: S2 (.wk dst1))
  have hstep4 := ePu (K := CK) (Γ := CΓ) (.wk dst2) (fun _ => Tok.sep) v2 S3
  set S4 : Stks := update S3 (.wk dst2) (.sep :: S3 (.wk dst2))
  have hS4a : S4 (.wk w0) = (eZ z).reverse ++ [.sep] ++ a0 := by
    simp [S4, S3, hk1a.symm, hk2a.symm, hS2a, List.append_assoc]
  have hS4d1 : S4 (.wk dst1) = .sep :: d1 := by simp [S4, S3, hk12, hS2d1]
  have hS4d2 : S4 (.wk dst2) = .sep :: d2 := by simp [S4, S3, hk12.symm, hS2d2]
  have hnoRev : ∀ t ∈ (eZ z).reverse, t ≠ .sep := by
    intro t ht; exact encodeZ_noSep z t (List.mem_reverse.mp ht)
  obtain ⟨v5, S5, hstep5, hkc5, hS5a, hS5d1, hS5d2, hfr5⟩ :=
    pUS2s w0 dst1 dst2 h1a.symm h2a.symm h12 (eZ z).reverse a0
      (.sep :: d1) (.sep :: d2) v2 S4 hnoRev hS4a hS4d1 hS4d2
  rw [List.reverse_reverse] at hS5d1 hS5d2
  have hS5s : S5 (.wk src) = rest := by
    rw [hfr5 (.wk src) hksa hk1 hk2]; simp [S4, S3, hk1, hk2, hS2s]
  refine ⟨v5, S5,
    eM (eS hstep1 (eS hstep2 (eS hstep3 (eS hstep4 hstep5))))
      (by simp [encodeZ_length]; omega),
    hkc5.trans hkc2, hS5s,
    by simpa [List.append_assoc] using hS5d1, by simpa [List.append_assoc] using hS5d2,
    fun k ha hb hc => ?_⟩
  by_cases hka : k = .wk w0
  · subst hka; exact hS5a
  · rw [hfr5 k hka hb hc]
    simp only [S4, S3, update_of_ne hc, update_of_ne hb]
    rw [hfr2 k ha hka]
    simp [S1, hka]
private def rvZL (src dst : WK) : CProg :=
  .seq (pkNE src)
    (.while (fun v => v.flag)
      (.seq (mvZ1 src dst) (pkNE src)))
private lemma rvZLs (src dst : WK)
    (hsd : src ≠ dst) (hsa : src ≠ w0) (hda : dst ≠ w0) :
    ∀ (zs : List (Bool × List Bool)) (B : ℕ) (d0 : List Tok) (v : Reg) (S : Stks),
      (∀ z ∈ zs, z.2.length ≤ B) →
      S (.wk src) = eZL zs → S (.wk dst) = d0 →
      ∃ v' S', EB (rvZL src dst) (v, S) (2 + zs.length * (14 + 6 * B)) (v', S') ∧
        KC v' v ∧
        S' (.wk src) = [] ∧ S' (.wk dst) = eZL zs.reverse ++ d0 ∧
        (∀ k, k ≠ .wk src → k ≠ .wk dst → S' k = S k) := by
  have hloop : ∀ (zs : List (Bool × List Bool)) (B : ℕ) (d0 : List Tok) (v : Reg) (S : Stks),
      (∀ z ∈ zs, z.2.length ≤ B) →
      S (.wk src) = eZL zs → S (.wk dst) = d0 → v.flag = zs.isEmpty.not →
      ∃ v' S',
        EB
          (.while (fun v => v.flag) (.seq (mvZ1 src dst) (pkNE src)))
          (v, S) (1 + zs.length * (14 + 6 * B)) (v', S') ∧
        KC v' v ∧
        S' (.wk src) = [] ∧ S' (.wk dst) = eZL zs.reverse ++ d0 ∧
        (∀ k, k ≠ .wk src → k ≠ .wk dst → S' k = S k) := by
    intro zs
    induction zs with
    | nil =>
      intro B d0 v S _ hS hD hfl
      exact ⟨v, S, eM (eb_while_false (by simpa using hfl)) (by simp), KC.refl v, hS,
        by simpa [encodeZList_nil] using hD, fun _ _ _ => rfl⟩
    | cons z zs' ih =>
      intro B d0 v S hB hS hD hfl
      have hfl' : v.flag = true := by simpa using hfl
      have hzB : z.2.length ≤ B := hB z (List.mem_cons_self ..)
      have hB' : ∀ x ∈ zs', x.2.length ≤ B := fun x hx => hB x (List.mem_cons_of_mem z hx)
      rw [encodeZList_cons] at hS
      obtain ⟨v1, S1, hmv, hkc1, hS1s, hS1d, hfr1⟩ :=
        mvZ1s src dst hsd hsa hda z (eZL zs') d0 v S hS hD
      have hpeek := ePk (K := CK) (Γ := CΓ) (.wk src)
        (fun v o => { v with flag := o.isSome }) v1 S1
      have hfl1 : (({ v1 with flag := (S1 (.wk src)).head?.isSome } : Reg)).flag =
          zs'.isEmpty.not := by
        rw [hS1s]; cases zs' with
        | nil => rfl
        | cons z' zs'' => simp [eZL, eZ]
      obtain ⟨v2, S2, hrest, hkc2, hS2s, hS2d, hfr2⟩ :=
        ih B (eZ z ++ [.sep] ++ d0) _ S1 hB' hS1s hS1d hfl1
      have hrev : eZL zs'.reverse ++ (eZ z ++ [.sep] ++ d0) =
          eZL (z :: zs').reverse ++ d0 := by
        simp [List.reverse_cons, encodeZList_append, encodeZList_cons, encodeZList_nil,
          List.append_assoc]
      refine ⟨v2, S2,
        eM (eb_while_true hfl' (eS hmv hpeek) hrest) (by
          simp only [List.length_cons]
          have : 6 * z.2.length ≤ 6 * B := Nat.mul_le_mul_left 6 hzB
          linarith),
        hkc2.trans hkc1, hS2s, hrev ▸ hS2d, fun k ha hb => by rw [hfr2 k ha hb, hfr1 k ha hb]⟩
  intro zs B d0 v S hB hS hD
  have hp0 := ePk (K := CK) (Γ := CΓ) (.wk src) (fun v o => { v with flag := o.isSome }) v S
  have hfl0 : (({ v with flag := (S (.wk src)).head?.isSome } : Reg)).flag = zs.isEmpty.not := by
    rw [hS]; cases zs with
    | nil => rfl
    | cons z zs' => simp [eZL, eZ]
  obtain ⟨v', S', hw, hkc, hSr', hSd', hfr⟩ := hloop zs B d0 _ S hB hS hD hfl0
  exact ⟨v', S', eM (eS hp0 hw) (by omega), hkc, hSr', hSd', hfr⟩
private def ngZ (w : WK) : CProg :=
  .seq (.pop (.wk w) (fun v o => { v with tok := o }))
       (.push (.wk w) (fun v => (v.tok.getD .b0).flip))
private lemma ngZs (w : WK) :
    ∀ (z : Bool × List Bool) (rest : List Tok) (v : Reg) (S : Stks),
      S (.wk w) = eZ z ++ [.sep] ++ rest →
      ∃ v' S', EB (ngZ w) (v, S) 2 (v', S') ∧
        KC v' v ∧
        S' (.wk w) = eZ (!z.1, z.2) ++ [.sep] ++ rest ∧
        (∀ k, k ≠ .wk w → S' k = S k) := by
  intro z rest v S hS
  have hpop := ePo (K := CK) (Γ := CΓ) (.wk w) (fun v o => { v with tok := o }) v S
  set v1 : Reg := { v with tok := (S (.wk w)).head? }
  set S1 : Stks := update S (.wk w) (S (.wk w)).tail
  have hpush := ePu (K := CK) (Γ := CΓ) (.wk w) (fun v => (v.tok.getD .b0).flip) v1 S1
  refine ⟨v1, update S1 (.wk w) ((v1.tok.getD .b0).flip :: S1 (.wk w)),
    eS hpop hpush, KC.refl v, ?_, fun k hk => ?_⟩
  · simp [S1, v1, hS, eZ, Tok.flip_ofBool]
  · simp [S1, hk]
private def pZ0 (w : WK) : CProg :=
  .seq (.push (.wk w) (fun _ => .sep))
       (.push (.wk w) (fun _ => .b0))
private lemma pZ0s (w : WK) (d0 : List Tok) (v : Reg) (S : Stks)
    (hD : S (.wk w) = d0) :
    ∃ v' S', EB (pZ0 w) (v, S) 2 (v', S') ∧
      KC v' v ∧
      S' (.wk w) = eZ (false, []) ++ [.sep] ++ d0 ∧
      (∀ k, k ≠ .wk w → S' k = S k) := by
  have h1 := ePu (K := CK) (Γ := CΓ) (.wk w) (fun _ => Tok.sep) v S
  set S1 : Stks := update S (.wk w) (.sep :: S (.wk w))
  have h2 := ePu (K := CK) (Γ := CΓ) (.wk w) (fun _ => Tok.b0) v S1
  refine ⟨v, update S1 (.wk w) (.b0 :: S1 (.wk w)), eS h1 h2,
    KC.refl v, ?_, fun k hk => ?_⟩
  · simp [S1, hD, eZ, eMg, Tok.ofBool]
  · simp [S1, hk]
private def pZ1 (w : WK) : CProg :=
  .seq (.push (.wk w) (fun _ => .sep))
  (.seq (.push (.wk w) (fun _ => .b1))
        (.push (.wk w) (fun _ => .b0)))
private lemma pZ1s (w : WK) (d0 : List Tok) (v : Reg) (S : Stks)
    (hD : S (.wk w) = d0) :
    ∃ v' S', EB (pZ1 w) (v, S) 3 (v', S') ∧
      KC v' v ∧
      S' (.wk w) = eZ (false, [true]) ++ [.sep] ++ d0 ∧
      (∀ k, k ≠ .wk w → S' k = S k) := by
  have h1 := ePu (K := CK) (Γ := CΓ) (.wk w) (fun _ => Tok.sep) v S
  set S1 : Stks := update S (.wk w) (.sep :: S (.wk w))
  have h2 := ePu (K := CK) (Γ := CΓ) (.wk w) (fun _ => Tok.b1) v S1
  set S2 : Stks := update S1 (.wk w) (.b1 :: S1 (.wk w))
  have h3 := ePu (K := CK) (Γ := CΓ) (.wk w) (fun _ => Tok.b0) v S2
  refine ⟨v, update S2 (.wk w) (.b0 :: S2 (.wk w)), eS h1 (eS h2 h3),
    KC.refl v, ?_, fun k hk => ?_⟩
  · simp [S2, S1, hD, eZ, eMg, Tok.ofBool]
  · simp [S2, S1, hk]
private def pZN1 (w : WK) : CProg :=
  .seq (.push (.wk w) (fun _ => .sep))
  (.seq (.push (.wk w) (fun _ => .b1))
        (.push (.wk w) (fun _ => .b1)))
private lemma pZN1s (w : WK) (d0 : List Tok) (v : Reg) (S : Stks)
    (hD : S (.wk w) = d0) :
    ∃ v' S', EB (pZN1 w) (v, S) 3 (v', S') ∧
      KC v' v ∧
      S' (.wk w) = eZ (true, [true]) ++ [.sep] ++ d0 ∧
      (∀ k, k ≠ .wk w → S' k = S k) := by
  have h1 := ePu (K := CK) (Γ := CΓ) (.wk w) (fun _ => Tok.sep) v S
  set S1 : Stks := update S (.wk w) (.sep :: S (.wk w))
  have h2 := ePu (K := CK) (Γ := CΓ) (.wk w) (fun _ => Tok.b1) v S1
  set S2 : Stks := update S1 (.wk w) (.b1 :: S1 (.wk w))
  have h3 := ePu (K := CK) (Γ := CΓ) (.wk w) (fun _ => Tok.b1) v S2
  refine ⟨v, update S2 (.wk w) (.b1 :: S2 (.wk w)), eS h1 (eS h2 h3),
    KC.refl v, ?_, fun k hk => ?_⟩
  · simp [S2, S1, hD, eZ, eMg, Tok.ofBool]
  · simp [S2, S1, hk]
private def unpZ (src mDst : WK) (toS1 : Bool) : CProg :=
  .seq (.pop (.wk src) (fun v o =>
    let b := (o.getD .b0).toBool
    if toS1 then { v with s1 := b } else { v with s2 := b }))
  (.seq (pUS src w4)
        (rvT w4 mDst))
private lemma unpZs (src mDst : WK) (toS1 : Bool)
    (hsm : src ≠ mDst) (hst : src ≠ w4) (hmt : mDst ≠ w4) :
    ∀ (z : Bool × List Bool) (rest : List Tok) (v : Reg) (S : Stks),
      S (.wk src) = eZ z ++ [.sep] ++ rest →
      S (.wk mDst) = [] → S (.wk w4) = [] →
      ∃ v' S', EB (unpZ src mDst toS1) (v, S) (5 + 7 * z.2.length) (v', S') ∧
        (if toS1 then v'.s1 = z.1 ∧ v'.s2 = v.s2 else v'.s2 = z.1 ∧ v'.s1 = v.s1) ∧
        v'.ok = v.ok ∧ v'.odd = v.odd ∧
        S' (.wk src) = rest ∧ S' (.wk mDst) = eMg z.2 ∧ S' (.wk w4) = [] ∧
        (∀ k, k ≠ .wk src → k ≠ .wk mDst → k ≠ .wk w4 → S' k = S k) := by
  intro z rest v S hS hM hT
  have hksm : (CK.wk src) ≠ CK.wk mDst := fun h => hsm (wi h)
  have hkst : (CK.wk src) ≠ CK.wk w4 := fun h => hst (wi h)
  have hkmt : (CK.wk mDst) ≠ CK.wk w4 := fun h => hmt (wi h)
  have hpop := ePo (K := CK) (Γ := CΓ) (.wk src)
    (fun v o => let b := (o.getD .b0).toBool; if toS1 then { v with s1 := b } else { v with s2 := b })
    v S
  set v1 : Reg :=
    let b := ((S (.wk src)).head?.getD .b0).toBool
    if toS1 then { v with s1 := b } else { v with s2 := b }
  set S1 : Stks := update S (.wk src) (S (.wk src)).tail
  have hv1s : (if toS1 then v1.s1 = z.1 ∧ v1.s2 = v.s2 else v1.s2 = z.1 ∧ v1.s1 = v.s1) ∧
      v1.ok = v.ok ∧ v1.odd = v.odd := by
    cases toS1 <;> simp [v1, hS, eZ, Tok.toBool_ofBool]
  have hS1s : S1 (.wk src) = eMg z.2 ++ [.sep] ++ rest := by
    simp [S1, hS, eZ]
  have hS1m : S1 (.wk mDst) = [] := by simp [S1, hksm.symm, hM]
  have hS1t : S1 (.wk w4) = [] := by simp [S1, hkst.symm, hT]
  obtain ⟨v2, S2, h2, hkc2, hS2s, hS2t, hfr2⟩ :=
    pUSs src w4 hst (eMg z.2) rest [] v1 S1
      (encodeMag_noSep z.2) hS1s hS1t
  rw [List.append_nil] at hS2t
  have hS2m : S2 (.wk mDst) = [] := by rw [hfr2 (.wk mDst) hksm.symm hkmt, hS1m]
  obtain ⟨v3, S3, h3, hkc3, _, hS3t, hS3m, hfr3⟩ :=
    rvTs w4 mDst hmt.symm (eMg z.2).reverse [] v2 S2 hS2t hS2m
  rw [List.reverse_reverse, List.append_nil] at hS3m
  have hS3s : S3 (.wk src) = rest := by rw [hfr3 (.wk src) hkst hksm, hS2s]
  have hkc := hkc3.trans hkc2
  refine ⟨v3, S3,
    eM (eS hpop (eS h2 h3)) (by simp [encodeMag_length]; omega),
    ?_, hkc.2.2.1.trans hv1s.2.1, hkc.2.2.2.trans hv1s.2.2,
    hS3s, hS3m, hS3t, fun k ha hb hc => ?_⟩
  · cases toS1
    · simp only [Bool.false_eq_true, ↓reduceIte] at hv1s ⊢
      exact ⟨hkc.2.1.trans hv1s.1.1, hkc.1.trans hv1s.1.2⟩
    · simp only [↓reduceIte] at hv1s ⊢
      exact ⟨hkc.1.trans hv1s.1.1, hkc.2.1.trans hv1s.1.2⟩
  · rw [hfr3 k hc hb, hfr2 k ha hc]; simp [S1, ha]
private def pkZ (mSrc dst : WK) (signFn : Reg → Bool) : CProg :=
  .seq (rvT mSrc w4)
  (.seq (.push (.wk dst) (fun _ => .sep))
  (.seq (rvT w4 dst)
        (.push (.wk dst) (fun v => Tok.ofBool (signFn v)))))
private lemma pkZs (mSrc dst : WK) (signFn : Reg → Bool)
    (hmd : mSrc ≠ dst) (hmt : mSrc ≠ w4) (hdt : dst ≠ w4)
    (hsign : ∀ v₁ v₂, KC v₁ v₂ → signFn v₁ = signFn v₂) :
    ∀ (bs : List Bool) (d0 : List Tok) (v : Reg) (S : Stks),
      S (.wk mSrc) = eMg bs → S (.wk dst) = d0 → S (.wk w4) = [] →
      ∃ v' S', EB (pkZ mSrc dst signFn) (v, S) (6 + 8 * bs.length) (v', S') ∧
        KC v' v ∧
        S' (.wk mSrc) = [] ∧ S' (.wk w4) = [] ∧
        S' (.wk dst) = eZ (signFn v, bs) ++ [.sep] ++ d0 ∧
        (∀ k, k ≠ .wk mSrc → k ≠ .wk dst → k ≠ .wk w4 → S' k = S k) := by
  intro bs d0 v S hM hD hT
  have hkmd : (CK.wk mSrc) ≠ CK.wk dst := fun h => hmd (wi h)
  have hkmt : (CK.wk mSrc) ≠ CK.wk w4 := fun h => hmt (wi h)
  have hkdt : (CK.wk dst) ≠ CK.wk w4 := fun h => hdt (wi h)
  obtain ⟨v1, S1, h1, hkc1, _, hS1m, hS1t, hfr1⟩ :=
    rvTs mSrc w4 hmt (eMg bs) [] v S hM hT
  rw [List.append_nil] at hS1t
  have hS1d : S1 (.wk dst) = d0 := by rw [hfr1 (.wk dst) hkmd.symm hkdt, hD]
  have h2 := ePu (K := CK) (Γ := CΓ) (.wk dst) (fun _ => Tok.sep) v1 S1
  set S2 : Stks := update S1 (.wk dst) (.sep :: S1 (.wk dst))
  have hS2t : S2 (.wk w4) = (eMg bs).reverse := by simp [S2, hkdt.symm, hS1t]
  have hS2d : S2 (.wk dst) = .sep :: d0 := by simp [S2, hS1d]
  obtain ⟨v3, S3, h3, hkc3, _, hS3t, hS3d, hfr3⟩ :=
    rvTs w4 dst hdt.symm (eMg bs).reverse (.sep :: d0) v1 S2 hS2t hS2d
  rw [List.reverse_reverse] at hS3d
  have h4 := ePu (K := CK) (Γ := CΓ) (.wk dst) (fun v => Tok.ofBool (signFn v)) v3 S3
  set S4 : Stks := update S3 (.wk dst) (Tok.ofBool (signFn v3) :: S3 (.wk dst))
  have hkc : KC v3 v := hkc3.trans hkc1
  have hS4m : S4 (.wk mSrc) = [] := by
    simp only [S4, update_of_ne hkmd]
    rw [hfr3 (.wk mSrc) hkmt hkmd]; simp [S2, hkmd, hS1m]
  have hS4t : S4 (.wk w4) = [] := by simp [S4, hkdt.symm, hS3t]
  have hS4d : S4 (.wk dst) = eZ (signFn v, bs) ++ [.sep] ++ d0 := by
    simp [S4, hS3d, hsign v3 v hkc, eZ, List.append_assoc]
  refine ⟨v3, S4,
    eM (eS h1 (eS h2 (eS h3 h4))) (by simp [encodeMag_length]; omega),
    hkc, hS4m, hS4t, hS4d, fun k ha hb hc => ?_⟩
  simp only [S4, update_of_ne hb]
  rw [hfr3 k hc hb]
  simp only [S2, update_of_ne hb]
  exact hfr1 k ha hc
private lemma evalMag_head_tail (bs : List Bool) :
    vMg bs = (if bs.headD false then 1 else 0) + 2 * vMg bs.tail := by
  cases bs with
  | nil => simp [vMg]
  | cons b bs' => simp [vMg]
private def aML : Bool → List Bool → List Bool → List Bool
  | false, [], [] => []
  | true, [], [] => [true]
  | c, da :: as, [] =>
    xor da c :: aML (c && da) as []
  | c, [], db :: bs =>
    xor db c :: aML (c && db) [] bs
  | c, da :: as, db :: bs =>
    xor da (xor db c) :: aML ((da && db) || (c && (da || db))) as bs
private lemma evalMag_addMagList (c : Bool) (a b : List Bool) :
    vMg (aML c a b) = vMg a + vMg b + (if c then 1 else 0) := by
  induction a generalizing c b with
  | nil =>
    induction b generalizing c with
    | nil => cases c <;> simp [aML, vMg]
    | cons db bs ihb =>
      simp only [aML, vMg]
      rw [ihb (c && db)]
      cases db <;> cases c <;> simp [vMg] <;> omega
  | cons da as iha =>
    cases b with
    | nil =>
      simp only [aML, vMg]
      rw [iha (c && da) []]
      cases da <;> cases c <;> simp [vMg] <;> omega
    | cons db bs =>
      simp only [aML, vMg]
      rw [iha ((da && db) || (c && (da || db))) bs]
      cases da <;> cases db <;> cases c <;> simp <;> omega
private lemma addMagList_length_le (c : Bool) (a b : List Bool) :
    (aML c a b).length ≤ max a.length b.length + 1 := by
  induction a generalizing c b with
  | nil =>
    induction b generalizing c with
    | nil => cases c <;> simp [aML]
    | cons db bs ihb =>
      simp only [aML, List.length_cons, List.length_nil]
      have h := ihb (c && db)
      simp at h ⊢; omega
  | cons da as iha =>
    cases b with
    | nil =>
      simp only [aML, List.length_cons, List.length_nil]
      have h := iha (c && da) []
      simp at h ⊢; omega
    | cons db bs =>
      simp only [aML, List.length_cons]
      have h := iha ((da && db) || (c && (da || db))) bs
      omega
private def checkAddCond (wA wB : WK) : CProg :=
  .seq (.peek (.wk wA) (fun v o => { v with bit := o.isSome }))
  (.seq (.peek (.wk wB) (fun v o => { v with bit2 := o.isSome }))
        (.load (fun v => { v with flag := v.bit || v.bit2 || v.carry })))
private def addMagStep (wA wB : WK) : CProg :=
  .seq (.pop (.wk wA) (fun v o => { v with bit := (o.getD .b0).toBool }))
  (.seq (.pop (.wk wB) (fun v o => { v with bit2 := (o.getD .b0).toBool }))
  (.seq (.push (.wk w4) (fun v => Tok.ofBool (xor v.bit (xor v.bit2 v.carry))))
  (.seq (.load (fun v => { v with carry := (v.bit && v.bit2) || (v.carry && (v.bit || v.bit2)) }))
        (checkAddCond wA wB))))
private def addMag (wA wB wRes : WK) : CProg :=
  .seq (.load (fun v => { v with carry := false }))
  (.seq (checkAddCond wA wB)
  (.seq (.while (fun v => v.flag) (addMagStep wA wB))
        (rvT w4 wRes)))
private lemma aMgs (wA wB wRes : WK)
    (hab : wA ≠ wB) (har : wA ≠ wRes) (hbr : wB ≠ wRes)
    (hat : wA ≠ w4) (hbt : wB ≠ w4) (hrt : wRes ≠ w4) :
    ∀ (a b : List Bool) (v : Reg) (S : Stks),
      S (.wk wA) = eMg a → S (.wk wB) = eMg b →
      S (.wk wRes) = [] → S (.wk w4) = [] →
      ∃ v' S',
        EB (addMag wA wB wRes) (v, S) (20 + 12 * (max a.length b.length + 1)) (v', S') ∧
        KC v' v ∧
        S' (.wk wA) = [] ∧ S' (.wk wB) = [] ∧ S' (.wk w4) = [] ∧
        S' (.wk wRes) = eMg (aML false a b) ∧
        (∀ k, k ≠ .wk wA → k ≠ .wk wB → k ≠ .wk wRes → k ≠ .wk w4 → S' k = S k) := by
  have hkab : (CK.wk wA) ≠ CK.wk wB := fun h => hab (wi h)
  have hkat : (CK.wk wA) ≠ CK.wk w4 := fun h => hat (wi h)
  have hkbt : (CK.wk wB) ≠ CK.wk w4 := fun h => hbt (wi h)
  have hcheck : ∀ (a b : List Bool) (v : Reg) (S : Stks),
      S (.wk wA) = eMg a → S (.wk wB) = eMg b →
      ∃ v', EB (checkAddCond wA wB) (v, S) 3 (v', S) ∧
        KC v' v ∧ v'.carry = v.carry ∧
        v'.flag = (a.isEmpty.not || b.isEmpty.not || v.carry) := by
    intro a b v S hA hB
    have h1 := ePk (K := CK) (Γ := CΓ) (.wk wA) (fun v o => { v with bit := o.isSome }) v S
    set v1 : Reg := { v with bit := (S (.wk wA)).head?.isSome }
    have h2 := ePk (K := CK) (Γ := CΓ) (.wk wB) (fun v o => { v with bit2 := o.isSome }) v1 S
    set v2 : Reg := { v1 with bit2 := (S (.wk wB)).head?.isSome }
    have h3 := eLd (K := CK) (Γ := CΓ)
      (fun v => { v with flag := v.bit || v.bit2 || v.carry }) v2 S
    refine ⟨{ v2 with flag := v2.bit || v2.bit2 || v2.carry },
      eS h1 (eS h2 h3), KC.refl v, rfl, ?_⟩
    simp only [v2, v1, hA, hB, eMg]
    cases a <;> cases b <;> simp
  have hloop : ∀ (n : ℕ) (a b : List Bool) (c : Bool) (d0 : List Tok) (v : Reg) (S : Stks),
      a.length + b.length = n →
      S (.wk wA) = eMg a → S (.wk wB) = eMg b → S (.wk w4) = d0 →
      v.carry = c → v.flag = (a.isEmpty.not || b.isEmpty.not || c) →
      ∃ v' S',
        EB (.while (fun v => v.flag) (addMagStep wA wB)) (v, S)
          (1 + 8 * (aML c a b).length) (v', S') ∧
        KC v' v ∧
        S' (.wk wA) = [] ∧ S' (.wk wB) = [] ∧
        S' (.wk w4) = (eMg (aML c a b)).reverse ++ d0 ∧
        (∀ k, k ≠ .wk wA → k ≠ .wk wB → k ≠ .wk w4 → S' k = S k) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a b c d0 v S hn hA hB hT hc hfl
      by_cases hdone : a = [] ∧ b = [] ∧ c = false
      · rcases hdone with ⟨rfl, rfl, rfl⟩
        have hfl' : v.flag = false := by simpa using hfl
        exact ⟨v, S, eM (eb_while_false hfl') (by simp [aML]), KC.refl v,
          hA, hB, by simpa [aML, eMg] using hT, fun _ _ _ _ => rfl⟩
      · have hfl' : v.flag = true := by
          rw [hfl]
          cases a with
          | nil =>
            cases b with
            | nil =>
              cases c with
              | false => exact absurd ⟨rfl, rfl, rfl⟩ hdone
              | true => rfl
            | cons _ _ => simp
          | cons _ _ => simp
        have hpop1 := ePo (K := CK) (Γ := CΓ) (.wk wA)
          (fun v o => { v with bit := (o.getD .b0).toBool }) v S
        set v1 : Reg := { v with bit := ((S (.wk wA)).head?.getD .b0).toBool }
        set S1 : Stks := update S (.wk wA) (S (.wk wA)).tail
        have hpop2 := ePo (K := CK) (Γ := CΓ) (.wk wB)
          (fun v o => { v with bit2 := (o.getD .b0).toBool }) v1 S1
        set v2 : Reg := { v1 with bit2 := ((S1 (.wk wB)).head?.getD .b0).toBool }
        set S2 : Stks := update S1 (.wk wB) (S1 (.wk wB)).tail
        have hv2bit : v2.bit = a.headD false := by
          simp only [v2, v1, hA, eMg]
          cases a with
          | nil => rfl
          | cons x xs => simp [Tok.toBool_ofBool]
        have hv2bit2 : v2.bit2 = b.headD false := by
          simp only [v2, S1, update_of_ne hkab.symm, hB, eMg]
          cases b with
          | nil => rfl
          | cons x xs => simp [Tok.toBool_ofBool]
        have hv2c : v2.carry = c := hc
        set da := a.headD false
        set db := b.headD false
        set sumBit := xor da (xor db c)
        set nextC := (da && db) || (c && (da || db))
        have hpush := ePu (K := CK) (Γ := CΓ) (.wk w4)
          (fun v => Tok.ofBool (xor v.bit (xor v.bit2 v.carry))) v2 S2
        set S3 : Stks := update S2 (.wk w4)
          (Tok.ofBool (xor v2.bit (xor v2.bit2 v2.carry)) :: S2 (.wk w4))
        have hload := eLd (K := CK) (Γ := CΓ)
          (fun v => { v with carry := (v.bit && v.bit2) || (v.carry && (v.bit || v.bit2)) }) v2 S3
        set v3 : Reg := { v2 with carry := (v2.bit && v2.bit2) || (v2.carry && (v2.bit || v2.bit2)) }
        have hS3a : S3 (.wk wA) = eMg a.tail := by
          simp only [S3, S2, S1, update_of_ne hkat, update_of_ne hkab,
            update_self, hA, eMg, List.map_tail]
        have hS3b : S3 (.wk wB) = eMg b.tail := by
          simp only [S3, S2, S1, update_of_ne hkbt, update_self,
            update_of_ne hkab.symm, hB, eMg, List.map_tail]
        have hS3t : S3 (.wk w4) = Tok.ofBool sumBit :: d0 := by
          simp only [S3, S2, S1, update_self, update_of_ne hkbt.symm,
            update_of_ne hkat.symm, hT, hv2bit, hv2bit2, hv2c, sumBit, da, db]
        have hv3c : v3.carry = nextC := by
          simp only [v3, hv2bit, hv2bit2, hv2c, nextC, da, db]
        obtain ⟨v4, hchk, hkc4, hv4c, hv4fl⟩ := hcheck a.tail b.tail v3 S3 hS3a hS3b
        have hbody : EB (addMagStep wA wB) (v, S) 7 (v4, S3) :=
          eS hpop1 (eS hpop2 (eS hpush (eS hload hchk)))
        have hkc_body : KC v4 v := hkc4
        by_cases hbothNil : a = [] ∧ b = []
        · rcases hbothNil with ⟨rfl, rfl⟩
          have hc1 : c = true := by cases c with | true => rfl | false => exact absurd ⟨rfl, rfl, rfl⟩ hdone
          subst hc1
          have hnc : nextC = false := rfl
          have hsb : sumBit = true := rfl
          have hv4fl' : v4.flag = false := by simp [hv4fl, hv3c, hnc]
          have hstop := eb_while_false (body := addMagStep wA wB) hv4fl' (S := S3)
          refine ⟨v4, S3, eM (eb_while_true hfl' hbody hstop) (by simp [aML]),
            hkc_body, hS3a, hS3b, by simpa [aML, eMg, hsb] using hS3t,
            fun k ha hb ht => ?_⟩
          simp only [S3, S2, S1, update_of_ne ht, update_of_ne hb,
            update_of_ne ha]
        · have hlt : a.tail.length + b.tail.length < n := by
            rw [← hn]; cases a with
            | nil => cases b with
              | nil => exact absurd ⟨rfl, rfl⟩ hbothNil
              | cons _ _ => simp
            | cons _ _ => cases b <;> (simp; try omega)
          have hadd_eq : aML c a b = sumBit :: aML nextC a.tail b.tail := by
            cases a with
            | nil => cases b with
              | nil => exact absurd ⟨rfl, rfl⟩ hbothNil
              | cons db bs => cases db <;> cases c <;> simp [aML, sumBit, nextC, da, db]
            | cons da' as => cases b with
              | nil => cases da' <;> cases c <;> simp [aML, sumBit, nextC, da, db]
              | cons db' bs => simp [aML, sumBit, nextC, da, db]
          obtain ⟨v5, S5, hrest, hkc5, hS5a, hS5b, hS5t, hfr5⟩ :=
            ih (a.tail.length + b.tail.length) hlt a.tail b.tail nextC
              (Tok.ofBool sumBit :: d0) v4 S3 rfl hS3a hS3b hS3t (hv4c.trans hv3c)
              (by rw [hv4fl, hv3c])
          refine ⟨v5, S5,
            eM (eb_while_true hfl' hbody hrest) (by rw [hadd_eq]; simp; omega),
            hkc5.trans hkc_body, hS5a, hS5b, ?_, fun k ha hb ht => ?_⟩
          · rw [hadd_eq]
            simpa [eMg, List.reverse_cons, List.append_assoc] using hS5t
          · rw [hfr5 k ha hb ht]
            simp only [S3, S2, S1, update_of_ne ht, update_of_ne hb,
              update_of_ne ha]
  intro a b v S hA hB hR hT
  have h0 := eLd (K := CK) (Γ := CΓ) (fun v => { v with carry := false }) v S
  set v0 : Reg := { v with carry := false }
  obtain ⟨v1, hchk0, hkc1, hv1c, hv1fl⟩ := hcheck a b v0 S hA hB
  obtain ⟨v2, S2, hw, hkc2, hS2a, hS2b, hS2t, hfr2⟩ :=
    hloop (a.length + b.length) a b false [] v1 S rfl hA hB hT hv1c hv1fl
  rw [List.append_nil] at hS2t
  have hS2r : S2 (.wk wRes) = [] := by
    rw [hfr2 (.wk wRes) (fun h => har (wi h).symm)
      (fun h => hbr (wi h).symm) (fun h => hrt (wi h)), hR]
  obtain ⟨v3, S3, hrev, hkc3, _, hS3t, hS3r, hfr3⟩ :=
    rvTs w4 wRes hrt.symm (eMg (aML false a b)).reverse [] v2 S2 hS2t hS2r
  rw [List.reverse_reverse, List.append_nil] at hS3r
  have hS3a : S3 (.wk wA) = [] := by
    rw [hfr3 (.wk wA) hkat (fun h => har (wi h)), hS2a]
  have hS3b : S3 (.wk wB) = [] := by
    rw [hfr3 (.wk wB) hkbt (fun h => hbr (wi h)), hS2b]
  have hlen := addMagList_length_le false a b
  refine ⟨v3, S3,
    eM (eS h0 (eS hchk0 (eS hw hrev))) (by
      simp only [List.length_reverse, encodeMag_length]; omega),
    hkc3.trans (hkc2.trans hkc1), hS3a, hS3b, hS3t, hS3r, fun k ha hb hr ht => ?_⟩
  rw [hfr3 k ht hr, hfr2 k ha hb ht]
private def cmpStep (acc : Fin 3) (da db : Bool) : Fin 3 :=
  match da, db with
  | false, true => 1
  | true, false => 2
  | _, _ => acc
private def cMA : Fin 3 → List Bool → List Bool → Fin 3
  | acc, [], [] => acc
  | acc, da :: as, [] => cMA (cmpStep acc da false) as []
  | acc, [], db :: bs => cMA (cmpStep acc false db) [] bs
  | acc, da :: as, db :: bs => cMA (cmpStep acc da db) as bs
private lemma cmpMagAux_spec (acc : Fin 3) (a b : List Bool) :
    cMA acc a b =
      if vMg a < vMg b then 1 else if vMg b < vMg a then 2 else acc := by
  induction a generalizing acc b with
  | nil =>
    induction b generalizing acc with
    | nil => simp [cMA, vMg]
    | cons db bs ihb =>
      simp only [cMA, vMg]
      rw [ihb (cmpStep acc false db)]
      by_cases h1 : 0 < vMg bs
      · have h2 : 0 < (if db then 1 else 0) + 2 * vMg bs := by
          cases db <;> (simp; try omega)
        simp [vMg, h1, h2]
      · have h0 : vMg bs = 0 := by omega
        cases db <;> simp [cmpStep, vMg, h0]
  | cons da as iha =>
    cases b with
    | nil =>
      simp only [cMA, vMg]
      rw [iha (cmpStep acc da false) []]
      by_cases h1 : 0 < vMg as
      · have h2 : 0 < (if da then 1 else 0) + 2 * vMg as := by
          cases da <;> (simp; try omega)
        simp [vMg, h1, h2]
      · have h0 : vMg as = 0 := by omega
        cases da <;> simp [cmpStep, vMg, h0]
    | cons db bs =>
      simp only [cMA, vMg]
      rw [iha (cmpStep acc da db) bs]
      by_cases hlt : vMg as < vMg bs
      · have h1 : (if da then 1 else 0) + 2 * vMg as < (if db then 1 else 0) + 2 * vMg bs := by
          cases da <;> cases db <;> simp <;> omega
        simp [hlt, h1]
      · by_cases hgt : vMg bs < vMg as
        · have h1 : ¬ ((if da then 1 else 0) + 2 * vMg as < (if db then 1 else 0) + 2 * vMg bs) := by
            cases da <;> cases db <;> simp <;> omega
          have h2 : (if db then 1 else 0) + 2 * vMg bs < (if da then 1 else 0) + 2 * vMg as := by
            cases da <;> cases db <;> simp <;> omega
          simp [hlt, hgt, h1, h2]
        · have heq : vMg as = vMg bs := by omega
          cases da <;> cases db <;> simp [cmpStep, heq]
private def checkOrNonEmpty (wA wB : WK) : CProg :=
  .seq (.peek (.wk wA) (fun v o => { v with bit := o.isSome }))
  (.seq (.peek (.wk wB) (fun v o => { v with bit2 := o.isSome }))
        (.load (fun v => { v with flag := v.bit || v.bit2 })))
private def popOptSaveFnA (v : Reg) (o : Option Tok) : Reg :=
  match o with
  | some t => { v with tok := some t, bit := t.toBool, carry := true }
  | none => { v with tok := none, bit := false, carry := false }
private def popOptSaveFnB (v : Reg) (o : Option Tok) : Reg :=
  match o with
  | some t => { v with tok := some t, bit2 := t.toBool, carry := true }
  | none => { v with tok := none, bit2 := false, carry := false }
private lemma popOptSaveFnA_kc (v : Reg) (o : Option Tok) : KC (popOptSaveFnA v o) v := by
  cases o <;> exact KC.refl v
private lemma popOptSaveFnB_kc (v : Reg) (o : Option Tok) : KC (popOptSaveFnB v o) v := by
  cases o <;> exact KC.refl v
private lemma popOptSaveFnA_cmp (v : Reg) (o : Option Tok) : (popOptSaveFnA v o).cmp = v.cmp := by
  cases o <;> rfl
private lemma popOptSaveFnB_cmp (v : Reg) (o : Option Tok) : (popOptSaveFnB v o).cmp = v.cmp := by
  cases o <;> rfl
private lemma popOptSaveFnB_bit (v : Reg) (o : Option Tok) : (popOptSaveFnB v o).bit = v.bit := by
  cases o <;> rfl
private def cmpMagStep (wA wB : WK) : CProg :=
  .seq (.pop (.wk wA) popOptSaveFnA)
  (.seq (.ite (fun v => v.carry) (.push (.wk w4) (fun v => v.tok.getD .b0)) .nop)
  (.seq (.pop (.wk wB) popOptSaveFnB)
  (.seq (.ite (fun v => v.carry) (.push (.wk w5) (fun v => v.tok.getD .b0)) .nop)
  (.seq (.load (fun v => { v with cmp := cmpStep v.cmp v.bit v.bit2 }))
        (checkOrNonEmpty wA wB)))))
private def cmpMag (wA wB : WK) : CProg :=
  .seq (.load (fun v => { v with cmp := 0 }))
  (.seq (checkOrNonEmpty wA wB)
  (.seq (.while (fun v => v.flag) (cmpMagStep wA wB))
  (.seq (rvT w4 wA)
        (rvT w5 wB))))
private lemma cMgs (wA wB : WK)
    (hab : wA ≠ wB)
    (hat1 : wA ≠ w4) (hat2 : wA ≠ w5)
    (hbt1 : wB ≠ w4) (hbt2 : wB ≠ w5) :
    ∀ (a b : List Bool) (v : Reg) (S : Stks),
      S (.wk wA) = eMg a → S (.wk wB) = eMg b →
      S (.wk w4) = [] → S (.wk w5) = [] →
      ∃ v' S',
        EB (cmpMag wA wB) (v, S) (20 + 20 * (a.length + b.length)) (v', S') ∧
        KC v' v ∧
        v'.cmp = (if vMg a < vMg b then 1 else if vMg b < vMg a then 2 else 0) ∧
        (∀ k, S' k = S k) := by
  have hkab : (CK.wk wA) ≠ CK.wk wB := fun h => hab (wi h)
  have hkat1 : (CK.wk wA) ≠ CK.wk w4 := fun h => hat1 (wi h)
  have hkat2 : (CK.wk wA) ≠ CK.wk w5 := fun h => hat2 (wi h)
  have hkbt1 : (CK.wk wB) ≠ CK.wk w4 := fun h => hbt1 (wi h)
  have hkbt2 : (CK.wk wB) ≠ CK.wk w5 := fun h => hbt2 (wi h)
  have hkt12 : (CK.wk w4) ≠ CK.wk w5 := by decide
  have hchk : ∀ (a b : List Bool) (v : Reg) (S : Stks),
      S (.wk wA) = eMg a → S (.wk wB) = eMg b →
      ∃ v', EB (checkOrNonEmpty wA wB) (v, S) 3 (v', S) ∧
        KC v' v ∧ v'.cmp = v.cmp ∧
        v'.flag = (a.isEmpty.not || b.isEmpty.not) := by
    intro a b v S hA hB
    have h1 := ePk (K := CK) (Γ := CΓ) (.wk wA) (fun v o => { v with bit := o.isSome }) v S
    set v1 : Reg := { v with bit := (S (.wk wA)).head?.isSome }
    have h2 := ePk (K := CK) (Γ := CΓ) (.wk wB) (fun v o => { v with bit2 := o.isSome }) v1 S
    set v2 : Reg := { v1 with bit2 := (S (.wk wB)).head?.isSome }
    have h3 := eLd (K := CK) (Γ := CΓ) (fun v => { v with flag := v.bit || v.bit2 }) v2 S
    refine ⟨{ v2 with flag := v2.bit || v2.bit2 }, eS h1 (eS h2 h3),
      KC.refl v, rfl, ?_⟩
    simp only [v2, v1, hA, hB, eMg]
    cases a <;> cases b <;> simp
  have hloop : ∀ (n : ℕ) (a b : List Bool) (acc : Fin 3) (t1 t2 : List Tok) (v : Reg) (S : Stks),
      a.length + b.length = n →
      S (.wk wA) = eMg a → S (.wk wB) = eMg b →
      S (.wk w4) = t1 → S (.wk w5) = t2 →
      v.cmp = acc → v.flag = (a.isEmpty.not || b.isEmpty.not) →
      ∃ v' S',
        EB (.while (fun v => v.flag) (cmpMagStep wA wB)) (v, S)
          (1 + 11 * (a.length + b.length)) (v', S') ∧
        KC v' v ∧
        v'.cmp = cMA acc a b ∧
        S' (.wk wA) = [] ∧ S' (.wk wB) = [] ∧
        S' (.wk w4) = (eMg a).reverse ++ t1 ∧
        S' (.wk w5) = (eMg b).reverse ++ t2 ∧
        (∀ k, k ≠ .wk wA → k ≠ .wk wB → k ≠ .wk w4 → k ≠ .wk w5 → S' k = S k) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a b acc t1 t2 v S hn hA hB hT1 hT2 hcmp hfl
      by_cases hnil : a = [] ∧ b = []
      · rcases hnil with ⟨rfl, rfl⟩
        exact ⟨v, S, eM (eb_while_false (by simpa using hfl)) (by simp),
          KC.refl v, by simpa [cMA] using hcmp, hA, hB,
          by simpa [eMg] using hT1, by simpa [eMg] using hT2, fun _ _ _ _ _ => rfl⟩
      · have hfl' : v.flag = true := by
          rw [hfl]; cases a with
          | nil => cases b with | nil => exact absurd ⟨rfl, rfl⟩ hnil | cons _ _ => simp
          | cons _ _ => simp
        set t1' : List Tok := match a with | [] => t1 | x :: _ => Tok.ofBool x :: t1
        set t2' : List Tok := match b with | [] => t2 | x :: _ => Tok.ofBool x :: t2
        have hpop1 := ePo (K := CK) (Γ := CΓ) (.wk wA) popOptSaveFnA v S
        set v1 : Reg := popOptSaveFnA v (S (.wk wA)).head?
        set S1 : Stks := update S (.wk wA) (S (.wk wA)).tail
        have hstepA : ∃ S2,
            EB (.ite (fun v => v.carry) (.push (.wk w4) (fun v => v.tok.getD .b0)) .nop)
              (v1, S1) 2 (v1, S2) ∧
            S2 (.wk wA) = eMg a.tail ∧
            S2 (.wk wB) = eMg b ∧
            S2 (.wk w4) = t1' ∧
            S2 (.wk w5) = t2 ∧
            v1.bit = a.headD false ∧
            (∀ k, k ≠ .wk wA → k ≠ .wk w4 → S2 k = S k) := by
          cases a with
          | nil =>
            have hcar : v1.carry = false := by simp [v1, popOptSaveFnA, hA, eMg]
            refine ⟨S1, eM (eIF hcar (eNp v1 S1)) (by omega),
              by simp [S1, hA, eMg], by simp [S1, hkab.symm, hB],
              by simp [S1, hkat1.symm, hT1, t1'], by simp [S1, hkat2.symm, hT2],
              by simp [v1, popOptSaveFnA, hA, eMg],
              fun k ha _ => by simp [S1, ha]⟩
          | cons da as =>
            have hcar : v1.carry = true := by simp [v1, popOptSaveFnA, hA, eMg]
            have htok : v1.tok = some (Tok.ofBool da) := by simp [v1, popOptSaveFnA, hA, eMg]
            have hpush := ePu (K := CK) (Γ := CΓ) (.wk w4)
              (fun v => v.tok.getD .b0) v1 S1
            set S2 : Stks := update S1 (.wk w4) (v1.tok.getD .b0 :: S1 (.wk w4))
            refine ⟨S2, eIT hcar hpush,
              by simp [S2, S1, hkat1, hA, eMg],
              by simp [S2, S1, hkbt1, hkab.symm, hB],
              by simp [S2, S1, hkat1.symm, hT1, htok, t1'],
              by simp [S2, S1, hkt12.symm, hkat2.symm, hT2],
              by simp [v1, popOptSaveFnA, hA, eMg, Tok.toBool_ofBool],
              fun k ha ht1 => by simp [S2, S1, ha, ht1]⟩
        obtain ⟨S2, hiteA, hS2a, hS2b, hS2t1, hS2t2, hv1bit, hfrA⟩ := hstepA
        have hv1cmp : v1.cmp = acc := (popOptSaveFnA_cmp v _).trans hcmp
        have hpop2 := ePo (K := CK) (Γ := CΓ) (.wk wB) popOptSaveFnB v1 S2
        set v2 : Reg := popOptSaveFnB v1 (S2 (.wk wB)).head?
        set S3 : Stks := update S2 (.wk wB) (S2 (.wk wB)).tail
        have hv2bit : v2.bit = a.headD false := (popOptSaveFnB_bit v1 _).trans hv1bit
        have hv2cmp : v2.cmp = acc := (popOptSaveFnB_cmp v1 _).trans hv1cmp
        have hstepB : ∃ S4,
            EB (.ite (fun v => v.carry) (.push (.wk w5) (fun v => v.tok.getD .b0)) .nop)
              (v2, S3) 2 (v2, S4) ∧
            S4 (.wk wA) = eMg a.tail ∧
            S4 (.wk wB) = eMg b.tail ∧
            S4 (.wk w4) = t1' ∧
            S4 (.wk w5) = t2' ∧
            v2.bit2 = b.headD false ∧
            (∀ k, k ≠ .wk wB → k ≠ .wk w5 → S4 k = S2 k) := by
          cases b with
          | nil =>
            have hcar : v2.carry = false := by simp [v2, popOptSaveFnB, hS2b, eMg]
            refine ⟨S3, eM (eIF hcar (eNp v2 S3)) (by omega),
              by simp [S3, hkab, hS2a], by simp [S3, hS2b, eMg],
              by simp [S3, hkbt1.symm, hS2t1], by simp [S3, hkbt2.symm, hS2t2, t2'],
              by simp [v2, popOptSaveFnB, hS2b, eMg],
              fun k hb _ => by simp [S3, hb]⟩
          | cons db bs =>
            have hcar : v2.carry = true := by simp [v2, popOptSaveFnB, hS2b, eMg]
            have htok : v2.tok = some (Tok.ofBool db) := by simp [v2, popOptSaveFnB, hS2b, eMg]
            have hpush := ePu (K := CK) (Γ := CΓ) (.wk w5)
              (fun v => v.tok.getD .b0) v2 S3
            set S4 : Stks := update S3 (.wk w5) (v2.tok.getD .b0 :: S3 (.wk w5))
            refine ⟨S4, eIT hcar hpush,
              by simp [S4, S3, hkat2, hkab, hS2a],
              by simp [S4, S3, hkbt2, hS2b, eMg],
              by simp [S4, S3, hkt12, hkbt1.symm, hS2t1],
              by simp [S4, S3, hkbt2.symm, hS2t2, htok, t2'],
              by simp [v2, popOptSaveFnB, hS2b, eMg, Tok.toBool_ofBool],
              fun k hb ht2 => by simp [S4, S3, hb, ht2]⟩
        obtain ⟨S4, hiteB, hS4a, hS4b, hS4t1, hS4t2, hv2bit2, hfrB⟩ := hstepB
        have hload := eLd (K := CK) (Γ := CΓ)
          (fun v => { v with cmp := cmpStep v.cmp v.bit v.bit2 }) v2 S4
        set v3 : Reg := { v2 with cmp := cmpStep v2.cmp v2.bit v2.bit2 }
        have hv3cmp : v3.cmp = cmpStep acc (a.headD false) (b.headD false) := by
          simp [v3, hv2cmp, hv2bit, hv2bit2]
        obtain ⟨v4, hchk4, hkc4, hv4cmp, hv4fl⟩ := hchk a.tail b.tail v3 S4 hS4a hS4b
        have hbody : EB (cmpMagStep wA wB) (v, S) 10 (v4, S4) :=
          eS hpop1 (eS hiteA (eS hpop2 (eS hiteB (eS hload hchk4))))
        have hkc_body : KC v4 v :=
          hkc4.trans ((popOptSaveFnB_kc v1 _).trans (popOptSaveFnA_kc v _))
        have hlt : a.tail.length + b.tail.length < n := by
          rw [← hn]; cases a with
          | nil => cases b with | nil => exact absurd ⟨rfl, rfl⟩ hnil | cons _ _ => simp
          | cons _ _ => cases b <;> (simp; try omega)
        have hcmp_eq : cMA acc a b =
            cMA (cmpStep acc (a.headD false) (b.headD false)) a.tail b.tail := by
          cases a with
          | nil => cases b with
            | nil => exact absurd ⟨rfl, rfl⟩ hnil
            | cons _ _ => simp [cMA]
          | cons _ _ => cases b <;> simp [cMA]
        obtain ⟨v5, S5, hrest, hkc5, hv5cmp, hS5a, hS5b, hS5t1, hS5t2, hfr5⟩ :=
          ih (a.tail.length + b.tail.length) hlt a.tail b.tail
            (cmpStep acc (a.headD false) (b.headD false)) t1' t2'
            v4 S4 rfl hS4a hS4b hS4t1 hS4t2 (hv4cmp.trans hv3cmp) hv4fl
        refine ⟨v5, S5,
          eM (eb_while_true hfl' hbody hrest) (by omega),
          hkc5.trans hkc_body, hcmp_eq.symm ▸ hv5cmp, hS5a, hS5b, ?_, ?_,
          fun k ha hb ht1 ht2 => ?_⟩
        · cases a with
          | nil => simpa [eMg, t1'] using hS5t1
          | cons da as => simpa [eMg, t1', List.reverse_cons, List.append_assoc] using hS5t1
        · cases b with
          | nil => simpa [eMg, t2'] using hS5t2
          | cons db bs => simpa [eMg, t2', List.reverse_cons, List.append_assoc] using hS5t2
        · rw [hfr5 k ha hb ht1 ht2, hfrB k hb ht2, hfrA k ha ht1]
  intro a b v S hA hB hT1 hT2
  have h0 := eLd (K := CK) (Γ := CΓ) (fun v => { v with cmp := 0 }) v S
  set v0 : Reg := { v with cmp := 0 }
  obtain ⟨v1, hchk0, hkc1, hv1cmp, hv1fl⟩ := hchk a b v0 S hA hB
  obtain ⟨v2, S2, hw, hkc2, hv2cmp, hS2a, hS2b, hS2t1, hS2t2, hfr2⟩ :=
    hloop (a.length + b.length) a b 0 [] [] v1 S rfl hA hB hT1 hT2 hv1cmp hv1fl
  rw [List.append_nil] at hS2t1 hS2t2
  obtain ⟨v3, S3, hr1, hkc3, hv3cmp, hS3t1, hS3a, hfr3⟩ :=
    rvTs w4 wA hat1.symm (eMg a).reverse [] v2 S2 hS2t1 hS2a
  rw [List.reverse_reverse, List.append_nil] at hS3a
  have hS3t2 : S3 (.wk w5) = (eMg b).reverse := by
    rw [hfr3 (.wk w5) hkt12.symm hkat2.symm, hS2t2]
  have hS3b : S3 (.wk wB) = [] := by
    rw [hfr3 (.wk wB) hkbt1 hkab.symm, hS2b]
  obtain ⟨v4, S4, hr2, hkc4, hv4cmp, hS4t2, hS4b, hfr4⟩ :=
    rvTs w5 wB hbt2.symm (eMg b).reverse [] v3 S3 hS3t2 hS3b
  rw [List.reverse_reverse, List.append_nil] at hS4b
  have hS4all : ∀ k, S4 k = S k := by
    intro k
    by_cases hkb : k = .wk wB
    · subst hkb; rw [hS4b, hB]
    · by_cases hkt2 : k = .wk w5
      · subst hkt2; rw [hS4t2, hT2]
      · rw [hfr4 k hkt2 hkb]
        by_cases hka : k = .wk wA
        · subst hka; rw [hS3a, hA]
        · by_cases hkt1 : k = .wk w4
          · subst hkt1; rw [hS3t1, hT1]
          · rw [hfr3 k hkt1 hka, hfr2 k hka hkb hkt1 hkt2]
  refine ⟨v4, S4,
    eM (eS h0 (eS hchk0 (eS hw (eS hr1 hr2)))) (by
      simp only [List.length_reverse, encodeMag_length]; omega),
    hkc4.trans (hkc3.trans (hkc2.trans hkc1)),
    by rw [hv4cmp, hv3cmp, hv2cmp, cmpMagAux_spec],
    hS4all⟩
private def sML : Bool → List Bool → List Bool → List Bool
  | _, [], [] => []
  | bw, da :: as, [] =>
    xor da bw :: sML (!da && bw) as []
  | bw, [], db :: bs =>
    xor db bw :: sML (db || bw) [] bs
  | bw, da :: as, db :: bs =>
    xor da (xor db bw) :: sML ((!da && db) || (bw && (!da || db))) as bs
private lemma evalMag_subMagList (bw : Bool) (a b : List Bool)
    (hle : vMg b + (if bw then 1 else 0) ≤ vMg a) :
    vMg (sML bw a b) = vMg a - (vMg b + (if bw then 1 else 0)) := by
  induction a generalizing bw b with
  | nil =>
    induction b generalizing bw with
    | nil => cases bw <;> simp [sML, vMg] at hle ⊢
    | cons db bs ihb =>
      simp only [vMg] at hle
      have hdb : db = false := by cases db with | false => rfl | true => simp at hle
      have hbs : vMg bs = 0 := by omega
      have hbw : bw = false := by cases bw with | false => rfl | true => simp at hle
      subst hdb; subst hbw
      simp only [sML, Bool.false_or, Bool.xor_false, vMg]
      rw [ihb false (by simp [vMg, hbs])]
      simp [vMg, hbs]
  | cons da as iha =>
    cases b with
    | nil =>
      simp only [sML, vMg]
      have hle' : vMg [] + (if !da && bw then 1 else 0) ≤ vMg as := by
        simp only [vMg] at hle ⊢
        cases da <;> cases bw <;> simp at hle ⊢; all_goals omega
      rw [iha (!da && bw) [] hle']
      simp only [vMg] at hle ⊢
      cases da <;> cases bw <;> simp at hle ⊢; all_goals omega
    | cons db bs =>
      simp only [sML, vMg]
      have hle' : vMg bs + (if (!da && db) || (bw && (!da || db)) then 1 else 0) ≤
          vMg as := by
        simp only [vMg] at hle
        cases da <;> cases db <;> cases bw <;> simp at hle ⊢ <;> omega
      rw [iha ((!da && db) || (bw && (!da || db))) bs hle']
      simp only [vMg] at hle ⊢
      cases da <;> cases db <;> cases bw <;> simp at hle ⊢ <;> omega
private lemma subMagList_length (bw : Bool) (a b : List Bool) :
    (sML bw a b).length = max a.length b.length := by
  induction a generalizing bw b with
  | nil =>
    induction b generalizing bw with
    | nil => simp [sML]
    | cons db bs ihb =>
      simp only [sML, List.length_cons, List.length_nil]
      rw [ihb (db || bw)]; simp
  | cons da as iha =>
    cases b with
    | nil =>
      simp only [sML, List.length_cons, List.length_nil]
      rw [iha (!da && bw) []]; simp
    | cons db bs =>
      simp only [sML, List.length_cons]
      rw [iha ((!da && db) || (bw && (!da || db))) bs]; omega
private def subMagStep (wA wB : WK) : CProg :=
  .seq (.pop (.wk wA) (fun v o => { v with bit := (o.getD .b0).toBool }))
  (.seq (.pop (.wk wB) (fun v o => { v with bit2 := (o.getD .b0).toBool }))
  (.seq (.push (.wk w4) (fun v => Tok.ofBool (xor v.bit (xor v.bit2 v.carry))))
  (.seq (.load (fun v => { v with carry := (!v.bit && v.bit2) || (v.carry && (!v.bit || v.bit2)) }))
        (checkOrNonEmpty wA wB))))
private def subMag (wA wB wRes : WK) : CProg :=
  .seq (.load (fun v => { v with carry := false }))
  (.seq (checkOrNonEmpty wA wB)
  (.seq (.while (fun v => v.flag) (subMagStep wA wB))
        (rvT w4 wRes)))
private lemma sMgs (wA wB wRes : WK)
    (hab : wA ≠ wB) (har : wA ≠ wRes) (hbr : wB ≠ wRes)
    (hat : wA ≠ w4) (hbt : wB ≠ w4) (hrt : wRes ≠ w4) :
    ∀ (a b : List Bool) (v : Reg) (S : Stks),
      S (.wk wA) = eMg a → S (.wk wB) = eMg b →
      S (.wk wRes) = [] → S (.wk w4) = [] →
      ∃ v' S',
        EB (subMag wA wB wRes) (v, S) (20 + 12 * max a.length b.length) (v', S') ∧
        KC v' v ∧
        S' (.wk wA) = [] ∧ S' (.wk wB) = [] ∧ S' (.wk w4) = [] ∧
        S' (.wk wRes) = eMg (sML false a b) ∧
        (∀ k, k ≠ .wk wA → k ≠ .wk wB → k ≠ .wk wRes → k ≠ .wk w4 → S' k = S k) := by
  have hkab : (CK.wk wA) ≠ CK.wk wB := fun h => hab (wi h)
  have hkat : (CK.wk wA) ≠ CK.wk w4 := fun h => hat (wi h)
  have hkbt : (CK.wk wB) ≠ CK.wk w4 := fun h => hbt (wi h)
  have hchk : ∀ (a b : List Bool) (v : Reg) (S : Stks),
      S (.wk wA) = eMg a → S (.wk wB) = eMg b →
      ∃ v', EB (checkOrNonEmpty wA wB) (v, S) 3 (v', S) ∧
        KC v' v ∧ v'.carry = v.carry ∧
        v'.flag = (a.isEmpty.not || b.isEmpty.not) := by
    intro a b v S hA hB
    have h1 := ePk (K := CK) (Γ := CΓ) (.wk wA) (fun v o => { v with bit := o.isSome }) v S
    set v1 : Reg := { v with bit := (S (.wk wA)).head?.isSome }
    have h2 := ePk (K := CK) (Γ := CΓ) (.wk wB) (fun v o => { v with bit2 := o.isSome }) v1 S
    set v2 : Reg := { v1 with bit2 := (S (.wk wB)).head?.isSome }
    have h3 := eLd (K := CK) (Γ := CΓ) (fun v => { v with flag := v.bit || v.bit2 }) v2 S
    refine ⟨{ v2 with flag := v2.bit || v2.bit2 }, eS h1 (eS h2 h3),
      KC.refl v, rfl, ?_⟩
    simp only [v2, v1, hA, hB, eMg]
    cases a <;> cases b <;> simp
  have hloop : ∀ (n : ℕ) (a b : List Bool) (bw : Bool) (d0 : List Tok) (v : Reg) (S : Stks),
      a.length + b.length = n →
      S (.wk wA) = eMg a → S (.wk wB) = eMg b → S (.wk w4) = d0 →
      v.carry = bw → v.flag = (a.isEmpty.not || b.isEmpty.not) →
      ∃ v' S',
        EB (.while (fun v => v.flag) (subMagStep wA wB)) (v, S)
          (1 + 8 * max a.length b.length) (v', S') ∧
        KC v' v ∧
        S' (.wk wA) = [] ∧ S' (.wk wB) = [] ∧
        S' (.wk w4) = (eMg (sML bw a b)).reverse ++ d0 ∧
        (∀ k, k ≠ .wk wA → k ≠ .wk wB → k ≠ .wk w4 → S' k = S k) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a b bw d0 v S hn hA hB hT hbw hfl
      by_cases hnil : a = [] ∧ b = []
      · rcases hnil with ⟨rfl, rfl⟩
        exact ⟨v, S, eM (eb_while_false (by simpa using hfl)) (by simp),
          KC.refl v, hA, hB, by simpa [sML, eMg] using hT, fun _ _ _ _ => rfl⟩
      · have hfl' : v.flag = true := by
          rw [hfl]; cases a with
          | nil => cases b with | nil => exact absurd ⟨rfl, rfl⟩ hnil | cons _ _ => simp
          | cons _ _ => simp
        have hpop1 := ePo (K := CK) (Γ := CΓ) (.wk wA)
          (fun v o => { v with bit := (o.getD .b0).toBool }) v S
        set v1 : Reg := { v with bit := ((S (.wk wA)).head?.getD .b0).toBool }
        set S1 : Stks := update S (.wk wA) (S (.wk wA)).tail
        have hpop2 := ePo (K := CK) (Γ := CΓ) (.wk wB)
          (fun v o => { v with bit2 := (o.getD .b0).toBool }) v1 S1
        set v2 : Reg := { v1 with bit2 := ((S1 (.wk wB)).head?.getD .b0).toBool }
        set S2 : Stks := update S1 (.wk wB) (S1 (.wk wB)).tail
        have hv2bit : v2.bit = a.headD false := by
          simp only [v2, v1, hA, eMg]; cases a with
          | nil => rfl
          | cons x xs => simp [Tok.toBool_ofBool]
        have hv2bit2 : v2.bit2 = b.headD false := by
          simp only [v2, S1, update_of_ne hkab.symm, hB, eMg]; cases b with
          | nil => rfl
          | cons x xs => simp [Tok.toBool_ofBool]
        have hv2c : v2.carry = bw := hbw
        set da := a.headD false
        set db := b.headD false
        set diffBit := xor da (xor db bw)
        set nextBw := (!da && db) || (bw && (!da || db))
        have hpush := ePu (K := CK) (Γ := CΓ) (.wk w4)
          (fun v => Tok.ofBool (xor v.bit (xor v.bit2 v.carry))) v2 S2
        set S3 : Stks := update S2 (.wk w4)
          (Tok.ofBool (xor v2.bit (xor v2.bit2 v2.carry)) :: S2 (.wk w4))
        have hload := eLd (K := CK) (Γ := CΓ)
          (fun v => { v with carry := (!v.bit && v.bit2) || (v.carry && (!v.bit || v.bit2)) }) v2 S3
        set v3 : Reg :=
          { v2 with carry := (!v2.bit && v2.bit2) || (v2.carry && (!v2.bit || v2.bit2)) }
        have hS3a : S3 (.wk wA) = eMg a.tail := by
          simp only [S3, S2, S1, update_of_ne hkat, update_of_ne hkab,
            update_self, hA, eMg, List.map_tail]
        have hS3b : S3 (.wk wB) = eMg b.tail := by
          simp only [S3, S2, S1, update_of_ne hkbt, update_self,
            update_of_ne hkab.symm, hB, eMg, List.map_tail]
        have hS3t : S3 (.wk w4) = Tok.ofBool diffBit :: d0 := by
          simp only [S3, S2, S1, update_self, update_of_ne hkbt.symm,
            update_of_ne hkat.symm, hT, hv2bit, hv2bit2, hv2c, diffBit, da, db]
        have hv3c : v3.carry = nextBw := by
          simp only [v3, hv2bit, hv2bit2, hv2c, nextBw, da, db]
        obtain ⟨v4, hchk4, hkc4, hv4c, hv4fl⟩ := hchk a.tail b.tail v3 S3 hS3a hS3b
        have hbody : EB (subMagStep wA wB) (v, S) 7 (v4, S3) :=
          eS hpop1 (eS hpop2 (eS hpush (eS hload hchk4)))
        have hlt : a.tail.length + b.tail.length < n := by
          rw [← hn]; cases a with
          | nil => cases b with | nil => exact absurd ⟨rfl, rfl⟩ hnil | cons _ _ => simp
          | cons _ _ => cases b <;> (simp; try omega)
        have hsub_eq : sML bw a b = diffBit :: sML nextBw a.tail b.tail := by
          cases a with
          | nil => cases b with
            | nil => exact absurd ⟨rfl, rfl⟩ hnil
            | cons db' bs => cases db' <;> cases bw <;> simp [sML, diffBit, nextBw, da, db]
          | cons da' as => cases b with
            | nil => cases da' <;> cases bw <;> simp [sML, diffBit, nextBw, da, db]
            | cons db' bs => simp [sML, diffBit, nextBw, da, db]
        have hmax : max a.tail.length b.tail.length + 1 = max a.length b.length := by
          cases a with
          | nil => cases b with | nil => exact absurd ⟨rfl, rfl⟩ hnil | cons _ _ => simp
          | cons _ _ => cases b <;> simp
        obtain ⟨v5, S5, hrest, hkc5, hS5a, hS5b, hS5t, hfr5⟩ :=
          ih (a.tail.length + b.tail.length) hlt a.tail b.tail nextBw
            (Tok.ofBool diffBit :: d0) v4 S3 rfl hS3a hS3b hS3t (hv4c.trans hv3c) hv4fl
        refine ⟨v5, S5,
          eM (eb_while_true hfl' hbody hrest) (by omega),
          hkc5.trans hkc4, hS5a, hS5b, ?_, fun k ha hb ht => ?_⟩
        · rw [hsub_eq]
          simpa [eMg, List.reverse_cons, List.append_assoc] using hS5t
        · rw [hfr5 k ha hb ht]
          simp only [S3, S2, S1, update_of_ne ht, update_of_ne hb,
            update_of_ne ha]
  intro a b v S hA hB hR hT
  have h0 := eLd (K := CK) (Γ := CΓ) (fun v => { v with carry := false }) v S
  set v0 : Reg := { v with carry := false }
  obtain ⟨v1, hchk0, hkc1, hv1c, hv1fl⟩ := hchk a b v0 S hA hB
  obtain ⟨v2, S2, hw, hkc2, hS2a, hS2b, hS2t, hfr2⟩ :=
    hloop (a.length + b.length) a b false [] v1 S rfl hA hB hT hv1c hv1fl
  rw [List.append_nil] at hS2t
  have hS2r : S2 (.wk wRes) = [] := by
    rw [hfr2 (.wk wRes) (fun h => har (wi h).symm)
      (fun h => hbr (wi h).symm) (fun h => hrt (wi h)), hR]
  obtain ⟨v3, S3, hrev, hkc3, _, hS3t, hS3r, hfr3⟩ :=
    rvTs w4 wRes hrt.symm (eMg (sML false a b)).reverse [] v2 S2 hS2t hS2r
  rw [List.reverse_reverse, List.append_nil] at hS3r
  have hS3a : S3 (.wk wA) = [] := by
    rw [hfr3 (.wk wA) hkat (fun h => har (wi h)), hS2a]
  have hS3b : S3 (.wk wB) = [] := by
    rw [hfr3 (.wk wB) hkbt (fun h => hbr (wi h)), hS2b]
  refine ⟨v3, S3,
    eM (eS h0 (eS hchk0 (eS hw hrev))) (by
      simp only [List.length_reverse, encodeMag_length, subMagList_length]; omega),
    hkc3.trans (hkc2.trans hkc1), hS3a, hS3b, hS3t, hS3r, fun k ha hb hr ht => ?_⟩
  rw [hfr3 k ht hr, hfr2 k ha hb ht]
private def moveMag (src dst : WK) : CProg :=
  .seq (rvT src w4) (rvT w4 dst)
private lemma mvMs (src dst : WK)
    (hsd : src ≠ dst) (hst : src ≠ w4) (hdt : dst ≠ w4) :
    ∀ (ts : List Tok) (v : Reg) (S : Stks),
      S (.wk src) = ts → S (.wk dst) = [] → S (.wk w4) = [] →
      ∃ v' S', EB (moveMag src dst) (v, S) (4 + 8 * ts.length) (v', S') ∧
        KC v' v ∧
        S' (.wk src) = [] ∧ S' (.wk dst) = ts ∧ S' (.wk w4) = [] ∧
        (∀ k, k ≠ .wk src → k ≠ .wk dst → k ≠ .wk w4 → S' k = S k) := by
  intro ts v S hS hD hT
  obtain ⟨v1, S1, h1, hkc1, _, hS1s, hS1t, hfr1⟩ := rvTs src w4 hst ts [] v S hS hT
  rw [List.append_nil] at hS1t
  have hS1d : S1 (.wk dst) = [] := by
    rw [hfr1 (.wk dst) (fun h => hsd (wi h).symm) (fun h => hdt (wi h)), hD]
  obtain ⟨v2, S2, h2, hkc2, _, hS2t, hS2d, hfr2⟩ :=
    rvTs w4 dst hdt.symm ts.reverse [] v1 S1 hS1t hS1d
  rw [List.reverse_reverse, List.append_nil] at hS2d
  have hS2s : S2 (.wk src) = [] := by
    rw [hfr2 (.wk src) (fun h => hst (wi h)) (fun h => hsd (wi h)), hS1s]
  refine ⟨v2, S2, eM (eS h1 h2) (by simp; omega),
    hkc2.trans hkc1, hS2s, hS2d, hS2t, fun k ha hb hc => ?_⟩
  rw [hfr2 k hc hb, hfr1 k ha hc]
private def mulMagStep : CProg :=
  .seq (.pop (.wk w1) (fun v o => { v with bit := (o.getD .b0).toBool }))
  (.seq (.ite (fun v => v.bit)
          (.seq (cpT w2 w7 w4)
          (.seq (addMag w6 w7 w3)
                (moveMag w3 w6)))
          .nop)
  (.seq (.push (.wk w2) (fun _ => .b0))
        (pkNE w1)))
private def mulMag : CProg :=
  .seq (pkNE w1)
  (.seq (.while (fun v => v.flag) mulMagStep)
  (.seq (clrT w2)
        (moveMag w6 w3)))
private lemma mMgs :
    ∀ (a b : List Bool) (v : Reg) (S : Stks),
      S (.wk w1) = eMg a → S (.wk w2) = eMg b →
      S (.wk w3) = [] → S (.wk w4) = [] →
      S (.wk w6) = [] → S (.wk w7) = [] →
      ∃ (v' : Reg) (S' : Stks) (c : List Bool),
        EB mulMag (v, S)
          (20 + 60 * (a.length + b.length + 1) * (a.length + b.length + 1)) (v', S') ∧
        KC v' v ∧
        vMg c = vMg a * vMg b ∧
        c.length ≤ a.length + b.length ∧
        S' (.wk w1) = [] ∧ S' (.wk w2) = [] ∧
        S' (.wk w3) = eMg c ∧ S' (.wk w4) = [] ∧
        S' (.wk w6) = [] ∧ S' (.wk w7) = [] ∧
        (∀ k, k ≠ .wk w1 → k ≠ .wk w2 → k ≠ .wk w3 → k ≠ .wk w4 →
              k ≠ .wk w6 → k ≠ .wk w7 → S' k = S k) := by
  have hloop : ∀ (a b acc : List Bool) (v : Reg) (S : Stks),
      acc.length ≤ b.length →
      S (.wk w1) = eMg a → S (.wk w2) = eMg b →
      S (.wk w6) = eMg acc →
      S (.wk w3) = [] → S (.wk w4) = [] → S (.wk w7) = [] →
      v.flag = a.isEmpty.not →
      ∃ (v' : Reg) (S' : Stks) (acc' b' : List Bool),
        EB (.while (fun v => v.flag) mulMagStep) (v, S)
          (1 + a.length * (50 + 35 * (a.length + b.length))) (v', S') ∧
        KC v' v ∧
        vMg acc' = vMg acc + vMg a * vMg b ∧
        acc'.length ≤ a.length + b.length ∧
        b'.length = a.length + b.length ∧
        S' (.wk w1) = [] ∧ S' (.wk w2) = eMg b' ∧
        S' (.wk w6) = eMg acc' ∧
        S' (.wk w3) = [] ∧ S' (.wk w4) = [] ∧ S' (.wk w7) = [] ∧
        (∀ k, k ≠ .wk w1 → k ≠ .wk w2 → k ≠ .wk w3 → k ≠ .wk w4 →
              k ≠ .wk w6 → k ≠ .wk w7 → S' k = S k) := by
    intro a
    induction a with
    | nil =>
      intro b acc v S hacc hA hB hAcc hR hT hCp hfl
      refine ⟨v, S, acc, b, eM (eb_while_false (by simpa using hfl)) (by simp),
        KC.refl v, by simp [vMg], by simpa using hacc, by simp,
        hA, hB, hAcc, hR, hT, hCp, fun _ _ _ _ _ _ _ => rfl⟩
    | cons da as ih =>
      intro b acc v S hacc hA hB hAcc hR hT hCp hfl
      have hfl' : v.flag = true := by simpa using hfl
      have hpop := ePo (K := CK) (Γ := CΓ) (.wk w1)
        (fun v o => { v with bit := (o.getD .b0).toBool }) v S
      set v1 : Reg := { v with bit := ((S (.wk w1)).head?.getD .b0).toBool }
      set S1 : Stks := update S (.wk w1) (S (.wk w1)).tail
      have hv1bit : v1.bit = da := by simp [v1, hA, eMg, Tok.toBool_ofBool]
      have hS1a : S1 (.wk w1) = eMg as := by simp [S1, hA, eMg]
      have hS1b : S1 (.wk w2) = eMg b := by
        simp only [S1, update_of_ne (show (CK.wk w2) ≠ CK.wk w1 by decide), hB]
      have hS1acc : S1 (.wk w6) = eMg acc := by
        simp only [S1, update_of_ne (show (CK.wk w6) ≠ CK.wk w1 by decide), hAcc]
      have hS1r : S1 (.wk w3) = [] := by
        simp only [S1, update_of_ne (show (CK.wk w3) ≠ CK.wk w1 by decide), hR]
      have hS1t : S1 (.wk w4) = [] := by
        simp only [S1, update_of_ne (show (CK.wk w4) ≠ CK.wk w1 by decide), hT]
      have hS1cp : S1 (.wk w7) = [] := by
        simp only [S1, update_of_ne (show (CK.wk w7) ≠ CK.wk w1 by decide), hCp]
      have hbranch : ∃ (v2 : Reg) (S2 : Stks) (acc1 : List Bool),
          EB
            (.ite (fun v => v.bit)
              (.seq (cpT w2 w7 w4)
              (.seq (addMag w6 w7 w3)
                    (moveMag w3 w6)))
              .nop)
            (v1, S1) (45 + 30 * (b.length + 1)) (v2, S2) ∧
          KC v2 v1 ∧
          vMg acc1 = vMg acc + (if da then vMg b else 0) ∧
          acc1.length ≤ b.length + 1 ∧
          S2 (.wk w1) = eMg as ∧ S2 (.wk w2) = eMg b ∧
          S2 (.wk w6) = eMg acc1 ∧
          S2 (.wk w3) = [] ∧ S2 (.wk w4) = [] ∧ S2 (.wk w7) = [] ∧
          (∀ k, k ≠ .wk w1 → k ≠ .wk w2 → k ≠ .wk w3 → k ≠ .wk w4 →
                k ≠ .wk w6 → k ≠ .wk w7 → S2 k = S1 k) := by
        cases da
        · refine ⟨v1, S1, acc,
            eM (eIF hv1bit (eNp v1 S1)) (by omega),
            KC.refl v1, by simp, by omega,
            hS1a, hS1b, hS1acc, hS1r, hS1t, hS1cp, fun _ _ _ _ _ _ _ => rfl⟩
        · obtain ⟨va, Sa, hcp, hkca, hSab, hSacp, hSat, hfra⟩ :=
            cpTs w2 w7 w4 D D D
              (eMg b) [] v1 S1 hS1b hS1cp hS1t
          rw [List.append_nil] at hSacp
          have hSaacc : Sa (.wk w6) = eMg acc := by
            rw [hfra (.wk w6) D D D, hS1acc]
          have hSar : Sa (.wk w3) = [] := by
            rw [hfra (.wk w3) D D D, hS1r]
          obtain ⟨vb, Sb, hadd, hkcb, hSbacc, hSbcp, hSbt, hSbr, hfrb⟩ :=
            aMgs w6 w7 w3 D D D
              D D D acc b va Sa hSaacc hSacp hSar hSat
          set acc1 := aML false acc b
          obtain ⟨vc, Sc, hmv, hkcc, hScr, hScacc, hSct, hfrc⟩ :=
            mvMs w3 w6 D D D
              (eMg acc1) vb Sb hSbr hSbacc hSbt
          have hlen1 : acc1.length ≤ b.length + 1 := by
            dsimp only [acc1]; have := addMagList_length_le false acc b; omega
          have hev1 : vMg acc1 = vMg acc + vMg b := by
            simpa using evalMag_addMagList false acc b
          refine ⟨vc, Sc, acc1,
            eM (eIT hv1bit (eS hcp (eS hadd hmv))) (by
              simp only [encodeMag_length]; omega),
            hkcc.trans (hkcb.trans hkca), by simpa using hev1, hlen1,
            ?_, ?_, hScacc, hScr, hSct, ?_, fun k h1 h2 h3 h4 h5 h6 => ?_⟩
          · rw [hfrc (.wk w1) D D D,
              hfrb (.wk w1) D D D D,
              hfra (.wk w1) D D D, hS1a]
          · rw [hfrc (.wk w2) D D D,
              hfrb (.wk w2) D D D D, hSab]
          · rw [hfrc (.wk w7) D D D, hSbcp]
          · rw [hfrc k h3 h5 h4, hfrb k h5 h6 h3 h4, hfra k h2 h6 h4]
      obtain ⟨v2, S2, acc1, hite, hkc2, hev1, hlen1, hS2a, hS2b, hS2acc, hS2r, hS2t, hS2cp, hfr2⟩ :=
        hbranch
      have hpush := ePu (K := CK) (Γ := CΓ) (.wk w2) (fun _ => Tok.b0) v2 S2
      set S3 : Stks := update S2 (.wk w2) (.b0 :: S2 (.wk w2))
      have hS3a : S3 (.wk w1) = eMg as := by
        simp only [S3, update_of_ne (show (CK.wk w1) ≠ CK.wk w2 by decide), hS2a]
      have hS3b : S3 (.wk w2) = eMg (false :: b) := by simp [S3, hS2b, eMg, Tok.ofBool]
      have hS3acc : S3 (.wk w6) = eMg acc1 := by
        simp only [S3, update_of_ne (show (CK.wk w6) ≠ CK.wk w2 by decide), hS2acc]
      have hS3r : S3 (.wk w3) = [] := by
        simp only [S3, update_of_ne (show (CK.wk w3) ≠ CK.wk w2 by decide), hS2r]
      have hS3t : S3 (.wk w4) = [] := by
        simp only [S3, update_of_ne (show (CK.wk w4) ≠ CK.wk w2 by decide), hS2t]
      have hS3cp : S3 (.wk w7) = [] := by
        simp only [S3, update_of_ne (show (CK.wk w7) ≠ CK.wk w2 by decide), hS2cp]
      have hpeek := ePk (K := CK) (Γ := CΓ) (.wk w1)
        (fun v o => { v with flag := o.isSome }) v2 S3
      set v3 : Reg := { v2 with flag := (S3 (.wk w1)).head?.isSome }
      have hv3fl : v3.flag = as.isEmpty.not := by
        simp only [v3, hS3a, eMg]; cases as <;> rfl
      have hbody : EB mulMagStep (v, S) (48 + 30 * (b.length + 1)) (v3, S3) :=
        eM (eS hpop (eS hite (eS hpush hpeek))) (by omega)
      obtain ⟨v4, S4, acc', b', hrest, hkc4, hev', hlen', hb',
              hS4a, hS4b, hS4acc, hS4r, hS4t, hS4cp, hfr4⟩ :=
        ih (false :: b) acc1 v3 S3 (by simpa using hlen1) hS3a hS3b hS3acc hS3r hS3t hS3cp hv3fl
      refine ⟨v4, S4, acc', b',
        eM (eb_while_true hfl' hbody hrest) (by
          simp only [List.length_cons]
          have : as.length + (b.length + 1) = as.length + 1 + b.length := by omega
          rw [this]
          nlinarith),
        hkc4.trans hkc2,
        ?_, by simp only [List.length_cons] at hlen' ⊢; omega,
        by simp only [List.length_cons] at hb' ⊢; omega,
        hS4a, hS4b, hS4acc, hS4r, hS4t, hS4cp, fun k h1 h2 h3 h4 h5 h6 => ?_⟩
      · rw [hev', hev1]
        simp only [vMg]
        cases da <;> simp <;> ring
      · rw [hfr4 k h1 h2 h3 h4 h5 h6]
        simp only [S3, update_of_ne h2]
        rw [hfr2 k h1 h2 h3 h4 h5 h6]
        simp [S1, h1]
  intro a b v S hA hB hR hT hAcc hCp
  have hp0 := ePk (K := CK) (Γ := CΓ) (.wk w1)
    (fun v o => { v with flag := o.isSome }) v S
  set v0 : Reg := { v with flag := (S (.wk w1)).head?.isSome }
  have hv0fl : v0.flag = a.isEmpty.not := by simp only [v0, hA, eMg]; cases a <;> rfl
  obtain ⟨v1, S1, acc', b', hw, hkc1, hev', hlen', hb',
          hS1a, hS1b, hS1acc, hS1r, hS1t, hS1cp, hfr1⟩ :=
    hloop a b [] v0 S (Nat.zero_le _) hA hB hAcc hR hT hCp hv0fl
  obtain ⟨v2, S2, hclr, hkc2, hS2b, hfr2⟩ := clrTs w2 (eMg b') v1 S1 hS1b
  have hS2acc : S2 (.wk w6) = eMg acc' := by rw [hfr2 (.wk w6) D, hS1acc]
  have hS2r : S2 (.wk w3) = [] := by rw [hfr2 (.wk w3) D, hS1r]
  have hS2t : S2 (.wk w4) = [] := by rw [hfr2 (.wk w4) D, hS1t]
  obtain ⟨v3, S3, hmv, hkc3, hS3acc, hS3r, hS3t, hfr3⟩ :=
    mvMs w6 w3 D D D
      (eMg acc') v2 S2 hS2acc hS2r hS2t
  refine ⟨v3, S3, acc',
    eM (eS hp0 (eS hw (eS hclr hmv))) (by
      simp only [encodeMag_length]
      nlinarith),
    hkc3.trans (hkc2.trans hkc1),
    by simpa [vMg] using hev', hlen',
    by rw [hfr3 (.wk w1) D D D, hfr2 (.wk w1) D, hS1a],
    by rw [hfr3 (.wk w2) D D D, hS2b],
    hS3r, hS3t, hS3acc,
    by rw [hfr3 (.wk w7) D D D, hfr2 (.wk w7) D, hS1cp],
    fun k h1 h2 h3 h4 h5 h6 => by rw [hfr3 k h5 h3 h4, hfr2 k h2, hfr1 k h1 h2 h3 h4 h5 h6]⟩
private def addZ (srcA srcB dst : WK) : CProg :=
  .seq (unpZ srcA w1 true)
  (.seq (unpZ srcB w2 false)
  (.ite (fun v => v.s1 == v.s2)
    (.seq (addMag w1 w2 w3) (pkZ w3 dst (fun v => v.s1)))
    (.seq (cmpMag w1 w2)
      (.ite (fun v => v.cmp == 1)
        (.seq (subMag w2 w1 w3) (pkZ w3 dst (fun v => v.s2)))
        (.seq (subMag w1 w2 w3) (pkZ w3 dst (fun v => v.s1)))))))
private lemma aZs (srcA srcB dst : WK)
    (hab : srcA ≠ srcB)
    (hAa : srcA ≠ w1) (hAb : srcA ≠ w2) (hAr : srcA ≠ w3)
    (hAt1 : srcA ≠ w4) (hAt2 : srcA ≠ w5)
    (hBa : srcB ≠ w1) (hBb : srcB ≠ w2) (hBr : srcB ≠ w3)
    (hBt1 : srcB ≠ w4) (hBt2 : srcB ≠ w5)
    (hDa : dst ≠ w1) (hDb : dst ≠ w2) (hDr : dst ≠ w3)
    (hDt1 : dst ≠ w4) (hDt2 : dst ≠ w5) :
    ∀ (za zb : Bool × List Bool) (restA restB : List Tok) (v : Reg) (S : Stks),
      S (.wk srcA) = eZ za ++ [.sep] ++ restA →
      S (.wk srcB) = eZ zb ++ [.sep] ++ restB →
      S (.wk w1) = [] → S (.wk w2) = [] → S (.wk w3) = [] →
      S (.wk w4) = [] → S (.wk w5) = [] →
      ∃ (v' : Reg) (S' : Stks) (zc : Bool × List Bool),
        EB (addZ srcA srcB dst) (v, S)
          (80 + 50 * (za.2.length + zb.2.length + 1)) (v', S') ∧
        v'.ok = v.ok ∧ v'.odd = v.odd ∧
        vZ zc = vZ za + vZ zb ∧
        zc.2.length ≤ max za.2.length zb.2.length + 1 ∧
        S' (.wk w1) = [] ∧ S' (.wk w2) = [] ∧ S' (.wk w3) = [] ∧
        S' (.wk w4) = [] ∧ S' (.wk w5) = [] ∧
        (let S_pop := update (update S (.wk srcA) restA) (.wk srcB) restB
         S' (.wk dst) = eZ zc ++ [.sep] ++ S_pop (.wk dst) ∧
         (∀ k, k ≠ .wk dst → k ≠ .wk w1 → k ≠ .wk w2 → k ≠ .wk w3 →
               k ≠ .wk w4 → k ≠ .wk w5 → S' k = S_pop k)) := by
  intro za zb restA restB v S hSA hSB hMA hMB hMR hT1 hT2
  have hkab : (CK.wk srcA) ≠ CK.wk srcB := fun h => hab (wi h)
  obtain ⟨v1, S1, hu1, hv1s, hv1ok, hv1odd, hS1A, hS1MA, hS1T1, hfr1⟩ :=
    unpZs srcA w1 true hAa hAt1 D za restA v S hSA hMA hT1
  simp only [↓reduceIte] at hv1s
  have hS1B : S1 (.wk srcB) = eZ zb ++ [.sep] ++ restB := by
    rw [hfr1 (.wk srcB) hkab.symm (fun h => hBa (wi h)) (fun h => hBt1 (wi h)), hSB]
  have hS1MB : S1 (.wk w2) = [] := by
    rw [hfr1 (.wk w2) (fun h => hAb (wi h).symm) D D, hMB]
  obtain ⟨v2, S2, hu2, hv2s, hv2ok, hv2odd, hS2B, hS2MB, hS2T1, hfr2⟩ :=
    unpZs srcB w2 false hBb hBt1 D zb restB v1 S1 hS1B hS1MB hS1T1
  simp only [Bool.false_eq_true, ↓reduceIte] at hv2s
  have hv2s1 : v2.s1 = za.1 := hv2s.2.trans hv1s.1
  have hv2s2 : v2.s2 = zb.1 := hv2s.1
  have hv2ok' : v2.ok = v.ok := hv2ok.trans hv1ok
  have hv2odd' : v2.odd = v.odd := hv2odd.trans hv1odd
  have hS2MA : S2 (.wk w1) = eMg za.2 := by
    rw [hfr2 (.wk w1) (fun h => hBa (wi h).symm) D D, hS1MA]
  have hS2MR : S2 (.wk w3) = [] := by
    rw [hfr2 (.wk w3) (fun h => hBr (wi h).symm) D D,
      hfr1 (.wk w3) (fun h => hAr (wi h).symm) D D, hMR]
  have hS2T2 : S2 (.wk w5) = [] := by
    rw [hfr2 (.wk w5) (fun h => hBt2 (wi h).symm) D D,
      hfr1 (.wk w5) (fun h => hAt2 (wi h).symm) D D, hT2]
  set S_pop : Stks := update (update S (.wk srcA) restA) (.wk srcB) restB
  have hS2_eq : ∀ k, k ≠ .wk w1 → k ≠ .wk w2 → k ≠ .wk w3 →
      k ≠ .wk w4 → k ≠ .wk w5 → S2 k = S_pop k := by
    intro k ha hb hr ht1 ht2
    by_cases hkb : k = .wk srcB
    · subst hkb; simp [S_pop, hS2B]
    · rw [hfr2 k hkb hb ht1]
      by_cases hka : k = .wk srcA
      · subst hka; simp [S_pop, hkab, hS1A]
      · rw [hfr1 k hka ha ht1]; simp [S_pop, hka, hkb]
  have hS2dst : S2 (.wk dst) = S_pop (.wk dst) :=
    hS2_eq (.wk dst) (fun h => hDa (wi h)) (fun h => hDb (wi h))
      (fun h => hDr (wi h)) (fun h => hDt1 (wi h)) (fun h => hDt2 (wi h))
  by_cases hsame : za.1 = zb.1
  · have hcond : (v2.s1 == v2.s2) = true := by simp [hv2s1, hv2s2, hsame]
    obtain ⟨v3, S3, hadd, hkc3, hS3MA, hS3MB, hS3T1, hS3MR, hfr3⟩ :=
      aMgs w1 w2 w3 D D D
        D D D za.2 zb.2 v2 S2 hS2MA hS2MB hS2MR hS2T1
    set resMag := aML false za.2 zb.2
    have hS3dst : S3 (.wk dst) = S_pop (.wk dst) := by
      rw [hfr3 (.wk dst) (fun h => hDa (wi h)) (fun h => hDb (wi h))
        (fun h => hDr (wi h)) (fun h => hDt1 (wi h)), hS2dst]
    obtain ⟨v4, S4, hpk, hkc4, hS4MR, hS4T1, hS4dst, hfr4⟩ :=
      pkZs w3 dst (fun v => v.s1) hDr.symm D hDt1
        (fun _ _ h => h.1) resMag (S_pop (.wk dst)) v3 S3 hS3MR hS3dst hS3T1
    have hkc34 : KC v4 v2 := hkc4.trans hkc3
    have hv3s1 : v3.s1 = za.1 := hkc3.1.trans hv2s1
    refine ⟨v4, S4, (za.1, resMag),
      eM (eS hu1 (eS hu2 (eIT hcond (eS hadd hpk)))) (by
        have hlr : resMag.length ≤ max za.2.length zb.2.length + 1 :=
          addMagList_length_le false za.2 zb.2
        omega),
      hkc34.2.2.1.trans hv2ok', hkc34.2.2.2.trans hv2odd', ?_,
      addMagList_length_le false za.2 zb.2,
      by rw [hfr4 (.wk w1) D (fun h => hDa (wi h).symm) D, hS3MA],
      by rw [hfr4 (.wk w2) D (fun h => hDb (wi h).symm) D, hS3MB],
      hS4MR, hS4T1,
      by rw [hfr4 (.wk w5) D (fun h => hDt2 (wi h).symm) D,
            hfr3 (.wk w5) D D D D, hS2T2],
      hv3s1 ▸ hS4dst, fun k hd ha hb hr ht1 ht2 => ?_⟩
    · have hev := evalMag_addMagList false za.2 zb.2
      simp only [vZ, resMag, hsame]
      cases zb.1 <;> simp at hev ⊢ <;> omega
    · rw [hfr4 k hr hd ht1, hfr3 k ha hb hr ht1, hS2_eq k ha hb hr ht1 ht2]
  · have hcond : (v2.s1 == v2.s2) = false := by
      cases h1 : za.1 <;> cases h2 : zb.1 <;> simp_all
    obtain ⟨v3, S3, hcmp, hkc3, hv3cmp, hS3eq⟩ :=
      cMgs w1 w2 D D D D D
        za.2 zb.2 v2 S2 hS2MA hS2MB hS2T1 hS2T2
    by_cases hlt : vMg za.2 < vMg zb.2
    · have hcmp1 : (v3.cmp == 1) = true := by simp [hv3cmp, hlt]
      obtain ⟨v4, S4, hsub, hkc4, hS4MB, hS4MA, hS4T1, hS4MR, hfr4⟩ :=
        sMgs w2 w1 w3 D D D
          D D D zb.2 za.2 v3 S3
          (by rw [hS3eq, hS2MB]) (by rw [hS3eq, hS2MA]) (by rw [hS3eq, hS2MR]) (by rw [hS3eq, hS2T1])
      set resMag := sML false zb.2 za.2
      have hS4dst : S4 (.wk dst) = S_pop (.wk dst) := by
        rw [hfr4 (.wk dst) (fun h => hDb (wi h)) (fun h => hDa (wi h))
          (fun h => hDr (wi h)) (fun h => hDt1 (wi h)), hS3eq, hS2dst]
      obtain ⟨v5, S5, hpk, hkc5, hS5MR, hS5T1, hS5dst, hfr5⟩ :=
        pkZs w3 dst (fun v => v.s2) hDr.symm D hDt1
          (fun _ _ h => h.2.1) resMag (S_pop (.wk dst)) v4 S4 hS4MR hS4dst hS4T1
      have hkc : KC v5 v2 := hkc5.trans (hkc4.trans hkc3)
      have hv4s2 : v4.s2 = zb.1 := (hkc4.trans hkc3).2.1.trans hv2s2
      have hlen : resMag.length ≤ max za.2.length zb.2.length + 1 := by
        rw [subMagList_length]; omega
      refine ⟨v5, S5, (zb.1, resMag),
        eM (eS hu1 (eS hu2 (eIF hcond
          (eS hcmp (eIT hcmp1 (eS hsub hpk)))))) (by
          have : resMag.length = max zb.2.length za.2.length := subMagList_length false zb.2 za.2
          omega),
        hkc.2.2.1.trans hv2ok', hkc.2.2.2.trans hv2odd', ?_, hlen,
        by rw [hfr5 (.wk w1) D (fun h => hDa (wi h).symm) D, hS4MA],
        by rw [hfr5 (.wk w2) D (fun h => hDb (wi h).symm) D, hS4MB],
        hS5MR, hS5T1,
        by rw [hfr5 (.wk w5) D (fun h => hDt2 (wi h).symm) D,
              hfr4 (.wk w5) D D D D, hS3eq, hS2T2],
        hv4s2 ▸ hS5dst, fun k hd ha hb hr ht1 ht2 => ?_⟩
      · have hev := evalMag_subMagList false zb.2 za.2 (by simp; omega)
        simp only [vZ, resMag]
        cases h1 : za.1 <;> cases h2 : zb.1 <;> simp_all <;> omega
      · rw [hfr5 k hr hd ht1, hfr4 k hb ha hr ht1, hS3eq, hS2_eq k ha hb hr ht1 ht2]
    · have hcmp1 : (v3.cmp == 1) = false := by
        rw [hv3cmp, if_neg hlt]; split_ifs <;> decide
      obtain ⟨v4, S4, hsub, hkc4, hS4MA, hS4MB, hS4T1, hS4MR, hfr4⟩ :=
        sMgs w1 w2 w3 D D D
          D D D za.2 zb.2 v3 S3
          (by rw [hS3eq, hS2MA]) (by rw [hS3eq, hS2MB]) (by rw [hS3eq, hS2MR]) (by rw [hS3eq, hS2T1])
      set resMag := sML false za.2 zb.2
      have hS4dst : S4 (.wk dst) = S_pop (.wk dst) := by
        rw [hfr4 (.wk dst) (fun h => hDa (wi h)) (fun h => hDb (wi h))
          (fun h => hDr (wi h)) (fun h => hDt1 (wi h)), hS3eq, hS2dst]
      obtain ⟨v5, S5, hpk, hkc5, hS5MR, hS5T1, hS5dst, hfr5⟩ :=
        pkZs w3 dst (fun v => v.s1) hDr.symm D hDt1
          (fun _ _ h => h.1) resMag (S_pop (.wk dst)) v4 S4 hS4MR hS4dst hS4T1
      have hkc : KC v5 v2 := hkc5.trans (hkc4.trans hkc3)
      have hv4s1 : v4.s1 = za.1 := (hkc4.trans hkc3).1.trans hv2s1
      have hlen : resMag.length ≤ max za.2.length zb.2.length + 1 := by
        rw [subMagList_length]; omega
      refine ⟨v5, S5, (za.1, resMag),
        eM (eS hu1 (eS hu2 (eIF hcond
          (eS hcmp (eIF hcmp1 (eS hsub hpk)))))) (by
          have : resMag.length = max za.2.length zb.2.length := subMagList_length false za.2 zb.2
          omega),
        hkc.2.2.1.trans hv2ok', hkc.2.2.2.trans hv2odd', ?_, hlen,
        by rw [hfr5 (.wk w1) D (fun h => hDa (wi h).symm) D, hS4MA],
        by rw [hfr5 (.wk w2) D (fun h => hDb (wi h).symm) D, hS4MB],
        hS5MR, hS5T1,
        by rw [hfr5 (.wk w5) D (fun h => hDt2 (wi h).symm) D,
              hfr4 (.wk w5) D D D D, hS3eq, hS2T2],
        hv4s1 ▸ hS5dst, fun k hd ha hb hr ht1 ht2 => ?_⟩
      · have hev := evalMag_subMagList false za.2 zb.2 (by simp; omega)
        simp only [vZ, resMag]
        cases h1 : za.1 <;> cases h2 : zb.1 <;> simp_all <;> omega
      · rw [hfr5 k hr hd ht1, hfr4 k ha hb hr ht1, hS3eq, hS2_eq k ha hb hr ht1 ht2]
private def mulZ (srcA srcB dst : WK) : CProg :=
  .seq (unpZ srcA w1 true)
  (.seq (unpZ srcB w2 false)
  (.seq mulMag
        (pkZ w3 dst (fun v => xor v.s1 v.s2))))
private lemma mZs (srcA srcB dst : WK)
    (hab : srcA ≠ srcB)
    (hAa : srcA ≠ w1) (hAb : srcA ≠ w2) (hAr : srcA ≠ w3)
    (hAt1 : srcA ≠ w4) (hAm1 : srcA ≠ w6) (hAm2 : srcA ≠ w7)
    (hBa : srcB ≠ w1) (hBb : srcB ≠ w2) (hBr : srcB ≠ w3)
    (hBt1 : srcB ≠ w4) (hBm1 : srcB ≠ w6) (hBm2 : srcB ≠ w7)
    (hDa : dst ≠ w1) (hDb : dst ≠ w2) (hDr : dst ≠ w3)
    (hDt1 : dst ≠ w4) (hDm1 : dst ≠ w6) (hDm2 : dst ≠ w7) :
    ∀ (za zb : Bool × List Bool) (restA restB : List Tok) (v : Reg) (S : Stks),
      S (.wk srcA) = eZ za ++ [.sep] ++ restA →
      S (.wk srcB) = eZ zb ++ [.sep] ++ restB →
      S (.wk w1) = [] → S (.wk w2) = [] → S (.wk w3) = [] →
      S (.wk w4) = [] → S (.wk w6) = [] → S (.wk w7) = [] →
      ∃ (v' : Reg) (S' : Stks) (zc : Bool × List Bool),
        EB (mulZ srcA srcB dst) (v, S)
          (50 + 80 * (za.2.length + zb.2.length + 1) * (za.2.length + zb.2.length + 1)) (v', S') ∧
        v'.ok = v.ok ∧ v'.odd = v.odd ∧
        vZ zc = vZ za * vZ zb ∧
        zc.2.length ≤ za.2.length + zb.2.length ∧
        S' (.wk w1) = [] ∧ S' (.wk w2) = [] ∧ S' (.wk w3) = [] ∧
        S' (.wk w4) = [] ∧ S' (.wk w6) = [] ∧ S' (.wk w7) = [] ∧
        (let S_pop := update (update S (.wk srcA) restA) (.wk srcB) restB
         S' (.wk dst) = eZ zc ++ [.sep] ++ S_pop (.wk dst) ∧
         (∀ k, k ≠ .wk dst → k ≠ .wk w1 → k ≠ .wk w2 → k ≠ .wk w3 →
               k ≠ .wk w4 → k ≠ .wk w6 → k ≠ .wk w7 → S' k = S_pop k)) := by
  intro za zb restA restB v S hSA hSB hMA hMB hMR hT1 hM1 hM2
  have hkab : (CK.wk srcA) ≠ CK.wk srcB := fun h => hab (wi h)
  obtain ⟨v1, S1, hu1, hv1s, hv1ok, hv1odd, hS1A, hS1MA, hS1T1, hfr1⟩ :=
    unpZs srcA w1 true hAa hAt1 D za restA v S hSA hMA hT1
  simp only [↓reduceIte] at hv1s
  have hS1B : S1 (.wk srcB) = eZ zb ++ [.sep] ++ restB := by
    rw [hfr1 (.wk srcB) hkab.symm (fun h => hBa (wi h)) (fun h => hBt1 (wi h)), hSB]
  have hS1MB : S1 (.wk w2) = [] := by
    rw [hfr1 (.wk w2) (fun h => hAb (wi h).symm) D D, hMB]
  obtain ⟨v2, S2, hu2, hv2s, hv2ok, hv2odd, hS2B, hS2MB, hS2T1, hfr2⟩ :=
    unpZs srcB w2 false hBb hBt1 D zb restB v1 S1 hS1B hS1MB hS1T1
  simp only [Bool.false_eq_true, ↓reduceIte] at hv2s
  have hv2s1 : v2.s1 = za.1 := hv2s.2.trans hv1s.1
  have hv2s2 : v2.s2 = zb.1 := hv2s.1
  have hv2ok' : v2.ok = v.ok := hv2ok.trans hv1ok
  have hv2odd' : v2.odd = v.odd := hv2odd.trans hv1odd
  have hS2MA : S2 (.wk w1) = eMg za.2 := by
    rw [hfr2 (.wk w1) (fun h => hBa (wi h).symm) D D, hS1MA]
  have hS2MR : S2 (.wk w3) = [] := by
    rw [hfr2 (.wk w3) (fun h => hBr (wi h).symm) D D,
      hfr1 (.wk w3) (fun h => hAr (wi h).symm) D D, hMR]
  have hS2M1 : S2 (.wk w6) = [] := by
    rw [hfr2 (.wk w6) (fun h => hBm1 (wi h).symm) D D,
      hfr1 (.wk w6) (fun h => hAm1 (wi h).symm) D D, hM1]
  have hS2M2 : S2 (.wk w7) = [] := by
    rw [hfr2 (.wk w7) (fun h => hBm2 (wi h).symm) D D,
      hfr1 (.wk w7) (fun h => hAm2 (wi h).symm) D D, hM2]
  set S_pop : Stks := update (update S (.wk srcA) restA) (.wk srcB) restB
  have hS2_eq : ∀ k, k ≠ .wk w1 → k ≠ .wk w2 → k ≠ .wk w3 →
      k ≠ .wk w4 → k ≠ .wk w6 → k ≠ .wk w7 → S2 k = S_pop k := by
    intro k ha hb hr ht1 hm1 hm2
    by_cases hkb : k = .wk srcB
    · subst hkb; simp [S_pop, hS2B]
    · rw [hfr2 k hkb hb ht1]
      by_cases hka : k = .wk srcA
      · subst hka; simp [S_pop, hkab, hS1A]
      · rw [hfr1 k hka ha ht1]; simp [S_pop, hka, hkb]
  obtain ⟨v3, S3, resMag, hmul, hkc3, hev, hlen, hS3MA, hS3MB, hS3MR, hS3T1, hS3M1, hS3M2, hfr3⟩ :=
    mMgs za.2 zb.2 v2 S2 hS2MA hS2MB hS2MR hS2T1 hS2M1 hS2M2
  have hS3dst : S3 (.wk dst) = S_pop (.wk dst) := by
    rw [hfr3 (.wk dst) (fun h => hDa (wi h)) (fun h => hDb (wi h))
      (fun h => hDr (wi h)) (fun h => hDt1 (wi h))
      (fun h => hDm1 (wi h)) (fun h => hDm2 (wi h)),
      hS2_eq (.wk dst) (fun h => hDa (wi h)) (fun h => hDb (wi h))
        (fun h => hDr (wi h)) (fun h => hDt1 (wi h))
        (fun h => hDm1 (wi h)) (fun h => hDm2 (wi h))]
  obtain ⟨v4, S4, hpk, hkc4, hS4MR, hS4T1, hS4dst, hfr4⟩ :=
    pkZs w3 dst (fun v => xor v.s1 v.s2) hDr.symm D hDt1
      (fun _ _ h => by rw [h.1, h.2.1]) resMag (S_pop (.wk dst)) v3 S3 hS3MR hS3dst hS3T1
  have hkc : KC v4 v2 := hkc4.trans hkc3
  have hv3xor : xor v3.s1 v3.s2 = xor za.1 zb.1 := by
    rw [hkc3.1, hkc3.2.1, hv2s1, hv2s2]
  refine ⟨v4, S4, (xor za.1 zb.1, resMag),
    eM (eS hu1 (eS hu2 (eS hmul hpk))) (by nlinarith),
    hkc.2.2.1.trans hv2ok', hkc.2.2.2.trans hv2odd', ?_, hlen,
    by rw [hfr4 (.wk w1) D (fun h => hDa (wi h).symm) D, hS3MA],
    by rw [hfr4 (.wk w2) D (fun h => hDb (wi h).symm) D, hS3MB],
    hS4MR, hS4T1,
    by rw [hfr4 (.wk w6) D (fun h => hDm1 (wi h).symm) D, hS3M1],
    by rw [hfr4 (.wk w7) D (fun h => hDm2 (wi h).symm) D, hS3M2],
    hv3xor ▸ hS4dst, fun k hd ha hb hr ht1 hm1 hm2 => ?_⟩
  · simp only [vZ, hev]
    cases za.1 <;> cases zb.1 <;> simp
  · rw [hfr4 k hr hd ht1, hfr3 k ha hb hr ht1 hm1 hm2, hS2_eq k ha hb hr ht1 hm1 hm2]
private lemma coeff_psMat_det_eq_zero_of_lt {s d : ℕ} (A : Matrix (Fin s) (Fin s) ℤ) (hd : s < d) :
    PowerSeries.coeff d (psMat A).det = 0 := by
  have hprod_deg : ∀ (t : Finset (Fin s)) (f : Fin s → PowerSeries ℤ),
      (∀ i ∈ t, ∀ k, 1 < k → PowerSeries.coeff k (f i) = 0) →
      ∀ k, t.card < k → PowerSeries.coeff k (∏ i ∈ t, f i) = 0 := by
    intro t
    induction t using Finset.cons_induction with
    | empty =>
      intro f _ k hk
      simp only [Finset.card_empty] at hk
      rw [Finset.prod_empty, PowerSeries.coeff_one, if_neg (by omega)]
    | cons a s ha ih =>
      intro f hf k hk
      simp only [Finset.card_cons] at hk
      rw [Finset.prod_cons, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a₁ a₂ => PowerSeries.coeff a₁ (f a) * PowerSeries.coeff a₂ (∏ x ∈ s, f x))]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      by_cases hj1 : 1 < j
      · rw [hf a (Finset.mem_cons_self a s) j hj1, zero_mul]
      · have hj2 : s.card < k - j := by omega
        rw [ih f (fun i hi => hf i (Finset.mem_cons_of_mem hi)) (k - j) hj2, mul_zero]
  rw [Matrix.det_apply, map_sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [Units.smul_def, map_zsmul]
  have hfac : ∀ i ∈ (Finset.univ : Finset (Fin s)), ∀ k, 1 < k →
      PowerSeries.coeff k (psMat A (σ i) i) = 0 := by
    intro i _ k hk
    simp only [psMat, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
      map_sub, smul_eq_mul]
    have h1 : PowerSeries.coeff k (if σ i = i then (1 : PowerSeries ℤ) else 0) = 0 := by
      split_ifs <;> simp [PowerSeries.coeff_one, show k ≠ 0 by omega]
    have h2 : PowerSeries.coeff k ((PowerSeries.X : PowerSeries ℤ) * PowerSeries.C (A (σ i) i)) = 0 := by
      cases k with
      | zero => omega
      | succ k' =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C, if_neg (by omega)]
    rw [h1, h2, sub_self]
  have h0 := hprod_deg Finset.univ (fun i => psMat A (σ i) i) hfac d (by simpa using hd)
  rw [h0, smul_zero]
private lemma leadBerkCoeffs_eq_zero_of_lt {r s d : ℕ} (M : Matrix (Fin r) (Fin r) ℤ)
    (hs : s ≤ r) (hd : s < d) : lBC M s hs d = 0 := by
  rw [← coeff_psMat_leadSub_eq_leadBerk]
  exact coeff_psMat_det_eq_zero_of_lt (leadSub M s hs) hd
private def ZLM (zs : List (Bool × List Bool)) (xs : List ℤ) (B : ℕ) : Prop :=
  zs.map vZ = xs ∧ ∀ z ∈ zs, z.2.length ≤ B
private lemma ZLM.length_eq {zs : List (Bool × List Bool)} {xs : List ℤ} {B : ℕ}
    (h : ZLM zs xs B) : zs.length = xs.length := by
  have := congrArg List.length h.1
  simpa using this
private lemma ZLM.reverse {zs : List (Bool × List Bool)} {xs : List ℤ} {B : ℕ}
    (h : ZLM zs xs B) : ZLM zs.reverse xs.reverse B :=
  ⟨by rw [List.map_reverse, h.1], fun z hz => h.2 z (List.mem_reverse.mp hz)⟩
private lemma ZLM.mono {zs : List (Bool × List Bool)} {xs : List ℤ} {B₁ B₂ : ℕ}
    (h : ZLM zs xs B₁) (hle : B₁ ≤ B₂) : ZLM zs xs B₂ :=
  ⟨h.1, fun z hz => (h.2 z hz).trans hle⟩
private lemma zipWith_mul_sum_ofFn {s : ℕ} (f g : Fin s → ℤ) :
    (List.zipWith (· * ·) (List.ofFn f) (List.ofFn g)).sum = ∑ i : Fin s, f i * g i := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.zipWith_cons_cons, List.sum_cons,
      Fin.sum_univ_succ, ih]
private lemma zipWith_mul_evalZ (us vs : List (Bool × List Bool)) :
    List.zipWith (fun a b => vZ a * vZ b) us vs =
      List.zipWith (· * ·) (us.map vZ) (vs.map vZ) := by
  induction us generalizing vs with
  | nil => simp
  | cons u us ih =>
    cases vs with
    | nil => simp
    | cons v vs => simp only [List.map_cons, List.zipWith_cons_cons, ih]
private lemma encodeZList_length_le (l : List (Bool × List Bool)) (B : ℕ)
    (h : ∀ z ∈ l, z.2.length ≤ B) :
    (eZL l).length ≤ l.length * (B + 2) := by
  induction l with
  | nil => simp [encodeZList_nil]
  | cons z zs ih =>
    rw [encodeZList_cons, List.length_append, List.length_append, encodeZ_length]
    have h1 := h z (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem z hx))
    simp only [List.length_cons, List.length_nil]
    nlinarith
private def AE (S : Stks) : Prop :=
  S (.wk w1) = [] ∧ S (.wk w2) = [] ∧ S (.wk w3) = [] ∧
  S (.wk w4) = [] ∧ S (.wk w5) = [] ∧
  S (.wk w6) = [] ∧ S (.wk w7) = [] ∧
  S (.wk w8) = [] ∧ S (.wk w9) = [] ∧ S (.wk w10) = [] ∧
  S (.wk w12) = [] ∧ S (.wk w13) = []
private def NA (w : WK) : Prop :=
  w ≠ w0 ∧ w ≠ w1 ∧ w ≠ w2 ∧ w ≠ w3 ∧ w ≠ w4 ∧ w ≠ w5 ∧
  w ≠ w6 ∧ w ≠ w7 ∧ w ≠ w8 ∧ w ≠ w9 ∧ w ≠ w10 ∧
  w ≠ w11 ∧ w ≠ w12 ∧ w ≠ w13
private def dotP (uStk vStk : WK) : CProg :=
  .seq (pZ0 w11)
  (.seq (pkNE uStk)
  (.seq (.while (fun v => v.flag)
          (.seq (cpZ1 uStk w8 w12)
          (.seq (cpZ1 vStk w9 w13)
          (.seq (mulZ w8 w9 w10)
          (.seq (addZ w11 w10 w11)
                (pkNE uStk))))))
  (.seq (rvZL w12 uStk)
        (rvZL w13 vStk))))
private lemma dotPs (uStk vStk : WK)
    (huv : uStk ≠ vStk) (hu : NA uStk) (hv : NA vStk) :
    ∀ (us vs : List (Bool × List Bool)) (restV : List Tok) (Bu Bv : ℕ) (v : Reg) (S : Stks),
      us.length = vs.length →
      (∀ z ∈ us, z.2.length ≤ Bu) → (∀ z ∈ vs, z.2.length ≤ Bv) →
      S (.wk uStk) = eZL us →
      S (.wk vStk) = eZL vs ++ restV →
      S (.wk w11) = [] → AE S →
      ∃ (v' : Reg) (S' : Stks) (zRes : Bool × List Bool),
        EB (dotP uStk vStk) (v, S)
          (20 + (us.length + 1) * (220 + 200 * (Bu + Bv + us.length + 1) ^ 2)) (v', S') ∧
        v'.ok = v.ok ∧ v'.odd = v.odd ∧
        vZ zRes = (List.zipWith (fun a b => vZ a * vZ b) us vs).sum ∧
        zRes.2.length ≤ Bu + Bv + us.length ∧
        S' (.wk w11) = eZ zRes ++ [.sep] ∧
        (∀ k, k ≠ .wk w11 → S' k = S k) := by
  have hkuv : (CK.wk uStk) ≠ CK.wk vStk := fun h => huv (wi h)
  have hloop : ∀ (us vs uPrev vPrev : List (Bool × List Bool)) (restV : List Tok)
      (zAcc : Bool × List Bool) (Bu Bv k0 : ℕ) (v : Reg) (S : Stks),
      us.length = vs.length →
      (∀ z ∈ us, z.2.length ≤ Bu) → (∀ z ∈ vs, z.2.length ≤ Bv) →
      zAcc.2.length ≤ Bu + Bv + k0 →
      S (.wk uStk) = eZL us →
      S (.wk vStk) = eZL vs ++ restV →
      S (.wk w12) = eZL uPrev →
      S (.wk w13) = eZL vPrev →
      S (.wk w11) = eZ zAcc ++ [.sep] →
      S (.wk w1) = [] → S (.wk w2) = [] → S (.wk w3) = [] →
      S (.wk w4) = [] → S (.wk w5) = [] →
      S (.wk w6) = [] → S (.wk w7) = [] →
      S (.wk w8) = [] → S (.wk w9) = [] → S (.wk w10) = [] →
      v.flag = us.isEmpty.not →
      ∃ (v' : Reg) (S' : Stks) (zRes : Bool × List Bool),
        EB
          (.while (fun v => v.flag)
            (.seq (cpZ1 uStk w8 w12)
            (.seq (cpZ1 vStk w9 w13)
            (.seq (mulZ w8 w9 w10)
            (.seq (addZ w11 w10 w11)
                  (pkNE uStk))))))
          (v, S)
          (1 + us.length * (180 + 180 * (Bu + Bv + k0 + us.length + 1) ^ 2)) (v', S') ∧
        v'.ok = v.ok ∧ v'.odd = v.odd ∧
        vZ zRes = vZ zAcc + (List.zipWith (fun a b => vZ a * vZ b) us vs).sum ∧
        zRes.2.length ≤ Bu + Bv + k0 + us.length ∧
        S' (.wk uStk) = [] ∧ S' (.wk vStk) = restV ∧
        S' (.wk w12) = eZL (us.reverse ++ uPrev) ∧
        S' (.wk w13) = eZL (vs.reverse ++ vPrev) ∧
        S' (.wk w11) = eZ zRes ++ [.sep] ∧
        S' (.wk w1) = [] ∧ S' (.wk w2) = [] ∧ S' (.wk w3) = [] ∧
        S' (.wk w4) = [] ∧ S' (.wk w5) = [] ∧
        S' (.wk w6) = [] ∧ S' (.wk w7) = [] ∧
        S' (.wk w8) = [] ∧ S' (.wk w9) = [] ∧ S' (.wk w10) = [] ∧
        (∀ k, k ≠ .wk uStk → k ≠ .wk vStk → k ≠ .wk w12 → k ≠ .wk w13 →
              k ≠ .wk w11 → k ≠ .wk w1 → k ≠ .wk w2 → k ≠ .wk w3 →
              k ≠ .wk w4 → k ≠ .wk w5 → k ≠ .wk w6 → k ≠ .wk w7 →
              k ≠ .wk w8 → k ≠ .wk w9 → k ≠ .wk w10 → S' k = S k) := by
    intro us
    induction us with
    | nil =>
      intro vs uPrev vPrev restV zAcc Bu Bv k0 v S hlen _ _ hacc hSu hSv hSus hSvs hSacc
            hMA hMB hMR hT1 hT2 hM1 hM2 hA hB hP hfl
      cases vs with
      | cons _ _ => simp at hlen
      | nil =>
        refine ⟨v, S, zAcc, eM (eb_while_false (by simpa using hfl)) (by simp),
          rfl, rfl, by simp, by simpa using hacc,
          hSu, by simpa [encodeZList_nil] using hSv, by simpa using hSus, by simpa using hSvs,
          hSacc, hMA, hMB, hMR, hT1, hT2, hM1, hM2, hA, hB, hP,
          fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
    | cons u us' ih =>
      intro vs uPrev vPrev restV zAcc Bu Bv k0 v S hlen hBu hBv hacc hSu hSv hSus hSvs hSacc
            hMA hMB hMR hT1 hT2 hM1 hM2 hA hB hP hfl
      cases vs with
      | nil => simp at hlen
      | cons w vs' =>
        have hlen' : us'.length = vs'.length := Nat.succ.inj hlen
        have hfl' : v.flag = true := by simpa using hfl
        have huB : u.2.length ≤ Bu := hBu u (List.mem_cons_self ..)
        have hwB : w.2.length ≤ Bv := hBv w (List.mem_cons_self ..)
        have hBu' : ∀ z ∈ us', z.2.length ≤ Bu := fun z hz => hBu z (List.mem_cons_of_mem u hz)
        have hBv' : ∀ z ∈ vs', z.2.length ≤ Bv := fun z hz => hBv z (List.mem_cons_of_mem w hz)
        rw [encodeZList_cons] at hSu hSv
        rw [List.append_assoc] at hSv
        obtain ⟨v1, S1, hcp1, hkc1, hS1u, hS1A, hS1us, hfr1⟩ :=
          cpZ1s uStk w8 w12 hu.2.2.2.2.2.2.2.2.1 hu.2.2.2.2.2.2.2.2.2.2.2.2.1
            D hu.1 D D
            u (eZL us') [] (eZL uPrev) v S hSu hA hSus
        rw [List.append_nil] at hS1A
        have hS1v : S1 (.wk vStk) = eZ w ++ [.sep] ++ (eZL vs' ++ restV) := by
          rw [hfr1 (.wk vStk) hkuv.symm (fun h => hv.2.2.2.2.2.2.2.2.1 (wi h))
            (fun h => hv.2.2.2.2.2.2.2.2.2.2.2.2.1 (wi h)), hSv]
        have hS1B : S1 (.wk w9) = [] := by
          rw [hfr1 (.wk w9) (fun h => hu.2.2.2.2.2.2.2.2.2.1 (wi h).symm)
            D D, hB]
        have hS1vs : S1 (.wk w13) = eZL vPrev := by
          rw [hfr1 (.wk w13) (fun h => hu.2.2.2.2.2.2.2.2.2.2.2.2.2 (wi h).symm)
            D D, hSvs]
        obtain ⟨v2, S2, hcp2, hkc2, hS2v, hS2B, hS2vs, hfr2⟩ :=
          cpZ1s vStk w9 w13 hv.2.2.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.2.2.2.2.2
            D hv.1 D D
            w (eZL vs' ++ restV) [] (eZL vPrev) v1 S1 hS1v hS1B hS1vs
        rw [List.append_nil] at hS2B
        have hS2A : S2 (.wk w8) = eZ u ++ [.sep] ++ [] := by
          rw [hfr2 (.wk w8) (fun h => hv.2.2.2.2.2.2.2.2.1 (wi h).symm)
            D D, hS1A, List.append_nil]
        have hS2B' : S2 (.wk w9) = eZ w ++ [.sep] ++ [] := by rw [hS2B, List.append_nil]
        have hS2MA : S2 (.wk w1) = [] := by
          rw [hfr2 (.wk w1) (fun h => hv.2.1 (wi h).symm) D D,
            hfr1 (.wk w1) (fun h => hu.2.1 (wi h).symm) D D, hMA]
        have hS2MB : S2 (.wk w2) = [] := by
          rw [hfr2 (.wk w2) (fun h => hv.2.2.1 (wi h).symm) D D,
            hfr1 (.wk w2) (fun h => hu.2.2.1 (wi h).symm) D D, hMB]
        have hS2MR : S2 (.wk w3) = [] := by
          rw [hfr2 (.wk w3) (fun h => hv.2.2.2.1 (wi h).symm) D D,
            hfr1 (.wk w3) (fun h => hu.2.2.2.1 (wi h).symm) D D, hMR]
        have hS2T1 : S2 (.wk w4) = [] := by
          rw [hfr2 (.wk w4) (fun h => hv.2.2.2.2.1 (wi h).symm) D D,
            hfr1 (.wk w4) (fun h => hu.2.2.2.2.1 (wi h).symm) D D, hT1]
        have hS2T2 : S2 (.wk w5) = [] := by
          rw [hfr2 (.wk w5) (fun h => hv.2.2.2.2.2.1 (wi h).symm) D D,
            hfr1 (.wk w5) (fun h => hu.2.2.2.2.2.1 (wi h).symm) D D, hT2]
        have hS2M1 : S2 (.wk w6) = [] := by
          rw [hfr2 (.wk w6) (fun h => hv.2.2.2.2.2.2.1 (wi h).symm) D D,
            hfr1 (.wk w6) (fun h => hu.2.2.2.2.2.2.1 (wi h).symm) D D, hM1]
        have hS2M2 : S2 (.wk w7) = [] := by
          rw [hfr2 (.wk w7) (fun h => hv.2.2.2.2.2.2.2.1 (wi h).symm) D D,
            hfr1 (.wk w7) (fun h => hu.2.2.2.2.2.2.2.1 (wi h).symm) D D, hM2]
        have hS2P : S2 (.wk w10) = [] := by
          rw [hfr2 (.wk w10) (fun h => hv.2.2.2.2.2.2.2.2.2.2.1 (wi h).symm) D D,
            hfr1 (.wk w10) (fun h => hu.2.2.2.2.2.2.2.2.2.2.1 (wi h).symm) D D, hP]
        have hS2acc : S2 (.wk w11) = eZ zAcc ++ [.sep] := by
          rw [hfr2 (.wk w11) (fun h => hv.2.2.2.2.2.2.2.2.2.2.2.1 (wi h).symm) D D,
            hfr1 (.wk w11) (fun h => hu.2.2.2.2.2.2.2.2.2.2.2.1 (wi h).symm) D D, hSacc]
        obtain ⟨v3, S3, zProd, hmul, hv3ok, hv3odd, hevP, hlenP,
                hS3MA, hS3MB, hS3MR, hS3T1, hS3M1, hS3M2, hS3P, hfr3⟩ :=
          mZs w8 w9 w10 D
            D D D D D D
            D D D D D D
            D D D D D D
            u w [] [] v2 S2 hS2A hS2B' hS2MA hS2MB hS2MR hS2T1 hS2M1 hS2M2
        have hS3P' : S3 (.wk w10) = eZ zProd ++ [.sep] ++ [] := by
          simpa [update_of_ne (show (CK.wk w10) ≠ CK.wk w9 by decide),
            update_of_ne (show (CK.wk w10) ≠ CK.wk w8 by decide), hS2P] using hS3P
        have hS3acc : S3 (.wk w11) = eZ zAcc ++ [.sep] ++ [] := by
          rw [hfr3 (.wk w11) D D D D
            D D D]
          simp [update_of_ne (show (CK.wk w11) ≠ CK.wk w9 by decide),
            update_of_ne (show (CK.wk w11) ≠ CK.wk w8 by decide), hS2acc]
        have hS3T2 : S3 (.wk w5) = [] := by
          rw [hfr3 (.wk w5) D D D D
            D D D]
          simp [update_of_ne (show (CK.wk w5) ≠ CK.wk w9 by decide),
            update_of_ne (show (CK.wk w5) ≠ CK.wk w8 by decide), hS2T2]
        obtain ⟨v4, S4, zAcc1, hadd, hv4ok, hv4odd, hevA, hlenA,
                hS4MA, hS4MB, hS4MR, hS4T1, hS4T2, hS4acc, hfr4⟩ :=
          aZs w11 w10 w11 D
            D D D D D
            D D D D D
            D D D D D
            zAcc zProd [] [] v3 S3 hS3acc hS3P' hS3MA hS3MB hS3MR hS3T1 hS3T2
        have hS4acc' : S4 (.wk w11) = eZ zAcc1 ++ [.sep] := by
          simpa [update_of_ne (show (CK.wk w11) ≠ CK.wk w10 by decide)] using hS4acc
        have hS4_other : ∀ k, k ≠ .wk w11 → k ≠ .wk w10 → k ≠ .wk w8 →
            k ≠ .wk w9 → k ≠ .wk w1 → k ≠ .wk w2 → k ≠ .wk w3 →
            k ≠ .wk w4 → k ≠ .wk w5 → k ≠ .wk w6 → k ≠ .wk w7 →
            S4 k = S2 k := by
          intro k h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
          rw [hfr4 k h1 h5 h6 h7 h8 h9]
          simp only [update_of_ne h2, update_of_ne h1]
          rw [hfr3 k h2 h5 h6 h7 h8 h10 h11]
          simp only [update_of_ne h4, update_of_ne h3]
        have hS4u : S4 (.wk uStk) = eZL us' := by
          rw [hS4_other (.wk uStk)
            (fun h => hu.2.2.2.2.2.2.2.2.2.2.2.1 (wi h))
            (fun h => hu.2.2.2.2.2.2.2.2.2.2.1 (wi h))
            (fun h => hu.2.2.2.2.2.2.2.2.1 (wi h))
            (fun h => hu.2.2.2.2.2.2.2.2.2.1 (wi h))
            (fun h => hu.2.1 (wi h))
            (fun h => hu.2.2.1 (wi h))
            (fun h => hu.2.2.2.1 (wi h))
            (fun h => hu.2.2.2.2.1 (wi h))
            (fun h => hu.2.2.2.2.2.1 (wi h))
            (fun h => hu.2.2.2.2.2.2.1 (wi h))
            (fun h => hu.2.2.2.2.2.2.2.1 (wi h))]
          rw [hfr2 (.wk uStk) hkuv (fun h => hu.2.2.2.2.2.2.2.2.2.1 (wi h))
            (fun h => hu.2.2.2.2.2.2.2.2.2.2.2.2.2 (wi h)), hS1u]
        have hS4v : S4 (.wk vStk) = eZL vs' ++ restV := by
          rw [hS4_other (.wk vStk)
            (fun h => hv.2.2.2.2.2.2.2.2.2.2.2.1 (wi h))
            (fun h => hv.2.2.2.2.2.2.2.2.2.2.1 (wi h))
            (fun h => hv.2.2.2.2.2.2.2.2.1 (wi h))
            (fun h => hv.2.2.2.2.2.2.2.2.2.1 (wi h))
            (fun h => hv.2.1 (wi h))
            (fun h => hv.2.2.1 (wi h))
            (fun h => hv.2.2.2.1 (wi h))
            (fun h => hv.2.2.2.2.1 (wi h))
            (fun h => hv.2.2.2.2.2.1 (wi h))
            (fun h => hv.2.2.2.2.2.2.1 (wi h))
            (fun h => hv.2.2.2.2.2.2.2.1 (wi h)), hS2v]
        have hS4us : S4 (.wk w12) = eZL (u :: uPrev) := by
          rw [hS4_other (.wk w12) D D D D
            D D D D D D D]
          rw [hfr2 (.wk w12) (fun h => hv.2.2.2.2.2.2.2.2.2.2.2.2.1 (wi h).symm)
            D D, hS1us, encodeZList_cons]
        have hS4vs : S4 (.wk w13) = eZL (w :: vPrev) := by
          rw [hS4_other (.wk w13) D D D D
            D D D D D D D]
          rw [hS2vs, encodeZList_cons]
        have hS4M1 : S4 (.wk w6) = [] := by
          rw [hfr4 (.wk w6) D D D D D D]
          simp [update_of_ne (show (CK.wk w6) ≠ CK.wk w10 by decide),
            update_of_ne (show (CK.wk w6) ≠ CK.wk w11 by decide), hS3M1]
        have hS4M2 : S4 (.wk w7) = [] := by
          rw [hfr4 (.wk w7) D D D D D D]
          simp [update_of_ne (show (CK.wk w7) ≠ CK.wk w10 by decide),
            update_of_ne (show (CK.wk w7) ≠ CK.wk w11 by decide), hS3M2]
        have hS4A : S4 (.wk w8) = [] := by
          rw [hfr4 (.wk w8) D D D D D D]
          simp [update_of_ne (show (CK.wk w8) ≠ CK.wk w10 by decide),
            update_of_ne (show (CK.wk w8) ≠ CK.wk w11 by decide)]
          rw [hfr3 (.wk w8) D D D D
            D D D]
          simp [update_of_ne (show (CK.wk w8) ≠ CK.wk w9 by decide)]
        have hS4B : S4 (.wk w9) = [] := by
          rw [hfr4 (.wk w9) D D D D D D]
          simp [update_of_ne (show (CK.wk w9) ≠ CK.wk w10 by decide),
            update_of_ne (show (CK.wk w9) ≠ CK.wk w11 by decide)]
          rw [hfr3 (.wk w9) D D D D
            D D D]
          simp
        have hS4P : S4 (.wk w10) = [] := by
          rw [hfr4 (.wk w10) D D D D D D]
          simp
        have hpk := ePk (K := CK) (Γ := CΓ) (.wk uStk)
          (fun v o => { v with flag := o.isSome }) v4 S4
        set v5 : Reg := { v4 with flag := (S4 (.wk uStk)).head?.isSome }
        have hv5fl : v5.flag = us'.isEmpty.not := by
          simp only [v5, hS4u]; cases us' with
          | nil => rfl
          | cons _ _ => simp [eZL, eZ]
        have hacc1 : zAcc1.2.length ≤ Bu + Bv + (k0 + 1) := by omega
        obtain ⟨v6, S6, zRes, hrest, hv6ok, hv6odd, hevR, hlenR,
                hS6u, hS6v, hS6us, hS6vs, hS6acc,
                hS6MA, hS6MB, hS6MR, hS6T1, hS6T2, hS6M1, hS6M2, hS6A, hS6B, hS6P, hfr6⟩ :=
          ih vs' (u :: uPrev) (w :: vPrev) restV zAcc1 Bu Bv (k0 + 1) v5 S4
            hlen' hBu' hBv' hacc1 hS4u hS4v hS4us hS4vs hS4acc'
            hS4MA hS4MB hS4MR hS4T1 hS4T2 hS4M1 hS4M2 hS4A hS4B hS4P hv5fl
        have hbody := eS hcp1 (eS hcp2 (eS hmul (eS hadd hpk)))
        have hstepBnd : 1 + (14 + 7 * u.2.length + (14 + 7 * w.2.length +
            (50 + 80 * (u.2.length + w.2.length + 1) * (u.2.length + w.2.length + 1) +
            (80 + 50 * (zAcc.2.length + zProd.2.length + 1) + 1)))) +
            (1 + us'.length * (180 + 180 * (Bu + Bv + (k0 + 1) + us'.length + 1) ^ 2)) ≤
            1 + (u :: us').length * (180 + 180 * (Bu + Bv + k0 + (u :: us').length + 1) ^ 2) := by
          simp only [List.length_cons]
          have hS_eq : Bu + Bv + (k0 + 1) + us'.length + 1 = Bu + Bv + k0 + (us'.length + 1) + 1 := by omega
          rw [hS_eq]
          set M := Bu + Bv + k0 + (us'.length + 1) + 1
          have h1 : u.2.length + w.2.length + 1 ≤ M := by omega
          have h2 : zAcc.2.length + zProd.2.length + 1 ≤ 2 * M := by omega
          have h3 : (u.2.length + w.2.length + 1) * (u.2.length + w.2.length + 1) ≤ M * M :=
            Nat.mul_le_mul h1 h1
          have h4 : M ≤ M * M := Nat.le_mul_self M
          have h5 : M ^ 2 = M * M := sq M
          rw [h5]
          nlinarith
        refine ⟨v6, S6, zRes,
          eM (eb_while_true hfl' hbody hrest) hstepBnd,
          hv6ok.trans (hv4ok.trans (hv3ok.trans (hkc2.2.2.1.trans hkc1.2.2.1))),
          hv6odd.trans (hv4odd.trans (hv3odd.trans (hkc2.2.2.2.trans hkc1.2.2.2))),
          ?_, by simp only [List.length_cons]; omega,
          hS6u, hS6v,
          by simpa [List.reverse_cons, List.append_assoc] using hS6us,
          by simpa [List.reverse_cons, List.append_assoc] using hS6vs,
          hS6acc, hS6MA, hS6MB, hS6MR, hS6T1, hS6T2, hS6M1, hS6M2, hS6A, hS6B, hS6P,
          fun k h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 => ?_⟩
        · rw [hevR, hevA, hevP]
          simp only [List.zipWith_cons_cons, List.sum_cons]
          ring
        · rw [hfr6 k h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15,
            hS4_other k h5 h15 h13 h14 h6 h7 h8 h9 h10 h11 h12,
            hfr2 k h2 h14 h4, hfr1 k h1 h13 h3]
  intro us vs restV Bu Bv v S hlen hBu hBv hSu hSv hSacc hAE
  obtain ⟨hMA, hMB, hMR, hT1, hT2, hM1, hM2, hA, hB, hP, hUs, hVs⟩ := hAE
  obtain ⟨v0, S0, hpz, hkc0, hS0acc, hfr0⟩ := pZ0s w11 [] v S hSacc
  rw [List.append_nil] at hS0acc
  have hS0u : S0 (.wk uStk) = eZL us := by
    rw [hfr0 (.wk uStk) (fun h => hu.2.2.2.2.2.2.2.2.2.2.2.1 (wi h)), hSu]
  have hS0v : S0 (.wk vStk) = eZL vs ++ restV := by
    rw [hfr0 (.wk vStk) (fun h => hv.2.2.2.2.2.2.2.2.2.2.2.1 (wi h)), hSv]
  have hpk0 := ePk (K := CK) (Γ := CΓ) (.wk uStk)
    (fun v o => { v with flag := o.isSome }) v0 S0
  set v1 : Reg := { v0 with flag := (S0 (.wk uStk)).head?.isSome }
  have hv1fl : v1.flag = us.isEmpty.not := by
    simp only [v1, hS0u]; cases us with
    | nil => rfl
    | cons _ _ => simp [eZL, eZ]
  obtain ⟨v2, S2, zRes, hw, hv2ok, hv2odd, hevR, hlenR,
          hS2u, hS2v, hS2us, hS2vs, hS2acc,
          hS2MA, hS2MB, hS2MR, hS2T1, hS2T2, hS2M1, hS2M2, hS2A, hS2B, hS2P, hfr2⟩ :=
    hloop us vs [] [] restV (false, []) Bu Bv 0 v1 S0 hlen hBu hBv (by simp) hS0u hS0v
      (by rw [hfr0 (.wk w12) D, hUs]; rfl)
      (by rw [hfr0 (.wk w13) D, hVs]; rfl)
      hS0acc
      (by rw [hfr0 (.wk w1) D, hMA])
      (by rw [hfr0 (.wk w2) D, hMB])
      (by rw [hfr0 (.wk w3) D, hMR])
      (by rw [hfr0 (.wk w4) D, hT1])
      (by rw [hfr0 (.wk w5) D, hT2])
      (by rw [hfr0 (.wk w6) D, hM1])
      (by rw [hfr0 (.wk w7) D, hM2])
      (by rw [hfr0 (.wk w8) D, hA])
      (by rw [hfr0 (.wk w9) D, hB])
      (by rw [hfr0 (.wk w10) D, hP]) hv1fl
  rw [List.append_nil] at hS2us hS2vs
  obtain ⟨v3, S3, hru, hkc3, hS3us, hS3u, hfr3⟩ :=
    rvZLs w12 uStk hu.2.2.2.2.2.2.2.2.2.2.2.2.1.symm D hu.1
      us.reverse Bu [] v2 S2 (fun z hz => hBu z (List.mem_reverse.mp hz)) hS2us hS2u
  rw [List.reverse_reverse, List.append_nil] at hS3u
  have hS3vs : S3 (.wk w13) = eZL vs.reverse := by
    rw [hfr3 (.wk w13) D (fun h => hu.2.2.2.2.2.2.2.2.2.2.2.2.2 (wi h).symm), hS2vs]
  have hS3v : S3 (.wk vStk) = restV := by
    rw [hfr3 (.wk vStk) (fun h => hv.2.2.2.2.2.2.2.2.2.2.2.2.1 (wi h)) hkuv.symm, hS2v]
  obtain ⟨v4, S4, hrv, hkc4, hS4vs, hS4v, hfr4⟩ :=
    rvZLs w13 vStk hv.2.2.2.2.2.2.2.2.2.2.2.2.2.symm D hv.1
      vs.reverse Bv restV v3 S3 (fun z hz => hBv z (List.mem_reverse.mp hz)) hS3vs hS3v
  rw [List.reverse_reverse] at hS4v
  have hS4acc : S4 (.wk w11) = eZ zRes ++ [.sep] := by
    rw [hfr4 (.wk w11) D (fun h => hv.2.2.2.2.2.2.2.2.2.2.2.1 (wi h).symm),
      hfr3 (.wk w11) D (fun h => hu.2.2.2.2.2.2.2.2.2.2.2.1 (wi h).symm),
      hS2acc]
  have hS4all : ∀ k, k ≠ .wk w11 → S4 k = S k := by
    intro k hkacc
    by_cases hkv : k = .wk vStk
    · subst hkv; rw [hS4v, hSv]
    · by_cases hkvs : k = .wk w13
      · subst hkvs; rw [hS4vs, hVs]
      · rw [hfr4 k hkvs hkv]
        by_cases hku : k = .wk uStk
        · subst hku; rw [hS3u, hSu]
        · by_cases hkus : k = .wk w12
          · subst hkus; rw [hS3us, hUs]
          · rw [hfr3 k hkus hku]
            by_cases h1 : k = .wk w1
            · subst h1; rw [hS2MA, hMA]
            · by_cases h2 : k = .wk w2
              · subst h2; rw [hS2MB, hMB]
              · by_cases h3 : k = .wk w3
                · subst h3; rw [hS2MR, hMR]
                · by_cases h4 : k = .wk w4
                  · subst h4; rw [hS2T1, hT1]
                  · by_cases h5 : k = .wk w5
                    · subst h5; rw [hS2T2, hT2]
                    · by_cases h6 : k = .wk w6
                      · subst h6; rw [hS2M1, hM1]
                      · by_cases h7 : k = .wk w7
                        · subst h7; rw [hS2M2, hM2]
                        · by_cases h8 : k = .wk w8
                          · subst h8; rw [hS2A, hA]
                          · by_cases h9 : k = .wk w9
                            · subst h9; rw [hS2B, hB]
                            · by_cases h10 : k = .wk w10
                              · subst h10; rw [hS2P, hP]
                              · rw [hfr2 k hku hkv hkus hkvs hkacc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10,
                                  hfr0 k hkacc]
  have htotBnd : 2 + (1 + (1 + us.length * (180 + 180 * (Bu + Bv + 0 + us.length + 1) ^ 2) +
      (2 + us.reverse.length * (14 + 6 * Bu) + (2 + vs.reverse.length * (14 + 6 * Bv))))) ≤
      20 + (us.length + 1) * (220 + 200 * (Bu + Bv + us.length + 1) ^ 2) := by
    simp only [List.length_reverse, ← hlen, Nat.add_zero]
    set M := Bu + Bv + us.length + 1
    have hM1 : Bu ≤ M := by omega
    have hM2 : Bv ≤ M := by omega
    have hM3 : M ≤ M ^ 2 := by rw [sq]; exact Nat.le_mul_self M
    nlinarith
  refine ⟨v4, S4, zRes,
    eM (eS hpz (eS hpk0 (eS hw (eS hru hrv)))) htotBnd,
    hkc4.2.2.1.trans (hkc3.2.2.1.trans (hv2ok.trans hkc0.2.2.1)),
    hkc4.2.2.2.trans (hkc3.2.2.2.trans (hv2odd.trans hkc0.2.2.2)),
    by simpa [vZ, vMg] using hevR,
    by omega, hS4acc, hS4all⟩
private def mvZL (cnt cnt2 src dst : WK) : CProg :=
  .seq (pkNE cnt)
  (.seq (.while (fun v => v.flag)
          (.seq (.pop (.wk cnt) (fun v _ => v))
          (.seq (.push (.wk cnt2) (fun _ => .sep))
          (.seq (mvZ1 src dst)
                (pkNE cnt)))))
        (rvT cnt2 cnt))
private lemma mvZLs (cnt cnt2 src dst : WK)
    (h1 : cnt ≠ cnt2) (h2 : cnt ≠ src) (h3 : cnt ≠ dst) (h4 : cnt2 ≠ src) (h5 : cnt2 ≠ dst)
    (h6 : src ≠ dst) (_hc : cnt ≠ w0) (_hc2 : cnt2 ≠ w0) (hs : src ≠ w0) (hd : dst ≠ w0) :
    ∀ (zs : List (Bool × List Bool)) (rest d0 : List Tok) (B : ℕ) (v : Reg) (S : Stks),
      (∀ z ∈ zs, z.2.length ≤ B) →
      S (.wk cnt) = List.replicate zs.length .sep → S (.wk cnt2) = [] →
      S (.wk src) = eZL zs ++ rest → S (.wk dst) = d0 →
      ∃ v' S',
        EB (mvZL cnt cnt2 src dst) (v, S)
          (10 + zs.length * (22 + 6 * B)) (v', S') ∧
        KC v' v ∧
        S' (.wk cnt) = List.replicate zs.length .sep ∧ S' (.wk cnt2) = [] ∧
        S' (.wk src) = rest ∧ S' (.wk dst) = eZL zs.reverse ++ d0 ∧
        (∀ k, k ≠ .wk cnt → k ≠ .wk cnt2 → k ≠ .wk src → k ≠ .wk dst → S' k = S k) := by
  have hk1 : (CK.wk cnt) ≠ CK.wk cnt2 := fun h => h1 (wi h)
  have hk2 : (CK.wk cnt) ≠ CK.wk src := fun h => h2 (wi h)
  have hk3 : (CK.wk cnt) ≠ CK.wk dst := fun h => h3 (wi h)
  have hk4 : (CK.wk cnt2) ≠ CK.wk src := fun h => h4 (wi h)
  have hk5 : (CK.wk cnt2) ≠ CK.wk dst := fun h => h5 (wi h)
  have hloop : ∀ (zs : List (Bool × List Bool)) (k2 : ℕ) (rest d0 : List Tok) (B : ℕ)
      (v : Reg) (S : Stks),
      (∀ z ∈ zs, z.2.length ≤ B) →
      S (.wk cnt) = List.replicate zs.length .sep → S (.wk cnt2) = List.replicate k2 .sep →
      S (.wk src) = eZL zs ++ rest → S (.wk dst) = d0 →
      v.flag = zs.isEmpty.not →
      ∃ v' S',
        EB
          (.while (fun v => v.flag)
            (.seq (.pop (.wk cnt) (fun v _ => v))
            (.seq (.push (.wk cnt2) (fun _ => .sep))
            (.seq (mvZ1 src dst) (pkNE cnt)))))
          (v, S) (1 + zs.length * (16 + 6 * B)) (v', S') ∧
        KC v' v ∧
        S' (.wk cnt) = [] ∧ S' (.wk cnt2) = List.replicate (zs.length + k2) .sep ∧
        S' (.wk src) = rest ∧ S' (.wk dst) = eZL zs.reverse ++ d0 ∧
        (∀ k, k ≠ .wk cnt → k ≠ .wk cnt2 → k ≠ .wk src → k ≠ .wk dst → S' k = S k) := by
    intro zs
    induction zs with
    | nil =>
      intro k2 rest d0 B v S _ hC hC2 hSr hD hfl
      exact ⟨v, S, eM (eb_while_false (by simpa using hfl)) (by simp), KC.refl v,
        by simpa using hC, by simpa using hC2, by simpa [encodeZList_nil] using hSr,
        by simpa [encodeZList_nil] using hD, fun _ _ _ _ _ => rfl⟩
    | cons z zs' ih =>
      intro k2 rest d0 B v S hB hC hC2 hSr hD hfl
      have hfl' : v.flag = true := by simpa using hfl
      have hzB : z.2.length ≤ B := hB z (List.mem_cons_self ..)
      have hB' : ∀ x ∈ zs', x.2.length ≤ B := fun x hx => hB x (List.mem_cons_of_mem z hx)
      have hpop := ePo (K := CK) (Γ := CΓ) (.wk cnt) (fun v _ => v) v S
      set S1 : Stks := update S (.wk cnt) (S (.wk cnt)).tail
      have hpush := ePu (K := CK) (Γ := CΓ) (.wk cnt2) (fun _ => Tok.sep) v S1
      set S2 : Stks := update S1 (.wk cnt2) (.sep :: S1 (.wk cnt2))
      have hS2c : S2 (.wk cnt) = List.replicate zs'.length .sep := by
        simp [S2, S1, hk1, hC, List.replicate_succ]
      have hS2c2 : S2 (.wk cnt2) = List.replicate (k2 + 1) .sep := by
        simp [S2, S1, hk1.symm, hC2, List.replicate_succ]
      have hS2s : S2 (.wk src) = eZ z ++ [.sep] ++ (eZL zs' ++ rest) := by
        simp [S2, S1, hk4.symm, hk2.symm, hSr, encodeZList_cons, List.append_assoc]
      have hS2d : S2 (.wk dst) = d0 := by simp [S2, S1, hk5.symm, hk3.symm, hD]
      obtain ⟨v3, S3, hmv, hkc3, hS3s, hS3d, hfr3⟩ :=
        mvZ1s src dst h6 hs hd z (eZL zs' ++ rest) d0 v S2 hS2s hS2d
      have hS3c : S3 (.wk cnt) = List.replicate zs'.length .sep := by
        rw [hfr3 (.wk cnt) hk2 hk3, hS2c]
      have hS3c2 : S3 (.wk cnt2) = List.replicate (k2 + 1) .sep := by
        rw [hfr3 (.wk cnt2) hk4 hk5, hS2c2]
      have hpk := ePk (K := CK) (Γ := CΓ) (.wk cnt)
        (fun v o => { v with flag := o.isSome }) v3 S3
      set v4 : Reg := { v3 with flag := (S3 (.wk cnt)).head?.isSome }
      have hv4fl : v4.flag = zs'.isEmpty.not := by
        simp only [v4, hS3c]; cases zs' <;> simp [List.replicate_succ]
      obtain ⟨v5, S5, hrest, hkc5, hS5c, hS5c2, hS5s, hS5d, hfr5⟩ :=
        ih (k2 + 1) rest (eZ z ++ [.sep] ++ d0) B v4 S3 hB' hS3c hS3c2 hS3s hS3d hv4fl
      have hrev : eZL zs'.reverse ++ (eZ z ++ [.sep] ++ d0) =
          eZL (z :: zs').reverse ++ d0 := by
        simp [List.reverse_cons, encodeZList_append, encodeZList_cons, encodeZList_nil,
          List.append_assoc]
      refine ⟨v5, S5,
        eM (eb_while_true hfl' (eS hpop (eS hpush (eS hmv hpk))) hrest) (by
          simp only [List.length_cons]
          have : 6 * z.2.length ≤ 6 * B := Nat.mul_le_mul_left 6 hzB
          linarith),
        hkc5.trans hkc3, hS5c, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hS5c2,
        hS5s, hrev ▸ hS5d, fun k ha hb hc hd => ?_⟩
      rw [hfr5 k ha hb hc hd, hfr3 k hc hd]
      simp [S2, S1, ha, hb]
  intro zs rest d0 B v S hB hC hC2 hSr hD
  have hp0 := ePk (K := CK) (Γ := CΓ) (.wk cnt) (fun v o => { v with flag := o.isSome }) v S
  set v0 : Reg := { v with flag := (S (.wk cnt)).head?.isSome }
  have hv0fl : v0.flag = zs.isEmpty.not := by
    simp only [v0, hC]; cases zs <;> simp [List.replicate_succ]
  obtain ⟨v1, S1, hw, hkc1, hS1c, hS1c2, hS1s, hS1d, hfr1⟩ :=
    hloop zs 0 rest d0 B v0 S hB hC hC2 hSr hD hv0fl
  rw [Nat.add_zero] at hS1c2
  obtain ⟨v2, S2, hrev, hkc2, _, hS2c2, hS2c, hfr2⟩ :=
    rvTs cnt2 cnt h1.symm (List.replicate zs.length .sep) [] v1 S1 hS1c2 hS1c
  rw [List.reverse_replicate, List.append_nil] at hS2c
  refine ⟨v2, S2,
    eM (eS hp0 (eS hw hrev)) (by simp; nlinarith),
    hkc2.trans hkc1, hS2c, hS2c2,
    by rw [hfr2 (.wk src) hk4.symm hk2.symm, hS1s],
    by rw [hfr2 (.wk dst) hk5.symm hk3.symm, hS1d],
    fun k ha hb hc hd => by rw [hfr2 k hb ha, hfr1 k ha hb hc hd]⟩
private def cpZL (cnt cnt2 src dst1 dst2 : WK) : CProg :=
  .seq (pkNE cnt)
  (.seq (.while (fun v => v.flag)
          (.seq (.pop (.wk cnt) (fun v _ => v))
          (.seq (.push (.wk cnt2) (fun _ => .sep))
          (.seq (cpZ1 src dst1 dst2)
                (pkNE cnt)))))
        (rvT cnt2 cnt))
private lemma cpZLs (cnt cnt2 src dst1 dst2 : WK)
    (h1 : cnt ≠ cnt2) (h2 : cnt ≠ src) (h3 : cnt ≠ dst1) (h4 : cnt ≠ dst2)
    (h5 : cnt2 ≠ src) (h6 : cnt2 ≠ dst1) (h7 : cnt2 ≠ dst2)
    (h8 : src ≠ dst1) (h9 : src ≠ dst2) (h10 : dst1 ≠ dst2)
    (hs : src ≠ w0) (hd1 : dst1 ≠ w0) (hd2 : dst2 ≠ w0) :
    ∀ (zs : List (Bool × List Bool)) (rest d1 d2 : List Tok) (B : ℕ) (v : Reg) (S : Stks),
      (∀ z ∈ zs, z.2.length ≤ B) →
      S (.wk cnt) = List.replicate zs.length .sep → S (.wk cnt2) = [] →
      S (.wk src) = eZL zs ++ rest → S (.wk dst1) = d1 → S (.wk dst2) = d2 →
      ∃ v' S',
        EB (cpZL cnt cnt2 src dst1 dst2) (v, S)
          (10 + zs.length * (24 + 7 * B)) (v', S') ∧
        KC v' v ∧
        S' (.wk cnt) = List.replicate zs.length .sep ∧ S' (.wk cnt2) = [] ∧
        S' (.wk src) = rest ∧
        S' (.wk dst1) = eZL zs.reverse ++ d1 ∧
        S' (.wk dst2) = eZL zs.reverse ++ d2 ∧
        (∀ k, k ≠ .wk cnt → k ≠ .wk cnt2 → k ≠ .wk src → k ≠ .wk dst1 → k ≠ .wk dst2 → S' k = S k) := by
  have hk1 : (CK.wk cnt) ≠ CK.wk cnt2 := fun h => h1 (wi h)
  have hk2 : (CK.wk cnt) ≠ CK.wk src := fun h => h2 (wi h)
  have hk3 : (CK.wk cnt) ≠ CK.wk dst1 := fun h => h3 (wi h)
  have hk4 : (CK.wk cnt) ≠ CK.wk dst2 := fun h => h4 (wi h)
  have hk5 : (CK.wk cnt2) ≠ CK.wk src := fun h => h5 (wi h)
  have hk6 : (CK.wk cnt2) ≠ CK.wk dst1 := fun h => h6 (wi h)
  have hk7 : (CK.wk cnt2) ≠ CK.wk dst2 := fun h => h7 (wi h)
  have hloop : ∀ (zs : List (Bool × List Bool)) (k2 : ℕ) (rest d1 d2 : List Tok) (B : ℕ)
      (v : Reg) (S : Stks),
      (∀ z ∈ zs, z.2.length ≤ B) →
      S (.wk cnt) = List.replicate zs.length .sep → S (.wk cnt2) = List.replicate k2 .sep →
      S (.wk src) = eZL zs ++ rest → S (.wk dst1) = d1 → S (.wk dst2) = d2 →
      v.flag = zs.isEmpty.not →
      ∃ v' S',
        EB
          (.while (fun v => v.flag)
            (.seq (.pop (.wk cnt) (fun v _ => v))
            (.seq (.push (.wk cnt2) (fun _ => .sep))
            (.seq (cpZ1 src dst1 dst2) (pkNE cnt)))))
          (v, S) (1 + zs.length * (18 + 7 * B)) (v', S') ∧
        KC v' v ∧
        S' (.wk cnt) = [] ∧ S' (.wk cnt2) = List.replicate (zs.length + k2) .sep ∧
        S' (.wk src) = rest ∧
        S' (.wk dst1) = eZL zs.reverse ++ d1 ∧
        S' (.wk dst2) = eZL zs.reverse ++ d2 ∧
        (∀ k, k ≠ .wk cnt → k ≠ .wk cnt2 → k ≠ .wk src → k ≠ .wk dst1 → k ≠ .wk dst2 → S' k = S k) := by
    intro zs
    induction zs with
    | nil =>
      intro k2 rest d1 d2 B v S _ hC hC2 hSr hD1 hD2 hfl
      exact ⟨v, S, eM (eb_while_false (by simpa using hfl)) (by simp), KC.refl v,
        by simpa using hC, by simpa using hC2, by simpa [encodeZList_nil] using hSr,
        by simpa [encodeZList_nil] using hD1, by simpa [encodeZList_nil] using hD2,
        fun _ _ _ _ _ _ => rfl⟩
    | cons z zs' ih =>
      intro k2 rest d1 d2 B v S hB hC hC2 hSr hD1 hD2 hfl
      have hfl' : v.flag = true := by simpa using hfl
      have hzB : z.2.length ≤ B := hB z (List.mem_cons_self ..)
      have hB' : ∀ x ∈ zs', x.2.length ≤ B := fun x hx => hB x (List.mem_cons_of_mem z hx)
      have hpop := ePo (K := CK) (Γ := CΓ) (.wk cnt) (fun v _ => v) v S
      set S1 : Stks := update S (.wk cnt) (S (.wk cnt)).tail
      have hpush := ePu (K := CK) (Γ := CΓ) (.wk cnt2) (fun _ => Tok.sep) v S1
      set S2 : Stks := update S1 (.wk cnt2) (.sep :: S1 (.wk cnt2))
      have hS2c : S2 (.wk cnt) = List.replicate zs'.length .sep := by
        simp [S2, S1, hk1, hC, List.replicate_succ]
      have hS2c2 : S2 (.wk cnt2) = List.replicate (k2 + 1) .sep := by
        simp [S2, S1, hk1.symm, hC2, List.replicate_succ]
      have hS2s : S2 (.wk src) = eZ z ++ [.sep] ++ (eZL zs' ++ rest) := by
        simp [S2, S1, hk5.symm, hk2.symm, hSr, encodeZList_cons, List.append_assoc]
      have hS2d1 : S2 (.wk dst1) = d1 := by simp [S2, S1, hk6.symm, hk3.symm, hD1]
      have hS2d2 : S2 (.wk dst2) = d2 := by simp [S2, S1, hk7.symm, hk4.symm, hD2]
      obtain ⟨v3, S3, hcp, hkc3, hS3s, hS3d1, hS3d2, hfr3⟩ :=
        cpZ1s src dst1 dst2 h8 h9 h10 hs hd1 hd2
          z (eZL zs' ++ rest) d1 d2 v S2 hS2s hS2d1 hS2d2
      have hS3c : S3 (.wk cnt) = List.replicate zs'.length .sep := by
        rw [hfr3 (.wk cnt) hk2 hk3 hk4, hS2c]
      have hS3c2 : S3 (.wk cnt2) = List.replicate (k2 + 1) .sep := by
        rw [hfr3 (.wk cnt2) hk5 hk6 hk7, hS2c2]
      have hpk := ePk (K := CK) (Γ := CΓ) (.wk cnt)
        (fun v o => { v with flag := o.isSome }) v3 S3
      set v4 : Reg := { v3 with flag := (S3 (.wk cnt)).head?.isSome }
      have hv4fl : v4.flag = zs'.isEmpty.not := by
        simp only [v4, hS3c]; cases zs' <;> simp [List.replicate_succ]
      obtain ⟨v5, S5, hrest, hkc5, hS5c, hS5c2, hS5s, hS5d1, hS5d2, hfr5⟩ :=
        ih (k2 + 1) rest (eZ z ++ [.sep] ++ d1) (eZ z ++ [.sep] ++ d2) B
          v4 S3 hB' hS3c hS3c2 hS3s hS3d1 hS3d2 hv4fl
      have hrev1 : eZL zs'.reverse ++ (eZ z ++ [.sep] ++ d1) =
          eZL (z :: zs').reverse ++ d1 := by
        simp [List.reverse_cons, encodeZList_append, encodeZList_cons, encodeZList_nil,
          List.append_assoc]
      have hrev2 : eZL zs'.reverse ++ (eZ z ++ [.sep] ++ d2) =
          eZL (z :: zs').reverse ++ d2 := by
        simp [List.reverse_cons, encodeZList_append, encodeZList_cons, encodeZList_nil,
          List.append_assoc]
      refine ⟨v5, S5,
        eM (eb_while_true hfl' (eS hpop (eS hpush (eS hcp hpk))) hrest) (by
          simp only [List.length_cons]
          have : 7 * z.2.length ≤ 7 * B := Nat.mul_le_mul_left 7 hzB
          linarith),
        hkc5.trans hkc3, hS5c, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hS5c2,
        hS5s, hrev1 ▸ hS5d1, hrev2 ▸ hS5d2, fun k ha hb hc hd he => ?_⟩
      rw [hfr5 k ha hb hc hd he, hfr3 k hc hd he]
      simp [S2, S1, ha, hb]
  intro zs rest d1 d2 B v S hB hC hC2 hSr hD1 hD2
  have hp0 := ePk (K := CK) (Γ := CΓ) (.wk cnt) (fun v o => { v with flag := o.isSome }) v S
  set v0 : Reg := { v with flag := (S (.wk cnt)).head?.isSome }
  have hv0fl : v0.flag = zs.isEmpty.not := by
    simp only [v0, hC]; cases zs <;> simp [List.replicate_succ]
  obtain ⟨v1, S1, hw, hkc1, hS1c, hS1c2, hS1s, hS1d1, hS1d2, hfr1⟩ :=
    hloop zs 0 rest d1 d2 B v0 S hB hC hC2 hSr hD1 hD2 hv0fl
  rw [Nat.add_zero] at hS1c2
  obtain ⟨v2, S2, hrev, hkc2, _, hS2c2, hS2c, hfr2⟩ :=
    rvTs cnt2 cnt h1.symm (List.replicate zs.length .sep) [] v1 S1 hS1c2 hS1c
  rw [List.reverse_replicate, List.append_nil] at hS2c
  refine ⟨v2, S2,
    eM (eS hp0 (eS hw hrev)) (by simp; nlinarith),
    hkc2.trans hkc1, hS2c, hS2c2,
    by rw [hfr2 (.wk src) hk5.symm hk2.symm, hS1s],
    by rw [hfr2 (.wk dst1) hk6.symm hk3.symm, hS1d1],
    by rw [hfr2 (.wk dst2) hk7.symm hk4.symm, hS1d2],
    fun k ha hb hc hd he => by rw [hfr2 k hb ha, hfr1 k ha hb hc hd he]⟩
private def mulMatVecRow : CProg :=
  .seq (cpZL w40 w41 w16 w24 w17)
  (.seq (rvZL w24 w23)
  (.seq (dotP w23 w18)
  (.seq (mvZ1 w11 w20)
        (clrT w23))))
private def mMV : CProg :=
  .seq (cpT w36 w40 w41)
  (.seq (pkNE w36)
  (.seq (.while (fun v => v.flag)
          (.seq (.pop (.wk w36) (fun v _ => v))
          (.seq (.push (.wk w37) (fun _ => .sep))
          (.seq mulMatVecRow
                (pkNE w36)))))
  (.seq (rvT w37 w36)
  (.seq (clrT w40)
  (.seq (rvZL w17 w16)
  (.seq (clrT w18)
        (rvZL w20 w18)))))))
private lemma mulMatVec_step_bound (s Bm Bv encV : ℕ) (henc : encV ≤ s * (Bv + 2)) :
    4 + 9 * s + (1 + (1 + s * (80 + (s + 1) * (270 + 210 * (Bm + Bv + s + 1) ^ 2)) +
    (2 + 4 * s + (2 + 3 * s + (2 + s * s * (14 + 6 * Bm) +
    (2 + 3 * encV + (2 + s * (14 + 6 * (Bm + Bv + s))))))))) ≤
    60 + (s + 1) ^ 2 * (500 + 260 * (Bm + Bv + s + 1) ^ 2) := by
  set M := Bm + Bv + s + 1
  have hM1 : Bm ≤ M := by omega
  have hM2 : Bv ≤ M := by omega
  have hM3 : M ≤ M ^ 2 := by rw [sq]; exact Nat.le_mul_self M
  have hs1 : s * s ≤ (s + 1) ^ 2 := by nlinarith
  have hs2 : s ≤ (s + 1) ^ 2 := by nlinarith
  have hs3 : s * (s + 1) ≤ (s + 1) ^ 2 := by nlinarith
  have h1 : s * ((s + 1) * (270 + 210 * M ^ 2)) ≤ (s + 1) ^ 2 * (270 + 210 * M ^ 2) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hs3
  have h2 : s * s * (14 + 6 * Bm) ≤ (s + 1) ^ 2 * (14 + 6 * M ^ 2) :=
    Nat.mul_le_mul hs1 (by omega)
  have h3 : s * (Bv + 2) ≤ (s + 1) ^ 2 * (M ^ 2 + 2) :=
    Nat.mul_le_mul hs2 (by omega)
  have h4 : s * (14 + 6 * (Bm + Bv + s)) ≤ (s + 1) ^ 2 * (14 + 6 * M ^ 2) :=
    Nat.mul_le_mul hs2 (by omega)
  have h5 : (s + 1) ^ 2 ≥ 1 := by nlinarith
  simp only [mul_add, ← mul_assoc] at h1 h2 h3 h4 ⊢
  linarith
private lemma mMVs {s : ℕ} (Ms : Matrix (Fin s) (Fin s) ℤ) (u : Fin s → ℤ)
    (msList vList : List (Bool × List Bool)) (Bm Bv : ℕ) (v : Reg) (S : Stks)
    (hMs : ZLM msList (List.ofFn fun i : Fin s => List.ofFn fun j : Fin s => Ms i j).flatten Bm)
    (hV : ZLM vList (List.ofFn u) Bv)
    (hS_cntS : S (.wk w36) = List.replicate s .sep)
    (hS_cntS2 : S (.wk w37) = [])
    (hS_cntCol : S (.wk w40) = []) (hS_cntCol2 : S (.wk w41) = [])
    (hS_mSub : S (.wk w16) = eZL msList) (hS_mSub2 : S (.wk w17) = [])
    (hS_vVec : S (.wk w18) = eZL vList) (hS_vNext : S (.wk w20) = [])
    (hS_row : S (.wk w23) = []) (hS_row2 : S (.wk w24) = [])
    (hS_acc : S (.wk w11) = []) (hAE : AE S) :
    ∃ (v' : Reg) (S' : Stks) (vList' : List (Bool × List Bool)),
      EB mMV (v, S)
        (60 + (s + 1) ^ 2 * (500 + 260 * (Bm + Bv + s + 1) ^ 2)) (v', S') ∧
      v'.ok = v.ok ∧ v'.odd = v.odd ∧
      ZLM vList' (List.ofFn (Ms.mulVec u)) (Bm + Bv + s) ∧
      S' (.wk w18) = eZL vList' ∧
      (∀ k, k ≠ .wk w18 → S' k = S k) := by
  have hnot_row : NA w23 := by unfold NA; decide
  have hnot_v : NA w18 := by unfold NA; decide
  have hlenV : vList.length = s := by simpa using hV.length_eq
  have hrows : ∀ (rowsRem : List (List (Bool × List Bool)))
      (msDone vOut : List (Bool × List Bool)) (k2 : ℕ) (v : Reg) (S : Stks),
      (∀ r ∈ rowsRem, r.length = s ∧ ∀ z ∈ r, z.2.length ≤ Bm) →
      S (.wk w36) = List.replicate rowsRem.length .sep →
      S (.wk w37) = List.replicate k2 .sep →
      S (.wk w40) = List.replicate s .sep → S (.wk w41) = [] →
      S (.wk w16) = eZL rowsRem.flatten →
      S (.wk w17) = eZL msDone →
      S (.wk w18) = eZL vList →
      S (.wk w20) = eZL vOut →
      S (.wk w23) = [] → S (.wk w24) = [] →
      S (.wk w11) = [] → AE S →
      v.flag = rowsRem.isEmpty.not →
      ∃ (v' : Reg) (S' : Stks) (vOut' : List (Bool × List Bool)),
        EB
          (.while (fun v => v.flag)
            (.seq (.pop (.wk w36) (fun v _ => v))
            (.seq (.push (.wk w37) (fun _ => .sep))
            (.seq mulMatVecRow (pkNE w36)))))
          (v, S)
          (1 + rowsRem.length * (80 + (s + 1) * (270 + 210 * (Bm + Bv + s + 1) ^ 2))) (v', S') ∧
        v'.ok = v.ok ∧ v'.odd = v.odd ∧
        vOut'.length = rowsRem.length ∧
        (∀ z ∈ vOut', z.2.length ≤ Bm + Bv + s) ∧
        vOut'.map vZ =
          (rowsRem.map fun r => (List.zipWith (fun a b => vZ a * vZ b) r vList).sum).reverse ∧
        S' (.wk w36) = [] ∧ S' (.wk w37) = List.replicate (rowsRem.length + k2) .sep ∧
        S' (.wk w40) = List.replicate s .sep ∧ S' (.wk w41) = [] ∧
        S' (.wk w16) = [] ∧
        S' (.wk w17) = eZL (rowsRem.flatten.reverse ++ msDone) ∧
        S' (.wk w18) = eZL vList ∧
        S' (.wk w20) = eZL (vOut' ++ vOut) ∧
        S' (.wk w23) = [] ∧ S' (.wk w24) = [] ∧
        S' (.wk w11) = [] ∧ AE S' ∧
        (∀ k, k ≠ .wk w36 → k ≠ .wk w37 → k ≠ .wk w40 → k ≠ .wk w41 →
              k ≠ .wk w16 → k ≠ .wk w17 → k ≠ .wk w20 →
              k ≠ .wk w23 → k ≠ .wk w24 → k ≠ .wk w11 → S' k = S k) := by
    intro rowsRem
    induction rowsRem with
    | nil =>
      intro msDone vOut k2 v S _ hCS hCS2 hCC hCC2 hM hM2 hVv hVn hRt hRt2 hAc hAE0 hfl
      refine ⟨v, S, [], eM (eb_while_false (by simpa using hfl)) (by simp),
        rfl, rfl, rfl, fun _ h => (List.not_mem_nil h).elim, rfl,
        by simpa using hCS, by simpa using hCS2, hCC, hCC2,
        by simpa [encodeZList_nil] using hM, by simpa using hM2, hVv, by simpa using hVn,
        hRt, hRt2, hAc, hAE0, fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
    | cons r rs ih =>
      intro msDone vOut k2 v S hR hCS hCS2 hCC hCC2 hM hM2 hVv hVn hRt hRt2 hAc hAE0 hfl
      have hfl' : v.flag = true := by simpa using hfl
      have hr : r.length = s ∧ ∀ z ∈ r, z.2.length ≤ Bm := hR r (List.mem_cons_self ..)
      have hRs : ∀ x ∈ rs, x.length = s ∧ ∀ z ∈ x, z.2.length ≤ Bm :=
        fun x hx => hR x (List.mem_cons_of_mem r hx)
      have hpop := ePo (K := CK) (Γ := CΓ) (.wk w36) (fun v _ => v) v S
      set S1 : Stks := update S (.wk w36) (S (.wk w36)).tail
      have hpush := ePu (K := CK) (Γ := CΓ) (.wk w37) (fun _ => Tok.sep) v S1
      set S2 : Stks := update S1 (.wk w37) (.sep :: S1 (.wk w37))
      have hS2_other : ∀ k, k ≠ .wk w36 → k ≠ .wk w37 → S2 k = S k := by
        intro k ha hb; simp only [S2, S1, update_of_ne hb, update_of_ne ha]
      have hS2cs : S2 (.wk w36) = List.replicate rs.length .sep := by
        simp [S2, S1, update_of_ne (show (CK.wk w36) ≠ CK.wk w37 by decide),
          hCS, List.replicate_succ]
      have hS2cs2 : S2 (.wk w37) = List.replicate (k2 + 1) .sep := by
        simp [S2, S1, update_of_ne (show (CK.wk w37) ≠ CK.wk w36 by decide),
          hCS2, List.replicate_succ]
      have hS2m : S2 (.wk w16) = eZL r ++ eZL rs.flatten := by
        rw [hS2_other (.wk w16) (by decide) (by decide), hM, List.flatten_cons, encodeZList_append]
      obtain ⟨v3, S3, hcp, hkc3, hS3cc, hS3cc2, hS3m, hS3rt2, hS3m2, hfr3⟩ :=
        cpZLs w40 w41 w16 w24 w17
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          r (eZL rs.flatten) [] (eZL msDone) Bm v S2 hr.2
          (by rw [hS2_other (.wk w40) (by decide) (by decide), hCC, hr.1])
          (by rw [hS2_other (.wk w41) (by decide) (by decide), hCC2])
          hS2m
          (by rw [hS2_other (.wk w24) (by decide) (by decide), hRt2])
          (by rw [hS2_other (.wk w17) (by decide) (by decide), hM2])
      rw [List.append_nil] at hS3rt2
      rw [← encodeZList_append] at hS3m2
      have hS3rt : S3 (.wk w23) = [] := by
        rw [hfr3 (.wk w23) (by decide) (by decide) (by decide) (by decide) (by decide),
          hS2_other (.wk w23) (by decide) (by decide), hRt]
      obtain ⟨v4, S4, hrevR, hkc4, hS4rt2, hS4rt, hfr4⟩ :=
        rvZLs w24 w23 (by decide) (by decide) (by decide)
          r.reverse Bm [] v3 S3 (fun z hz => hr.2 z (List.mem_reverse.mp hz)) hS3rt2 hS3rt
      rw [List.reverse_reverse, List.append_nil] at hS4rt
      have hS4v : S4 (.wk w18) = eZL vList ++ [] := by
        rw [hfr4 (.wk w18) (by decide) (by decide),
          hfr3 (.wk w18) (by decide) (by decide) (by decide) (by decide) (by decide),
          hS2_other (.wk w18) (by decide) (by decide), hVv, List.append_nil]
      have hS4acc : S4 (.wk w11) = [] := by
        rw [hfr4 (.wk w11) (by decide) (by decide),
          hfr3 (.wk w11) (by decide) (by decide) (by decide) (by decide) (by decide),
          hS2_other (.wk w11) (by decide) (by decide), hAc]
      have hS4AE : AE S4 := by
        have hf : ∀ w : WK, w ≠ w36 → w ≠ w37 → w ≠ w40 → w ≠ w41 →
            w ≠ w16 → w ≠ w17 → w ≠ w23 → w ≠ w24 → S4 (.wk w) = S (.wk w) := by
          intro w h1 h2 h3 h4 h5 h6 h7 h8
          rw [hfr4 (.wk w) (fun h => h8 (wi h)) (fun h => h7 (wi h)),
            hfr3 (.wk w) (fun h => h3 (wi h)) (fun h => h4 (wi h))
              (fun h => h5 (wi h)) (fun h => h8 (wi h)) (fun h => h6 (wi h)),
            hS2_other (.wk w) (fun h => h1 (wi h)) (fun h => h2 (wi h))]
        exact ⟨by rw [hf _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hAE0.1],
               by rw [hf _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hAE0.2.1],
               by rw [hf _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hAE0.2.2.1],
               by rw [hf _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hAE0.2.2.2.1],
               by rw [hf _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hAE0.2.2.2.2.1],
               by rw [hf _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hAE0.2.2.2.2.2.1],
               by rw [hf _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hAE0.2.2.2.2.2.2.1],
               by rw [hf _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hAE0.2.2.2.2.2.2.2.1],
               by rw [hf _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hAE0.2.2.2.2.2.2.2.2.1],
               by rw [hf _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hAE0.2.2.2.2.2.2.2.2.2.1],
               by rw [hf _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hAE0.2.2.2.2.2.2.2.2.2.2.1],
               by rw [hf _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hAE0.2.2.2.2.2.2.2.2.2.2.2]⟩
      obtain ⟨v5, S5, zDot, hdot, hv5ok, hv5odd, hevDot, hlenDot, hS5acc, hfr5⟩ :=
        dotPs w23 w18 (by decide) hnot_row hnot_v
          r vList [] Bm Bv v4 S4 (hr.1.trans hlenV.symm) hr.2 hV.2 hS4rt hS4v hS4acc hS4AE
      have hS5acc' : S5 (.wk w11) = eZ zDot ++ [.sep] ++ [] := by rw [hS5acc, List.append_nil]
      have hS5vn : S5 (.wk w20) = eZL vOut := by
        rw [hfr5 (.wk w20) (by decide), hfr4 (.wk w20) (by decide) (by decide),
          hfr3 (.wk w20) (by decide) (by decide) (by decide) (by decide) (by decide),
          hS2_other (.wk w20) (by decide) (by decide), hVn]
      obtain ⟨v6, S6, hmv, hkc6, hS6acc, hS6vn, hfr6⟩ :=
        mvZ1s w11 w20 (by decide) (by decide) (by decide)
          zDot [] (eZL vOut) v5 S5 hS5acc' hS5vn
      rw [← encodeZList_cons] at hS6vn
      have hS6rt : S6 (.wk w23) = eZL r := by
        rw [hfr6 (.wk w23) (by decide) (by decide), hfr5 (.wk w23) (by decide), hS4rt]
      obtain ⟨v7, S7, hclr, hkc7, hS7rt, hfr7⟩ := clrTs w23 (eZL r) v6 S6 hS6rt
      have hS7_from_S4 : ∀ k, k ≠ .wk w11 → k ≠ .wk w20 → k ≠ .wk w23 →
          S7 k = S4 k := by
        intro k ha hb hc; rw [hfr7 k hc, hfr6 k ha hb, hfr5 k ha]
      have hS7cs : S7 (.wk w36) = List.replicate rs.length .sep := by
        rw [hS7_from_S4 (.wk w36) (by decide) (by decide) (by decide),
          hfr4 (.wk w36) (by decide) (by decide),
          hfr3 (.wk w36) (by decide) (by decide) (by decide) (by decide) (by decide), hS2cs]
      have hpk := ePk (K := CK) (Γ := CΓ) (.wk w36)
        (fun v o => { v with flag := o.isSome }) v7 S7
      set v8 : Reg := { v7 with flag := (S7 (.wk w36)).head?.isSome }
      have hv8fl : v8.flag = rs.isEmpty.not := by
        simp only [v8, hS7cs]; cases rs <;> simp [List.replicate_succ]
      have hS7AE : AE S7 := by
        have hf : ∀ w : WK, w ≠ w11 → w ≠ w20 → w ≠ w23 → S7 (.wk w) = S4 (.wk w) :=
          fun w ha hb hc => hS7_from_S4 (.wk w) (fun h => ha (wi h))
            (fun h => hb (wi h)) (fun h => hc (wi h))
        exact ⟨by rw [hf _ (by decide) (by decide) (by decide), hS4AE.1],
               by rw [hf _ (by decide) (by decide) (by decide), hS4AE.2.1],
               by rw [hf _ (by decide) (by decide) (by decide), hS4AE.2.2.1],
               by rw [hf _ (by decide) (by decide) (by decide), hS4AE.2.2.2.1],
               by rw [hf _ (by decide) (by decide) (by decide), hS4AE.2.2.2.2.1],
               by rw [hf _ (by decide) (by decide) (by decide), hS4AE.2.2.2.2.2.1],
               by rw [hf _ (by decide) (by decide) (by decide), hS4AE.2.2.2.2.2.2.1],
               by rw [hf _ (by decide) (by decide) (by decide), hS4AE.2.2.2.2.2.2.2.1],
               by rw [hf _ (by decide) (by decide) (by decide), hS4AE.2.2.2.2.2.2.2.2.1],
               by rw [hf _ (by decide) (by decide) (by decide), hS4AE.2.2.2.2.2.2.2.2.2.1],
               by rw [hf _ (by decide) (by decide) (by decide), hS4AE.2.2.2.2.2.2.2.2.2.2.1],
               by rw [hf _ (by decide) (by decide) (by decide), hS4AE.2.2.2.2.2.2.2.2.2.2.2]⟩
      obtain ⟨v9, S9, vOut', hrest, hv9ok, hv9odd, hlenO, hBO, hmapO,
              hS9cs, hS9cs2, hS9cc, hS9cc2, hS9m, hS9m2, hS9v, hS9vn, hS9rt, hS9rt2, hS9acc, hS9AE, hfr9⟩ :=
        ih (r.reverse ++ msDone) (zDot :: vOut) (k2 + 1) v8 S7 hRs hS7cs
          (by rw [hS7_from_S4 (.wk w37) (by decide) (by decide) (by decide),
                hfr4 (.wk w37) (by decide) (by decide),
                hfr3 (.wk w37) (by decide) (by decide) (by decide) (by decide) (by decide), hS2cs2])
          (by rw [hS7_from_S4 (.wk w40) (by decide) (by decide) (by decide),
                hfr4 (.wk w40) (by decide) (by decide), hS3cc, hr.1])
          (by rw [hS7_from_S4 (.wk w41) (by decide) (by decide) (by decide),
                hfr4 (.wk w41) (by decide) (by decide), hS3cc2])
          (by rw [hS7_from_S4 (.wk w16) (by decide) (by decide) (by decide),
                hfr4 (.wk w16) (by decide) (by decide), hS3m])
          (by rw [hS7_from_S4 (.wk w17) (by decide) (by decide) (by decide),
                hfr4 (.wk w17) (by decide) (by decide), hS3m2])
          (by rw [hS7_from_S4 (.wk w18) (by decide) (by decide) (by decide), hS4v, List.append_nil])
          (by rw [hfr7 (.wk w20) (by decide), hS6vn])
          hS7rt
          (by rw [hS7_from_S4 (.wk w24) (by decide) (by decide) (by decide), hS4rt2])
          (by rw [hfr7 (.wk w11) (by decide), hS6acc])
          hS7AE hv8fl
      have hlen_enc_r : (eZL r).length ≤ s * (Bm + 2) := by
        simpa [hr.1] using encodeZList_length_le r Bm hr.2
      have hbody := eS hpop (eS hpush
        (eS (eS hcp (eS hrevR (eS hdot (eS hmv hclr)))) hpk))
      have hstepBnd : 1 + (1 + (1 + (10 + r.length * (24 + 7 * Bm) +
          (2 + r.reverse.length * (14 + 6 * Bm) +
          (20 + (r.length + 1) * (220 + 200 * (Bm + Bv + r.length + 1) ^ 2) +
          (12 + 6 * zDot.2.length + (2 + 3 * (eZL r).length)))) + 1))) +
          (1 + rs.length * (80 + (s + 1) * (270 + 210 * (Bm + Bv + s + 1) ^ 2))) ≤
          1 + (r :: rs).length * (80 + (s + 1) * (270 + 210 * (Bm + Bv + s + 1) ^ 2)) := by
        simp only [List.length_cons, List.length_reverse, hr.1] at hlenDot ⊢
        set M := Bm + Bv + s + 1
        have hM1 : Bm ≤ M := by omega
        have hM2 : M ≤ M ^ 2 := by rw [sq]; exact Nat.le_mul_self M
        have hM3 : zDot.2.length ≤ M ^ 2 := by omega
        have hM4 : Bm + 2 ≤ M + 1 := by omega
        have hM5 : s * (Bm + 2) ≤ (s + 1) * (M + 1) := Nat.mul_le_mul (by omega) hM4
        have hM6 : s * Bm ≤ (s + 1) * M ^ 2 := by
          calc s * Bm ≤ (s + 1) * M := Nat.mul_le_mul (by omega) hM1
            _ ≤ (s + 1) * M ^ 2 := Nat.mul_le_mul_left _ hM2
        have hM7 : (s + 1) * M ≤ (s + 1) * M ^ 2 := Nat.mul_le_mul_left _ hM2
        have hM8 : M ^ 2 ≤ (s + 1) * M ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
        nlinarith
      refine ⟨v9, S9, vOut' ++ [zDot],
        eM (eb_while_true hfl' hbody hrest) hstepBnd,
        hv9ok.trans (hkc7.2.2.1.trans (hkc6.2.2.1.trans (hv5ok.trans (hkc4.2.2.1.trans hkc3.2.2.1)))),
        hv9odd.trans (hkc7.2.2.2.trans (hkc6.2.2.2.trans (hv5odd.trans (hkc4.2.2.2.trans hkc3.2.2.2)))),
        by simp [hlenO],
        fun z hz => by
          rcases List.mem_append.mp hz with h | h
          · exact hBO z h
          · simp only [List.mem_singleton] at h; subst h; omega,
        by simp [List.map_append, hmapO, hevDot],
        hS9cs, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hS9cs2,
        hS9cc, hS9cc2, hS9m,
        by simpa [List.flatten_cons, List.reverse_append, List.append_assoc] using hS9m2,
        hS9v, by simpa [List.append_assoc] using hS9vn,
        hS9rt, hS9rt2, hS9acc, hS9AE,
        fun k h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => by
          rw [hfr9 k h1 h2 h3 h4 h5 h6 h7 h8 h9 h10,
            hS7_from_S4 k h10 h7 h8, hfr4 k h9 h8, hfr3 k h3 h4 h5 h9 h6, hS2_other k h1 h2]⟩
  have hsplit : ∃ rows : List (List (Bool × List Bool)),
      rows.length = s ∧ rows.flatten = msList ∧
      (∀ r ∈ rows, r.length = s ∧ ∀ z ∈ r, z.2.length ≤ Bm) ∧
      rows.map (fun r => r.map vZ) = List.ofFn fun i : Fin s => List.ofFn fun j : Fin s => Ms i j := by
    have haux : ∀ (l : List (Bool × List Bool)) (xs : List (List ℤ)),
        l.map vZ = xs.flatten → (∀ z ∈ l, z.2.length ≤ Bm) →
        (∀ row ∈ xs, row.length = s) →
        ∃ rows : List (List (Bool × List Bool)),
          rows.length = xs.length ∧ rows.flatten = l ∧
          (∀ r ∈ rows, r.length = s ∧ ∀ z ∈ r, z.2.length ≤ Bm) ∧
          rows.map (fun r => r.map vZ) = xs := by
      intro l xs
      induction xs generalizing l with
      | nil =>
        intro hm _ _
        have hl : l = [] := List.map_eq_nil_iff.mp hm
        exact ⟨[], rfl, hl.symm, fun _ h => (List.not_mem_nil h).elim, rfl⟩
      | cons x xs ihx =>
        intro hm hBl hxlen
        have hlenx : x.length = s := hxlen x (List.mem_cons_self ..)
        have htake : (l.take s).map vZ = x := by
          have := congrArg (List.take s) hm
          rw [← List.map_take, List.flatten_cons, List.take_left' hlenx] at this
          exact this
        have hdrop : (l.drop s).map vZ = xs.flatten := by
          have := congrArg (List.drop s) hm
          rw [← List.map_drop, List.flatten_cons, List.drop_left' hlenx] at this
          exact this
        obtain ⟨rs, hlenrs, hflatrs, hBrs, hmaprs⟩ := ihx (l.drop s) hdrop
          (fun z hz => hBl z (List.mem_of_mem_drop hz))
          (fun row hrow => hxlen row (List.mem_cons_of_mem x hrow))
        refine ⟨l.take s :: rs, by simp [hlenrs], by simp [hflatrs], ?_, by simp [htake, hmaprs]⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · refine ⟨?_, fun z hz => hBl z (List.mem_of_mem_take hz)⟩
          have := congrArg List.length htake
          simpa [hlenx] using this
        · exact hBrs r hr'
    obtain ⟨rows, hlenr, hflatr, hBr, hmapr⟩ := haux msList
      (List.ofFn fun i : Fin s => List.ofFn fun j : Fin s => Ms i j)
      hMs.1 hMs.2 (by intro row hrow; rw [List.mem_ofFn] at hrow; rcases hrow with ⟨i, rfl⟩; simp)
    exact ⟨rows, by simpa using hlenr, hflatr, hBr, hmapr⟩
  obtain ⟨rows, hlenRows, hflatRows, hBRows, hmapRows⟩ := hsplit
  obtain ⟨v1, S1, hcpC, hkc1, hS1cs, hS1cc, hS1cc2, hfr1⟩ :=
    cpTs w36 w40 w41 (by decide) (by decide) (by decide)
      (List.replicate s .sep) [] v S hS_cntS hS_cntCol hS_cntCol2
  rw [List.append_nil] at hS1cc
  have hpk0 := ePk (K := CK) (Γ := CΓ) (.wk w36)
    (fun v o => { v with flag := o.isSome }) v1 S1
  set v2 : Reg := { v1 with flag := (S1 (.wk w36)).head?.isSome }
  have hv2fl : v2.flag = rows.isEmpty.not := by
    simp only [v2, hS1cs, ← hlenRows]; cases rows <;> simp [List.replicate_succ]
  have hS1AE : AE S1 := by
    have hf : ∀ w : WK, w ≠ w36 → w ≠ w40 → w ≠ w41 → S1 (.wk w) = S (.wk w) :=
      fun w ha hb hc => hfr1 (.wk w) (fun h => ha (wi h))
        (fun h => hb (wi h)) (fun h => hc (wi h))
    exact ⟨by rw [hf _ (by decide) (by decide) (by decide), hAE.1],
           by rw [hf _ (by decide) (by decide) (by decide), hAE.2.1],
           by rw [hf _ (by decide) (by decide) (by decide), hAE.2.2.1],
           by rw [hf _ (by decide) (by decide) (by decide), hAE.2.2.2.1],
           by rw [hf _ (by decide) (by decide) (by decide), hAE.2.2.2.2.1],
           by rw [hf _ (by decide) (by decide) (by decide), hAE.2.2.2.2.2.1],
           by rw [hf _ (by decide) (by decide) (by decide), hAE.2.2.2.2.2.2.1],
           by rw [hf _ (by decide) (by decide) (by decide), hAE.2.2.2.2.2.2.2.1],
           by rw [hf _ (by decide) (by decide) (by decide), hAE.2.2.2.2.2.2.2.2.1],
           by rw [hf _ (by decide) (by decide) (by decide), hAE.2.2.2.2.2.2.2.2.2.1],
           by rw [hf _ (by decide) (by decide) (by decide), hAE.2.2.2.2.2.2.2.2.2.2.1],
           by rw [hf _ (by decide) (by decide) (by decide), hAE.2.2.2.2.2.2.2.2.2.2.2]⟩
  obtain ⟨v3, S3, vOut, hw, hv3ok, hv3odd, hlenO, hBO, hmapO,
          hS3cs, hS3cs2, hS3cc, hS3cc2, hS3m, hS3m2, hS3v, hS3vn, hS3rt, hS3rt2, hS3acc, hS3AE, hfr3⟩ :=
    hrows rows [] [] 0 v2 S1 hBRows
      (by rw [hS1cs, hlenRows])
      (by rw [hfr1 (.wk w37) (by decide) (by decide) (by decide), hS_cntS2]; rfl)
      hS1cc hS1cc2
      (by rw [hfr1 (.wk w16) (by decide) (by decide) (by decide), hS_mSub, hflatRows])
      (by rw [hfr1 (.wk w17) (by decide) (by decide) (by decide), hS_mSub2]; rfl)
      (by rw [hfr1 (.wk w18) (by decide) (by decide) (by decide), hS_vVec])
      (by rw [hfr1 (.wk w20) (by decide) (by decide) (by decide), hS_vNext]; rfl)
      (by rw [hfr1 (.wk w23) (by decide) (by decide) (by decide), hS_row])
      (by rw [hfr1 (.wk w24) (by decide) (by decide) (by decide), hS_row2])
      (by rw [hfr1 (.wk w11) (by decide) (by decide) (by decide), hS_acc])
      hS1AE hv2fl
  rw [Nat.add_zero, hlenRows] at hS3cs2
  rw [List.append_nil, hflatRows] at hS3m2
  rw [List.append_nil] at hS3vn
  obtain ⟨v4, S4, hrS, hkc4, _, hS4cs2, hS4cs, hfr4⟩ :=
    rvTs w37 w36 (by decide) (List.replicate s .sep) [] v3 S3 hS3cs2 hS3cs
  rw [List.reverse_replicate, List.append_nil] at hS4cs
  obtain ⟨v5, S5, hclrC, hkc5, hS5cc, hfr5⟩ :=
    clrTs w40 (List.replicate s .sep) v4 S4
      (by rw [hfr4 (.wk w40) (by decide) (by decide), hS3cc])
  obtain ⟨v6, S6, hrM, hkc6, hS6m2, hS6m, hfr6⟩ :=
    rvZLs w17 w16 (by decide) (by decide) (by decide)
      msList.reverse Bm [] v5 S5 (fun z hz => hMs.2 z (List.mem_reverse.mp hz))
      (by rw [hfr5 (.wk w17) (by decide), hfr4 (.wk w17) (by decide) (by decide), hS3m2])
      (by rw [hfr5 (.wk w16) (by decide), hfr4 (.wk w16) (by decide) (by decide), hS3m])
  rw [List.reverse_reverse, List.append_nil] at hS6m
  obtain ⟨v7, S7, hclrV, hkc7, hS7v, hfr7⟩ :=
    clrTs w18 (eZL vList) v6 S6
      (by rw [hfr6 (.wk w18) (by decide) (by decide), hfr5 (.wk w18) (by decide),
            hfr4 (.wk w18) (by decide) (by decide), hS3v])
  obtain ⟨v8, S8, hrV, hkc8, hS8vn, hS8v, hfr8⟩ :=
    rvZLs w20 w18 (by decide) (by decide) (by decide)
      vOut (Bm + Bv + s) [] v7 S7 hBO
      (by rw [hfr7 (.wk w20) (by decide), hfr6 (.wk w20) (by decide) (by decide),
            hfr5 (.wk w20) (by decide), hfr4 (.wk w20) (by decide) (by decide), hS3vn])
      hS7v
  rw [List.append_nil] at hS8v
  have hmatch : ZLM vOut.reverse (List.ofFn (Ms.mulVec u)) (Bm + Bv + s) := by
    refine ⟨?_, fun z hz => hBO z (List.mem_reverse.mp hz)⟩
    rw [List.map_reverse, hmapO, List.reverse_reverse]
    have h1 : rows.map (fun r => (List.zipWith (fun a b => vZ a * vZ b) r vList).sum) =
        (rows.map (fun r => r.map vZ)).map (fun xs => (List.zipWith (· * ·) xs (List.ofFn u)).sum) := by
      rw [List.map_map]
      refine List.map_congr_left fun r _ => ?_
      simp only [Function.comp_apply, zipWith_mul_evalZ, hV.1]
    rw [h1, hmapRows, List.map_ofFn]
    congr 1
    funext i
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, zipWith_mul_sum_ofFn]
  have hS8all : ∀ k, k ≠ .wk w18 → S8 k = S k := by
    intro k hkv
    by_cases hvn : k = .wk w20
    · subst hvn; rw [hS8vn, hS_vNext]
    · rw [hfr8 k hvn hkv, hfr7 k hkv]
      by_cases hm : k = .wk w16
      · subst hm; rw [hS6m, hS_mSub]
      · by_cases hm2 : k = .wk w17
        · subst hm2; rw [hS6m2, hS_mSub2]
        · rw [hfr6 k hm2 hm]
          by_cases hcc : k = .wk w40
          · subst hcc; rw [hS5cc, hS_cntCol]
          · rw [hfr5 k hcc]
            by_cases hcs : k = .wk w36
            · subst hcs; rw [hS4cs, hS_cntS]
            · by_cases hcs2 : k = .wk w37
              · subst hcs2; rw [hS4cs2, hS_cntS2]
              · rw [hfr4 k hcs2 hcs]
                by_cases hcc2 : k = .wk w41
                · subst hcc2; rw [hS3cc2, hS_cntCol2]
                · by_cases hrt : k = .wk w23
                  · subst hrt; rw [hS3rt, hS_row]
                  · by_cases hrt2 : k = .wk w24
                    · subst hrt2; rw [hS3rt2, hS_row2]
                    · by_cases hac : k = .wk w11
                      · subst hac; rw [hS3acc, hS_acc]
                      · rw [hfr3 k hcs hcs2 hcc hcc2 hm hm2 hvn hrt hrt2 hac, hfr1 k hcs hcc hcc2]
  have hlenMs : msList.length = s * s := by
    have := hMs.length_eq
    rw [List.length_flatten, List.map_ofFn] at this
    simpa [List.sum_ofFn] using this
  have hlenEncV : (eZL vList).length ≤ s * (Bv + 2) := by
    simpa [hlenV] using encodeZList_length_le vList Bv hV.2
  have htotBnd : 4 + 9 * (List.replicate s Tok.sep).length +
      (1 + (1 + rows.length * (80 + (s + 1) * (270 + 210 * (Bm + Bv + s + 1) ^ 2)) +
      (2 + 4 * (List.replicate s Tok.sep).length +
      (2 + 3 * (List.replicate s Tok.sep).length +
      (2 + msList.reverse.length * (14 + 6 * Bm) +
      (2 + 3 * (eZL vList).length +
      (2 + vOut.length * (14 + 6 * (Bm + Bv + s))))))))) ≤
      60 + (s + 1) ^ 2 * (500 + 260 * (Bm + Bv + s + 1) ^ 2) := by
    simp only [List.length_replicate, List.length_reverse, hlenRows, hlenMs, hlenO]
    exact mulMatVec_step_bound s Bm Bv (eZL vList).length hlenEncV
  refine ⟨v8, S8, vOut.reverse,
    eM (eS hcpC (eS hpk0 (eS hw (eS hrS (eS hclrC (eS hrM (eS hclrV hrV))))))) htotBnd,
    hkc8.2.2.1.trans (hkc7.2.2.1.trans (hkc6.2.2.1.trans (hkc5.2.2.1.trans
      (hkc4.2.2.1.trans (hv3ok.trans hkc1.2.2.1))))),
    hkc8.2.2.2.trans (hkc7.2.2.2.trans (hkc6.2.2.2.trans (hkc5.2.2.2.trans
      (hkc4.2.2.2.trans (hv3odd.trans hkc1.2.2.2))))),
    hmatch, hS8v, hS8all⟩
private def extractBlockRow : CProg :=
  .seq (cpZL w40 w41 w14 w17 w15)
  (.seq (cpZ1 w14 w19 w15)
        (mvZL w38 w39 w14 w15))
private def exB : CProg :=
  .seq (cpT w36 w40 w41)
  (.seq (pkNE w36)
  (.seq (.while (fun v => v.flag)
          (.seq (.pop (.wk w36) (fun v _ => v))
          (.seq (.push (.wk w37) (fun _ => .sep))
          (.seq extractBlockRow
                (pkNE w36)))))
  (.seq (rvT w37 w36)
  (.seq (clrT w40)
  (.seq (cpZL w36 w37 w14 w22 w15)
  (.seq (cpZ1 w14 w8 w15)
  (.seq (rvZL w14 w15)
  (.seq (rvZL w15 w14)
  (.seq (rvZL w17 w16)
  (.seq (rvZL w19 w18)
        (rvZL w22 w21)))))))))))
private lemma extractBlock_step_bound (r s B0 zaL tailL msLen : ℕ)
    (hsle : s ≤ r) (hza : zaL ≤ B0) (htail : tailL ≤ r * r) (hmsl : msLen ≤ r * r) :
    4 + 9 * s + (1 + (1 + s * (45 + r * (26 + 7 * B0)) +
    (2 + 4 * s + (2 + 3 * s + (10 + s * (24 + 7 * B0) +
    (14 + 7 * zaL + (2 + tailL * (14 + 6 * B0) +
    (2 + r * r * (14 + 6 * B0) + (2 + msLen * (14 + 6 * B0) +
    (2 + s * (14 + 6 * B0) + (2 + s * (14 + 6 * B0)))))))))))) ≤
    100 + (r + 1) ^ 2 * (250 + 70 * B0) := by
  have h1 : r ≤ (r + 1) ^ 2 := by nlinarith
  have h2 : r * r ≤ (r + 1) ^ 2 := by nlinarith
  have h3 : s ≤ (r + 1) ^ 2 := hsle.trans h1
  have h4 : s * r ≤ (r + 1) ^ 2 := (Nat.mul_le_mul_right r hsle).trans h2
  have h5 : tailL * (14 + 6 * B0) ≤ (r + 1) ^ 2 * (14 + 6 * B0) :=
    Nat.mul_le_mul_right _ (htail.trans h2)
  have h6 : msLen * (14 + 6 * B0) ≤ (r + 1) ^ 2 * (14 + 6 * B0) :=
    Nat.mul_le_mul_right _ (hmsl.trans h2)
  have h7 : r * r * (14 + 6 * B0) ≤ (r + 1) ^ 2 * (14 + 6 * B0) :=
    Nat.mul_le_mul_right _ h2
  have h8 : s * (r * (26 + 7 * B0)) ≤ (r + 1) ^ 2 * (26 + 7 * B0) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ h4
  have h9 : s * (14 + 6 * B0) ≤ (r + 1) ^ 2 * (14 + 6 * B0) := Nat.mul_le_mul_right _ h3
  have h10 : s * (24 + 7 * B0) ≤ (r + 1) ^ 2 * (24 + 7 * B0) := Nat.mul_le_mul_right _ h3
  have h11 : B0 ≤ (r + 1) ^ 2 * B0 := Nat.le_mul_of_pos_left _ (by nlinarith)
  simp only [mul_add, ← mul_assoc] at h5 h6 h7 h8 h9 h10 ⊢
  linarith
private lemma exBs {r s : ℕ} (hs : s < r) (M : Matrix (Fin r) (Fin r) ℤ)
    (matList : List (Bool × List Bool)) (B0 : ℕ) (v : Reg) (S : Stks)
    (hMat : ZLM matList (List.ofFn fun i : Fin r => List.ofFn fun j : Fin r => M i j).flatten B0)
    (hS_mat : S (.wk w14) = eZL matList) (hS_mat2 : S (.wk w15) = [])
    (hS_cntS : S (.wk w36) = List.replicate s .sep) (hS_cntS2 : S (.wk w37) = [])
    (hS_cntRem : S (.wk w38) = List.replicate (r - 1 - s) .sep) (hS_cntRem2 : S (.wk w39) = [])
    (hS_cntCol : S (.wk w40) = []) (hS_cntCol2 : S (.wk w41) = [])
    (hS_mSub : S (.wk w16) = []) (hS_mSub2 : S (.wk w17) = [])
    (hS_vVec : S (.wk w18) = []) (hS_vVec2 : S (.wk w19) = [])
    (hS_rVec : S (.wk w21) = []) (hS_rVec2 : S (.wk w22) = [])
    (hS_aInt : S (.wk w8) = []) :
    ∃ (v' : Reg) (S' : Stks) (msL cL rL : List (Bool × List Bool)) (zA : Bool × List Bool),
      EB exB (v, S) (100 + (r + 1) ^ 2 * (250 + 70 * B0)) (v', S') ∧
      KC v' v ∧
      ZLM msL (List.ofFn fun i : Fin s => List.ofFn fun j : Fin s => leadSub M s (by omega) i j).flatten B0 ∧
      ZLM cL (List.ofFn fun i : Fin s => M ⟨i.val, by omega⟩ ⟨s, hs⟩) B0 ∧
      ZLM rL (List.ofFn fun j : Fin s => M ⟨s, hs⟩ ⟨j.val, by omega⟩) B0 ∧
      vZ zA = M ⟨s, hs⟩ ⟨s, hs⟩ ∧ zA.2.length ≤ B0 ∧
      S' (.wk w16) = eZL msL ∧
      S' (.wk w18) = eZL cL ∧
      S' (.wk w21) = eZL rL ∧
      S' (.wk w8) = eZ zA ++ [.sep] ∧
      (∀ k, k ≠ .wk w16 → k ≠ .wk w18 → k ≠ .wk w21 → k ≠ .wk w8 → S' k = S k) := by
  have hsplitMat : ∃ (topRows : List (List (Bool × List Bool) × (Bool × List Bool) × List (Bool × List Bool)))
      (rRow : List (Bool × List Bool)) (zA : Bool × List Bool) (tailRest : List (Bool × List Bool)),
      topRows.length = s ∧
      rRow.length = s ∧
      (∀ p ∈ topRows, p.1.length = s ∧ p.2.2.length = r - 1 - s ∧
        (∀ z ∈ p.1, z.2.length ≤ B0) ∧ p.2.1.2.length ≤ B0 ∧ (∀ z ∈ p.2.2, z.2.length ≤ B0)) ∧
      (∀ z ∈ rRow, z.2.length ≤ B0) ∧ zA.2.length ≤ B0 ∧ (∀ z ∈ tailRest, z.2.length ≤ B0) ∧
      matList = (topRows.flatMap fun p => p.1 ++ [p.2.1] ++ p.2.2) ++ rRow ++ [zA] ++ tailRest ∧
      (topRows.map fun p => p.1).flatten.map vZ =
        (List.ofFn fun i : Fin s => List.ofFn fun j : Fin s => leadSub M s (by omega) i j).flatten ∧
      (topRows.map fun p => p.2.1).map vZ = List.ofFn (fun i : Fin s => M ⟨i.val, by omega⟩ ⟨s, hs⟩) ∧
      rRow.map vZ = List.ofFn (fun j : Fin s => M ⟨s, hs⟩ ⟨j.val, by omega⟩) ∧
      vZ zA = M ⟨s, hs⟩ ⟨s, hs⟩ := by
    have hlenMat : matList.length = r * r := by
      have := hMat.length_eq
      rw [List.length_flatten, List.map_ofFn] at this
      simpa [List.sum_ofFn] using this
    let getZ (i j : ℕ) : Bool × List Bool := matList.getD (i * r + j) (false, [])
    have hgetZ_val : ∀ (i j : Fin r), vZ (getZ i.val j.val) = M i j := by
      intro i j
      have hidx : i.val * r + j.val < matList.length := by
        rw [hlenMat]; nlinarith [i.isLt, j.isLt]
      have h1 : vZ (matList.getD (i.val * r + j.val) (false, [])) =
          (matList.map vZ)[i.val * r + j.val]'(by simp [hidx]) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
      rw [h1]
      have h2 : (matList.map vZ)[i.val * r + j.val]'(by simp [hidx]) =
          ((List.ofFn fun a : Fin r => List.ofFn fun b : Fin r => M a b).flatten)[i.val * r + j.val]'(by
            rw [← hMat.1]; simp [hidx]) := by
        congr 1; exact hMat.1
      rw [h2]
      have hflat : ∀ (f : Fin r → Fin r → ℤ) (a b : Fin r) (hl : a.val * r + b.val <
          (List.ofFn fun x : Fin r => List.ofFn fun y : Fin r => f x y).flatten.length),
          (List.ofFn fun x : Fin r => List.ofFn fun y : Fin r => f x y).flatten[a.val * r + b.val]'hl =
            f a b := by
        intro f a b hl
        have hlen_each : ∀ row ∈ (List.ofFn fun x : Fin r => List.ofFn fun y : Fin r => f x y),
            row.length = r := by
          intro row hrow; rw [List.mem_ofFn] at hrow; rcases hrow with ⟨x, rfl⟩; simp
        have htake_drop : ∀ (L : List (List ℤ)) (k : ℕ) (hk : k < L.length)
            (hrl : ∀ row ∈ L, row.length = r)
            (j : ℕ) (hj : j < r) (hidx : k * r + j < L.flatten.length),
              L.flatten[k * r + j]'hidx = (L[k]'hk)[j]'(by rw [hrl _ (List.getElem_mem hk)]; exact hj) := by
          intro L
          induction L with
          | nil => intro k hk; simp at hk
          | cons row rest ihL =>
            intro k hk hrl j hj hidx'
            have hrow : row.length = r := hrl row (List.mem_cons_self ..)
            cases k with
            | zero =>
              simp only [Nat.zero_mul, Nat.zero_add, List.flatten_cons, List.getElem_cons_zero]
              rw [List.getElem_append_left (by omega)]
            | succ k' =>
              simp only [Nat.succ_mul, List.flatten_cons, List.getElem_cons_succ]
              have hge : row.length ≤ k' * r + r + j := by omega
              rw [List.getElem_append_right hge]
              have heq : k' * r + r + j - row.length = k' * r + j := by omega
              simp only [heq]
              exact ihL k' (by simpa using hk) (fun x hx => hrl x (List.mem_cons_of_mem row hx)) j hj _
        have hres := htake_drop (List.ofFn fun x : Fin r => List.ofFn fun y : Fin r => f x y)
          a.val (by simp) hlen_each b.val b.isLt hl
        simpa using hres
      exact hflat M i j _
    have hgetZ_B : ∀ (i j : ℕ), i < r → j < r → (getZ i j).2.length ≤ B0 := by
      intro i j hi hj
      have hidx : i * r + j < matList.length := by rw [hlenMat]; nlinarith
      have hmem : getZ i j ∈ matList := by
        dsimp only [getZ]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
        exact List.getElem_mem hidx
      exact hMat.2 _ hmem
    let topRows := List.ofFn fun i : Fin s =>
      (List.ofFn fun j : Fin s => getZ i.val j.val,
       getZ i.val s,
       List.ofFn fun j : Fin (r - 1 - s) => getZ i.val (s + 1 + j.val))
    let rRow := List.ofFn fun j : Fin s => getZ s j.val
    let zA := getZ s s
    let tailRest := matList.drop (s * r + s + 1)
    have hflatlen : (topRows.flatMap fun p => p.1 ++ [p.2.1] ++ p.2.2).length = s * r := by
      dsimp only [topRows]
      rw [List.length_flatMap, List.map_ofFn, List.sum_ofFn]
      simp only [Function.comp_apply, List.length_append, List.length_ofFn, List.length_singleton,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have : s + 1 + (r - 1 - s) = r := by omega
      rw [this]
    have hlenR_eq : rRow.length = s := by simp [rRow]
    have hmat_eq : matList = (topRows.flatMap fun p => p.1 ++ [p.2.1] ++ p.2.2) ++ rRow ++ [zA] ++ tailRest := by
      apply List.ext_getElem
      · have hdroplen : tailRest.length = r * r - (s * r + s + 1) := by
          simp [tailRest, hlenMat]
        have hle : s * r + s + 1 ≤ r * r := by nlinarith
        simp only [List.length_append, hflatlen, hlenR_eq, List.length_singleton, hdroplen, hlenMat]
        omega
      · intro idx hi1 hi2
        have htop_eq : (topRows.flatMap fun p => p.1 ++ [p.2.1] ++ p.2.2) =
            (List.ofFn fun i : Fin s => List.ofFn fun j : Fin r => getZ i.val j.val).flatten := by
          rw [List.flatMap_def]
          dsimp only [topRows]
          rw [List.map_ofFn]
          congr 1; apply List.ext_getElem (by simp)
          intro k hk1 hk2
          simp only [List.getElem_ofFn, Function.comp_apply]
          apply List.ext_getElem (by simp; omega)
          intro j hj1 hj2
          simp only [List.getElem_ofFn]
          by_cases h1 : j < s
          · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
            simp
          · by_cases h2 : j = s
            · subst h2
              rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
              simp
            · rw [List.getElem_append_right (by simp; omega)]
              simp only [List.length_append, List.length_ofFn, List.length_singleton, List.getElem_ofFn]
              congr 1; omega
        by_cases hlt1 : idx < s * r
        · rw [List.getElem_append_left (by simp only [List.length_append, hflatlen, hlenR_eq, List.length_singleton]; omega),
            List.getElem_append_left (by simp only [List.length_append, hflatlen, hlenR_eq]; omega),
            List.getElem_append_left (by omega)]
          have hrpos : 0 < r := by omega
          have hq : idx / r < s := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          have hrem : idx % r < r := Nat.mod_lt idx hrpos
          have heq_idx : (idx / r) * r + idx % r = idx := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod idx r
          have hget_top : (topRows.flatMap fun p => p.1 ++ [p.2.1] ++ p.2.2)[idx]'(by omega) =
              getZ (idx / r) (idx % r) := by
            have hL : ∀ (L : List (List (Bool × List Bool))) (k : ℕ) (hk : k < L.length)
                (hrl : ∀ row ∈ L, row.length = r)
                (j : ℕ) (hj : j < r) (hidx : k * r + j < L.flatten.length),
                  L.flatten[k * r + j]'hidx =
                    (L[k]'hk)[j]'(by rw [hrl _ (List.getElem_mem hk)]; exact hj) := by
              intro L; induction L with
              | nil => intro k hk; simp at hk
              | cons row rest ihL =>
                intro k hk hrl j hj hidx'
                have hrow : row.length = r := hrl row (List.mem_cons_self ..)
                cases k with
                | zero =>
                  simp only [Nat.zero_mul, Nat.zero_add, List.flatten_cons, List.getElem_cons_zero]
                  rw [List.getElem_append_left (by omega)]
                | succ k' =>
                  simp only [Nat.succ_mul, List.flatten_cons, List.getElem_cons_succ]
                  rw [List.getElem_append_right (by omega)]
                  have heq : k' * r + r + j - row.length = k' * r + j := by omega
                  simp only [heq]
                  exact ihL k' (by simpa using hk) (fun x hx => hrl x (List.mem_cons_of_mem row hx)) j hj _
            have h1 := hL (List.ofFn fun i : Fin s => List.ofFn fun j : Fin r => getZ i.val j.val)
              (idx / r) (by simp [hq])
              (by intro row hrow; rw [List.mem_ofFn] at hrow; rcases hrow with ⟨i, rfl⟩; simp)
              (idx % r) hrem (by rw [← htop_eq, heq_idx]; omega)
            have h1' : (List.ofFn fun i : Fin s => List.ofFn fun j : Fin r => getZ i.val j.val).flatten[(idx / r) * r + idx % r]'(by rw [← htop_eq, heq_idx]; omega) =
                getZ (idx / r) (idx % r) := by simpa using h1
            have h2' : (topRows.flatMap fun p => p.1 ++ [p.2.1] ++ p.2.2)[idx]'(by omega) =
                (List.ofFn fun i : Fin s => List.ofFn fun j : Fin r => getZ i.val j.val).flatten[(idx / r) * r + idx % r]'(by rw [← htop_eq, heq_idx]; omega) := by
              simp only [htop_eq, heq_idx]
            exact h2'.trans h1'
          rw [hget_top]
          simp [getZ, heq_idx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]
        · by_cases hlt2 : idx < s * r + s
          · rw [List.getElem_append_left (by simp only [List.length_append, hflatlen, hlenR_eq, List.length_singleton]; omega),
              List.getElem_append_left (by simp only [List.length_append, hflatlen, hlenR_eq]; omega),
              List.getElem_append_right (by omega)]
            simp only [rRow, List.getElem_ofFn, hflatlen, getZ]
            have : s * r + (idx - s * r) = idx := by omega
            simp [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]
          · by_cases hlt3 : idx = s * r + s
            · subst hlt3
              rw [List.getElem_append_left (by simp only [List.length_append, hflatlen, hlenR_eq, List.length_singleton]; omega),
                List.getElem_append_right (by simp only [List.length_append, hflatlen, hlenR_eq]; omega)]
              simp only [List.length_append, hflatlen, hlenR_eq, Nat.sub_self, List.getElem_singleton]
              simp [zA, getZ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]
            · rw [List.getElem_append_right (by simp only [List.length_append, hflatlen, hlenR_eq, List.length_singleton]; omega)]
              simp only [tailRest, List.getElem_drop, List.length_append, hflatlen, hlenR_eq,
                List.length_singleton]
              congr 1; omega
    refine ⟨topRows, rRow, zA, tailRest, by simp [topRows], by simp [rRow], ?_, ?_, ?_, ?_,
      hmat_eq, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rw [List.mem_ofFn] at hp; rcases hp with ⟨i, rfl⟩
      refine ⟨by simp, by simp, ?_, hgetZ_B i.val s (by omega) hs, ?_⟩
      · intro z hz; rw [List.mem_ofFn] at hz; rcases hz with ⟨j, rfl⟩
        exact hgetZ_B i.val j.val (by omega) (by omega)
      · intro z hz; rw [List.mem_ofFn] at hz; rcases hz with ⟨j, rfl⟩
        exact hgetZ_B i.val (s + 1 + j.val) (by omega) (by omega)
    · intro z hz; rw [List.mem_ofFn] at hz; rcases hz with ⟨j, rfl⟩
      exact hgetZ_B s j.val hs (by omega)
    · exact hgetZ_B s s hs hs
    · intro z hz; exact hMat.2 z (List.mem_of_mem_drop hz)
    · rw [List.map_ofFn, List.map_flatten, List.map_ofFn]
      congr 1; apply List.ext_getElem (by simp)
      intro i hi1 hi2; simp only [List.length_ofFn] at hi1
      simp only [List.getElem_ofFn, Function.comp_apply, List.map_ofFn]
      congr 1; funext j; simp only [Function.comp_apply, leadSub, Matrix.of_apply]
      exact hgetZ_val ⟨i, by omega⟩ ⟨j.val, by omega⟩
    · rw [List.map_ofFn, List.map_ofFn]
      congr 1; funext i; simp only [Function.comp_apply]
      exact hgetZ_val ⟨i.val, by omega⟩ ⟨s, hs⟩
    · rw [List.map_ofFn]
      congr 1; funext j; simp only [Function.comp_apply]
      exact hgetZ_val ⟨s, hs⟩ ⟨j.val, by omega⟩
    · exact hgetZ_val ⟨s, hs⟩ ⟨s, hs⟩
  obtain ⟨topRows, rRow, zA, tailRest, hlenTop, hlenR, hBTop, hBR, hBA, hBTail,
          hmatEq, hmsVal, hcVal, hrVal, haVal⟩ := hsplitMat
  have htopLoop : ∀ (rem : List (List (Bool × List Bool) × (Bool × List Bool) × List (Bool × List Bool)))
      (restTok : List Tok) (doneMat doneMs doneC : List (Bool × List Bool)) (k2 : ℕ)
      (v : Reg) (S : Stks),
      (∀ p ∈ rem, p.1.length = s ∧ p.2.2.length = r - 1 - s ∧
        (∀ z ∈ p.1, z.2.length ≤ B0) ∧ p.2.1.2.length ≤ B0 ∧ (∀ z ∈ p.2.2, z.2.length ≤ B0)) →
      S (.wk w36) = List.replicate rem.length .sep →
      S (.wk w37) = List.replicate k2 .sep →
      S (.wk w40) = List.replicate s .sep → S (.wk w41) = [] →
      S (.wk w38) = List.replicate (r - 1 - s) .sep → S (.wk w39) = [] →
      S (.wk w14) = eZL (rem.flatMap fun p => p.1 ++ [p.2.1] ++ p.2.2) ++ restTok →
      S (.wk w15) = eZL doneMat →
      S (.wk w17) = eZL doneMs →
      S (.wk w19) = eZL doneC →
      v.flag = rem.isEmpty.not →
      ∃ v' S',
        EB
          (.while (fun v => v.flag)
            (.seq (.pop (.wk w36) (fun v _ => v))
            (.seq (.push (.wk w37) (fun _ => .sep))
            (.seq extractBlockRow (pkNE w36)))))
          (v, S) (1 + rem.length * (45 + r * (26 + 7 * B0))) (v', S') ∧
        KC v' v ∧
        S' (.wk w36) = [] ∧ S' (.wk w37) = List.replicate (rem.length + k2) .sep ∧
        S' (.wk w40) = List.replicate s .sep ∧ S' (.wk w41) = [] ∧
        S' (.wk w38) = List.replicate (r - 1 - s) .sep ∧ S' (.wk w39) = [] ∧
        S' (.wk w14) = restTok ∧
        S' (.wk w15) = eZL ((rem.flatMap fun p => p.1 ++ [p.2.1] ++ p.2.2).reverse ++ doneMat) ∧
        S' (.wk w17) = eZL ((rem.map fun p => p.1).flatten.reverse ++ doneMs) ∧
        S' (.wk w19) = eZL ((rem.map fun p => p.2.1).reverse ++ doneC) ∧
        (∀ k, k ≠ .wk w36 → k ≠ .wk w37 → k ≠ .wk w40 → k ≠ .wk w41 →
              k ≠ .wk w38 → k ≠ .wk w39 → k ≠ .wk w14 → k ≠ .wk w15 →
              k ≠ .wk w17 → k ≠ .wk w19 → S' k = S k) := by
    intro rem
    induction rem with
    | nil =>
      intro restTok doneMat doneMs doneC k2 v S _ hCS hCS2 hCC hCC2 hCR hCR2 hM hM2 hMS2 hV2 hfl
      refine ⟨v, S, eM (eb_while_false (by simpa using hfl)) (by simp), KC.refl v,
        by simpa using hCS, by simpa using hCS2, hCC, hCC2, hCR, hCR2,
        by simpa [encodeZList_nil] using hM, by simpa using hM2, by simpa using hMS2, by simpa using hV2,
        fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
    | cons p rem' ih =>
      intro restTok doneMat doneMs doneC k2 v S hP hCS hCS2 hCC hCC2 hCR hCR2 hM hM2 hMS2 hV2 hfl
      have hfl' : v.flag = true := by simpa using hfl
      have hp := hP p (List.mem_cons_self ..)
      have hPrem' := fun q hq => hP q (List.mem_cons_of_mem p hq)
      have hpop := ePo (K := CK) (Γ := CΓ) (.wk w36) (fun v _ => v) v S
      set S1 : Stks := update S (.wk w36) (S (.wk w36)).tail
      have hpush := ePu (K := CK) (Γ := CΓ) (.wk w37) (fun _ => Tok.sep) v S1
      set S2 : Stks := update S1 (.wk w37) (.sep :: S1 (.wk w37))
      have hS2_other : ∀ k, k ≠ .wk w36 → k ≠ .wk w37 → S2 k = S k := by
        intro k ha hb; simp only [S2, S1, update_of_ne hb, update_of_ne ha]
      have hS2cs : S2 (.wk w36) = List.replicate rem'.length .sep := by
        simp [S2, S1, update_of_ne (show (CK.wk w36) ≠ CK.wk w37 by decide),
          hCS, List.replicate_succ]
      have hS2cs2 : S2 (.wk w37) = List.replicate (k2 + 1) .sep := by
        simp [S2, S1, update_of_ne (show (CK.wk w37) ≠ CK.wk w36 by decide),
          hCS2, List.replicate_succ]
      have hS2m : S2 (.wk w14) = eZL p.1 ++
          (eZ p.2.1 ++ [.sep] ++ (eZL p.2.2 ++
            (eZL (rem'.flatMap fun q => q.1 ++ [q.2.1] ++ q.2.2) ++ restTok))) := by
        rw [hS2_other (.wk w14) D D, hM]
        simp [List.flatMap_cons, encodeZList_append, encodeZList_cons, List.append_assoc]
      obtain ⟨v3, S3, hcp1, hkc3, hS3cc, hS3cc2, hS3m, hS3ms2, hS3m2, hfr3⟩ :=
        cpZLs w40 w41 w14 w17 w15
          D D D D D D D
          D D D D D D
          p.1 _ (eZL doneMs) (eZL doneMat) B0 v S2 hp.2.2.1
          (by rw [hS2_other (.wk w40) D D, hCC, hp.1])
          (by rw [hS2_other (.wk w41) D D, hCC2])
          hS2m
          (by rw [hS2_other (.wk w17) D D, hMS2])
          (by rw [hS2_other (.wk w15) D D, hM2])
      rw [← encodeZList_append] at hS3ms2 hS3m2
      have hS3v2 : S3 (.wk w19) = eZL doneC := by
        rw [hfr3 (.wk w19) D D D D D,
          hS2_other (.wk w19) D D, hV2]
      obtain ⟨v4, S4, hcp2, hkc4, hS4m, hS4v2, hS4m2, hfr4⟩ :=
        cpZ1s w14 w19 w15 D D D
          D D D
          p.2.1 _ (eZL doneC) (eZL (p.1.reverse ++ doneMat)) v3 S3 hS3m hS3v2 hS3m2
      rw [← encodeZList_cons] at hS4v2 hS4m2
      obtain ⟨v5, S5, hmv, hkc5, hS5cr, hS5cr2, hS5m, hS5m2, hfr5⟩ :=
        mvZLs w38 w39 w14 w15
          D D D D D D
          D D D D
          p.2.2 _ (eZL (p.2.1 :: (p.1.reverse ++ doneMat))) B0 v4 S4 hp.2.2.2.2
          (by rw [hfr4 (.wk w38) D D D,
                hfr3 (.wk w38) D D D D D,
                hS2_other (.wk w38) D D, hCR, hp.2.1])
          (by rw [hfr4 (.wk w39) D D D,
                hfr3 (.wk w39) D D D D D,
                hS2_other (.wk w39) D D, hCR2])
          hS4m hS4m2
      rw [← encodeZList_append] at hS5m2
      have hS5cs : S5 (.wk w36) = List.replicate rem'.length .sep := by
        rw [hfr5 (.wk w36) D D D D,
          hfr4 (.wk w36) D D D,
          hfr3 (.wk w36) D D D D D, hS2cs]
      have hpk := ePk (K := CK) (Γ := CΓ) (.wk w36)
        (fun v o => { v with flag := o.isSome }) v5 S5
      set v6 : Reg := { v5 with flag := (S5 (.wk w36)).head?.isSome }
      have hv6fl : v6.flag = rem'.isEmpty.not := by
        simp only [v6, hS5cs]; cases rem' <;> simp [List.replicate_succ]
      obtain ⟨v7, S7, hrest, hkc7, hS7cs, hS7cs2, hS7cc, hS7cc2, hS7cr, hS7cr2,
              hS7m, hS7m2, hS7ms2, hS7v2, hfr7⟩ :=
        ih restTok (p.2.2.reverse ++ p.2.1 :: (p.1.reverse ++ doneMat))
          (p.1.reverse ++ doneMs) (p.2.1 :: doneC) (k2 + 1) v6 S5 hPrem' hS5cs
          (by rw [hfr5 (.wk w37) D D D D,
                hfr4 (.wk w37) D D D,
                hfr3 (.wk w37) D D D D D, hS2cs2])
          (by rw [hfr5 (.wk w40) D D D D,
                hfr4 (.wk w40) D D D, hS3cc, hp.1])
          (by rw [hfr5 (.wk w41) D D D D,
                hfr4 (.wk w41) D D D, hS3cc2])
          (by rw [hS5cr, hp.2.1]) hS5cr2 hS5m hS5m2
          (by rw [hfr5 (.wk w17) D D D D,
                hfr4 (.wk w17) D D D, hS3ms2])
          (by rw [hfr5 (.wk w19) D D D D, hS4v2])
          hv6fl
      have hbody := eS hpop (eS hpush (eS (eS hcp1 (eS hcp2 hmv)) hpk))
      have hstepBnd : 1 + (1 + (1 + (10 + p.1.length * (24 + 7 * B0) +
          (14 + 7 * p.2.1.2.length + (10 + p.2.2.length * (22 + 6 * B0))) + 1))) +
          (1 + rem'.length * (45 + r * (26 + 7 * B0))) ≤
          1 + (p :: rem').length * (45 + r * (26 + 7 * B0)) := by
        simp only [List.length_cons, hp.1, hp.2.1]
        have hlenSum : s + (r - 1 - s) + 1 = r := by omega
        have h1 : 7 * p.2.1.2.length ≤ 7 * B0 := Nat.mul_le_mul_left 7 hp.2.2.2.1
        nlinarith
      refine ⟨v7, S7, eM (eb_while_true hfl' hbody hrest) hstepBnd,
        hkc7.trans (hkc5.trans (hkc4.trans hkc3)),
        hS7cs, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hS7cs2,
        hS7cc, hS7cc2, hS7cr, hS7cr2, hS7m,
        by simpa [List.flatMap_cons, List.reverse_append, List.append_assoc] using hS7m2,
        by simpa [List.flatten_cons, List.reverse_append, List.append_assoc] using hS7ms2,
        by simpa [List.reverse_cons, List.append_assoc] using hS7v2,
        fun k h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => by
          rw [hfr7 k h1 h2 h3 h4 h5 h6 h7 h8 h9 h10,
            hfr5 k h5 h6 h7 h8, hfr4 k h7 h10 h8, hfr3 k h3 h4 h7 h9 h8, hS2_other k h1 h2]⟩
  obtain ⟨v1, S1, hcpC, hkc1, hS1cs, hS1cc, hS1cc2, hfr1⟩ :=
    cpTs w36 w40 w41 D D D
      (List.replicate s .sep) [] v S hS_cntS hS_cntCol hS_cntCol2
  rw [List.append_nil] at hS1cc
  have hpk0 := ePk (K := CK) (Γ := CΓ) (.wk w36)
    (fun v o => { v with flag := o.isSome }) v1 S1
  set v2 : Reg := { v1 with flag := (S1 (.wk w36)).head?.isSome }
  have hv2fl : v2.flag = topRows.isEmpty.not := by
    simp only [v2, hS1cs, ← hlenTop]; cases topRows <;> simp [List.replicate_succ]
  have hS1m : S1 (.wk w14) = eZL (topRows.flatMap fun p => p.1 ++ [p.2.1] ++ p.2.2) ++
      (eZL rRow ++ (eZ zA ++ [.sep] ++ eZL tailRest)) := by
    rw [hfr1 (.wk w14) D D D, hS_mat, hmatEq]
    simp [encodeZList_append, encodeZList_cons, List.append_assoc]
  obtain ⟨v3, S3, htop, hkc3, hS3cs, hS3cs2, hS3cc, hS3cc2, hS3cr, hS3cr2,
          hS3m, hS3m2, hS3ms2, hS3v2, hfr3⟩ :=
    htopLoop topRows (eZL rRow ++ (eZ zA ++ [.sep] ++ eZL tailRest))
      [] [] [] 0 v2 S1 hBTop
      (by rw [hS1cs, hlenTop])
      (by rw [hfr1 (.wk w37) D D D, hS_cntS2]; rfl)
      hS1cc hS1cc2
      (by rw [hfr1 (.wk w38) D D D, hS_cntRem])
      (by rw [hfr1 (.wk w39) D D D, hS_cntRem2])
      hS1m
      (by rw [hfr1 (.wk w15) D D D, hS_mat2]; rfl)
      (by rw [hfr1 (.wk w17) D D D, hS_mSub2]; rfl)
      (by rw [hfr1 (.wk w19) D D D, hS_vVec2]; rfl)
      hv2fl
  rw [Nat.add_zero, hlenTop] at hS3cs2
  rw [List.append_nil] at hS3m2 hS3ms2 hS3v2
  obtain ⟨v4, S4, hrS, hkc4, _, hS4cs2, hS4cs, hfr4⟩ :=
    rvTs w37 w36 D (List.replicate s .sep) [] v3 S3 hS3cs2 hS3cs
  rw [List.reverse_replicate, List.append_nil] at hS4cs
  obtain ⟨v5, S5, hclrC, hkc5, hS5cc, hfr5⟩ :=
    clrTs w40 (List.replicate s .sep) v4 S4
      (by rw [hfr4 (.wk w40) D D, hS3cc])
  obtain ⟨v6, S6, hcpR, hkc6, hS6cs, hS6cs2, hS6m, hS6r2, hS6m2, hfr6⟩ :=
    cpZLs w36 w37 w14 w22 w15
      D D D D D D D
      D D D D D D
      rRow (eZ zA ++ [.sep] ++ eZL tailRest) []
      (eZL (topRows.flatMap fun p => p.1 ++ [p.2.1] ++ p.2.2).reverse) B0 v5 S5 hBR
      (by rw [hfr5 (.wk w36) D, hS4cs, hlenR])
      (by rw [hfr5 (.wk w37) D, hS4cs2])
      (by rw [hfr5 (.wk w14) D, hfr4 (.wk w14) D D, hS3m])
      (by rw [hfr5 (.wk w22) D, hfr4 (.wk w22) D D,
            hfr3 (.wk w22) D D D D D
              D D D D D,
            hfr1 (.wk w22) D D D, hS_rVec2])
      (by rw [hfr5 (.wk w15) D, hfr4 (.wk w15) D D, hS3m2])
  rw [List.append_nil] at hS6r2
  rw [← encodeZList_append] at hS6m2
  obtain ⟨v7, S7, hcpA, hkc7, hS7m, hS7a, hS7m2, hfr7⟩ :=
    cpZ1s w14 w8 w15 D D D
      D D D zA (eZL tailRest) []
      (eZL (rRow.reverse ++ (topRows.flatMap fun p => p.1 ++ [p.2.1] ++ p.2.2).reverse)) v6 S6
      hS6m
      (by rw [hfr6 (.wk w8) D D D D D,
            hfr5 (.wk w8) D, hfr4 (.wk w8) D D,
            hfr3 (.wk w8) D D D D D
              D D D D D,
            hfr1 (.wk w8) D D D, hS_aInt])
      hS6m2
  rw [List.append_nil] at hS7a
  rw [← encodeZList_cons] at hS7m2
  obtain ⟨v8, S8, hrTail, hkc8, hS8m, hS8m2, hfr8⟩ :=
    rvZLs w14 w15 D D D
      tailRest B0 (eZL (zA :: (rRow.reverse ++ (topRows.flatMap fun p => p.1 ++ [p.2.1] ++ p.2.2).reverse)))
      v7 S7 hBTail hS7m hS7m2
  have hS8m2_eq : S8 (.wk w15) = eZL matList.reverse := by
    rw [hS8m2, ← encodeZList_append]
    congr 1
    rw [hmatEq]
    simp [List.reverse_append, List.append_assoc]
  obtain ⟨v9, S9, hrMat, hkc9, hS9m2, hS9m, hfr9⟩ :=
    rvZLs w15 w14 D D D
      matList.reverse B0 [] v8 S8 (fun z hz => hMat.2 z (List.mem_reverse.mp hz)) hS8m2_eq hS8m
  rw [List.reverse_reverse, List.append_nil] at hS9m
  set msL := (topRows.map fun p => p.1).flatten
  set cL := topRows.map fun p => p.2.1
  have hBmsL : ∀ z ∈ msL, z.2.length ≤ B0 := by
    intro z hz; simp only [msL, List.mem_flatten, List.mem_map] at hz
    rcases hz with ⟨row, ⟨p, hp, rfl⟩, hzr⟩
    exact (hBTop p hp).2.2.1 z hzr
  have hBcL : ∀ z ∈ cL, z.2.length ≤ B0 := by
    intro z hz; simp only [cL, List.mem_map] at hz
    rcases hz with ⟨p, hp, rfl⟩
    exact (hBTop p hp).2.2.2.1
  obtain ⟨v10, S10, hrMs, hkc10, hS10ms2, hS10ms, hfr10⟩ :=
    rvZLs w17 w16 D D D
      msL.reverse B0 [] v9 S9 (fun z hz => hBmsL z (List.mem_reverse.mp hz))
      (by rw [hfr9 (.wk w17) D D, hfr8 (.wk w17) D D,
            hfr7 (.wk w17) D D D,
            hfr6 (.wk w17) D D D D D,
            hfr5 (.wk w17) D, hfr4 (.wk w17) D D, hS3ms2])
      (by rw [hfr9 (.wk w16) D D, hfr8 (.wk w16) D D,
            hfr7 (.wk w16) D D D,
            hfr6 (.wk w16) D D D D D,
            hfr5 (.wk w16) D, hfr4 (.wk w16) D D,
            hfr3 (.wk w16) D D D D D
              D D D D D,
            hfr1 (.wk w16) D D D, hS_mSub])
  rw [List.reverse_reverse, List.append_nil] at hS10ms
  obtain ⟨v11, S11, hrC, hkc11, hS11v2, hS11v, hfr11⟩ :=
    rvZLs w19 w18 D D D
      cL.reverse B0 [] v10 S10 (fun z hz => hBcL z (List.mem_reverse.mp hz))
      (by rw [hfr10 (.wk w19) D D,
            hfr9 (.wk w19) D D, hfr8 (.wk w19) D D,
            hfr7 (.wk w19) D D D,
            hfr6 (.wk w19) D D D D D,
            hfr5 (.wk w19) D, hfr4 (.wk w19) D D, hS3v2])
      (by rw [hfr10 (.wk w18) D D,
            hfr9 (.wk w18) D D, hfr8 (.wk w18) D D,
            hfr7 (.wk w18) D D D,
            hfr6 (.wk w18) D D D D D,
            hfr5 (.wk w18) D, hfr4 (.wk w18) D D,
            hfr3 (.wk w18) D D D D D
              D D D D D,
            hfr1 (.wk w18) D D D, hS_vVec])
  rw [List.reverse_reverse, List.append_nil] at hS11v
  obtain ⟨v12, S12, hrR, hkc12, hS12r2, hS12r, hfr12⟩ :=
    rvZLs w22 w21 D D D
      rRow.reverse B0 [] v11 S11 (fun z hz => hBR z (List.mem_reverse.mp hz))
      (by rw [hfr11 (.wk w22) D D, hfr10 (.wk w22) D D,
            hfr9 (.wk w22) D D, hfr8 (.wk w22) D D,
            hfr7 (.wk w22) D D D, hS6r2])
      (by rw [hfr11 (.wk w21) D D, hfr10 (.wk w21) D D,
            hfr9 (.wk w21) D D, hfr8 (.wk w21) D D,
            hfr7 (.wk w21) D D D,
            hfr6 (.wk w21) D D D D D,
            hfr5 (.wk w21) D, hfr4 (.wk w21) D D,
            hfr3 (.wk w21) D D D D D
              D D D D D,
            hfr1 (.wk w21) D D D, hS_rVec])
  rw [List.reverse_reverse, List.append_nil] at hS12r
  have hS12all : ∀ k, k ≠ .wk w16 → k ≠ .wk w18 → k ≠ .wk w21 → k ≠ .wk w8 → S12 k = S k := by
    intro k hms hv hr ha
    by_cases hr2 : k = .wk w22
    · subst hr2; rw [hS12r2, hS_rVec2]
    · rw [hfr12 k hr2 hr]
      by_cases hv2 : k = .wk w19
      · subst hv2; rw [hS11v2, hS_vVec2]
      · rw [hfr11 k hv2 hv]
        by_cases hms2 : k = .wk w17
        · subst hms2; rw [hS10ms2, hS_mSub2]
        · rw [hfr10 k hms2 hms]
          by_cases hm : k = .wk w14
          · subst hm; rw [hS9m, hS_mat]
          · by_cases hm2 : k = .wk w15
            · subst hm2; rw [hS9m2, hS_mat2]
            · rw [hfr9 k hm2 hm, hfr8 k hm hm2, hfr7 k hm ha hm2]
              by_cases hcs : k = .wk w36
              · subst hcs; rw [hS6cs, hlenR, hS_cntS]
              · by_cases hcs2 : k = .wk w37
                · subst hcs2; rw [hS6cs2, hS_cntS2]
                · rw [hfr6 k hcs hcs2 hm hr2 hm2]
                  by_cases hcc : k = .wk w40
                  · subst hcc; rw [hS5cc, hS_cntCol]
                  · rw [hfr5 k hcc, hfr4 k hcs2 hcs]
                    by_cases hcc2 : k = .wk w41
                    · subst hcc2; rw [hS3cc2, hS_cntCol2]
                    · by_cases hcr : k = .wk w38
                      · subst hcr; rw [hS3cr, hS_cntRem]
                      · by_cases hcr2 : k = .wk w39
                        · subst hcr2; rw [hS3cr2, hS_cntRem2]
                        · rw [hfr3 k hcs hcs2 hcc hcc2 hcr hcr2 hm hm2 hms2 hv2,
                            hfr1 k hcs hcc hcc2]
  have hlenMat : matList.length = r * r := by
    have := hMat.length_eq; rw [List.length_flatten, List.map_ofFn] at this
    simpa [List.sum_ofFn] using this
  have hlenTail : tailRest.length ≤ r * r := by
    have := congrArg List.length hmatEq
    simp only [List.length_append, List.length_singleton, hlenMat] at this; omega
  have hlenMsL : msL.length ≤ r * r := by
    have h1 := congrArg List.length hmsVal
    rw [List.length_map] at h1
    have h2 : (List.ofFn fun i : Fin s => List.ofFn fun j : Fin s => leadSub M s (by omega) i j).flatten.length = s * s := by
      rw [List.length_flatten, List.map_ofFn]
      simp [List.sum_ofFn]
    rw [h1, h2]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hlenCL : cL.length = s := by simp [cL, hlenTop]
  have htotBnd : 4 + 9 * (List.replicate s Tok.sep).length +
      (1 + (1 + topRows.length * (45 + r * (26 + 7 * B0)) +
      (2 + 4 * (List.replicate s Tok.sep).length +
      (2 + 3 * (List.replicate s Tok.sep).length +
      (10 + rRow.length * (24 + 7 * B0) +
      (14 + 7 * zA.2.length +
      (2 + tailRest.length * (14 + 6 * B0) +
      (2 + matList.reverse.length * (14 + 6 * B0) +
      (2 + msL.reverse.length * (14 + 6 * B0) +
      (2 + cL.reverse.length * (14 + 6 * B0) +
      (2 + rRow.reverse.length * (14 + 6 * B0)))))))))))) ≤
      100 + (r + 1) ^ 2 * (250 + 70 * B0) := by
    simp only [List.length_replicate, List.length_reverse, hlenTop, hlenR, hlenMat, hlenCL]
    exact extractBlock_step_bound r s B0 zA.2.length tailRest.length msL.length
      (by omega) hBA hlenTail hlenMsL
  refine ⟨v12, S12, msL, cL, rRow, zA,
    eM (eS hcpC (eS hpk0 (eS htop (eS hrS (eS hclrC (eS hcpR
      (eS hcpA (eS hrTail (eS hrMat (eS hrMs (eS hrC hrR))))))))))) htotBnd,
    hkc12.trans (hkc11.trans (hkc10.trans (hkc9.trans (hkc8.trans (hkc7.trans
      (hkc6.trans (hkc5.trans (hkc4.trans (hkc3.trans hkc1))))))))),
    ⟨hmsVal, hBmsL⟩, ⟨hcVal, hBcL⟩, ⟨hrVal, hBR⟩, haVal, hBA,
    by rw [hfr12 (.wk w16) D D, hfr11 (.wk w16) D D, hS10ms],
    by rw [hfr12 (.wk w18) D D, hS11v],
    hS12r,
    by rw [hfr12 (.wk w8) D D, hfr11 (.wk w8) D D,
          hfr10 (.wk w8) D D, hfr9 (.wk w8) D D,
          hfr8 (.wk w8) D D, hS7a],
    hS12all⟩
private def berkBuildCStep : CProg :=
  .seq (dotP w21 w18)
  (.seq (ngZ w11)
  (.seq (mvZ1 w11 w26)
        mMV))
private def berkConvStep : CProg :=
  .seq (mvZ1 w27 w28)
  (.seq (dotP w28 w25)
  (.seq (mvZ1 w11 w29)
        (pkNE w27)))
private def bBC : CProg :=
  .seq exB
  (.seq (pZ1 w26)
  (.seq (ngZ w8)
  (.seq (mvZ1 w8 w26)
  (.seq (cpT w36 w42 w43)
  (.seq (pkNE w42)
  (.seq (.while (fun v => v.flag)
          (.seq (.pop (.wk w42) (fun v _ => v))
          (.seq (.push (.wk w43) (fun _ => .sep))
          (.seq berkBuildCStep
                (pkNE w42)))))
  (.seq (clrT w43)
  (.seq (clrT w16)
  (.seq (clrT w18)
  (.seq (clrT w21)
        (rvZL w26 w25)))))))))))
private def bCV : CProg :=
  .seq (rvZL w27 w29)
  (.seq (pZ0 w29)
  (.seq (rvZL w29 w27)
  (.seq (pkNE w27)
  (.seq (.while (fun v => v.flag) berkConvStep)
  (.seq (clrT w28)
  (.seq (clrT w25)
        (rvZL w29 w27)))))))
private def bSP : CProg :=
  .seq bBC bCV
private lemma berkBuildC_step_bound (r s B0 Bc zaL eMs eV eR : ℕ)
    (hsr : s < r) (hB0Bc : B0 ≤ Bc) (hza : zaL ≤ B0)
    (heMs : eMs ≤ s * s * (B0 + 2)) (heV : eV ≤ s * (Bc + 2)) (heR : eR ≤ s * (B0 + 2)) :
    100 + (r + 1) ^ 2 * (250 + 70 * B0) +
    (3 + (2 + (12 + 6 * zaL + (4 + 9 * s +
    (1 + (1 + s * (120 + (s + 1) ^ 2 * (800 + 500 * (Bc + s + 1) ^ 2)) +
    (2 + 3 * s + (2 + 3 * eMs + (2 + 3 * eV + (2 + 3 * eR +
    (2 + (s + 2) * (14 + 6 * Bc)))))))))))) ≤
    300 + (r + 1) ^ 3 * (1500 + 800 * (Bc + r + 2) ^ 2) := by
  set M := Bc + r + 2
  have hM2 : M ≤ M ^ 2 := by rw [sq]; exact Nat.le_mul_self M
  have hBc2 : (Bc + s + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hr1 : r + 1 ≤ (r + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
  have hr2 : (r + 1) ^ 2 ≤ (r + 1) ^ 3 := by
    have : 1 ≤ r + 1 := by omega
    nlinarith [pow_succ (r + 1) 2]
  have hrr : r + 1 ≤ (r + 1) ^ 3 := hr1.trans hr2
  have hs2le : s + 2 ≤ r + 1 := by omega
  have hs2r2 : s * s ≤ (r + 1) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hss : s * (s + 1) ^ 2 ≤ (r + 1) ^ 3 := by
    have h1 : s ≤ r + 1 := by omega
    have h2 : (s + 1) ^ 2 ≤ (r + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc s * (s + 1) ^ 2 ≤ (r + 1) * (r + 1) ^ 2 := Nat.mul_le_mul h1 h2
      _ = (r + 1) ^ 3 := by ring
  have hA1 : (r + 1) ^ 2 * (250 + 70 * B0) ≤ (r + 1) ^ 3 * (250 + 70 * M ^ 2) :=
    Nat.mul_le_mul hr2 (by omega)
  have hA2 : s * ((s + 1) ^ 2 * (800 + 500 * (Bc + s + 1) ^ 2)) ≤ (r + 1) ^ 3 * (800 + 500 * M ^ 2) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul hss (by omega)
  have hA4 : s * s * (B0 + 2) ≤ (r + 1) ^ 3 * (M ^ 2 + 2) :=
    Nat.mul_le_mul (hs2r2.trans hr2) (by omega)
  have hA8 : (s + 2) * (14 + 6 * Bc) ≤ (r + 1) ^ 3 * (14 + 6 * M ^ 2) :=
    Nat.mul_le_mul (hs2le.trans hrr) (by omega)
  have hA11 : s * (Bc + 2) ≤ (r + 1) ^ 3 * (M ^ 2 + 2) :=
    Nat.mul_le_mul ((by omega : s ≤ r + 1).trans hrr) (by omega)
  have hA12 : s * (B0 + 2) ≤ (r + 1) ^ 3 * (M ^ 2 + 2) :=
    Nat.mul_le_mul ((by omega : s ≤ r + 1).trans hrr) (by omega)
  have hA13 : zaL ≤ (r + 1) ^ 3 * M ^ 2 := by
    calc zaL ≤ M ^ 2 := by omega
      _ ≤ (r + 1) ^ 3 * M ^ 2 := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (by positivity))
  have hA14 : s ≤ (r + 1) ^ 3 := (by omega : s ≤ r + 1).trans hrr
  simp only [mul_add, ← mul_assoc] at hA1 hA2 hA4 hA8 hA11 hA12 ⊢
  linarith
private lemma berkBuildCLoop_spec {r s : ℕ} (hs : s < r)
    (Ms : Matrix (Fin s) (Fin s) ℤ) (R C : Fin s → ℤ)
    (msL rL : List (Bool × List Bool)) (B0 : ℕ)
    (hmsM : ZLM msL (List.ofFn fun i : Fin s => List.ofFn fun j : Fin s => Ms i j).flatten B0)
    (hrM : ZLM rL (List.ofFn R) B0) :
    let Bc := (r + 1) * (B0 + r) + 1
    ∀ (kRem k0 : ℕ) (vCur cPrev : List (Bool × List Bool)) (v : Reg) (S : Stks),
      kRem + k0 = s →
      ZLM vCur (List.ofFn ((Ms ^ k0).mulVec C)) (B0 + k0 * (B0 + s)) →
      S (.wk w42) = List.replicate kRem .sep →
      S (.wk w43) = List.replicate k0 .sep →
      S (.wk w36) = List.replicate s .sep → S (.wk w37) = [] →
      S (.wk w40) = [] → S (.wk w41) = [] →
      S (.wk w16) = eZL msL → S (.wk w17) = [] →
      S (.wk w18) = eZL vCur → S (.wk w20) = [] →
      S (.wk w21) = eZL rL →
      S (.wk w23) = [] → S (.wk w24) = [] →
      S (.wk w26) = eZL cPrev →
      S (.wk w11) = [] → AE S →
      v.flag = decide (0 < kRem) →
      ∃ (v' : Reg) (S' : Stks) (vEnd cAdded : List (Bool × List Bool)),
        EB
          (.while (fun v => v.flag)
            (.seq (.pop (.wk w42) (fun v _ => v))
            (.seq (.push (.wk w43) (fun _ => .sep))
            (.seq berkBuildCStep (pkNE w42)))))
          (v, S) (1 + kRem * (120 + (s + 1) ^ 2 * (800 + 500 * (Bc + s + 1) ^ 2))) (v', S') ∧
        v'.ok = v.ok ∧ v'.odd = v.odd ∧
        cAdded.length = kRem ∧
        (∀ z ∈ cAdded, z.2.length ≤ Bc) ∧
        cAdded.map vZ =
          (List.ofFn fun i : Fin kRem => -(dotProduct R ((Ms ^ (k0 + i.val)).mulVec C))).reverse ∧
        (∀ z ∈ vEnd, z.2.length ≤ Bc) ∧ vEnd.length = s ∧
        S' (.wk w42) = [] ∧ S' (.wk w43) = List.replicate s .sep ∧
        S' (.wk w16) = eZL msL ∧
        S' (.wk w18) = eZL vEnd ∧
        S' (.wk w21) = eZL rL ∧
        S' (.wk w26) = eZL (cAdded ++ cPrev) ∧
        S' (.wk w11) = [] ∧ AE S' ∧
        (∀ k, k ≠ .wk w42 → k ≠ .wk w43 → k ≠ .wk w18 → k ≠ .wk w26 → S' k = S k) := by
  intro Bc kRem
  induction kRem with
  | zero =>
    intro k0 vCur cPrev v S hsum hvCur hCK hCK2 hCS hCS2 hCC hCC2 hMS hMS2 hVv hVn hRv hRt hRt2 hC2 hAc hAE0 hfl
    have hlenV : vCur.length = s := by simpa using hvCur.length_eq
    have hvB : ∀ z ∈ vCur, z.2.length ≤ Bc := fun z hz => by
      have := hvCur.2 z hz
      have : B0 + k0 * (B0 + s) ≤ Bc := by
        dsimp only [Bc]
        have : k0 ≤ r := by omega
        have : s ≤ r := by omega
        nlinarith
      omega
    refine ⟨v, S, vCur, [], eM (eb_while_false (by simpa using hfl)) (by simp),
      rfl, rfl, rfl, fun _ h => (List.not_mem_nil h).elim, by simp, hvB, hlenV,
      by simpa using hCK, by simpa [show k0 = s by omega] using hCK2,
      hMS, hVv, hRv, by simpa using hC2, hAc, hAE0, fun _ _ _ _ _ => rfl⟩
  | succ k' ih =>
    intro k0 vCur cPrev v S hsum hvCur hCK hCK2 hCS hCS2 hCC hCC2 hMS hMS2 hVv hVn hRv hRt hRt2 hC2 hAc hAE0 hfl
    have hfl' : v.flag = true := by simpa using hfl
    have hpop := ePo (K := CK) (Γ := CΓ) (.wk w42) (fun v _ => v) v S
    set S1 : Stks := update S (.wk w42) (S (.wk w42)).tail
    have hpush := ePu (K := CK) (Γ := CΓ) (.wk w43) (fun _ => Tok.sep) v S1
    set S2 : Stks := update S1 (.wk w43) (.sep :: S1 (.wk w43))
    have hS2_other : ∀ k, k ≠ .wk w42 → k ≠ .wk w43 → S2 k = S k := by
      intro k ha hb; simp only [S2, S1, update_of_ne hb, update_of_ne ha]
    have hS2ck : S2 (.wk w42) = List.replicate k' .sep := by
      simp [S2, S1, update_of_ne (show (CK.wk w42) ≠ CK.wk w43 by decide),
        hCK, List.replicate_succ]
    have hS2ck2 : S2 (.wk w43) = List.replicate (k0 + 1) .sep := by
      simp [S2, S1, update_of_ne (show (CK.wk w43) ≠ CK.wk w42 by decide),
        hCK2, List.replicate_succ]
    have hS2AE : AE S2 := by
      have hf : ∀ w : WK, w ≠ w42 → w ≠ w43 → S2 (.wk w) = S (.wk w) :=
        fun w ha hb => hS2_other (.wk w) (fun h => ha (wi h)) (fun h => hb (wi h))
      exact ⟨by rw [hf _ D D, hAE0.1],
             by rw [hf _ D D, hAE0.2.1],
             by rw [hf _ D D, hAE0.2.2.1],
             by rw [hf _ D D, hAE0.2.2.2.1],
             by rw [hf _ D D, hAE0.2.2.2.2.1],
             by rw [hf _ D D, hAE0.2.2.2.2.2.1],
             by rw [hf _ D D, hAE0.2.2.2.2.2.2.1],
             by rw [hf _ D D, hAE0.2.2.2.2.2.2.2.1],
             by rw [hf _ D D, hAE0.2.2.2.2.2.2.2.2.1],
             by rw [hf _ D D, hAE0.2.2.2.2.2.2.2.2.2.1],
             by rw [hf _ D D, hAE0.2.2.2.2.2.2.2.2.2.2.1],
             by rw [hf _ D D, hAE0.2.2.2.2.2.2.2.2.2.2.2]⟩
    have hnotR : NA w21 := by unfold NA; decide
    have hnotV : NA w18 := by unfold NA; decide
    have hlenRV : rL.length = vCur.length := by
      have h1 := hrM.length_eq; have h2 := hvCur.length_eq; simp at h1 h2; omega
    obtain ⟨v3, S3, zDot, hdot, hv3ok, hv3odd, hevDot, hlenDot, hS3acc, hfr3⟩ :=
      dotPs w21 w18 D hnotR hnotV rL vCur [] B0 (B0 + k0 * (B0 + s))
        v S2 hlenRV hrM.2 hvCur.2
        (by rw [hS2_other (.wk w21) D D, hRv])
        (by rw [hS2_other (.wk w18) D D, hVv, List.append_nil])
        (by rw [hS2_other (.wk w11) D D, hAc]) hS2AE
    obtain ⟨v4, S4, hnegD, hkc4, hS4acc, hfr4⟩ :=
      ngZs w11 zDot [] v3 S3 (by rw [hS3acc, List.append_nil])
    obtain ⟨v5, S5, hmvD, hkc5, hS5acc, hS5c2, hfr5⟩ :=
      mvZ1s w11 w26 D D D
        (!zDot.1, zDot.2) [] (eZL cPrev) v4 S4 hS4acc
        (by rw [hfr4 (.wk w26) D, hfr3 (.wk w26) D,
              hS2_other (.wk w26) D D, hC2])
    rw [← encodeZList_cons] at hS5c2
    have hS5_other : ∀ k, k ≠ .wk w11 → k ≠ .wk w26 → S5 k = S2 k := by
      intro k ha hb; rw [hfr5 k ha hb, hfr4 k ha, hfr3 k ha]
    have hS5AE : AE S5 := by
      have hf : ∀ w : WK, w ≠ w11 → w ≠ w26 → S5 (.wk w) = S2 (.wk w) :=
        fun w ha hb => hS5_other (.wk w) (fun h => ha (wi h)) (fun h => hb (wi h))
      exact ⟨by rw [hf _ D D, hS2AE.1],
             by rw [hf _ D D, hS2AE.2.1],
             by rw [hf _ D D, hS2AE.2.2.1],
             by rw [hf _ D D, hS2AE.2.2.2.1],
             by rw [hf _ D D, hS2AE.2.2.2.2.1],
             by rw [hf _ D D, hS2AE.2.2.2.2.2.1],
             by rw [hf _ D D, hS2AE.2.2.2.2.2.2.1],
             by rw [hf _ D D, hS2AE.2.2.2.2.2.2.2.1],
             by rw [hf _ D D, hS2AE.2.2.2.2.2.2.2.2.1],
             by rw [hf _ D D, hS2AE.2.2.2.2.2.2.2.2.2.1],
             by rw [hf _ D D, hS2AE.2.2.2.2.2.2.2.2.2.2.1],
             by rw [hf _ D D, hS2AE.2.2.2.2.2.2.2.2.2.2.2]⟩
    obtain ⟨v6, S6, vNextL, hmvM, hv6ok, hv6odd, hvNextM, hS6v, hfr6⟩ :=
      mMVs Ms ((Ms ^ k0).mulVec C) msL vCur B0 (B0 + k0 * (B0 + s)) v5 S5 hmsM hvCur
        (by rw [hS5_other (.wk w36) D D, hS2_other (.wk w36) D D, hCS])
        (by rw [hS5_other (.wk w37) D D, hS2_other (.wk w37) D D, hCS2])
        (by rw [hS5_other (.wk w40) D D, hS2_other (.wk w40) D D, hCC])
        (by rw [hS5_other (.wk w41) D D, hS2_other (.wk w41) D D, hCC2])
        (by rw [hS5_other (.wk w16) D D, hS2_other (.wk w16) D D, hMS])
        (by rw [hS5_other (.wk w17) D D, hS2_other (.wk w17) D D, hMS2])
        (by rw [hS5_other (.wk w18) D D, hS2_other (.wk w18) D D, hVv])
        (by rw [hS5_other (.wk w20) D D, hS2_other (.wk w20) D D, hVn])
        (by rw [hS5_other (.wk w23) D D, hS2_other (.wk w23) D D, hRt])
        (by rw [hS5_other (.wk w24) D D, hS2_other (.wk w24) D D, hRt2])
        hS5acc hS5AE
    have hS6ck : S6 (.wk w42) = List.replicate k' .sep := by
      rw [hfr6 (.wk w42) D, hS5_other (.wk w42) D D, hS2ck]
    have hpk := ePk (K := CK) (Γ := CΓ) (.wk w42)
      (fun v o => { v with flag := o.isSome }) v6 S6
    set v7 : Reg := { v6 with flag := (S6 (.wk w42)).head?.isSome }
    have hv7fl : v7.flag = decide (0 < k') := by
      simp only [v7, hS6ck]; cases k' <;> simp [List.replicate_succ]
    have hvNextM' : ZLM vNextL (List.ofFn ((Ms ^ (k0 + 1)).mulVec C))
        (B0 + (k0 + 1) * (B0 + s)) := by
      have hpow : Ms.mulVec ((Ms ^ k0).mulVec C) = (Ms ^ (k0 + 1)).mulVec C := by
        rw [pow_succ', Matrix.mulVec_mulVec]
      have hB_eq : B0 + (B0 + k0 * (B0 + s)) + s = B0 + (k0 + 1) * (B0 + s) := by ring
      rw [hpow, hB_eq] at hvNextM
      exact hvNextM
    have hS6AE : AE S6 := by
      have hf : ∀ w : WK, w ≠ w18 → S6 (.wk w) = S5 (.wk w) :=
        fun w ha => hfr6 (.wk w) (fun h => ha (wi h))
      exact ⟨by rw [hf _ D, hS5AE.1], by rw [hf _ D, hS5AE.2.1],
             by rw [hf _ D, hS5AE.2.2.1], by rw [hf _ D, hS5AE.2.2.2.1],
             by rw [hf _ D, hS5AE.2.2.2.2.1], by rw [hf _ D, hS5AE.2.2.2.2.2.1],
             by rw [hf _ D, hS5AE.2.2.2.2.2.2.1], by rw [hf _ D, hS5AE.2.2.2.2.2.2.2.1],
             by rw [hf _ D, hS5AE.2.2.2.2.2.2.2.2.1], by rw [hf _ D, hS5AE.2.2.2.2.2.2.2.2.2.1],
             by rw [hf _ D, hS5AE.2.2.2.2.2.2.2.2.2.2.1], by rw [hf _ D, hS5AE.2.2.2.2.2.2.2.2.2.2.2]⟩
    obtain ⟨v8, S8, vEnd, cAdded, hrest, hv8ok, hv8odd, hlenCA, hBCA, hmapCA, hvEndB, hvEndL,
            hS8ck, hS8ck2, hS8ms, hS8v, hS8r, hS8c2, hS8acc, hS8AE, hfr8⟩ :=
      ih (k0 + 1) vNextL ((!zDot.1, zDot.2) :: cPrev) v7 S6 (by omega) hvNextM' hS6ck
        (by rw [hfr6 (.wk w43) D, hS5_other (.wk w43) D D, hS2ck2])
        (by rw [hfr6 (.wk w36) D, hS5_other (.wk w36) D D,
              hS2_other (.wk w36) D D, hCS])
        (by rw [hfr6 (.wk w37) D, hS5_other (.wk w37) D D,
              hS2_other (.wk w37) D D, hCS2])
        (by rw [hfr6 (.wk w40) D, hS5_other (.wk w40) D D,
              hS2_other (.wk w40) D D, hCC])
        (by rw [hfr6 (.wk w41) D, hS5_other (.wk w41) D D,
              hS2_other (.wk w41) D D, hCC2])
        (by rw [hfr6 (.wk w16) D, hS5_other (.wk w16) D D,
              hS2_other (.wk w16) D D, hMS])
        (by rw [hfr6 (.wk w17) D, hS5_other (.wk w17) D D,
              hS2_other (.wk w17) D D, hMS2])
        hS6v
        (by rw [hfr6 (.wk w20) D, hS5_other (.wk w20) D D,
              hS2_other (.wk w20) D D, hVn])
        (by rw [hfr6 (.wk w21) D, hS5_other (.wk w21) D D,
              hS2_other (.wk w21) D D, hRv])
        (by rw [hfr6 (.wk w23) D, hS5_other (.wk w23) D D,
              hS2_other (.wk w23) D D, hRt])
        (by rw [hfr6 (.wk w24) D, hS5_other (.wk w24) D D,
              hS2_other (.wk w24) D D, hRt2])
        (by rw [hfr6 (.wk w26) D, hS5c2])
        (by rw [hfr6 (.wk w11) D, hS5acc]) hS6AE hv7fl
    have hzDotVal : vZ (!zDot.1, zDot.2) = -(dotProduct R ((Ms ^ k0).mulVec C)) := by
      have hnegZ : vZ (!zDot.1, zDot.2) = -vZ zDot := by
        unfold vZ; cases zDot.1 <;> simp
      rw [hnegZ, hevDot, zipWith_mul_evalZ, hrM.1, hvCur.1, zipWith_mul_sum_ofFn]
      rfl
    have hzDotB : zDot.2.length ≤ Bc := by
      have h1 : rL.length = s := by simpa using hrM.length_eq
      rw [h1] at hlenDot
      dsimp only [Bc]
      have : k0 + 1 ≤ s := by omega
      have : s ≤ r := by omega
      nlinarith
    have hbody := eS hpop (eS hpush
      (eS (eS hdot (eS hnegD (eS hmvD hmvM))) hpk))
    have hstepBnd : 1 + (1 + (1 + (20 + (rL.length + 1) * (220 + 200 * (B0 + (B0 + k0 * (B0 + s)) + rL.length + 1) ^ 2) +
        (2 + (12 + 6 * zDot.2.length + (60 + (s + 1) ^ 2 * (500 + 260 * (B0 + (B0 + k0 * (B0 + s)) + s + 1) ^ 2)))) + 1))) +
        (1 + k' * (120 + (s + 1) ^ 2 * (800 + 500 * (Bc + s + 1) ^ 2))) ≤
        1 + (k' + 1) * (120 + (s + 1) ^ 2 * (800 + 500 * (Bc + s + 1) ^ 2)) := by
      have hrl : rL.length = s := by simpa using hrM.length_eq
      rw [hrl]
      have h1 : B0 + (B0 + k0 * (B0 + s)) + s + 1 ≤ Bc + s + 1 := by
        have hk0 : k0 + 1 ≤ s := by omega
        have hsr : s ≤ r := by omega
        dsimp only [Bc]; nlinarith
      have h2 : (B0 + (B0 + k0 * (B0 + s)) + s + 1) ^ 2 ≤ (Bc + s + 1) ^ 2 :=
        Nat.pow_le_pow_left h1 2
      have h3 : zDot.2.length ≤ (Bc + s + 1) ^ 2 := by
        have : Bc ≤ (Bc + s + 1) ^ 2 := by rw [sq]; nlinarith
        omega
      have h4 : s + 1 ≤ (s + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
      nlinarith
    refine ⟨v8, S8, vEnd, cAdded ++ [(!zDot.1, zDot.2)],
      eM (eb_while_true hfl' hbody hrest) hstepBnd,
      hv8ok.trans (hv6ok.trans (hkc5.2.2.1.trans (hkc4.2.2.1.trans hv3ok))),
      hv8odd.trans (hv6odd.trans (hkc5.2.2.2.trans (hkc4.2.2.2.trans hv3odd))),
      by simp [hlenCA],
      fun z hz => by
        rcases List.mem_append.mp hz with h | h
        · exact hBCA z h
        · simp only [List.mem_singleton] at h; subst h; exact hzDotB,
      by
        rw [List.map_append, hmapCA, List.map_singleton, hzDotVal,
          List.ofFn_succ, List.reverse_cons]
        simp [Nat.add_comm, Nat.add_left_comm],
      hvEndB, hvEndL, hS8ck, hS8ck2, hS8ms, hS8v, hS8r,
      by simpa [List.append_assoc] using hS8c2, hS8acc, hS8AE,
      fun k h1 h2 h3 h4 => by
        by_cases hac : k = .wk w11
        · subst hac; rw [hS8acc, hAc]
        · rw [hfr8 k h1 h2 h3 h4, hfr6 k h3, hS5_other k hac h4, hS2_other k h1 h2]⟩
private lemma bBCs {r s : ℕ} (hs : s < r) (M : Matrix (Fin r) (Fin r) ℤ)
    (matList : List (Bool × List Bool)) (B0 : ℕ) (v : Reg) (S : Stks)
    (hMat : ZLM matList (List.ofFn fun i : Fin r => List.ofFn fun j : Fin r => M i j).flatten B0)
    (hS_mat : S (.wk w14) = eZL matList) (hS_mat2 : S (.wk w15) = [])
    (hS_cntS : S (.wk w36) = List.replicate s .sep) (hS_cntS2 : S (.wk w37) = [])
    (hS_cntRem : S (.wk w38) = List.replicate (r - 1 - s) .sep) (hS_cntRem2 : S (.wk w39) = [])
    (hS_cntCol : S (.wk w40) = []) (hS_cntCol2 : S (.wk w41) = [])
    (hS_cntK : S (.wk w42) = []) (hS_cntK2 : S (.wk w43) = [])
    (hS_mSub : S (.wk w16) = []) (hS_mSub2 : S (.wk w17) = [])
    (hS_vVec : S (.wk w18) = []) (hS_vVec2 : S (.wk w19) = []) (hS_vNext : S (.wk w20) = [])
    (hS_rVec : S (.wk w21) = []) (hS_rVec2 : S (.wk w22) = [])
    (hS_row : S (.wk w23) = []) (hS_row2 : S (.wk w24) = [])
    (hS_cVec : S (.wk w25) = []) (hS_cVec2 : S (.wk w26) = [])
    (hS_acc : S (.wk w11) = []) (hAE : AE S) :
    let Bc := (r + 1) * (B0 + r) + 1
    let idx : Fin r := ⟨s, hs⟩
    let a : ℤ := M idx idx
    let R : Fin s → ℤ := fun j => M idx ⟨j.val, by omega⟩
    let C : Fin s → ℤ := fun i => M ⟨i.val, by omega⟩ idx
    let Ms : Matrix (Fin s) (Fin s) ℤ := leadSub M s (by omega)
    ∃ (v' : Reg) (S' : Stks) (cList : List (Bool × List Bool)),
      EB bBC (v, S)
        (300 + (r + 1) ^ 3 * (1500 + 800 * (Bc + r + 2) ^ 2)) (v', S') ∧
      v'.ok = v.ok ∧ v'.odd = v.odd ∧
      ZLM cList (List.ofFn fun j : Fin (s + 2) => bSV a R C Ms j.val) Bc ∧
      S' (.wk w25) = eZL cList ∧
      (∀ k, k ≠ .wk w25 → S' k = S k) := by
  intro Bc idx a R C Ms
  obtain ⟨v1, S1, msL, cL, rL, zA, hext, hkc1, hmsM, hcM, hrM, haV, haB,
          hS1ms, hS1v, hS1r, hS1a, hfr1⟩ :=
    exBs hs M matList B0 v S hMat hS_mat hS_mat2 hS_cntS hS_cntS2
      hS_cntRem hS_cntRem2 hS_cntCol hS_cntCol2 hS_mSub hS_mSub2 hS_vVec hS_vVec2
      hS_rVec hS_rVec2 hAE.2.2.2.2.2.2.2.1
  obtain ⟨v2, S2, hp1, hkc2, hS2c2, hfr2⟩ :=
    pZ1s w26 [] v1 S1
      (by rw [hfr1 (.wk w26) D D D D, hS_cVec2])
  rw [List.append_nil] at hS2c2
  obtain ⟨v3, S3, hneg, hkc3, hS3a, hfr3⟩ :=
    ngZs w8 zA [] v2 S2
      (by rw [hfr2 (.wk w8) D, hS1a, List.append_nil])
  obtain ⟨v4, S4, hmvA, hkc4, hS4a, hS4c2, hfr4⟩ :=
    mvZ1s w8 w26 D D D
      (!zA.1, zA.2) [] (eZ (false, [true]) ++ [.sep]) v3 S3 hS3a
      (by rw [hfr3 (.wk w26) D, hS2c2])
  set cInit : List (Bool × List Bool) := [(!zA.1, zA.2), (false, [true])]
  have hS4c2' : S4 (.wk w26) = eZL cInit := by
    simpa [cInit, encodeZList_cons, encodeZList_nil, List.append_assoc] using hS4c2
  obtain ⟨v5, S5, hcpK, hkc5, hS5cs, hS5ck, hS5ck2, hfr5⟩ :=
    cpTs w36 w42 w43 D D D
      (List.replicate s .sep) [] v4 S4
      (by rw [hfr4 (.wk w36) D D, hfr3 (.wk w36) D,
            hfr2 (.wk w36) D,
            hfr1 (.wk w36) D D D D, hS_cntS])
      (by rw [hfr4 (.wk w42) D D, hfr3 (.wk w42) D,
            hfr2 (.wk w42) D,
            hfr1 (.wk w42) D D D D, hS_cntK])
      (by rw [hfr4 (.wk w43) D D, hfr3 (.wk w43) D,
            hfr2 (.wk w43) D,
            hfr1 (.wk w43) D D D D, hS_cntK2])
  rw [List.append_nil] at hS5ck
  have hS5_other : ∀ k, k ≠ .wk w16 → k ≠ .wk w18 → k ≠ .wk w21 →
      k ≠ .wk w26 → k ≠ .wk w42 → S5 k = S k := by
    intro k h1 h2 h3 h4 h5
    by_cases hk2 : k = .wk w43
    · subst hk2; rw [hS5ck2, hS_cntK2]
    · by_cases hcs : k = .wk w36
      · subst hcs; rw [hS5cs, hS_cntS]
      · rw [hfr5 k hcs h5 hk2]
        by_cases ha : k = .wk w8
        · subst ha; rw [hS4a, hAE.2.2.2.2.2.2.2.1]
        · rw [hfr4 k ha h4, hfr3 k ha, hfr2 k h4, hfr1 k h1 h2 h3 ha]
  have hS5AE : AE S5 := by
    have hf : ∀ w : WK, w ≠ w16 → w ≠ w18 → w ≠ w21 → w ≠ w26 → w ≠ w42 →
        S5 (.wk w) = S (.wk w) := fun w h1 h2 h3 h4 h5 =>
      hS5_other (.wk w) (fun h => h1 (wi h)) (fun h => h2 (wi h))
        (fun h => h3 (wi h)) (fun h => h4 (wi h)) (fun h => h5 (wi h))
    exact ⟨by rw [hf _ D D D D D, hAE.1],
           by rw [hf _ D D D D D, hAE.2.1],
           by rw [hf _ D D D D D, hAE.2.2.1],
           by rw [hf _ D D D D D, hAE.2.2.2.1],
           by rw [hf _ D D D D D, hAE.2.2.2.2.1],
           by rw [hf _ D D D D D, hAE.2.2.2.2.2.1],
           by rw [hf _ D D D D D, hAE.2.2.2.2.2.2.1],
           by rw [hf _ D D D D D, hAE.2.2.2.2.2.2.2.1],
           by rw [hf _ D D D D D, hAE.2.2.2.2.2.2.2.2.1],
           by rw [hf _ D D D D D, hAE.2.2.2.2.2.2.2.2.2.1],
           by rw [hf _ D D D D D, hAE.2.2.2.2.2.2.2.2.2.2.1],
           by rw [hf _ D D D D D, hAE.2.2.2.2.2.2.2.2.2.2.2]⟩
  have hpkK := ePk (K := CK) (Γ := CΓ) (.wk w42)
    (fun v o => { v with flag := o.isSome }) v5 S5
  set v6 : Reg := { v5 with flag := (S5 (.wk w42)).head?.isSome }
  have hv6fl : v6.flag = decide (0 < s) := by
    simp only [v6, hS5ck]; cases s <;> simp [List.replicate_succ]
  have hvInit : ZLM cL (List.ofFn ((Ms ^ 0).mulVec C)) (B0 + 0 * (B0 + s)) := by
    simpa [pow_zero, Matrix.one_mulVec] using hcM
  obtain ⟨v7, S7, vEnd, cAdded, hwc, hv7ok, hv7odd, hlenCA, hBCA, hmapCA, hvEndB, hvEndL,
          hS7ck, hS7ck2, hS7ms, hS7v, hS7r, hS7c2, hS7acc, hS7AE, hfr7⟩ :=
    berkBuildCLoop_spec hs Ms R C msL rL B0 hmsM hrM s 0 cL cInit v6 S5 (by omega) hvInit hS5ck hS5ck2 hS5cs
      (by rw [hS5_other (.wk w37) D D D D D, hS_cntS2])
      (by rw [hS5_other (.wk w40) D D D D D, hS_cntCol])
      (by rw [hS5_other (.wk w41) D D D D D, hS_cntCol2])
      (by rw [hfr5 (.wk w16) D D D,
            hfr4 (.wk w16) D D, hfr3 (.wk w16) D,
            hfr2 (.wk w16) D, hS1ms])
      (by rw [hS5_other (.wk w17) D D D D D, hS_mSub2])
      (by rw [hfr5 (.wk w18) D D D,
            hfr4 (.wk w18) D D, hfr3 (.wk w18) D,
            hfr2 (.wk w18) D, hS1v])
      (by rw [hS5_other (.wk w20) D D D D D, hS_vNext])
      (by rw [hfr5 (.wk w21) D D D,
            hfr4 (.wk w21) D D, hfr3 (.wk w21) D,
            hfr2 (.wk w21) D, hS1r])
      (by rw [hS5_other (.wk w23) D D D D D, hS_row])
      (by rw [hS5_other (.wk w24) D D D D D, hS_row2])
      (by rw [hfr5 (.wk w26) D D D, hS4c2'])
      (by rw [hS5_other (.wk w11) D D D D D, hS_acc])
      hS5AE hv6fl
  obtain ⟨v8, S8, hclrK2, hkc8, hS8ck2, hfr8⟩ :=
    clrTs w43 (List.replicate s .sep) v7 S7 hS7ck2
  obtain ⟨v9, S9, hclrMs, hkc9, hS9ms, hfr9⟩ :=
    clrTs w16 (eZL msL) v8 S8 (by rw [hfr8 (.wk w16) D, hS7ms])
  obtain ⟨v10, S10, hclrV, hkc10, hS10v, hfr10⟩ :=
    clrTs w18 (eZL vEnd) v9 S9
      (by rw [hfr9 (.wk w18) D, hfr8 (.wk w18) D, hS7v])
  obtain ⟨v11, S11, hclrR, hkc11, hS11r, hfr11⟩ :=
    clrTs w21 (eZL rL) v10 S10
      (by rw [hfr10 (.wk w21) D, hfr9 (.wk w21) D,
            hfr8 (.wk w21) D, hS7r])
  set cRev : List (Bool × List Bool) := cAdded ++ cInit
  have hBcRev : ∀ z ∈ cRev, z.2.length ≤ Bc := by
    intro z hz
    rcases List.mem_append.mp hz with h | h
    · exact hBCA z h
    · simp only [cInit, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · dsimp only [Bc]; nlinarith
      · dsimp only [Bc]; simp
  obtain ⟨v12, S12, hrC, hkc12, hS12c2, hS12c, hfr12⟩ :=
    rvZLs w26 w25 D D D cRev Bc [] v11 S11 hBcRev
      (by rw [hfr11 (.wk w26) D, hfr10 (.wk w26) D,
            hfr9 (.wk w26) D, hfr8 (.wk w26) D, hS7c2])
      (by rw [hfr11 (.wk w25) D, hfr10 (.wk w25) D,
            hfr9 (.wk w25) D, hfr8 (.wk w25) D,
            hfr7 (.wk w25) D D D D,
            hS5_other (.wk w25) D D D D D, hS_cVec])
  rw [List.append_nil] at hS12c
  set cList := cRev.reverse
  have hcListM : ZLM cList (List.ofFn fun j : Fin (s + 2) => bSV a R C Ms j.val) Bc := by
    refine ⟨?_, fun z hz => hBcRev z (List.mem_reverse.mp hz)⟩
    have hmap_cRev : cList.map vZ =
        (1 : ℤ) :: (-a) :: List.ofFn (fun i : Fin s => -(dotProduct R ((Ms ^ i.val).mulVec C))) := by
      simp only [cList, cRev, cInit, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append, List.map_append, List.map_cons, List.map_nil,
        List.map_reverse, hmapCA, List.reverse_reverse, Nat.zero_add]
      have h1 : vZ (false, [true]) = 1 := by simp [vZ, vMg]
      have h2 : vZ (!zA.1, zA.2) = -a := by
        have hneg : vZ (!zA.1, zA.2) = -vZ zA := by unfold vZ; cases zA.1 <;> simp
        rw [hneg, haV]
      rw [h1, h2]
      rfl
    rw [hmap_cRev]
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    simp only [List.getElem_ofFn]
    cases j with
    | zero => simp [bSV]
    | succ j1 =>
      cases j1 with
      | zero => simp [bSV]
      | succ j2 =>
        simp only [List.getElem_cons_succ, List.getElem_ofFn, bSV]
        rfl
  have hS12_other : ∀ k, k ≠ .wk w25 → S12 k = S k := by
    intro k hkc
    by_cases hc2 : k = .wk w26
    · subst hc2; rw [hS12c2, hS_cVec2]
    · rw [hfr12 k hc2 hkc]
      by_cases hr : k = .wk w21
      · subst hr; rw [hS11r, hS_rVec]
      · rw [hfr11 k hr]
        by_cases hv : k = .wk w18
        · subst hv; rw [hS10v, hS_vVec]
        · rw [hfr10 k hv]
          by_cases hms : k = .wk w16
          · subst hms; rw [hS9ms, hS_mSub]
          · rw [hfr9 k hms]
            by_cases hck2 : k = .wk w43
            · subst hck2; rw [hS8ck2, hS_cntK2]
            · rw [hfr8 k hck2]
              by_cases hck : k = .wk w42
              · subst hck; rw [hS7ck, hS_cntK]
              · rw [hfr7 k hck hck2 hv hc2, hS5_other k hms hv hr hc2 hck]
  have hlenMsL : msL.length = s * s := by
    have := hmsM.length_eq; rw [List.length_flatten, List.map_ofFn] at this
    simpa [List.sum_ofFn] using this
  have hlenRL : rL.length = s := by simpa using hrM.length_eq
  have hlenCR : cRev.length = s + 2 := by simp [cRev, cInit, hlenCA]
  have hEncMs : (eZL msL).length ≤ s * s * (B0 + 2) := by
    simpa [hlenMsL] using encodeZList_length_le msL B0 hmsM.2
  have hEncV : (eZL vEnd).length ≤ s * (Bc + 2) := by
    simpa [hvEndL] using encodeZList_length_le vEnd Bc hvEndB
  have hEncR : (eZL rL).length ≤ s * (B0 + 2) := by
    simpa [hlenRL] using encodeZList_length_le rL B0 hrM.2
  have htotBnd : 100 + (r + 1) ^ 2 * (250 + 70 * B0) +
      (3 + (2 + (12 + 6 * zA.2.length + (4 + 9 * (List.replicate s Tok.sep).length +
      (1 + (1 + s * (120 + (s + 1) ^ 2 * (800 + 500 * (Bc + s + 1) ^ 2)) +
      (2 + 3 * (List.replicate s Tok.sep).length +
      (2 + 3 * (eZL msL).length +
      (2 + 3 * (eZL vEnd).length +
      (2 + 3 * (eZL rL).length +
      (2 + cRev.length * (14 + 6 * Bc)))))))))))) ≤
      300 + (r + 1) ^ 3 * (1500 + 800 * (Bc + r + 2) ^ 2) := by
    simp only [List.length_replicate, hlenCR]
    exact berkBuildC_step_bound r s B0 Bc zA.2.length (eZL msL).length
      (eZL vEnd).length (eZL rL).length
      hs (by dsimp only [Bc]; nlinarith) haB hEncMs hEncV hEncR
  refine ⟨v12, S12, cList,
    eM (eS hext (eS hp1 (eS hneg (eS hmvA (eS hcpK (eS hpkK
      (eS hwc (eS hclrK2 (eS hclrMs (eS hclrV (eS hclrR hrC))))))))))) htotBnd,
    hkc12.2.2.1.trans (hkc11.2.2.1.trans (hkc10.2.2.1.trans (hkc9.2.2.1.trans (hkc8.2.2.1.trans
      (hv7ok.trans (hkc5.2.2.1.trans (hkc4.2.2.1.trans (hkc3.2.2.1.trans
        (hkc2.2.2.1.trans hkc1.2.2.1))))))))),
    hkc12.2.2.2.trans (hkc11.2.2.2.trans (hkc10.2.2.2.trans (hkc9.2.2.2.trans (hkc8.2.2.2.trans
      (hv7odd.trans (hkc5.2.2.2.trans (hkc4.2.2.2.trans (hkc3.2.2.2.trans
        (hkc2.2.2.2.trans hkc1.2.2.2))))))))),
    hcListM, hS12c, hS12_other⟩
private lemma berkConvolve_step_bound (r s Bp Bc ePP eC : ℕ)
    (hsr : s < r) (hePP : ePP ≤ (s + 2) * (Bp + 2)) (heC : eC ≤ (s + 2) * (Bc + 2)) :
    2 + (s + 1) * (14 + 6 * Bp) +
    (2 + (2 + (s + 1 + 1) * (14 + 6 * Bp) +
    (1 + (1 + (s + 2) * (80 + (s + 3) * (250 + 210 * (Bp + Bc + s + 3) ^ 2)) +
    (2 + 3 * ePP + (2 + 3 * eC + (2 + (s + 2) * (14 + 6 * (Bp + Bc + s + 2))))))))) ≤
    200 + (r + 1) ^ 3 * (1000 + 600 * (Bp + Bc + r + 2) ^ 2) := by
  set M := Bp + Bc + r + 2
  have hM2 : M ≤ M ^ 2 := by rw [sq]; exact Nat.le_mul_self M
  have hP2 : (Bp + Bc + s + 3) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hr1 : r + 1 ≤ (r + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
  have hr2 : (r + 1) ^ 2 ≤ (r + 1) ^ 3 := by
    have : 1 ≤ r + 1 := by omega
    nlinarith [pow_succ (r + 1) 2]
  have hrr : r + 1 ≤ (r + 1) ^ 3 := hr1.trans hr2
  have hs2le : s + 2 ≤ r + 1 := by omega
  have hs3le : s + 3 ≤ 2 * (r + 1) := by omega
  have hconvM : (s + 2) * (s + 3) ≤ 2 * (r + 1) ^ 3 := by
    calc (s + 2) * (s + 3) ≤ (r + 1) * (2 * (r + 1)) := Nat.mul_le_mul hs2le hs3le
      _ = 2 * (r + 1) ^ 2 := by ring
      _ ≤ 2 * (r + 1) ^ 3 := Nat.mul_le_mul_left 2 hr2
  have hA3 : (s + 2) * ((s + 3) * (250 + 210 * (Bp + Bc + s + 3) ^ 2)) ≤
      (r + 1) ^ 3 * (500 + 420 * M ^ 2) := by
    rw [← mul_assoc]
    calc (s + 2) * (s + 3) * (250 + 210 * (Bp + Bc + s + 3) ^ 2)
        ≤ 2 * (r + 1) ^ 3 * (250 + 210 * M ^ 2) := Nat.mul_le_mul hconvM (by omega)
      _ = (r + 1) ^ 3 * (500 + 420 * M ^ 2) := by ring
  have hA5 : (s + 2) * (Bc + 2) ≤ (r + 1) ^ 3 * (M ^ 2 + 2) :=
    Nat.mul_le_mul (hs2le.trans hrr) (by omega)
  have hA6 : (s + 2) * (Bp + 2) ≤ (r + 1) ^ 3 * (M ^ 2 + 2) :=
    Nat.mul_le_mul (hs2le.trans hrr) (by omega)
  have hA7 : (s + 2) * (14 + 6 * (Bp + Bc + s + 2)) ≤ (r + 1) ^ 3 * (14 + 6 * M ^ 2) :=
    Nat.mul_le_mul (hs2le.trans hrr) (by omega)
  have hA9 : (s + 1 + 1) * (14 + 6 * Bp) ≤ (r + 1) ^ 3 * (14 + 6 * M ^ 2) :=
    Nat.mul_le_mul ((by omega : s + 1 + 1 ≤ r + 1).trans hrr) (by omega)
  have hA10 : (s + 1) * (14 + 6 * Bp) ≤ (r + 1) ^ 3 * (14 + 6 * M ^ 2) :=
    Nat.mul_le_mul ((by omega : s + 1 ≤ r + 1).trans hrr) (by omega)
  have hA15 : s + 2 ≤ (r + 1) ^ 3 := hs2le.trans hrr
  simp only [mul_add, ← mul_assoc] at hA3 hA5 hA6 hA7 hA9 hA10 ⊢
  linarith
private lemma bCVs {r s : ℕ} (hs : s < r) (M : Matrix (Fin r) (Fin r) ℤ)
    (pList cList : List (Bool × List Bool)) (Bp Bc : ℕ) (v12 : Reg) (S12 : Stks)
    (hP : ZLM pList (List.ofFn fun d : Fin (s + 1) => lBC M s (by omega) d.val) Bp)
    (hcListM : ZLM cList
      (List.ofFn fun j : Fin (s + 2) => bSV (M ⟨s, hs⟩ ⟨s, hs⟩)
        (fun j => M ⟨s, hs⟩ ⟨j.val, by omega⟩) (fun i => M ⟨i.val, by omega⟩ ⟨s, hs⟩)
        (leadSub M s (by omega)) j.val) Bc)
    (hS12_pVec : S12 (.wk w27) = eZL pList)
    (hS12_cVec : S12 (.wk w25) = eZL cList)
    (hS12_pPref : S12 (.wk w28) = [])
    (hS12_pNext : S12 (.wk w29) = [])
    (hS12_acc : S12 (.wk w11) = [])
    (hAE : AE S12) :
    ∃ (v' : Reg) (S' : Stks) (pList' : List (Bool × List Bool)),
      EB bCV (v12, S12)
        (200 + (r + 1) ^ 3 * (1000 + 600 * (Bp + Bc + r + 2) ^ 2)) (v', S') ∧
      v'.ok = v12.ok ∧ v'.odd = v12.odd ∧
      ZLM pList' (List.ofFn fun d : Fin (s + 2) => lBC M (s + 1) (by omega) d.val)
        (Bp + Bc + r + 1) ∧
      S' (.wk w27) = eZL pList' ∧
      S' (.wk w25) = [] ∧
      (∀ k, k ≠ .wk w27 → k ≠ .wk w25 → S' k = S12 k) := by
  let idx : Fin r := ⟨s, hs⟩
  let a : ℤ := M idx idx
  let R : Fin s → ℤ := fun j => M idx ⟨j.val, by omega⟩
  let C : Fin s → ℤ := fun i => M ⟨i.val, by omega⟩ idx
  let Ms : Matrix (Fin s) (Fin s) ℤ := leadSub M s (by omega)
  obtain ⟨v13, S13, hrP1, hkc13, hS13p, hS13pn, hfr13⟩ :=
    rvZLs w27 w29 D D D pList Bp [] v12 S12 hP.2
      hS12_pVec hS12_pNext
  rw [List.append_nil] at hS13pn
  obtain ⟨v14, S14, hp0, hkc14, hS14pn, hfr14⟩ :=
    pZ0s w29 (eZL pList.reverse) v13 S13 hS13pn
  rw [← encodeZList_cons] at hS14pn
  set pExt : List (Bool × List Bool) := pList ++ [(false, [])]
  have hBpExt : ∀ z ∈ pExt, z.2.length ≤ Bp := by
    intro z hz; rcases List.mem_append.mp hz with h | h
    · exact hP.2 z h
    · simp only [List.mem_singleton] at h; subst h; simp
  obtain ⟨v15, S15, hrP2, hkc15, hS15pn, hS15p, hfr15⟩ :=
    rvZLs w29 w27 D D D
      ((false, []) :: pList.reverse) Bp [] v14 S14
      (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | h
        · simp
        · exact hP.2 z (List.mem_reverse.mp h))
      hS14pn (by rw [hfr14 (.wk w27) D, hS13p])
  rw [List.append_nil] at hS15p
  have hS15p' : S15 (.wk w27) = eZL pExt := by
    simpa [pExt, List.reverse_cons] using hS15p
  have hS15_other : ∀ k, k ≠ .wk w27 → k ≠ .wk w25 → S15 k = S12 k := by
    intro k hp hc
    by_cases hpn : k = .wk w29
    · subst hpn; rw [hS15pn, hS12_pNext]
    · rw [hfr15 k hpn hp, hfr14 k hpn, hfr13 k hp hpn]
  have hS15c : S15 (.wk w25) = eZL cList := by
    rw [hfr15 (.wk w25) D D, hfr14 (.wk w25) D,
      hfr13 (.wk w25) D D, hS12_cVec]
  have hS15AE : AE S15 := by
    have hf : ∀ w : WK, w ≠ w27 → w ≠ w25 → S15 (.wk w) = S12 (.wk w) :=
      fun w hp hc => hS15_other (.wk w) (fun h => hp (wi h)) (fun h => hc (wi h))
    exact ⟨by rw [hf _ D D, hAE.1], by rw [hf _ D D, hAE.2.1],
           by rw [hf _ D D, hAE.2.2.1], by rw [hf _ D D, hAE.2.2.2.1],
           by rw [hf _ D D, hAE.2.2.2.2.1], by rw [hf _ D D, hAE.2.2.2.2.2.1],
           by rw [hf _ D D, hAE.2.2.2.2.2.2.1], by rw [hf _ D D, hAE.2.2.2.2.2.2.2.1],
           by rw [hf _ D D, hAE.2.2.2.2.2.2.2.2.1], by rw [hf _ D D, hAE.2.2.2.2.2.2.2.2.2.1],
           by rw [hf _ D D, hAE.2.2.2.2.2.2.2.2.2.2.1], by rw [hf _ D D, hAE.2.2.2.2.2.2.2.2.2.2.2]⟩
  have hconvLoop : ∀ (pRem pPrefL pOut : List (Bool × List Bool)) (v : Reg) (S : Stks),
      pRem.length + pPrefL.length = s + 2 →
      (∀ z ∈ pRem, z.2.length ≤ Bp) → (∀ z ∈ pPrefL, z.2.length ≤ Bp) →
      S (.wk w27) = eZL pRem →
      S (.wk w28) = eZL pPrefL →
      S (.wk w25) = eZL cList →
      S (.wk w29) = eZL pOut →
      S (.wk w11) = [] → AE S →
      v.flag = pRem.isEmpty.not →
      ∃ (v' : Reg) (S' : Stks) (pAdded : List (Bool × List Bool)),
        EB (.while (fun v => v.flag) berkConvStep) (v, S)
          (1 + pRem.length * (80 + (s + 3) * (250 + 210 * (Bp + Bc + s + 3) ^ 2))) (v', S') ∧
        v'.ok = v.ok ∧ v'.odd = v.odd ∧
        pAdded.length = pRem.length ∧
        (∀ z ∈ pAdded, z.2.length ≤ Bp + Bc + s + 2) ∧
        (∀ (d : ℕ) (hd : d < pRem.length) (hd' : d < pAdded.reverse.length),
          vZ (pAdded.reverse[d]'hd') =
            (List.zipWith (fun a b => vZ a * vZ b)
              ((pRem.take (d + 1)).reverse ++ pPrefL)
              (cList.take (pPrefL.length + d + 1))).sum) ∧
        S' (.wk w27) = [] ∧
        S' (.wk w28) = eZL (pRem.reverse ++ pPrefL) ∧
        S' (.wk w25) = eZL cList ∧
        S' (.wk w29) = eZL (pAdded ++ pOut) ∧
        S' (.wk w11) = [] ∧ AE S' ∧
        (∀ k, k ≠ .wk w27 → k ≠ .wk w28 → k ≠ .wk w29 → S' k = S k) := by
    intro pRem
    induction pRem with
    | nil =>
      intro pPrefL pOut v S _ _ _ hPv hPp hCv hPn hAc hAE0 hfl
      refine ⟨v, S, [], eM (eb_while_false (by simpa using hfl)) (by simp),
        rfl, rfl, rfl, fun _ h => (List.not_mem_nil h).elim, fun d hd _ => by simp at hd,
        hPv, by simpa using hPp, hCv, by simpa using hPn, hAc, hAE0, fun _ _ _ _ => rfl⟩
    | cons zP pRem' ih =>
      intro pPrefL pOut v S hsum hBrem hBpref hPv hPp hCv hPn hAc hAE0 hfl
      have hfl' : v.flag = true := by simpa using hfl
      have hzPB : zP.2.length ≤ Bp := hBrem zP (List.mem_cons_self ..)
      have hBrem' : ∀ z ∈ pRem', z.2.length ≤ Bp := fun z hz => hBrem z (List.mem_cons_of_mem zP hz)
      have hBpref' : ∀ z ∈ zP :: pPrefL, z.2.length ≤ Bp := fun z hz => by
        rcases List.mem_cons.mp hz with rfl | h; exact hzPB; exact hBpref z h
      rw [encodeZList_cons] at hPv
      obtain ⟨va, Sa, hmv1, hkca, hSap, hSapp, hfra⟩ :=
        mvZ1s w27 w28 D D D
          zP (eZL pRem') (eZL pPrefL) v S hPv hPp
      rw [← encodeZList_cons] at hSapp
      have hlenC : cList.length = s + 2 := by simpa using hcListM.length_eq
      set kCur := pPrefL.length + 1
      have hkLe : kCur ≤ cList.length := by rw [hlenC]; simp only [kCur, List.length_cons] at hsum ⊢; omega
      have hCv_split : Sa (.wk w25) = eZL (cList.take kCur) ++ eZL (cList.drop kCur) := by
        rw [hfra (.wk w25) D D, hCv, ← encodeZList_append, List.take_append_drop]
      have hSaAE : AE Sa := by
        have hf : ∀ w : WK, w ≠ w27 → w ≠ w28 → Sa (.wk w) = S (.wk w) :=
          fun w ha hb => hfra (.wk w) (fun h => ha (wi h)) (fun h => hb (wi h))
        exact ⟨by rw [hf _ D D, hAE0.1], by rw [hf _ D D, hAE0.2.1],
               by rw [hf _ D D, hAE0.2.2.1], by rw [hf _ D D, hAE0.2.2.2.1],
               by rw [hf _ D D, hAE0.2.2.2.2.1], by rw [hf _ D D, hAE0.2.2.2.2.2.1],
               by rw [hf _ D D, hAE0.2.2.2.2.2.2.1], by rw [hf _ D D, hAE0.2.2.2.2.2.2.2.1],
               by rw [hf _ D D, hAE0.2.2.2.2.2.2.2.2.1], by rw [hf _ D D, hAE0.2.2.2.2.2.2.2.2.2.1],
               by rw [hf _ D D, hAE0.2.2.2.2.2.2.2.2.2.2.1], by rw [hf _ D D, hAE0.2.2.2.2.2.2.2.2.2.2.2]⟩
      have hnotPP : NA w28 := by unfold NA; decide
      have hnotCV : NA w25 := by unfold NA; decide
      obtain ⟨vb, Sb, zConv, hdot, hvbok, hvbodd, hevC, hlenC', hSbacc, hfrb⟩ :=
        dotPs w28 w25 D hnotPP hnotCV
          (zP :: pPrefL) (cList.take kCur) (eZL (cList.drop kCur)) Bp Bc va Sa
          (by simp [kCur, hkLe]) hBpref' (fun z hz => hcListM.2 z (List.mem_of_mem_take hz))
          hSapp hCv_split (by rw [hfra (.wk w11) D D, hAc]) hSaAE
      obtain ⟨vc, Sc, hmv2, hkcc, hScacc, hScpn, hfrc⟩ :=
        mvZ1s w11 w29 D D D
          zConv [] (eZL pOut) vb Sb (by rw [hSbacc, List.append_nil])
          (by rw [hfrb (.wk w29) D, hfra (.wk w29) D D, hPn])
      rw [← encodeZList_cons] at hScpn
      have hSc_other : ∀ k, k ≠ .wk w11 → k ≠ .wk w29 → Sc k = Sa k := by
        intro k ha hb; rw [hfrc k ha hb, hfrb k ha]
      have hScp : Sc (.wk w27) = eZL pRem' := by
        rw [hSc_other (.wk w27) D D, hSap]
      have hpk := ePk (K := CK) (Γ := CΓ) (.wk w27)
        (fun v o => { v with flag := o.isSome }) vc Sc
      set vd : Reg := { vc with flag := (Sc (.wk w27)).head?.isSome }
      have hvdfl : vd.flag = pRem'.isEmpty.not := by
        simp only [vd, hScp]; cases pRem' with | nil => rfl | cons _ _ => simp [eZL, eZ]
      have hScAE : AE Sc := by
        have hf : ∀ w : WK, w ≠ w11 → w ≠ w29 → Sc (.wk w) = Sa (.wk w) :=
          fun w ha hb => hSc_other (.wk w) (fun h => ha (wi h)) (fun h => hb (wi h))
        exact ⟨by rw [hf _ D D, hSaAE.1], by rw [hf _ D D, hSaAE.2.1],
               by rw [hf _ D D, hSaAE.2.2.1], by rw [hf _ D D, hSaAE.2.2.2.1],
               by rw [hf _ D D, hSaAE.2.2.2.2.1], by rw [hf _ D D, hSaAE.2.2.2.2.2.1],
               by rw [hf _ D D, hSaAE.2.2.2.2.2.2.1], by rw [hf _ D D, hSaAE.2.2.2.2.2.2.2.1],
               by rw [hf _ D D, hSaAE.2.2.2.2.2.2.2.2.1], by rw [hf _ D D, hSaAE.2.2.2.2.2.2.2.2.2.1],
               by rw [hf _ D D, hSaAE.2.2.2.2.2.2.2.2.2.2.1], by rw [hf _ D D, hSaAE.2.2.2.2.2.2.2.2.2.2.2]⟩
      obtain ⟨ve, Se, pAdded', hrest, hveok, hveodd, hlenPA, hBPA, hvalPA,
              hSep, hSepp, hSec, hSepn, hSeacc, hSeAE, hfre⟩ :=
        ih (zP :: pPrefL) (zConv :: pOut) vd Sc (by simp at hsum ⊢; omega) hBrem' hBpref'
          hScp (by rw [hSc_other (.wk w28) D D, hSapp])
          (by rw [hSc_other (.wk w25) D D, hfra (.wk w25) D D, hCv])
          hScpn hScacc hScAE hvdfl
      have hlenZConv : zConv.2.length ≤ Bp + Bc + s + 2 := by
        simp only [List.length_cons] at hlenC' hsum; omega
      have hbody := eS hmv1 (eS hdot (eS hmv2 hpk))
      have hstepBnd : 1 + (12 + 6 * zP.2.length + (20 + ((zP :: pPrefL).length + 1) *
          (220 + 200 * (Bp + Bc + (zP :: pPrefL).length + 1) ^ 2) + (12 + 6 * zConv.2.length + 1))) +
          (1 + pRem'.length * (80 + (s + 3) * (250 + 210 * (Bp + Bc + s + 3) ^ 2))) ≤
          1 + (zP :: pRem').length * (80 + (s + 3) * (250 + 210 * (Bp + Bc + s + 3) ^ 2)) := by
        simp only [List.length_cons] at hsum ⊢
        have h1 : pPrefL.length + 1 + 1 ≤ s + 3 := by omega
        have h2 : Bp + Bc + (pPrefL.length + 1) + 1 ≤ Bp + Bc + s + 3 := by omega
        have h3 : (Bp + Bc + (pPrefL.length + 1) + 1) ^ 2 ≤ (Bp + Bc + s + 3) ^ 2 :=
          Nat.pow_le_pow_left h2 2
        have h4 : zP.2.length ≤ Bp + Bc + s + 3 := by omega
        have h5 : zConv.2.length ≤ Bp + Bc + s + 3 := by omega
        have h6 : Bp + Bc + s + 3 ≤ (Bp + Bc + s + 3) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
        nlinarith
      refine ⟨ve, Se, pAdded' ++ [zConv],
        eM (eb_while_true hfl' hbody hrest) hstepBnd,
        hveok.trans (hkcc.2.2.1.trans (hvbok.trans hkca.2.2.1)),
        hveodd.trans (hkcc.2.2.2.trans (hvbodd.trans hkca.2.2.2)),
        by simp [hlenPA],
        fun z hz => by
          rcases List.mem_append.mp hz with h | h
          · exact hBPA z h
          · simp only [List.mem_singleton] at h; subst h; exact hlenZConv,
        ?_, hSep, by simpa [List.reverse_cons, List.append_assoc] using hSepp,
        hSec, by simpa [List.append_assoc] using hSepn, hSeacc, hSeAE,
        fun k h1 h2 h3 => by
          by_cases hac : k = .wk w11
          · subst hac; rw [hSeacc, hAc]
          · rw [hfre k h1 h2 h3, hSc_other k hac h3, hfra k h1 h2]⟩
      · intro d hd hd'
        cases d with
        | zero =>
          simp only [List.reverse_append, List.singleton_append,
            List.getElem_cons_zero, List.take_succ_cons, List.take_zero, List.reverse_cons,
            List.reverse_nil, List.nil_append, Nat.add_zero]
          exact hevC
        | succ d' =>
          simp only [List.reverse_append, List.singleton_append,
            List.take_succ_cons, List.reverse_cons, List.append_assoc]
          have hd1 : d' < pRem'.length := by simp at hd; omega
          have hd2 : d' < pAdded'.reverse.length := by simp [hlenPA]; omega
          have hv := hvalPA d' hd1 hd2
          simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hv
  have hpkP := ePk (K := CK) (Γ := CΓ) (.wk w27)
    (fun v o => { v with flag := o.isSome }) v15 S15
  set v16 : Reg := { v15 with flag := (S15 (.wk w27)).head?.isSome }
  have hlenPExt : pExt.length = s + 2 := by
    have := hP.length_eq; simp [pExt] at this ⊢; omega
  have hv16fl : v16.flag = pExt.isEmpty.not := by
    simp only [v16, hS15p']; cases pExt with | nil => rfl | cons _ _ => simp [eZL, eZ]
  obtain ⟨v17, S17, pAdded, hconv, hv17ok, hv17odd, hlenPA, hBPA, hvalPA,
          hS17p, hS17pp, hS17c, hS17pn, hS17acc, hS17AE, hfr17⟩ :=
    hconvLoop pExt [] [] v16 S15 (by simp [hlenPExt]) hBpExt (fun _ h => (List.not_mem_nil h).elim) hS15p'
      (by rw [hS15_other (.wk w28) D D, hS12_pPref]; rfl)
      hS15c (by rw [hS15pn]; rfl)
      (by rw [hS15_other (.wk w11) D D, hS12_acc]) hS15AE hv16fl
  rw [List.append_nil] at hS17pp hS17pn
  obtain ⟨v18, S18, hclrPP, hkc18, hS18pp, hfr18⟩ :=
    clrTs w28 (eZL pExt.reverse) v17 S17 hS17pp
  obtain ⟨v19, S19, hclrCV, hkc19, hS19c, hfr19⟩ :=
    clrTs w25 (eZL cList) v18 S18 (by rw [hfr18 (.wk w25) D, hS17c])
  obtain ⟨v20, S20, hrP3, hkc20, hS20pn, hS20p, hfr20⟩ :=
    rvZLs w29 w27 D D D
      pAdded (Bp + Bc + s + 2) [] v19 S19 hBPA
      (by rw [hfr19 (.wk w29) D, hfr18 (.wk w29) D, hS17pn])
      (by rw [hfr19 (.wk w27) D, hfr18 (.wk w27) D, hS17p])
  rw [List.append_nil] at hS20p
  have hpNextM : ZLM pAdded.reverse
      (List.ofFn fun d : Fin (s + 2) => lBC M (s + 1) (by omega) d.val)
      (Bp + Bc + r + 1) := by
    refine ⟨?_, fun z hz => by have := hBPA z (List.mem_reverse.mp hz); omega⟩
    apply List.ext_getElem (by simp [hlenPA, hlenPExt])
    intro d hd1 hd2
    simp only [List.getElem_map, List.getElem_ofFn]
    have hd : d < pExt.length := by rw [hlenPExt]; simp at hd2; omega
    have hd' : d < pAdded.reverse.length := by simp [hlenPA]; exact hd
    rw [hvalPA d hd hd', List.append_nil, List.length_nil, zipWith_mul_evalZ]
    have htakeC : (cList.take (0 + d + 1)).map vZ =
        List.ofFn fun j : Fin (d + 1) => bSV a R C Ms j.val := by
      rw [List.map_take, hcListM.1]
      apply List.ext_getElem (by simp; omega)
      intro j hj1 hj2
      simp only [List.getElem_take, List.getElem_ofFn]; rfl
    have htakeP : (pExt.take (d + 1)).reverse.map vZ =
        List.ofFn fun j : Fin (d + 1) => lBC M s (by omega) (d - j.val) := by
      rw [List.map_reverse, List.map_take]
      have hpExt_map : pExt.map vZ =
          List.ofFn fun k : Fin (s + 2) => lBC M s (by omega) k.val := by
        simp only [pExt, List.map_append, hP.1, List.map_singleton]
        apply List.ext_getElem (by simp)
        intro k hk1 hk2
        simp only [List.getElem_ofFn]
        by_cases hks : k < s + 1
        · rw [List.getElem_append_left (by simp [hks])]
          simp only [List.getElem_ofFn]
        · have hk_eq : k = s + 1 := by simp at hk2; omega
          subst hk_eq
          rw [List.getElem_append_right (by simp)]
          simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton]
          rw [leadBerkCoeffs_eq_zero_of_lt M (by omega) (by omega)]
          simp [vZ, vMg]
      rw [hpExt_map]
      apply List.ext_getElem (by simp; omega)
      intro j hj1 hj2
      simp only [List.getElem_reverse, List.getElem_take, List.getElem_ofFn,
        List.length_take, List.length_ofFn]
      have hmin : min (d + 1) (s + 2) = d + 1 := by omega
      congr 1; omega
    rw [htakeC, htakeP, zipWith_mul_sum_ofFn]
    simp only [lBC, a, R, C, Ms, idx]
    rw [Fin.sum_univ_eq_sum_range (fun j => lBC M s (by omega) (d - j) *
      bSV (M ⟨s, hs⟩ ⟨s, hs⟩) (fun j => M ⟨s, hs⟩ ⟨j.val, by omega⟩)
        (fun i => M ⟨i.val, by omega⟩ ⟨s, hs⟩) (leadSub M s (by omega)) j)]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hS20c : S20 (.wk w25) = [] := by
    rw [hfr20 (.wk w25) D D, hS19c]
  have hS20all : ∀ k, k ≠ .wk w27 → k ≠ .wk w25 → S20 k = S12 k := by
    intro k hkp hcv
    by_cases hpn : k = .wk w29
    · subst hpn; rw [hS20pn, hS12_pNext]
    · rw [hfr20 k hpn hkp, hfr19 k hcv]
      by_cases hpp : k = .wk w28
      · subst hpp; rw [hS18pp, hS12_pPref]
      · rw [hfr18 k hpp, hfr17 k hkp hpp hpn, hS15_other k hkp hcv]
  have hlenPL : pList.length = s + 1 := by simpa using hP.length_eq
  have hlenCL : cList.length = s + 2 := by simpa using hcListM.length_eq
  have hEncPP : (eZL pExt.reverse).length ≤ (s + 2) * (Bp + 2) := by
    simpa [List.length_reverse, hlenPExt] using
      encodeZList_length_le pExt.reverse Bp (fun z hz => hBpExt z (List.mem_reverse.mp hz))
  have hEncC : (eZL cList).length ≤ (s + 2) * (Bc + 2) := by
    simpa [hlenCL] using encodeZList_length_le cList Bc hcListM.2
  have htotBnd : 2 + pList.length * (14 + 6 * Bp) +
      (2 + (2 + ((false, []) :: pList.reverse).length * (14 + 6 * Bp) +
      (1 + (1 + pExt.length * (80 + (s + 3) * (250 + 210 * (Bp + Bc + s + 3) ^ 2)) +
      (2 + 3 * (eZL pExt.reverse).length +
      (2 + 3 * (eZL cList).length +
      (2 + pAdded.length * (14 + 6 * (Bp + Bc + s + 2))))))))) ≤
      200 + (r + 1) ^ 3 * (1000 + 600 * (Bp + Bc + r + 2) ^ 2) := by
    simp only [List.length_cons, List.length_reverse, hlenPL, hlenPExt, hlenPA]
    exact berkConvolve_step_bound r s Bp Bc (eZL pExt.reverse).length (eZL cList).length
      hs hEncPP hEncC
  refine ⟨v20, S20, pAdded.reverse,
    eM (eS hrP1 (eS hp0 (eS hrP2 (eS hpkP (eS hconv
      (eS hclrPP (eS hclrCV hrP3))))))) htotBnd,
    hkc20.2.2.1.trans (hkc19.2.2.1.trans (hkc18.2.2.1.trans (hv17ok.trans
      (hkc15.2.2.1.trans (hkc14.2.2.1.trans hkc13.2.2.1))))),
    hkc20.2.2.2.trans (hkc19.2.2.2.trans (hkc18.2.2.2.trans (hv17odd.trans
      (hkc15.2.2.2.trans (hkc14.2.2.2.trans hkc13.2.2.2))))),
    hpNextM, hS20p, hS20c, hS20all⟩
private lemma bSPs {r s : ℕ} (hs : s < r) (M : Matrix (Fin r) (Fin r) ℤ)
    (matList pList : List (Bool × List Bool)) (B0 Bp : ℕ) (v : Reg) (S : Stks)
    (hMat : ZLM matList (List.ofFn fun i : Fin r => List.ofFn fun j : Fin r => M i j).flatten B0)
    (hP : ZLM pList (List.ofFn fun d : Fin (s + 1) => lBC M s (by omega) d.val) Bp)
    (hS_mat : S (.wk w14) = eZL matList) (hS_mat2 : S (.wk w15) = [])
    (hS_cntS : S (.wk w36) = List.replicate s .sep) (hS_cntS2 : S (.wk w37) = [])
    (hS_cntRem : S (.wk w38) = List.replicate (r - 1 - s) .sep) (hS_cntRem2 : S (.wk w39) = [])
    (hS_cntCol : S (.wk w40) = []) (hS_cntCol2 : S (.wk w41) = [])
    (hS_cntK : S (.wk w42) = []) (hS_cntK2 : S (.wk w43) = [])
    (hS_mSub : S (.wk w16) = []) (hS_mSub2 : S (.wk w17) = [])
    (hS_vVec : S (.wk w18) = []) (hS_vVec2 : S (.wk w19) = []) (hS_vNext : S (.wk w20) = [])
    (hS_rVec : S (.wk w21) = []) (hS_rVec2 : S (.wk w22) = [])
    (hS_row : S (.wk w23) = []) (hS_row2 : S (.wk w24) = [])
    (hS_cVec : S (.wk w25) = []) (hS_cVec2 : S (.wk w26) = [])
    (hS_pVec : S (.wk w27) = eZL pList)
    (hS_pPref : S (.wk w28) = []) (hS_pNext : S (.wk w29) = [])
    (hS_acc : S (.wk w11) = []) (hAE : AE S) :
    let Bc := (r + 1) * (B0 + r) + 1
    ∃ (v' : Reg) (S' : Stks) (pList' : List (Bool × List Bool)),
      EB bSP (v, S)
        (500 + (r + 1) ^ 3 * (2500 + 1400 * (Bp + Bc + r + 2) ^ 2)) (v', S') ∧
      v'.ok = v.ok ∧ v'.odd = v.odd ∧
      ZLM pList' (List.ofFn fun d : Fin (s + 2) => lBC M (s + 1) (by omega) d.val)
        (Bp + Bc + r + 1) ∧
      S' (.wk w27) = eZL pList' ∧
      (∀ k, k ≠ .wk w27 → S' k = S k) := by
  intro Bc
  obtain ⟨v1, S1, cList, hbc, hv1ok, hv1odd, hcM, hS1c, hfr1⟩ :=
    bBCs hs M matList B0 v S hMat hS_mat hS_mat2 hS_cntS hS_cntS2
      hS_cntRem hS_cntRem2 hS_cntCol hS_cntCol2 hS_cntK hS_cntK2 hS_mSub hS_mSub2
      hS_vVec hS_vVec2 hS_vNext hS_rVec hS_rVec2 hS_row hS_row2 hS_cVec hS_cVec2 hS_acc hAE
  have hS1AE : AE S1 := by
    have hf : ∀ w : WK, w ≠ w25 → S1 (.wk w) = S (.wk w) :=
      fun w h => hfr1 (.wk w) (fun e => h (wi e))
    exact ⟨by rw [hf _ D, hAE.1], by rw [hf _ D, hAE.2.1],
           by rw [hf _ D, hAE.2.2.1], by rw [hf _ D, hAE.2.2.2.1],
           by rw [hf _ D, hAE.2.2.2.2.1], by rw [hf _ D, hAE.2.2.2.2.2.1],
           by rw [hf _ D, hAE.2.2.2.2.2.2.1], by rw [hf _ D, hAE.2.2.2.2.2.2.2.1],
           by rw [hf _ D, hAE.2.2.2.2.2.2.2.2.1], by rw [hf _ D, hAE.2.2.2.2.2.2.2.2.2.1],
           by rw [hf _ D, hAE.2.2.2.2.2.2.2.2.2.2.1], by rw [hf _ D, hAE.2.2.2.2.2.2.2.2.2.2.2]⟩
  obtain ⟨v2, S2, pList', hcv, hv2ok, hv2odd, hpM, hS2p, hS2c, hfr2⟩ :=
    bCVs hs M pList cList Bp Bc v1 S1 hP hcM
      (by rw [hfr1 (.wk w27) D, hS_pVec])
      hS1c
      (by rw [hfr1 (.wk w28) D, hS_pPref])
      (by rw [hfr1 (.wk w29) D, hS_pNext])
      (by rw [hfr1 (.wk w11) D, hS_acc]) hS1AE
  have hBnd : 300 + (r + 1) ^ 3 * (1500 + 800 * (Bc + r + 2) ^ 2) +
      (200 + (r + 1) ^ 3 * (1000 + 600 * (Bp + Bc + r + 2) ^ 2)) ≤
      500 + (r + 1) ^ 3 * (2500 + 1400 * (Bp + Bc + r + 2) ^ 2) := by
    have hsq : (Bc + r + 2) ^ 2 ≤ (Bp + Bc + r + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hm := Nat.mul_le_mul_left ((r + 1) ^ 3) (Nat.mul_le_mul_left 800 hsq)
    simp only [mul_add, ← mul_assoc] at hm ⊢
    linarith
  refine ⟨v2, S2, pList', eM (eS hbc hcv) hBnd,
    hv2ok.trans hv1ok, hv2odd.trans hv1odd, hpM, hS2p, fun k hk => ?_⟩
  by_cases hc : k = .wk w25
  · subst hc; rw [hS2c, hS_cVec]
  · rw [hfr2 k hk hc, hfr1 k hc]
private def bDP : CProg :=
  .seq (pZ1 w27)
  (.seq (.load (fun v => { v with odd := false }))
  (.seq (pkNE w38)
  (.seq (.while (fun v => v.flag)
          (.seq (.pop (.wk w38) (fun v _ => v))
          (.seq (.load (fun v => { v with odd := !v.odd }))
          (.seq bSP
          (.seq (.push (.wk w36) (fun _ => .sep))
                (pkNE w38))))))
  (.seq (clrT w36)
  (.seq (rvZL w27 w29)
  (.seq (mvZ1 w29 w11)
  (.seq (clrT w29)
        (.ite (fun v => v.odd) (ngZ w11) .nop))))))))
private def BSE (S : Stks) : Prop :=
  S (.wk w15) = [] ∧
  S (.wk w36) = [] ∧ S (.wk w37) = [] ∧
  S (.wk w39) = [] ∧
  S (.wk w40) = [] ∧ S (.wk w41) = [] ∧
  S (.wk w42) = [] ∧ S (.wk w43) = [] ∧
  S (.wk w16) = [] ∧ S (.wk w17) = [] ∧
  S (.wk w18) = [] ∧ S (.wk w19) = [] ∧ S (.wk w20) = [] ∧
  S (.wk w21) = [] ∧ S (.wk w22) = [] ∧
  S (.wk w23) = [] ∧ S (.wk w24) = [] ∧
  S (.wk w25) = [] ∧ S (.wk w26) = [] ∧
  S (.wk w27) = [] ∧ S (.wk w28) = [] ∧ S (.wk w29) = [] ∧
  S (.wk w11) = [] ∧ AE S
private lemma berkDet_step_bound (r B0 Bdet Bc ztL encR : ℕ) (hBc : Bc = (r + 1) * (B0 + r) + 1)
    (hzt : ztL ≤ Bdet) (henc : encR ≤ r * (Bdet + 2)) :
    3 + (1 + (1 + (1 + r * (600 + (r + 1) ^ 3 * (2500 + 1400 * (Bdet + Bc + r + 2) ^ 2)) +
    (2 + 3 * r + (2 + (r + 1) * (14 + 6 * Bdet) +
    (12 + 6 * ztL + (2 + 3 * encR + 3))))))) ≤
    1000 + (r + 1) ^ 4 * (3500 + 2000 * (Bdet + (r + 1) * (B0 + r) + r + 4) ^ 2) := by
  set M := Bdet + (r + 1) * (B0 + r) + r + 4
  have h1 : Bdet + Bc + r + 2 ≤ M := by omega
  have h2 : (Bdet + Bc + r + 2) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left h1 2
  have h3 : Bdet ≤ M := by omega
  have h4 : M ≤ M ^ 2 := by rw [sq]; exact Nat.le_mul_self M
  have h5 : r * (r + 1) ^ 3 ≤ (r + 1) ^ 4 := by
    calc r * (r + 1) ^ 3 ≤ (r + 1) * (r + 1) ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ = (r + 1) ^ 4 := by ring
  have h6 : r + 1 ≤ (r + 1) ^ 4 := by
    have h1' : 1 ≤ r + 1 := by omega
    nlinarith [pow_succ (r + 1) 1, pow_succ (r + 1) 2, pow_succ (r + 1) 3]
  have hA1 : r * ((r + 1) ^ 3 * (2500 + 1400 * (Bdet + Bc + r + 2) ^ 2)) ≤
      (r + 1) ^ 4 * (2500 + 1400 * M ^ 2) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul h5 (by omega)
  have hA2 : (r + 1) * (14 + 6 * Bdet) ≤ (r + 1) ^ 4 * (14 + 6 * M ^ 2) :=
    Nat.mul_le_mul h6 (by omega)
  have hA3 : r * (Bdet + 2) ≤ (r + 1) ^ 4 * (M ^ 2 + 2) :=
    Nat.mul_le_mul ((by omega : r ≤ r + 1).trans h6) (by omega)
  have hA4 : ztL ≤ (r + 1) ^ 4 * M ^ 2 := by
    calc ztL ≤ M ^ 2 := by omega
      _ ≤ (r + 1) ^ 4 * M ^ 2 := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (by positivity))
  have hA5 : r ≤ (r + 1) ^ 4 := (by omega : r ≤ r + 1).trans h6
  simp only [mul_add, ← mul_assoc] at hA1 hA2 hA3 ⊢
  linarith
private lemma bDPs {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ)
    (matList : List (Bool × List Bool)) (B0 : ℕ) (v : Reg) (S : Stks)
    (hMat : ZLM matList (List.ofFn fun i : Fin r => List.ofFn fun j : Fin r => M i j).flatten B0)
    (hS_mat : S (.wk w14) = eZL matList)
    (hS_rem : S (.wk w38) = List.replicate r .sep)
    (hScratch : BSE S) :
    let Bdet := 1 + r * ((r + 1) * (B0 + r) + r + 2)
    ∃ (v' : Reg) (S' : Stks) (zDet : Bool × List Bool),
      EB bDP (v, S)
        (1000 + (r + 1) ^ 4 * (3500 + 2000 * (Bdet + (r + 1) * (B0 + r) + r + 4) ^ 2)) (v', S') ∧
      v'.ok = v.ok ∧
      vZ zDet = M.det ∧ zDet.2.length ≤ Bdet ∧
      S' (.wk w11) = eZ zDet ++ [.sep] ∧
      S' (.wk w38) = [] ∧
      (∀ k, k ≠ .wk w11 → k ≠ .wk w38 → S' k = S k) := by
  intro Bdet
  let Bc := (r + 1) * (B0 + r) + 1
  have hloop : ∀ (rem s : ℕ) (pList : List (Bool × List Bool)) (v : Reg) (S : Stks)
      (hsum : s + rem = r),
      ZLM pList (List.ofFn fun d : Fin (s + 1) => lBC M s (by omega) d.val)
        (1 + s * (Bc + r + 1)) →
      v.odd = decide (s % 2 = 1) →
      S (.wk w14) = eZL matList → S (.wk w15) = [] →
      S (.wk w36) = List.replicate s .sep → S (.wk w37) = [] →
      S (.wk w38) = List.replicate rem .sep → S (.wk w39) = [] →
      S (.wk w40) = [] → S (.wk w41) = [] →
      S (.wk w42) = [] → S (.wk w43) = [] →
      S (.wk w16) = [] → S (.wk w17) = [] →
      S (.wk w18) = [] → S (.wk w19) = [] → S (.wk w20) = [] →
      S (.wk w21) = [] → S (.wk w22) = [] →
      S (.wk w23) = [] → S (.wk w24) = [] →
      S (.wk w25) = [] → S (.wk w26) = [] →
      S (.wk w27) = eZL pList →
      S (.wk w28) = [] → S (.wk w29) = [] →
      S (.wk w11) = [] → AE S →
      v.flag = decide (0 < rem) →
      ∃ (v' : Reg) (S' : Stks) (pEnd : List (Bool × List Bool)),
        EB
          (.while (fun v => v.flag)
            (.seq (.pop (.wk w38) (fun v _ => v))
            (.seq (.load (fun v => { v with odd := !v.odd }))
            (.seq bSP
            (.seq (.push (.wk w36) (fun _ => .sep))
                  (pkNE w38))))))
          (v, S) (1 + rem * (600 + (r + 1) ^ 3 * (2500 + 1400 * (Bdet + Bc + r + 2) ^ 2))) (v', S') ∧
        v'.ok = v.ok ∧ v'.odd = decide (r % 2 = 1) ∧
        ZLM pEnd (List.ofFn fun d : Fin (r + 1) => lBC M r le_rfl d.val) Bdet ∧
        S' (.wk w38) = [] ∧ S' (.wk w36) = List.replicate r .sep ∧
        S' (.wk w27) = eZL pEnd ∧
        (∀ k, k ≠ .wk w38 → k ≠ .wk w36 → k ≠ .wk w27 → S' k = S k) := by
    intro rem
    induction rem with
    | zero =>
      intro s pList v S hsum hP hodd hM hM2 hCS hCS2 hCR hCR2 hCC hCC2 hCK hCK2
            hMS hMS2 hVv hVv2 hVn hRv hRv2 hRt hRt2 hCv hCv2 hPv hPp hPn hAc hAE0 hfl
      have hsr : s = r := by omega
      subst hsr
      have hP' : ZLM pList (List.ofFn fun d : Fin (s + 1) => lBC M s le_rfl d.val) Bdet :=
        hP.mono (le_of_eq (by dsimp only [Bdet, Bc]; ring))
      refine ⟨v, S, pList, eM (eb_while_false (by simpa using hfl)) (by simp),
        rfl, hodd, hP', by simpa using hCR, hCS, hPv, fun _ _ _ _ => rfl⟩
    | succ rem' ih =>
      intro s pList v S hsum hP hodd hM hM2 hCS hCS2 hCR hCR2 hCC hCC2 hCK hCK2
            hMS hMS2 hVv hVv2 hVn hRv hRv2 hRt hRt2 hCv hCv2 hPv hPp hPn hAc hAE0 hfl
      have hfl' : v.flag = true := by simpa using hfl
      have hsLt : s < r := by omega
      have hpop := ePo (K := CK) (Γ := CΓ) (.wk w38) (fun v _ => v) v S
      set S1 : Stks := update S (.wk w38) (S (.wk w38)).tail
      have hload := eLd (K := CK) (Γ := CΓ) (fun v => { v with odd := !v.odd }) v S1
      set v1 : Reg := { v with odd := !v.odd }
      have hv1odd : v1.odd = decide ((s + 1) % 2 = 1) := by
        simp only [v1, hodd]
        rcases Nat.mod_two_eq_zero_or_one s with h | h <;> simp [Nat.add_mod, h]
      have hS1cr : S1 (.wk w38) = List.replicate (r - 1 - s) .sep := by
        have : rem' = r - 1 - s := by omega
        simp [S1, hCR, List.replicate_succ, this]
      have hS1_other : ∀ k, k ≠ .wk w38 → S1 k = S k := fun k hk => update_of_ne hk _ _
      have hS1AE : AE S1 := by
        have hf : ∀ w : WK, w ≠ w38 → S1 (.wk w) = S (.wk w) :=
          fun w ha => hS1_other (.wk w) (fun h => ha (wi h))
        exact ⟨by rw [hf _ D, hAE0.1], by rw [hf _ D, hAE0.2.1],
               by rw [hf _ D, hAE0.2.2.1], by rw [hf _ D, hAE0.2.2.2.1],
               by rw [hf _ D, hAE0.2.2.2.2.1], by rw [hf _ D, hAE0.2.2.2.2.2.1],
               by rw [hf _ D, hAE0.2.2.2.2.2.2.1], by rw [hf _ D, hAE0.2.2.2.2.2.2.2.1],
               by rw [hf _ D, hAE0.2.2.2.2.2.2.2.2.1], by rw [hf _ D, hAE0.2.2.2.2.2.2.2.2.2.1],
               by rw [hf _ D, hAE0.2.2.2.2.2.2.2.2.2.2.1], by rw [hf _ D, hAE0.2.2.2.2.2.2.2.2.2.2.2]⟩
      obtain ⟨v2, S2, pList1, hstep, hv2ok, hv2odd, hP1, hS2p, hfr2⟩ :=
        bSPs hsLt M matList pList B0 (1 + s * (Bc + r + 1)) v1 S1 hMat hP
          (by rw [hS1_other (.wk w14) D, hM])
          (by rw [hS1_other (.wk w15) D, hM2])
          (by rw [hS1_other (.wk w36) D, hCS])
          (by rw [hS1_other (.wk w37) D, hCS2])
          hS1cr (by rw [hS1_other (.wk w39) D, hCR2])
          (by rw [hS1_other (.wk w40) D, hCC])
          (by rw [hS1_other (.wk w41) D, hCC2])
          (by rw [hS1_other (.wk w42) D, hCK])
          (by rw [hS1_other (.wk w43) D, hCK2])
          (by rw [hS1_other (.wk w16) D, hMS])
          (by rw [hS1_other (.wk w17) D, hMS2])
          (by rw [hS1_other (.wk w18) D, hVv])
          (by rw [hS1_other (.wk w19) D, hVv2])
          (by rw [hS1_other (.wk w20) D, hVn])
          (by rw [hS1_other (.wk w21) D, hRv])
          (by rw [hS1_other (.wk w22) D, hRv2])
          (by rw [hS1_other (.wk w23) D, hRt])
          (by rw [hS1_other (.wk w24) D, hRt2])
          (by rw [hS1_other (.wk w25) D, hCv])
          (by rw [hS1_other (.wk w26) D, hCv2])
          (by rw [hS1_other (.wk w27) D, hPv])
          (by rw [hS1_other (.wk w28) D, hPp])
          (by rw [hS1_other (.wk w29) D, hPn])
          (by rw [hS1_other (.wk w11) D, hAc]) hS1AE
      have hpush := ePu (K := CK) (Γ := CΓ) (.wk w36) (fun _ => Tok.sep) v2 S2
      set S3 : Stks := update S2 (.wk w36) (.sep :: S2 (.wk w36))
      have hS3_other : ∀ k, k ≠ .wk w38 → k ≠ .wk w36 → k ≠ .wk w27 → S3 k = S k := by
        intro k ha hb hc; simp only [S3, update_of_ne hb]; rw [hfr2 k hc, hS1_other k ha]
      have hS3cr : S3 (.wk w38) = List.replicate rem' .sep := by
        simp only [S3, update_of_ne (show (CK.wk w38) ≠ CK.wk w36 by decide)]
        rw [hfr2 (.wk w38) D, hS1cr]
        have : r - 1 - s = rem' := by omega
        rw [this]
      have hS3cs : S3 (.wk w36) = List.replicate (s + 1) .sep := by
        simp only [S3, update_self]
        rw [hfr2 (.wk w36) D, hS1_other (.wk w36) D, hCS, List.replicate_succ]
      have hpk := ePk (K := CK) (Γ := CΓ) (.wk w38)
        (fun v o => { v with flag := o.isSome }) v2 S3
      set v3 : Reg := { v2 with flag := (S3 (.wk w38)).head?.isSome }
      have hv3fl : v3.flag = decide (0 < rem') := by
        simp only [v3, hS3cr]; cases rem' <;> simp [List.replicate_succ]
      have hS3AE : AE S3 := by
        have hf : ∀ w : WK, w ≠ w38 → w ≠ w36 → w ≠ w27 → S3 (.wk w) = S (.wk w) :=
          fun w ha hb hc => hS3_other (.wk w) (fun h => ha (wi h))
            (fun h => hb (wi h)) (fun h => hc (wi h))
        exact ⟨by rw [hf _ D D D, hAE0.1],
               by rw [hf _ D D D, hAE0.2.1],
               by rw [hf _ D D D, hAE0.2.2.1],
               by rw [hf _ D D D, hAE0.2.2.2.1],
               by rw [hf _ D D D, hAE0.2.2.2.2.1],
               by rw [hf _ D D D, hAE0.2.2.2.2.2.1],
               by rw [hf _ D D D, hAE0.2.2.2.2.2.2.1],
               by rw [hf _ D D D, hAE0.2.2.2.2.2.2.2.1],
               by rw [hf _ D D D, hAE0.2.2.2.2.2.2.2.2.1],
               by rw [hf _ D D D, hAE0.2.2.2.2.2.2.2.2.2.1],
               by rw [hf _ D D D, hAE0.2.2.2.2.2.2.2.2.2.2.1],
               by rw [hf _ D D D, hAE0.2.2.2.2.2.2.2.2.2.2.2]⟩
      have hP1' : ZLM pList1
          (List.ofFn fun d : Fin (s + 1 + 1) => lBC M (s + 1) (by omega) d.val)
          (1 + (s + 1) * (Bc + r + 1)) := by
        have heq : 1 + s * (Bc + r + 1) + Bc + r + 1 = 1 + (s + 1) * (Bc + r + 1) := by ring
        rw [heq] at hP1
        exact hP1
      obtain ⟨v4, S4, pEnd, hrest, hv4ok, hv4odd, hPend, hS4cr, hS4cs, hS4p, hfr4⟩ :=
        ih (s + 1) pList1 v3 S3 (by omega) hP1' (hv2odd.trans hv1odd)
          (by rw [hS3_other (.wk w14) D D D, hM])
          (by rw [hS3_other (.wk w15) D D D, hM2])
          hS3cs (by rw [hS3_other (.wk w37) D D D, hCS2])
          hS3cr (by rw [hS3_other (.wk w39) D D D, hCR2])
          (by rw [hS3_other (.wk w40) D D D, hCC])
          (by rw [hS3_other (.wk w41) D D D, hCC2])
          (by rw [hS3_other (.wk w42) D D D, hCK])
          (by rw [hS3_other (.wk w43) D D D, hCK2])
          (by rw [hS3_other (.wk w16) D D D, hMS])
          (by rw [hS3_other (.wk w17) D D D, hMS2])
          (by rw [hS3_other (.wk w18) D D D, hVv])
          (by rw [hS3_other (.wk w19) D D D, hVv2])
          (by rw [hS3_other (.wk w20) D D D, hVn])
          (by rw [hS3_other (.wk w21) D D D, hRv])
          (by rw [hS3_other (.wk w22) D D D, hRv2])
          (by rw [hS3_other (.wk w23) D D D, hRt])
          (by rw [hS3_other (.wk w24) D D D, hRt2])
          (by rw [hS3_other (.wk w25) D D D, hCv])
          (by rw [hS3_other (.wk w26) D D D, hCv2])
          (by simp only [S3, update_of_ne (show (CK.wk w27) ≠ CK.wk w36 by decide), hS2p])
          (by rw [hS3_other (.wk w28) D D D, hPp])
          (by rw [hS3_other (.wk w29) D D D, hPn])
          (by rw [hS3_other (.wk w11) D D D, hAc])
          hS3AE hv3fl
      have hbody := eS hpop (eS hload (eS hstep (eS hpush hpk)))
      have hBmono : 1 + s * (Bc + r + 1) ≤ Bdet := by
        have hsr : s ≤ r := by omega
        have heq : Bc + r + 1 = (r + 1) * (B0 + r) + r + 2 := by dsimp only [Bc]; omega
        rw [heq]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hsr) 1
      have hstepBnd : 1 + (1 + (1 + (500 + (r + 1) ^ 3 * (2500 + 1400 * (1 + s * (Bc + r + 1) + Bc + r + 2) ^ 2) + (1 + 1)))) +
          (1 + rem' * (600 + (r + 1) ^ 3 * (2500 + 1400 * (Bdet + Bc + r + 2) ^ 2))) ≤
          1 + (rem' + 1) * (600 + (r + 1) ^ 3 * (2500 + 1400 * (Bdet + Bc + r + 2) ^ 2)) := by
        have hsq : (1 + s * (Bc + r + 1) + Bc + r + 2) ^ 2 ≤ (Bdet + Bc + r + 2) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        have hmul := Nat.mul_le_mul_left ((r + 1) ^ 3)
          (Nat.add_le_add_left (Nat.mul_le_mul_left 1400 hsq) 2500)
        linarith
      refine ⟨v4, S4, pEnd, eM (eb_while_true hfl' hbody hrest) hstepBnd,
        hv4ok.trans hv2ok, hv4odd, hPend, hS4cr, hS4cs, hS4p,
        fun k ha hb hc => by rw [hfr4 k ha hb hc, hS3_other k ha hb hc]⟩
  obtain ⟨hM2, hCS, hCS2, hCR2, hCC, hCC2, hCK, hCK2, hMS, hMS2, hVv, hVv2, hVn,
          hRv, hRv2, hRt, hRt2, hCv, hCv2, hPv, hPp, hPn, hAc, hAE⟩ := hScratch
  obtain ⟨v1, S1, hp1, hkc1, hS1p, hfr1⟩ := pZ1s w27 [] v S hPv
  rw [List.append_nil] at hS1p
  have hS1p' : S1 (.wk w27) = eZL [(false, [true])] := by
    simpa [encodeZList_cons, encodeZList_nil] using hS1p
  have hload0 := eLd (K := CK) (Γ := CΓ) (fun v => { v with odd := false }) v1 S1
  set v2 : Reg := { v1 with odd := false }
  have hpk0 := ePk (K := CK) (Γ := CΓ) (.wk w38)
    (fun v o => { v with flag := o.isSome }) v2 S1
  set v3 : Reg := { v2 with flag := (S1 (.wk w38)).head?.isSome }
  have hS1rem : S1 (.wk w38) = List.replicate r .sep := by
    rw [hfr1 (.wk w38) D, hS_rem]
  have hv3fl : v3.flag = decide (0 < r) := by
    simp only [v3, hS1rem]; cases r <;> simp [List.replicate_succ]
  have hp0M : ZLM [(false, [true])]
      (List.ofFn fun d : Fin (0 + 1) => lBC M 0 (Nat.zero_le r) d.val)
      (1 + 0 * (Bc + r + 1)) := by
    refine ⟨?_, fun z hz => by simp only [List.mem_singleton] at hz; subst hz; simp⟩
    simp [vZ, vMg, lBC]
  have hS1AE : AE S1 := by
    have hf : ∀ w : WK, w ≠ w27 → S1 (.wk w) = S (.wk w) :=
      fun w ha => hfr1 (.wk w) (fun h => ha (wi h))
    exact ⟨by rw [hf _ D, hAE.1], by rw [hf _ D, hAE.2.1],
           by rw [hf _ D, hAE.2.2.1], by rw [hf _ D, hAE.2.2.2.1],
           by rw [hf _ D, hAE.2.2.2.2.1], by rw [hf _ D, hAE.2.2.2.2.2.1],
           by rw [hf _ D, hAE.2.2.2.2.2.2.1], by rw [hf _ D, hAE.2.2.2.2.2.2.2.1],
           by rw [hf _ D, hAE.2.2.2.2.2.2.2.2.1], by rw [hf _ D, hAE.2.2.2.2.2.2.2.2.2.1],
           by rw [hf _ D, hAE.2.2.2.2.2.2.2.2.2.2.1], by rw [hf _ D, hAE.2.2.2.2.2.2.2.2.2.2.2]⟩
  obtain ⟨v4, S4, pEnd, hw, hv4ok, hv4odd, hPend, hS4cr, hS4cs, hS4p, hfr4⟩ :=
    hloop r 0 [(false, [true])] v3 S1 (Nat.zero_add r) hp0M rfl
      (by rw [hfr1 (.wk w14) D, hS_mat])
      (by rw [hfr1 (.wk w15) D, hM2])
      (by rw [hfr1 (.wk w36) D, hCS]; rfl)
      (by rw [hfr1 (.wk w37) D, hCS2])
      hS1rem (by rw [hfr1 (.wk w39) D, hCR2])
      (by rw [hfr1 (.wk w40) D, hCC])
      (by rw [hfr1 (.wk w41) D, hCC2])
      (by rw [hfr1 (.wk w42) D, hCK])
      (by rw [hfr1 (.wk w43) D, hCK2])
      (by rw [hfr1 (.wk w16) D, hMS])
      (by rw [hfr1 (.wk w17) D, hMS2])
      (by rw [hfr1 (.wk w18) D, hVv])
      (by rw [hfr1 (.wk w19) D, hVv2])
      (by rw [hfr1 (.wk w20) D, hVn])
      (by rw [hfr1 (.wk w21) D, hRv])
      (by rw [hfr1 (.wk w22) D, hRv2])
      (by rw [hfr1 (.wk w23) D, hRt])
      (by rw [hfr1 (.wk w24) D, hRt2])
      (by rw [hfr1 (.wk w25) D, hCv])
      (by rw [hfr1 (.wk w26) D, hCv2])
      hS1p' (by rw [hfr1 (.wk w28) D, hPp])
      (by rw [hfr1 (.wk w29) D, hPn])
      (by rw [hfr1 (.wk w11) D, hAc]) hS1AE hv3fl
  obtain ⟨v5, S5, hclrS, hkc5, hS5cs, hfr5⟩ := clrTs w36 (List.replicate r .sep) v4 S4 hS4cs
  obtain ⟨v6, S6, hrP, hkc6, hS6p, hS6pn, hfr6⟩ :=
    rvZLs w27 w29 D D D pEnd Bdet [] v5 S5 hPend.2
      (by rw [hfr5 (.wk w27) D, hS4p])
      (by rw [hfr5 (.wk w29) D, hfr4 (.wk w29) D D D,
            hfr1 (.wk w29) D, hPn])
  rw [List.append_nil] at hS6pn
  have hlenPEnd : pEnd.length = r + 1 := by simpa using hPend.length_eq
  cases hrev : pEnd.reverse with
  | nil =>
    have := congrArg List.length hrev
    simp [hlenPEnd] at this
  | cons zTop zRest =>
    rw [hrev, encodeZList_cons] at hS6pn
    have hzTopB : zTop.2.length ≤ Bdet := by
      apply hPend.2; rw [← List.mem_reverse, hrev]; exact List.mem_cons_self ..
    have hzTopVal : vZ zTop = lBC M r le_rfl r := by
      have hmap : pEnd.reverse.map vZ =
          (List.ofFn fun d : Fin (r + 1) => lBC M r le_rfl d.val).reverse := by
        rw [List.map_reverse, hPend.1]
      have hhd := congrArg List.head? hmap
      rw [hrev] at hhd
      simp only [List.map_cons, List.head?_cons, List.head?_reverse, List.getLast?_eq_getElem?,
        List.length_ofFn, Nat.add_sub_cancel, List.getElem?_ofFn, lt_add_one, ↓reduceDIte] at hhd
      exact Option.some.inj hhd
    obtain ⟨v7, S7, hmv, hkc7, hS7pn, hS7acc, hfr7⟩ :=
      mvZ1s w29 w11 D D D
        zTop (eZL zRest) [] v6 S6 hS6pn
        (by rw [hfr6 (.wk w11) D D, hfr5 (.wk w11) D,
              hfr4 (.wk w11) D D D,
              hfr1 (.wk w11) D, hAc])
    rw [List.append_nil] at hS7acc
    obtain ⟨v8, S8, hclrPN, hkc8, hS8pn, hfr8⟩ :=
      clrTs w29 (eZL zRest) v7 S7 hS7pn
    have hv8odd : v8.odd = decide (r % 2 = 1) :=
      hkc8.2.2.2.trans (hkc7.2.2.2.trans (hkc6.2.2.2.trans (hkc5.2.2.2.trans hv4odd)))
    have hv8ok : v8.ok = v.ok :=
      hkc8.2.2.1.trans (hkc7.2.2.1.trans (hkc6.2.2.1.trans (hkc5.2.2.1.trans (hv4ok.trans hkc1.2.2.1))))
    have hS8acc : S8 (.wk w11) = eZ zTop ++ [.sep] := by
      rw [hfr8 (.wk w11) D, hS7acc]
    have hsignBranch : ∃ (v9 : Reg) (S9 : Stks) (zDet : Bool × List Bool),
        EB (.ite (fun v => v.odd) (ngZ w11) .nop) (v8, S8) 3 (v9, S9) ∧
        v9.ok = v8.ok ∧ vZ zDet = M.det ∧ zDet.2.length ≤ Bdet ∧
        S9 (.wk w11) = eZ zDet ++ [.sep] ∧
        (∀ k, k ≠ .wk w11 → S9 k = S8 k) := by
      by_cases hoddR : r % 2 = 1
      · have hcond : v8.odd = true := by simp [hv8odd, hoddR]
        obtain ⟨v9, S9, hneg, hkc9, hS9acc, hfr9⟩ :=
          ngZs w11 zTop [] v8 S8 (by rw [hS8acc, List.append_nil])
        rw [List.append_nil] at hS9acc
        have hdet : vZ (!zTop.1, zTop.2) = M.det := by
          have h1 : vZ (!zTop.1, zTop.2) = -vZ zTop := by unfold vZ; cases zTop.1 <;> simp
          rw [h1, hzTopVal, det_eq_leadBerk]
          have hpow : (-1 : ℤ) ^ r = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hoddR)
          rw [hpow]; ring
        exact ⟨v9, S9, (!zTop.1, zTop.2), eIT hcond hneg, hkc9.2.2.1, hdet, hzTopB, hS9acc, hfr9⟩
      · have hcond : v8.odd = false := by simp [hv8odd, hoddR]
        have hdet : vZ zTop = M.det := by
          rw [hzTopVal, det_eq_leadBerk]
          have hev : Even r := Nat.even_iff.mpr (by omega)
          rw [hev.neg_one_pow, one_mul]
        exact ⟨v8, S8, zTop, eM (eIF hcond (eNp v8 S8)) (by omega),
          rfl, hdet, hzTopB, hS8acc, fun _ _ => rfl⟩
    obtain ⟨v9, S9, zDet, hite, hv9ok, hdetVal, hzDetB, hS9acc, hfr9⟩ := hsignBranch
    have hS9all : ∀ k, k ≠ .wk w11 → k ≠ .wk w38 → S9 k = S k := by
      intro k hac hcr
      rw [hfr9 k hac]
      by_cases hpn : k = .wk w29
      · subst hpn; rw [hS8pn, hPn]
      · rw [hfr8 k hpn, hfr7 k hpn hac]
        by_cases hp : k = .wk w27
        · subst hp; rw [hS6p, hPv]
        · rw [hfr6 k hp hpn]
          by_cases hcs : k = .wk w36
          · subst hcs; rw [hS5cs, hCS]
          · rw [hfr5 k hcs, hfr4 k hcr hcs hp, hfr1 k hp]
    have hS9cr : S9 (.wk w38) = [] := by
      rw [hfr9 (.wk w38) D, hfr8 (.wk w38) D,
        hfr7 (.wk w38) D D, hfr6 (.wk w38) D D,
        hfr5 (.wk w38) D, hS4cr]
    have hEncRest : (eZL zRest).length ≤ r * (Bdet + 2) := by
      have hlenRest : zRest.length = r := by
        have := congrArg List.length hrev; simp [hlenPEnd] at this; omega
      have hBrest : ∀ z ∈ zRest, z.2.length ≤ Bdet := fun z hz => by
        apply hPend.2; rw [← List.mem_reverse, hrev]; exact List.mem_cons_of_mem zTop hz
      simpa [hlenRest] using encodeZList_length_le zRest Bdet hBrest
    have htotBnd : 3 + (1 + (1 + (1 + r * (600 + (r + 1) ^ 3 * (2500 + 1400 * (Bdet + Bc + r + 2) ^ 2)) +
        (2 + 3 * (List.replicate r Tok.sep).length +
        (2 + pEnd.length * (14 + 6 * Bdet) +
        (12 + 6 * zTop.2.length + (2 + 3 * (eZL zRest).length + 3))))))) ≤
        1000 + (r + 1) ^ 4 * (3500 + 2000 * (Bdet + (r + 1) * (B0 + r) + r + 4) ^ 2) := by
      simp only [List.length_replicate, hlenPEnd]
      exact berkDet_step_bound r B0 Bdet Bc zTop.2.length (eZL zRest).length rfl hzTopB hEncRest
    refine ⟨v9, S9, zDet,
      eM (eS hp1 (eS hload0 (eS hpk0 (eS hw (eS hclrS
        (eS hrP (eS hmv (eS hclrPN hite)))))))) htotBnd,
      hv9ok.trans hv8ok, hdetVal, hzDetB, hS9acc, hS9cr, hS9all⟩
private def PE (S : Stks) : Prop :=
  ∀ w : WK, w ≠ w32 → w ≠ w33 → S (.wk w) = []
private lemma parserEmpty_arith {S : Stks} (h : PE S) : AE S :=
  ⟨h _ D D, h _ D D, h _ D D,
   h _ D D, h _ D D, h _ D D,
   h _ D D, h _ D D, h _ D D,
   h _ D D, h _ D D, h _ D D⟩
private lemma parserEmpty_berk {S : Stks} (h : PE S)
    (h1 : S (.wk w15) = []) (h2 : S (.wk w36) = []) (h3 : S (.wk w37) = [])
    (h4 : S (.wk w39) = []) (h5 : S (.wk w40) = []) (h6 : S (.wk w41) = [])
    (h7 : S (.wk w23) = []) (h8 : S (.wk w24) = []) (h9 : AE S) :
    BSE S :=
  ⟨h1, h2, h3, h4, h5, h6, h _ D D, h _ D D,
   h _ D D, h _ D D, h _ D D,
   h _ D D, h _ D D, h _ D D,
   h _ D D, h7, h8, h _ D D, h _ D D,
   h _ D D, h _ D D, h _ D D,
   h _ D D, h9⟩
private def clearInp : CProg :=
  .seq (.peek .inp (fun v o => { v with flag := o.isSome }))
       (.while (fun v => v.flag)
         (.seq (.pop .inp (fun v _ => v))
               (.peek .inp (fun v o => { v with flag := o.isSome }))))
private lemma clearInp_spec (xs : List Bool) (v : Reg) (S : Stks) (hI : S .inp = xs) :
    ∃ v' S', EB clearInp (v, S) (2 + 3 * xs.length) (v', S') ∧
      KC v' v ∧ S' .inp = [] ∧ (∀ k, k ≠ .inp → S' k = S k) := by
  have hloop : ∀ (ys : List Bool) (v : Reg) (S : Stks), S .inp = ys → v.flag = ys.isEmpty.not →
      ∃ v' S', EB (.while (fun v => v.flag)
          (.seq (.pop .inp (fun v _ => v)) (.peek .inp (fun v o => { v with flag := o.isSome }))))
        (v, S) (1 + 3 * ys.length) (v', S') ∧
        KC v' v ∧ S' .inp = [] ∧ (∀ k, k ≠ .inp → S' k = S k) := by
    intro ys; induction ys with
    | nil =>
      intro v S hS hfl
      exact ⟨v, S, eM (eb_while_false (by simpa using hfl)) (by simp),
        KC.refl v, hS, fun _ _ => rfl⟩
    | cons b bs ih =>
      intro v S hS hfl
      have hpop := ePo (K := CK) (Γ := CΓ) .inp (fun v _ => v) v S
      set S1 : Stks := update S .inp (S .inp).tail
      have hS1 : S1 .inp = bs := by simp [S1, hS]
      have hpk := ePk (K := CK) (Γ := CΓ) .inp (fun v o => { v with flag := o.isSome }) v S1
      set v1 : Reg := { v with flag := (S1 .inp).head?.isSome }
      have hv1fl : v1.flag = bs.isEmpty.not := by simp only [v1, hS1]; cases bs <;> rfl
      obtain ⟨v2, S2, hrest, hkc2, hS2, hfr2⟩ := ih v1 S1 hS1 hv1fl
      refine ⟨v2, S2, eM (eb_while_true (by simpa using hfl) (eS hpop hpk) hrest) (by simp; omega),
        hkc2, hS2, fun k hk => by rw [hfr2 k hk]; simp [S1, hk]⟩
  have hpk0 := ePk (K := CK) (Γ := CΓ) .inp (fun v o => { v with flag := o.isSome }) v S
  set v0 : Reg := { v with flag := (S .inp).head?.isSome }
  have hv0fl : v0.flag = xs.isEmpty.not := by simp only [v0, hI]; cases xs <;> rfl
  obtain ⟨v1, S1, hw, hkc1, hS1, hfr1⟩ := hloop xs v0 S hI hv0fl
  exact ⟨v1, S1, eM (eS hpk0 hw) (by omega), hkc1, hS1, hfr1⟩
private def parseUnary : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (parseUnary rest).map fun p => (p.1 + 1, p.2)
private lemma parseUnary_replicate (n : ℕ) (rest : List Bool) :
    parseUnary (List.replicate n true ++ [false] ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, parseUnary]
    rw [ih]; rfl
private def readUnaryStepFn (v : Reg) : Option Bool → Reg
  | none => { v with flag := false, ok := false }
  | some false => { v with flag := false }
  | some true => { v with flag := true }
private def rUN : CProg :=
  .seq (.load (fun v => { v with flag := true }))
       (.while (fun v => v.flag)
         (.seq (.pop .inp readUnaryStepFn)
               (.ite (fun v => v.flag) (.push (.wk w34) (fun _ => .sep)) .nop)))
private lemma rUNs (xs : List Bool) (v : Reg) (S : Stks)
    (hI : S .inp = xs) (hC : S (.wk w34) = []) :
    ∃ v' S', EB rUN (v, S) (7 + 4 * xs.length) (v', S') ∧
      (∀ k, k ≠ .inp → k ≠ .wk w34 → S' k = S k) ∧
      match parseUnary xs with
      | some (n, rest) =>
          v'.ok = v.ok ∧ n + 1 + rest.length = xs.length ∧
          S' .inp = rest ∧ S' (.wk w34) = List.replicate n .sep
      | none =>
          v'.ok = false ∧ S' .inp = [] ∧ S' (.wk w34) = List.replicate xs.length .sep := by
  have hloop : ∀ (ys : List Bool) (k : ℕ) (v : Reg) (S : Stks),
      S .inp = ys → S (.wk w34) = List.replicate k .sep → v.flag = true →
      ∃ v' S', EB (.while (fun v => v.flag)
          (.seq (.pop .inp readUnaryStepFn)
                (.ite (fun v => v.flag) (.push (.wk w34) (fun _ => .sep)) .nop)))
        (v, S) (5 + 4 * ys.length) (v', S') ∧
        (∀ k', k' ≠ .inp → k' ≠ .wk w34 → S' k' = S k') ∧
        match parseUnary ys with
        | some (n, rest) =>
            v'.ok = v.ok ∧ n + 1 + rest.length = ys.length ∧
            S' .inp = rest ∧ S' (.wk w34) = List.replicate (n + k) .sep
        | none =>
            v'.ok = false ∧ S' .inp = [] ∧ S' (.wk w34) = List.replicate (ys.length + k) .sep := by
    intro ys; induction ys with
    | nil =>
      intro k v S hS hK hfl
      have hpop := ePo (K := CK) (Γ := CΓ) .inp readUnaryStepFn v S
      set v1 : Reg := { v with flag := false, ok := false }
      set S1 : Stks := update S .inp []
      have hS1eq : update S .inp (S .inp).tail = S1 := by simp [S1, hS]
      have hv1eq : readUnaryStepFn v (S .inp).head? = v1 := by simp [hS, readUnaryStepFn, v1]
      rw [hS1eq, hv1eq] at hpop
      have hite := eIF (p := .push (.wk w34) (fun _ => .sep))
        (show v1.flag = false from rfl) (eNp v1 S1)
      have hstop := eb_while_false
        (body := .seq (.pop .inp readUnaryStepFn) (.ite (fun v => v.flag) (.push (.wk w34) (fun _ => .sep)) .nop))
        (show v1.flag = false from rfl) (S := S1)
      refine ⟨v1, S1, eM (eb_while_true hfl (eS hpop hite) hstop) (by simp),
        fun k' h1 _ => by simp [S1, h1], by simp [parseUnary, v1, S1, hK]⟩
    | cons b bs ih =>
      intro k v S hS hK hfl
      have hpop := ePo (K := CK) (Γ := CΓ) .inp readUnaryStepFn v S
      set S1 : Stks := update S .inp bs
      have hS1eq : update S .inp (S .inp).tail = S1 := by simp [S1, hS]
      rw [hS1eq] at hpop
      cases b with
      | false =>
        set v1 : Reg := { v with flag := false }
        have hv1eq : readUnaryStepFn v (S .inp).head? = v1 := by simp [hS, readUnaryStepFn, v1]
        rw [hv1eq] at hpop
        have hite := eIF (p := .push (.wk w34) (fun _ => .sep))
          (show v1.flag = false from rfl) (eNp v1 S1)
        have hstop := eb_while_false
          (body := .seq (.pop .inp readUnaryStepFn) (.ite (fun v => v.flag) (.push (.wk w34) (fun _ => .sep)) .nop))
          (show v1.flag = false from rfl) (S := S1)
        refine ⟨v1, S1, eM (eb_while_true hfl (eS hpop hite) hstop) (by simp; omega),
          fun k' h1 _ => by simp [S1, h1], ?_⟩
        simp [parseUnary, v1, S1, hK, Nat.add_comm]
      | true =>
        set v1 : Reg := { v with flag := true }
        have hv1eq : readUnaryStepFn v (S .inp).head? = v1 := by simp [hS, readUnaryStepFn, v1]
        rw [hv1eq] at hpop
        have hpush := ePu (K := CK) (Γ := CΓ) (.wk w34) (fun _ => Tok.sep) v1 S1
        set S2 : Stks := update S1 (.wk w34) (.sep :: S1 (.wk w34))
        have hite := eIT (q := .nop) (show v1.flag = true from rfl) hpush
        have hS2i : S2 .inp = bs := by simp [S2, S1]
        have hS2c : S2 (.wk w34) = List.replicate (k + 1) .sep := by
          simp [S2, S1, hK, List.replicate_succ]
        obtain ⟨v2, S3, hrest, hfr3, hres3⟩ := ih (k + 1) v1 S2 hS2i hS2c rfl
        refine ⟨v2, S3, eM (eb_while_true hfl (eS hpop hite) hrest) (by simp; omega),
          fun k' h1 h2 => by rw [hfr3 k' h1 h2]; simp [S2, S1, h1, h2], ?_⟩
        simp only [parseUnary]
        cases hpu : parseUnary bs with
        | none =>
          rw [hpu] at hres3
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres3
        | some p =>
          rw [hpu] at hres3
          simp only [Option.map_some]
          refine ⟨hres3.1, by simp; omega, hres3.2.2.1, ?_⟩
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres3.2.2.2
  have hld := eLd (K := CK) (Γ := CΓ) (fun v => { v with flag := true }) v S
  obtain ⟨v1, S1, hw, hfr, hres⟩ := hloop xs 0 { v with flag := true } S hI (by simpa using hC) rfl
  refine ⟨v1, S1, eM (eS hld hw) (by omega), hfr, ?_⟩
  cases hpu : parseUnary xs with
  | none => rw [hpu] at hres; simpa using hres
  | some p => rw [hpu] at hres; simpa using hres
private def takePad (m : ℕ) (xs : List Bool) : List Bool :=
  xs.take m ++ List.replicate (m - xs.length) false
private lemma takePad_length (m : ℕ) (xs : List Bool) : (takePad m xs).length = m := by
  simp [takePad]; omega
private lemma takePad_zero (xs : List Bool) : takePad 0 xs = [] := by simp [takePad]
private lemma takePad_succ (m : ℕ) (xs : List Bool) :
    takePad (m + 1) xs = xs.headD false :: takePad m xs.tail := by
  cases xs with
  | nil => simp [takePad, List.replicate_succ]
  | cons b bs => simp [takePad]
private lemma takePad_add (a b : ℕ) (xs : List Bool) :
    takePad (a + b) xs = takePad a xs ++ takePad b (xs.drop a) := by
  induction a generalizing xs with
  | zero => simp [takePad]
  | succ a ih =>
    rw [Nat.succ_add, takePad_succ, takePad_succ, List.cons_append, ih xs.tail]
    cases xs <;> simp
private lemma takePad_eq_take {m : ℕ} {xs : List Bool} (h : m ≤ xs.length) :
    takePad m xs = xs.take m := by
  simp [takePad, Nat.sub_eq_zero_of_le h]
private def readOneBit : CProg :=
  .seq (.pop .inp (fun v o => { v with bit := o.getD false, ok := v.ok && o.isSome }))
       (.push (.wk w31) (fun v => Tok.ofBool v.bit))
private def rAR : CProg :=
  .seq (pkNE w40)
  (.seq (.while (fun v => v.flag)
          (.seq (.pop (.wk w40) (fun v _ => v))
          (.seq (.push (.wk w41) (fun _ => .sep))
          (.seq readOneBit
                (pkNE w40)))))
        (rvT w41 w40))
private lemma rARs (m : ℕ) (xs : List Bool) (d0 : List Tok) (v : Reg) (S : Stks)
    (hI : S .inp = xs) (hCC : S (.wk w40) = List.replicate m .sep)
    (hCC2 : S (.wk w41) = []) (hA2 : S (.wk w31) = d0) :
    ∃ v' S', EB rAR (v, S) (4 + 10 * m) (v', S') ∧
      v'.ok = (v.ok && decide (m ≤ xs.length)) ∧
      S' .inp = xs.drop m ∧
      S' (.wk w40) = List.replicate m .sep ∧
      S' (.wk w41) = [] ∧
      S' (.wk w31) = (eMg (takePad m xs)).reverse ++ d0 ∧
      (∀ k, k ≠ .inp → k ≠ .wk w31 → S' k = S k) := by
  have hloop : ∀ (rem k2 : ℕ) (ys : List Bool) (acc : List Tok) (v : Reg) (S : Stks),
      S .inp = ys → S (.wk w40) = List.replicate rem .sep →
      S (.wk w41) = List.replicate k2 .sep → S (.wk w31) = acc →
      v.flag = decide (0 < rem) →
      ∃ v' S', EB (.while (fun v => v.flag)
          (.seq (.pop (.wk w40) (fun v _ => v))
          (.seq (.push (.wk w41) (fun _ => .sep))
          (.seq readOneBit (pkNE w40))))) (v, S) (1 + 6 * rem) (v', S') ∧
        v'.ok = (v.ok && decide (rem ≤ ys.length)) ∧
        S' .inp = ys.drop rem ∧ S' (.wk w40) = [] ∧
        S' (.wk w41) = List.replicate (rem + k2) .sep ∧
        S' (.wk w31) = (eMg (takePad rem ys)).reverse ++ acc ∧
        (∀ k, k ≠ .inp → k ≠ .wk w40 → k ≠ .wk w41 → k ≠ .wk w31 → S' k = S k) := by
    intro rem; induction rem with
    | zero =>
      intro k2 ys acc v S hS hC1 hC2 hA hfl
      exact ⟨v, S, eM (eb_while_false (by simpa using hfl)) (by simp),
        by simp, by simpa using hS, by simpa using hC1, by simpa using hC2,
        by simpa [takePad_zero, eMg] using hA, fun _ _ _ _ _ => rfl⟩
    | succ rem' ih =>
      intro k2 ys acc v S hS hC1 hC2 hA hfl
      have hpop1 := ePo (K := CK) (Γ := CΓ) (.wk w40) (fun v _ => v) v S
      set S1 : Stks := update S (.wk w40) (S (.wk w40)).tail
      have hpush1 := ePu (K := CK) (Γ := CΓ) (.wk w41) (fun _ => Tok.sep) v S1
      set S2 : Stks := update S1 (.wk w41) (.sep :: S1 (.wk w41))
      have hpop2 := ePo (K := CK) (Γ := CΓ) .inp
        (fun v o => { v with bit := o.getD false, ok := v.ok && o.isSome }) v S2
      set v3 : Reg := { v with bit := (S2 .inp).head?.getD false, ok := v.ok && (S2 .inp).head?.isSome }
      set S3 : Stks := update S2 .inp (S2 .inp).tail
      have hpush2 := ePu (K := CK) (Γ := CΓ) (.wk w31) (fun v => Tok.ofBool v.bit) v3 S3
      set S4 : Stks := update S3 (.wk w31) (Tok.ofBool v3.bit :: S3 (.wk w31))
      have hS2i : S2 .inp = ys := by simp [S2, S1, hS]
      have hv3bit : v3.bit = ys.headD false := by simp only [v3, hS2i]; cases ys <;> rfl
      have hv3ok : v3.ok = (v.ok && decide (0 < ys.length)) := by simp only [v3, hS2i]; cases ys <;> simp
      have hS4i : S4 .inp = ys.tail := by simp [S4, S3, hS2i]
      have hS4c1 : S4 (.wk w40) = List.replicate rem' .sep := by
        simp only [S4, S3, S2, S1, update_of_ne (show (CK.wk w40) ≠ .wk w31 by decide),
          update_of_ne (show (CK.wk w40) ≠ .inp by decide),
          update_of_ne (show (CK.wk w40) ≠ .wk w41 by decide), update_self,
          hC1, List.replicate_succ, List.tail_cons]
      have hS4c2 : S4 (.wk w41) = List.replicate (k2 + 1) .sep := by
        simp only [S4, S3, S2, S1, update_of_ne (show (CK.wk w41) ≠ .wk w31 by decide),
          update_of_ne (show (CK.wk w41) ≠ .inp by decide), update_self,
          update_of_ne (show (CK.wk w41) ≠ .wk w40 by decide), hC2, List.replicate_succ]
      have hS4a : S4 (.wk w31) = Tok.ofBool (ys.headD false) :: acc := by
        simp only [S4, S3, S2, S1, update_self,
          update_of_ne (show (CK.wk w31) ≠ .inp by decide),
          update_of_ne (show (CK.wk w31) ≠ .wk w41 by decide),
          update_of_ne (show (CK.wk w31) ≠ .wk w40 by decide), hA, hv3bit]
      have hpk := ePk (K := CK) (Γ := CΓ) (.wk w40)
        (fun v o => { v with flag := o.isSome }) v3 S4
      set v4 : Reg := { v3 with flag := (S4 (.wk w40)).head?.isSome }
      have hv4fl : v4.flag = decide (0 < rem') := by simp only [v4, hS4c1]; cases rem' <;> simp [List.replicate_succ]
      obtain ⟨v5, S5, hrest, hv5ok, hS5i, hS5c1, hS5c2, hS5a, hfr5⟩ :=
        ih (k2 + 1) ys.tail (Tok.ofBool (ys.headD false) :: acc) v4 S4 hS4i hS4c1 hS4c2 hS4a hv4fl
      have hbody := eS hpop1 (eS hpush1 (eS (eS hpop2 hpush2) hpk))
      refine ⟨v5, S5, eM (eb_while_true (by simpa using hfl) hbody hrest) (by omega),
        ?_, ?_, hS5c1, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hS5c2,
        ?_, fun k h1 h2 h3 h4 => by rw [hfr5 k h1 h2 h3 h4]; simp [S4, S3, S2, S1, h1, h2, h3, h4]⟩
      · rw [hv5ok]; change (v3.ok && decide (rem' ≤ ys.tail.length)) = _
        rw [hv3ok, Bool.and_assoc]; congr 1
        cases ys <;> simp
        rfl
      · rw [hS5i]; cases ys <;> simp
      · rw [hS5a, takePad_succ]
        simp [eMg, List.reverse_cons, List.append_assoc]
  have hpk0 := ePk (K := CK) (Γ := CΓ) (.wk w40) (fun v o => { v with flag := o.isSome }) v S
  set v0 : Reg := { v with flag := (S (.wk w40)).head?.isSome }
  have hv0fl : v0.flag = decide (0 < m) := by simp only [v0, hCC]; cases m <;> simp [List.replicate_succ]
  obtain ⟨v1, S1, hw, hv1ok, hS1i, hS1c1, hS1c2, hS1a, hfr1⟩ :=
    hloop m 0 xs d0 v0 S hI hCC (by simpa using hCC2) hA2 hv0fl
  rw [Nat.add_zero] at hS1c2
  obtain ⟨v2, S2, hr, hkc2, _, hS2c2, hS2c1, hfr2⟩ :=
    rvTs w41 w40 D (List.replicate m .sep) [] v1 S1 hS1c2 hS1c1
  rw [List.reverse_replicate, List.append_nil] at hS2c1
  refine ⟨v2, S2, eM (eS hpk0 (eS hw hr)) (by simp; omega),
    hkc2.2.2.1.trans hv1ok,
    by rw [hfr2 .inp D D, hS1i],
    hS2c1, hS2c2,
    by rw [hfr2 (.wk w31) D D, hS1a],
    fun k h1 h2 => ?_⟩
  by_cases hc1 : k = .wk w40
  · subst hc1; rw [hS2c1, hCC]
  · by_cases hc2 : k = .wk w41
    · subst hc2; rw [hS2c2, hCC2]
    · rw [hfr2 k hc2 hc1, hfr1 k h1 hc1 hc2 h2]
private def rAM : CProg :=
  .seq (cpT w34 w40 w41)
  (.seq (pkNE w34)
  (.seq (.while (fun v => v.flag)
          (.seq (.pop (.wk w34) (fun v _ => v))
          (.seq (.push (.wk w35) (fun _ => .sep))
          (.seq rAR
                (pkNE w34)))))
  (.seq (clrT w40)
  (.seq (rvT w35 w34)
        (rvT w31 w30)))))
private lemma rAMs (n : ℕ) (xs : List Bool) (v : Reg) (S : Stks)
    (hI : S .inp = xs) (hCN : S (.wk w34) = List.replicate n .sep)
    (hCN2 : S (.wk w35) = []) (hCC : S (.wk w40) = []) (hCC2 : S (.wk w41) = [])
    (hA : S (.wk w30) = []) (hA2 : S (.wk w31) = []) :
    ∃ v' S', EB rAM (v, S) (20 + 25 * (n + 1) ^ 2) (v', S') ∧
      v'.ok = (v.ok && decide (n * n ≤ xs.length)) ∧
      S' .inp = xs.drop (n * n) ∧
      S' (.wk w34) = List.replicate n .sep ∧
      S' (.wk w30) = eMg (takePad (n * n) xs) ∧
      (∀ k, k ≠ .inp → k ≠ .wk w30 → S' k = S k) := by
  obtain ⟨v1, S1, hcp, hkc1, hS1cn, hS1cc, hS1cc2, hfr1⟩ :=
    cpTs w34 w40 w41 D D D
      (List.replicate n .sep) [] v S hCN hCC hCC2
  rw [List.append_nil] at hS1cc
  have hloop : ∀ (rem k2 : ℕ) (ys : List Bool) (acc : List Tok) (v : Reg) (S : Stks),
      S .inp = ys → S (.wk w34) = List.replicate rem .sep →
      S (.wk w35) = List.replicate k2 .sep → S (.wk w40) = List.replicate n .sep →
      S (.wk w41) = [] → S (.wk w31) = acc → v.flag = decide (0 < rem) →
      ∃ v' S', EB (.while (fun v => v.flag)
          (.seq (.pop (.wk w34) (fun v _ => v))
          (.seq (.push (.wk w35) (fun _ => .sep))
          (.seq rAR (pkNE w34))))) (v, S) (1 + rem * (8 + 10 * n)) (v', S') ∧
        v'.ok = (v.ok && decide (rem * n ≤ ys.length)) ∧
        S' .inp = ys.drop (rem * n) ∧ S' (.wk w34) = [] ∧
        S' (.wk w35) = List.replicate (rem + k2) .sep ∧
        S' (.wk w31) = (eMg (takePad (rem * n) ys)).reverse ++ acc ∧
        (∀ k, k ≠ .inp → k ≠ .wk w34 → k ≠ .wk w35 → k ≠ .wk w31 → S' k = S k) := by
    intro rem; induction rem with
    | zero =>
      intro k2 ys acc v S hS hN1 hN2 hC1 hC2 hA' hfl
      exact ⟨v, S, eM (eb_while_false (by simpa using hfl)) (by simp),
        by simp, by simpa using hS, by simpa using hN1, by simpa using hN2,
        by simpa [takePad_zero, eMg] using hA', fun _ _ _ _ _ => rfl⟩
    | succ rem' ih =>
      intro k2 ys acc v S hS hN1 hN2 hC1 hC2 hA' hfl
      have hpop := ePo (K := CK) (Γ := CΓ) (.wk w34) (fun v _ => v) v S
      set Sa : Stks := update S (.wk w34) (S (.wk w34)).tail
      have hpush := ePu (K := CK) (Γ := CΓ) (.wk w35) (fun _ => Tok.sep) v Sa
      set Sb : Stks := update Sa (.wk w35) (.sep :: Sa (.wk w35))
      have hSb_o : ∀ k, k ≠ .wk w34 → k ≠ .wk w35 → Sb k = S k := by
        intro k h1 h2; simp [Sb, Sa, h1, h2]
      obtain ⟨vc, Sc, hrow, hvcok, hSci, hScc1, hScc2, hSca, hfrc⟩ :=
        rARs n ys acc v Sb (by rw [hSb_o .inp D D, hS])
          (by rw [hSb_o (.wk w40) D D, hC1])
          (by rw [hSb_o (.wk w41) D D, hC2])
          (by rw [hSb_o (.wk w31) D D, hA'])
      have hScn1 : Sc (.wk w34) = List.replicate rem' .sep := by
        rw [hfrc (.wk w34) D D]
        simp only [Sb, Sa, update_of_ne (show (CK.wk w34) ≠ .wk w35 by decide),
          update_self, hN1, List.replicate_succ, List.tail_cons]
      have hScn2 : Sc (.wk w35) = List.replicate (k2 + 1) .sep := by
        rw [hfrc (.wk w35) D D]
        simp only [Sb, Sa, update_self,
          update_of_ne (show (CK.wk w35) ≠ .wk w34 by decide), hN2, List.replicate_succ]
      have hpk := ePk (K := CK) (Γ := CΓ) (.wk w34) (fun v o => { v with flag := o.isSome }) vc Sc
      set vd : Reg := { vc with flag := (Sc (.wk w34)).head?.isSome }
      have hvdfl : vd.flag = decide (0 < rem') := by simp only [vd, hScn1]; cases rem' <;> simp [List.replicate_succ]
      obtain ⟨ve, Se, hrest, hveok, hSei, hSen1, hSen2, hSea, hfre⟩ :=
        ih (k2 + 1) (ys.drop n) ((eMg (takePad n ys)).reverse ++ acc) vd Sc
          hSci hScn1 hScn2 hScc1 hScc2 hSca hvdfl
      have hbody := eS hpop (eS hpush (eS hrow hpk))
      refine ⟨ve, Se, eM (eb_while_true (by simpa using hfl) hbody hrest) (by ring_nf; omega),
        ?_, ?_, hSen1, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hSen2,
        ?_, fun k h1 h2 h3 h4 => by rw [hfre k h1 h2 h3 h4, hfrc k h1 h4, hSb_o k h2 h3]⟩
      · rw [hveok]; change (vc.ok && decide (rem' * n ≤ (ys.drop n).length)) = _
        rw [hvcok, Bool.and_assoc, List.length_drop]; congr 1
        by_cases h1 : n ≤ ys.length <;> simp [h1, Nat.succ_mul]
        · omega
        · omega
      · rw [hSei, List.drop_drop, Nat.succ_mul, Nat.add_comm]
      · rw [hSea, show (rem' + 1) * n = n + rem' * n by ring, takePad_add]
        simp [eMg, List.reverse_append, List.append_assoc]
  have hpk0 := ePk (K := CK) (Γ := CΓ) (.wk w34) (fun v o => { v with flag := o.isSome }) v1 S1
  set v2 : Reg := { v1 with flag := (S1 (.wk w34)).head?.isSome }
  have hv2fl : v2.flag = decide (0 < n) := by simp only [v2, hS1cn]; cases n <;> simp [List.replicate_succ]
  obtain ⟨v3, S3, hw, hv3ok, hS3i, hS3n1, hS3n2, hS3a2, hfr3⟩ :=
    hloop n 0 xs [] v2 S1 (by rw [hfr1 .inp D D D, hI]) hS1cn
      (by rw [hfr1 (.wk w35) D D D, hCN2]; rfl) hS1cc hS1cc2
      (by rw [hfr1 (.wk w31) D D D, hA2]) hv2fl
  rw [Nat.add_zero] at hS3n2
  rw [List.append_nil] at hS3a2
  obtain ⟨v4, S4, hclrC, hkc4, hS4cc, hfr4⟩ :=
    clrTs w40 (List.replicate n .sep) v3 S3
      (by rw [hfr3 (.wk w40) D D D D, hS1cc])
  obtain ⟨v5, S5, hrN, hkc5, _, hS5n2, hS5n1, hfr5⟩ :=
    rvTs w35 w34 D (List.replicate n .sep) [] v4 S4
      (by rw [hfr4 (.wk w35) D, hS3n2])
      (by rw [hfr4 (.wk w34) D, hS3n1])
  rw [List.reverse_replicate, List.append_nil] at hS5n1
  obtain ⟨v6, S6, hrA, hkc6, _, hS6a2, hS6a, hfr6⟩ :=
    rvTs w31 w30 D (eMg (takePad (n * n) xs)).reverse [] v5 S5
      (by rw [hfr5 (.wk w31) D D, hfr4 (.wk w31) D, hS3a2])
      (by rw [hfr5 (.wk w30) D D, hfr4 (.wk w30) D,
            hfr3 (.wk w30) D D D D,
            hfr1 (.wk w30) D D D, hA])
  rw [List.reverse_reverse, List.append_nil] at hS6a
  have hBnd : 4 + 9 * (List.replicate n Tok.sep).length +
      (1 + (1 + n * (8 + 10 * n) +
      (2 + 3 * (List.replicate n Tok.sep).length +
      (2 + 4 * (List.replicate n Tok.sep).length +
      (2 + 4 * (eMg (takePad (n * n) xs)).reverse.length))))) ≤
      20 + 25 * (n + 1) ^ 2 := by
    simp only [List.length_replicate, List.length_reverse, encodeMag_length, takePad_length]
    nlinarith
  refine ⟨v6, S6,
    eM (eS hcp (eS hpk0 (eS hw (eS hclrC (eS hrN hrA))))) hBnd,
    hkc6.2.2.1.trans (hkc5.2.2.1.trans (hkc4.2.2.1.trans (hv3ok.trans (by simp [v2, hkc1.2.2.1])))),
    by rw [hfr6 .inp D D, hfr5 .inp D D,
          hfr4 .inp D, hS3i],
    by rw [hfr6 (.wk w34) D D, hS5n1],
    hS6a, fun k h1 h2 => ?_⟩
  by_cases ha2 : k = .wk w31
  · subst ha2; rw [hS6a2, hA2]
  · rw [hfr6 k ha2 h2]
    by_cases hn1 : k = .wk w34
    · subst hn1; rw [hS5n1, hCN]
    · by_cases hn2 : k = .wk w35
      · subst hn2; rw [hS5n2, hCN2]
      · rw [hfr5 k hn2 hn1]
        by_cases hcc : k = .wk w40
        · subst hcc; rw [hS4cc, hCC]
        · rw [hfr4 k hcc, hfr3 k h1 hn1 hn2 ha2]
          by_cases hcc2 : k = .wk w41
          · subst hcc2; rw [hS1cc2, hCC2]
          · exact hfr1 k hn1 hcc hcc2
private def iMA : CProg :=
  .seq (.push (.wk w2) (fun _ => .b1))
  (.seq (addMag w1 w2 w3)
        (moveMag w3 w1))
private lemma incMag_length_le (bs : List Bool) :
    (aML false bs [true]).length ≤ bs.length + 1 := by
  cases bs with
  | nil => simp [aML]
  | cons b bs' =>
    have := addMagList_length_le false (b :: bs') [true]
    simp at this ⊢; omega
private lemma iMAs (bs : List Bool) (v : Reg) (S : Stks)
    (hMA : S (.wk w1) = eMg bs) (hMB : S (.wk w2) = [])
    (hMR : S (.wk w3) = []) (hMT : S (.wk w4) = []) :
    ∃ (v' : Reg) (S' : Stks) (bs' : List Bool),
      EB iMA (v, S) (60 + 20 * bs.length) (v', S') ∧
      KC v' v ∧
      vMg bs' = vMg bs + 1 ∧ bs'.length ≤ bs.length + 1 ∧
      S' (.wk w1) = eMg bs' ∧ S' (.wk w2) = [] ∧
      S' (.wk w3) = [] ∧ S' (.wk w4) = [] ∧
      (∀ k, k ≠ .wk w1 → k ≠ .wk w2 → k ≠ .wk w3 → k ≠ .wk w4 → S' k = S k) := by
  have hpush := ePu (K := CK) (Γ := CΓ) (.wk w2) (fun _ => Tok.b1) v S
  set S1 : Stks := update S (.wk w2) (.b1 :: S (.wk w2))
  have hS1b : S1 (.wk w2) = eMg [true] := by simp [S1, hMB, eMg, Tok.ofBool]
  obtain ⟨v2, S2, hadd, hkc2, hS2a, hS2b, hS2t, hS2r, hfr2⟩ :=
    aMgs w1 w2 w3 D D D D D D
      bs [true] v S1
      (by simp only [S1, update_of_ne (show (CK.wk w1) ≠ .wk w2 by decide), hMA]) hS1b
      (by simp only [S1, update_of_ne (show (CK.wk w3) ≠ .wk w2 by decide), hMR])
      (by simp only [S1, update_of_ne (show (CK.wk w4) ≠ .wk w2 by decide), hMT])
  set bs' := aML false bs [true]
  obtain ⟨v3, S3, hmv, hkc3, hS3r, hS3a, hS3t, hfr3⟩ :=
    mvMs w3 w1 D D D (eMg bs') v2 S2 hS2r hS2a hS2t
  have hlen : bs'.length ≤ bs.length + 1 := incMag_length_le bs
  have hev : vMg bs' = vMg bs + 1 := by
    have := evalMag_addMagList false bs [true]
    simp [bs', vMg] at this ⊢; omega
  refine ⟨v3, S3, bs',
    eM (eS hpush (eS hadd hmv)) (by simp [encodeMag_length]; omega),
    hkc3.trans hkc2, hev, hlen, hS3a,
    by rw [hfr3 (.wk w2) D D D, hS2b],
    hS3r, hS3t, fun k h1 h2 h3 h4 => by rw [hfr3 k h3 h1 h4, hfr2 k h1 h2 h3 h4]; simp [S1, h2]⟩
private def matOfBits {r : ℕ} (adj : Fin (r + 1) → Fin (r + 1) → Bool) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun i j =>
    if i = j then ((Finset.univ.filter fun k : Fin (r + 1) => adj i.castSucc k).card : ℤ)
    else if adj i.castSucc j.castSucc then -1 else 0
private lemma matOfBits_eq_lapMinor {r : ℕ} (G : SimpleGraph (Fin (r + 1))) [DecidableRel G.Adj] :
    matOfBits (fun i j => decide (G.Adj i j)) = lapMinor G := by
  ext i j
  simp only [matOfBits, lapMinor, Matrix.of_apply, decide_eq_true_eq]
  split_ifs with h
  · congr 2
    ext k; simp [SimpleGraph.mem_neighborFinset]
  · rfl
  · rfl
private def emitNegOrZero : CProg :=
  .ite (fun v => v.bit) (pZN1 w15) (pZ0 w15)
private lemma emitNegOrZero_spec (b : Bool) (d0 : List Tok) (v : Reg) (S : Stks)
    (hb : v.bit = b) (hM2 : S (.wk w15) = d0) :
    ∃ (v' : Reg) (S' : Stks) (z : Bool × List Bool),
      EB emitNegOrZero (v, S) 4 (v', S') ∧
      KC v' v ∧
      vZ z = (if b then -1 else 0) ∧ z.2.length ≤ 1 ∧
      S' (.wk w15) = eZ z ++ [.sep] ++ d0 ∧
      (∀ k, k ≠ .wk w15 → S' k = S k) := by
  cases b with
  | true =>
    obtain ⟨v1, S1, hp, hkc, hS1, hfr⟩ := pZN1s w15 d0 v S hM2
    exact ⟨v1, S1, (true, [true]), eIT hb hp, hkc,
      by simp [vZ, vMg], by simp, hS1, hfr⟩
  | false =>
    obtain ⟨v1, S1, hp, hkc, hS1, hfr⟩ := pZ0s w15 d0 v S hM2
    exact ⟨v1, S1, (false, []), eM (eIF hb hp) (by omega), hkc,
      by simp [vZ, vMg], by simp, hS1, hfr⟩
private def eOD (wCnt wCnt2 : WK) : CProg :=
  .seq (pkNE wCnt)
  (.seq (.while (fun v => v.flag)
          (.seq (.pop (.wk wCnt) (fun v _ => v))
          (.seq (.push (.wk wCnt2) (fun _ => .sep))
          (.seq (.pop (.wk w23) (fun v o => { v with bit := (o.getD .b0).toBool }))
          (.seq emitNegOrZero
                (pkNE wCnt))))))
        (rvT wCnt2 wCnt))
private lemma eODs (wCnt wCnt2 : WK)
    (h12 : wCnt ≠ wCnt2) (h1r : wCnt ≠ w23) (h2r : wCnt2 ≠ w23)
    (h1m : wCnt ≠ w15) (h2m : wCnt2 ≠ w15)
    (bs : List Bool) (restRT : List Tok) (doneM : List (Bool × List Bool)) (v : Reg) (S : Stks)
    (hC1 : S (.wk wCnt) = List.replicate bs.length .sep) (hC2 : S (.wk wCnt2) = [])
    (hRT : S (.wk w23) = eMg bs ++ restRT)
    (hM2 : S (.wk w15) = eZL doneM) :
    ∃ (v' : Reg) (S' : Stks) (zs : List (Bool × List Bool)),
      EB (eOD wCnt wCnt2) (v, S) (4 + 13 * bs.length) (v', S') ∧
      KC v' v ∧
      zs.length = bs.length ∧ (∀ z ∈ zs, z.2.length ≤ 1) ∧
      zs.map vZ = (bs.map fun b => if b then (-1 : ℤ) else 0).reverse ∧
      S' (.wk wCnt) = List.replicate bs.length .sep ∧ S' (.wk wCnt2) = [] ∧
      S' (.wk w23) = restRT ∧ S' (.wk w15) = eZL (zs ++ doneM) ∧
      (∀ k, k ≠ .wk w23 → k ≠ .wk w15 → S' k = S k) := by
  have hk12 : (CK.wk wCnt) ≠ CK.wk wCnt2 := fun h => h12 (wi h)
  have hk1r : (CK.wk wCnt) ≠ CK.wk w23 := fun h => h1r (wi h)
  have hk2r : (CK.wk wCnt2) ≠ CK.wk w23 := fun h => h2r (wi h)
  have hk1m : (CK.wk wCnt) ≠ CK.wk w15 := fun h => h1m (wi h)
  have hk2m : (CK.wk wCnt2) ≠ CK.wk w15 := fun h => h2m (wi h)
  have hloop : ∀ (rem : List Bool) (k2 : ℕ) (acc : List (Bool × List Bool)) (v : Reg) (S : Stks),
      S (.wk wCnt) = List.replicate rem.length .sep → S (.wk wCnt2) = List.replicate k2 .sep →
      S (.wk w23) = eMg rem ++ restRT → S (.wk w15) = eZL acc →
      v.flag = rem.isEmpty.not →
      ∃ (v' : Reg) (S' : Stks) (zs : List (Bool × List Bool)),
        EB (.while (fun v => v.flag)
            (.seq (.pop (.wk wCnt) (fun v _ => v))
            (.seq (.push (.wk wCnt2) (fun _ => .sep))
            (.seq (.pop (.wk w23) (fun v o => { v with bit := (o.getD .b0).toBool }))
            (.seq emitNegOrZero (pkNE wCnt)))))) (v, S) (1 + 9 * rem.length) (v', S') ∧
        KC v' v ∧ zs.length = rem.length ∧ (∀ z ∈ zs, z.2.length ≤ 1) ∧
        zs.map vZ = (rem.map fun b => if b then (-1 : ℤ) else 0).reverse ∧
        S' (.wk wCnt) = [] ∧ S' (.wk wCnt2) = List.replicate (rem.length + k2) .sep ∧
        S' (.wk w23) = restRT ∧ S' (.wk w15) = eZL (zs ++ acc) ∧
        (∀ k, k ≠ .wk wCnt → k ≠ .wk wCnt2 → k ≠ .wk w23 → k ≠ .wk w15 → S' k = S k) := by
    intro rem; induction rem with
    | nil =>
      intro k2 acc v S h1 h2 hR hM hfl
      exact ⟨v, S, [], eM (eb_while_false (by simpa using hfl)) (by simp),
        KC.refl v, rfl, fun _ h => (List.not_mem_nil h).elim, by simp,
        by simpa using h1, by simpa using h2, by simpa [eMg] using hR, by simpa using hM,
        fun _ _ _ _ _ => rfl⟩
    | cons b rem' ih =>
      intro k2 acc v S h1 h2 hR hM hfl
      have hpop1 := ePo (K := CK) (Γ := CΓ) (.wk wCnt) (fun v _ => v) v S
      set S1 : Stks := update S (.wk wCnt) (S (.wk wCnt)).tail
      have hpush1 := ePu (K := CK) (Γ := CΓ) (.wk wCnt2) (fun _ => Tok.sep) v S1
      set S2 : Stks := update S1 (.wk wCnt2) (.sep :: S1 (.wk wCnt2))
      have hpop2 := ePo (K := CK) (Γ := CΓ) (.wk w23)
        (fun v o => { v with bit := (o.getD .b0).toBool }) v S2
      set v3 : Reg := { v with bit := ((S2 (.wk w23)).head?.getD .b0).toBool }
      set S3 : Stks := update S2 (.wk w23) (S2 (.wk w23)).tail
      have hS2rt : S2 (.wk w23) = Tok.ofBool b :: (eMg rem' ++ restRT) := by
        simp [S2, S1, hk2r.symm, hk1r.symm, hR, eMg]
      have hv3b : v3.bit = b := by simp [v3, hS2rt, Tok.toBool_ofBool]
      obtain ⟨v4, S4, z, hem, hkc4, hzVal, hzLen, hS4m, hfr4⟩ :=
        emitNegOrZero_spec b (eZL acc) v3 S3 hv3b
          (by simp [S3, S2, S1, show (CK.wk w15) ≠ .wk w23 by decide, hk2m.symm, hk1m.symm, hM])
      rw [← encodeZList_cons] at hS4m
      have hS4c1 : S4 (.wk wCnt) = List.replicate rem'.length .sep := by
        rw [hfr4 (.wk wCnt) hk1m]; simp [S3, S2, S1, hk1r, hk12, h1, List.replicate_succ]
      have hS4c2 : S4 (.wk wCnt2) = List.replicate (k2 + 1) .sep := by
        rw [hfr4 (.wk wCnt2) hk2m]; simp [S3, S2, S1, hk2r, hk12.symm, h2, List.replicate_succ]
      have hS4rt : S4 (.wk w23) = eMg rem' ++ restRT := by
        rw [hfr4 (.wk w23) D]; simp [S3, hS2rt]
      have hpk := ePk (K := CK) (Γ := CΓ) (.wk wCnt) (fun v o => { v with flag := o.isSome }) v4 S4
      set v5 : Reg := { v4 with flag := (S4 (.wk wCnt)).head?.isSome }
      have hv5fl : v5.flag = rem'.isEmpty.not := by simp only [v5, hS4c1]; cases rem' <;> simp [List.replicate_succ]
      obtain ⟨v6, S6, zs', hrest, hkc6, hlen', hB', hmap', hS6c1, hS6c2, hS6rt, hS6m, hfr6⟩ :=
        ih (k2 + 1) (z :: acc) v5 S4 hS4c1 hS4c2 hS4rt hS4m hv5fl
      have hbody := eS hpop1 (eS hpush1 (eS hpop2 (eS hem hpk)))
      refine ⟨v6, S6, zs' ++ [z], eM (eb_while_true (by simpa using hfl) hbody hrest) (by simp; omega),
        hkc6.trans hkc4, by simp [hlen'], fun w hw => by
          rcases List.mem_append.mp hw with h | h
          · exact hB' w h
          · simp only [List.mem_singleton] at h; subst h; exact hzLen,
        by simp [List.map_append, hmap', hzVal], hS6c1,
        by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hS6c2,
        hS6rt, by simpa [List.append_assoc] using hS6m,
        fun k ha hb hc hd => by rw [hfr6 k ha hb hc hd, hfr4 k hd]; simp [S3, S2, S1, ha, hb, hc]⟩
  have hpk0 := ePk (K := CK) (Γ := CΓ) (.wk wCnt) (fun v o => { v with flag := o.isSome }) v S
  set v0 : Reg := { v with flag := (S (.wk wCnt)).head?.isSome }
  have hv0fl : v0.flag = bs.isEmpty.not := by simp only [v0, hC1]; cases bs <;> simp [List.replicate_succ]
  obtain ⟨v1, S1, zs, hw, hkc1, hlen, hB, hmap, hS1c1, hS1c2, hS1rt, hS1m, hfr1⟩ :=
    hloop bs 0 doneM v0 S hC1 (by simpa using hC2) hRT hM2 hv0fl
  rw [Nat.add_zero] at hS1c2
  obtain ⟨v2, S2, hr, hkc2, _, hS2c2, hS2c1, hfr2⟩ :=
    rvTs wCnt2 wCnt h12.symm (List.replicate bs.length .sep) [] v1 S1 hS1c2 hS1c1
  rw [List.reverse_replicate, List.append_nil] at hS2c1
  refine ⟨v2, S2, zs, eM (eS hpk0 (eS hw hr)) (by simp; omega),
    hkc2.trans hkc1, hlen, hB, hmap, hS2c1, hS2c2,
    by rw [hfr2 (.wk w23) hk2r.symm hk1r.symm, hS1rt],
    by rw [hfr2 (.wk w15) hk2m.symm hk1m.symm, hS1m],
    fun k ha hb => ?_⟩
  by_cases hc1 : k = .wk wCnt
  · subst hc1; rw [hS2c1, hC1]
  · by_cases hc2 : k = .wk wCnt2
    · subst hc2; rw [hS2c2, hC2]
    · rw [hfr2 k hc2 hc1, hfr1 k hc1 hc2 ha hb]
private def sAR : CProg :=
  .seq (pkNE w40)
  (.seq (.while (fun v => v.flag)
          (.seq (.pop (.wk w40) (fun v _ => v))
          (.seq (.push (.wk w41) (fun _ => .sep))
          (.seq (.pop (.wk w30) (fun v o => { v with bit := (o.getD .b0).toBool }))
          (.seq (.push (.wk w24) (fun v => Tok.ofBool v.bit))
          (.seq (.ite (fun v => v.bit) iMA .nop)
                (pkNE w40)))))))
  (.seq (rvT w41 w40)
  (.seq (.pop (.wk w30) (fun v o => { v with bit := (o.getD .b0).toBool }))
  (.seq (.ite (fun v => v.bit) iMA .nop)
        (rvT w24 w23)))))
private lemma sARs {r : ℕ} (rowFirst : List Bool) (lastBit : Bool) (restAdj : List Tok)
    (v : Reg) (S : Stks) (hlen : rowFirst.length = r)
    (hCC : S (.wk w40) = List.replicate r .sep) (hCC2 : S (.wk w41) = [])
    (hAdj : S (.wk w30) = eMg rowFirst ++ [Tok.ofBool lastBit] ++ restAdj)
    (hRT : S (.wk w23) = []) (hRT2 : S (.wk w24) = [])
    (hMA : S (.wk w1) = []) (hMB : S (.wk w2) = [])
    (hMR : S (.wk w3) = []) (hMT : S (.wk w4) = []) :
    ∃ (v' : Reg) (S' : Stks) (degBs : List Bool),
      EB sAR (v, S) (100 + 50 * (r + 1) ^ 2) (v', S') ∧
      KC v' v ∧
      vMg degBs = (rowFirst.countP id) + (if lastBit then 1 else 0) ∧
      degBs.length ≤ r + 1 ∧
      S' (.wk w30) = restAdj ∧ S' (.wk w23) = eMg rowFirst ∧
      S' (.wk w1) = eMg degBs ∧
      S' (.wk w40) = List.replicate r .sep ∧ S' (.wk w41) = [] ∧
      S' (.wk w24) = [] ∧ S' (.wk w2) = [] ∧ S' (.wk w3) = [] ∧ S' (.wk w4) = [] ∧
      (∀ k, k ≠ .wk w30 → k ≠ .wk w23 → k ≠ .wk w1 → S' k = S k) := by
  have hloop : ∀ (rem : List Bool) (k2 : ℕ) (accRT : List Tok) (curMA : List Bool) (v : Reg) (S : Stks),
      curMA.length ≤ k2 → rem.length + k2 = r →
      S (.wk w40) = List.replicate rem.length .sep → S (.wk w41) = List.replicate k2 .sep →
      S (.wk w30) = eMg rem ++ [Tok.ofBool lastBit] ++ restAdj →
      S (.wk w24) = accRT → S (.wk w1) = eMg curMA →
      S (.wk w2) = [] → S (.wk w3) = [] → S (.wk w4) = [] →
      v.flag = rem.isEmpty.not →
      ∃ (v' : Reg) (S' : Stks) (ma' : List Bool),
        EB (.while (fun v => v.flag)
            (.seq (.pop (.wk w40) (fun v _ => v))
            (.seq (.push (.wk w41) (fun _ => .sep))
            (.seq (.pop (.wk w30) (fun v o => { v with bit := (o.getD .b0).toBool }))
            (.seq (.push (.wk w24) (fun v => Tok.ofBool v.bit))
            (.seq (.ite (fun v => v.bit) iMA .nop) (pkNE w40)))))))
          (v, S) (1 + rem.length * (70 + 20 * r)) (v', S') ∧
        KC v' v ∧ vMg ma' = vMg curMA + rem.countP id ∧ ma'.length ≤ r ∧
        S' (.wk w40) = [] ∧ S' (.wk w41) = List.replicate r .sep ∧
        S' (.wk w30) = Tok.ofBool lastBit :: restAdj ∧
        S' (.wk w24) = (eMg rem).reverse ++ accRT ∧
        S' (.wk w1) = eMg ma' ∧ S' (.wk w2) = [] ∧
        S' (.wk w3) = [] ∧ S' (.wk w4) = [] ∧
        (∀ k, k ≠ .wk w40 → k ≠ .wk w41 → k ≠ .wk w30 →
              k ≠ .wk w24 → k ≠ .wk w1 → S' k = S k) := by
    intro rem; induction rem with
    | nil =>
      intro k2 accRT curMA v S hlenMA hsum hC1 hC2 hA hR2 hMa hMb hMr hMt hfl
      exact ⟨v, S, curMA, eM (eb_while_false (by simpa using hfl)) (by simp),
        KC.refl v, by simp, by simp at hsum; omega, by simpa using hC1,
        by simp at hsum; simpa [hsum] using hC2, by simpa [eMg] using hA,
        by simpa [eMg] using hR2, hMa, hMb, hMr, hMt, fun _ _ _ _ _ _ => rfl⟩
    | cons b rem' ih =>
      intro k2 accRT curMA v S hlenMA hsum hC1 hC2 hA hR2 hMa hMb hMr hMt hfl
      have hpop1 := ePo (K := CK) (Γ := CΓ) (.wk w40) (fun v _ => v) v S
      set S1 : Stks := update S (.wk w40) (S (.wk w40)).tail
      have hpush1 := ePu (K := CK) (Γ := CΓ) (.wk w41) (fun _ => Tok.sep) v S1
      set S2 : Stks := update S1 (.wk w41) (.sep :: S1 (.wk w41))
      have hpop2 := ePo (K := CK) (Γ := CΓ) (.wk w30)
        (fun v o => { v with bit := (o.getD .b0).toBool }) v S2
      set v3 : Reg := { v with bit := ((S2 (.wk w30)).head?.getD .b0).toBool }
      set S3 : Stks := update S2 (.wk w30) (S2 (.wk w30)).tail
      have hS2a : S2 (.wk w30) = Tok.ofBool b :: (eMg rem' ++ [Tok.ofBool lastBit] ++ restAdj) := by
        simp only [S2, S1, update_of_ne (show (CK.wk w30) ≠ .wk w41 by decide),
          update_of_ne (show (CK.wk w30) ≠ .wk w40 by decide), hA, eMg, List.map_cons,
          List.cons_append]
      have hv3b : v3.bit = b := by simp [v3, hS2a, Tok.toBool_ofBool]
      have hpush2 := ePu (K := CK) (Γ := CΓ) (.wk w24) (fun v => Tok.ofBool v.bit) v3 S3
      set S4 : Stks := update S3 (.wk w24) (Tok.ofBool v3.bit :: S3 (.wk w24))
      have hS4_o : ∀ k, k ≠ .wk w40 → k ≠ .wk w41 → k ≠ .wk w30 → k ≠ .wk w24 → S4 k = S k := by
        intro k h1 h2 h3 h4; simp [S4, S3, S2, S1, h1, h2, h3, h4]
      have hinc : ∃ (v5 : Reg) (S5 : Stks) (ma1 : List Bool),
          EB (.ite (fun v => v.bit) iMA .nop) (v3, S4) (61 + 20 * curMA.length) (v5, S5) ∧
          KC v5 v3 ∧ vMg ma1 = vMg curMA + (if b then 1 else 0) ∧
          ma1.length ≤ curMA.length + 1 ∧
          S5 (.wk w1) = eMg ma1 ∧ S5 (.wk w2) = [] ∧ S5 (.wk w3) = [] ∧ S5 (.wk w4) = [] ∧
          (∀ k, k ≠ .wk w1 → k ≠ .wk w2 → k ≠ .wk w3 → k ≠ .wk w4 → S5 k = S4 k) := by
        cases b with
        | true =>
          obtain ⟨v5, S5, ma1, hi, hkc5, hev, hln, h5a, h5b, h5r, h5t, hfr5⟩ :=
            iMAs curMA v3 S4
              (by rw [hS4_o (.wk w1) D D D D, hMa])
              (by rw [hS4_o (.wk w2) D D D D, hMb])
              (by rw [hS4_o (.wk w3) D D D D, hMr])
              (by rw [hS4_o (.wk w4) D D D D, hMt])
          exact ⟨v5, S5, ma1, eM (eIT hv3b hi) (by omega), hkc5, by simpa using hev, hln, h5a, h5b, h5r, h5t, hfr5⟩
        | false =>
          exact ⟨v3, S4, curMA, eM (eIF hv3b (eNp v3 S4)) (by omega),
            KC.refl v3, by simp, by omega,
            by rw [hS4_o (.wk w1) D D D D, hMa],
            by rw [hS4_o (.wk w2) D D D D, hMb],
            by rw [hS4_o (.wk w3) D D D D, hMr],
            by rw [hS4_o (.wk w4) D D D D, hMt],
            fun _ _ _ _ _ => rfl⟩
      obtain ⟨v5, S5, ma1, hite, hkc5, hev1, hln1, hS5a, hS5b, hS5r, hS5t, hfr5⟩ := hinc
      have hS5c1 : S5 (.wk w40) = List.replicate rem'.length .sep := by
        rw [hfr5 (.wk w40) D D D D]
        simp only [S4, S3, S2, S1, update_of_ne (show (CK.wk w40) ≠ .wk w24 by decide),
          update_of_ne (show (CK.wk w40) ≠ .wk w30 by decide),
          update_of_ne (show (CK.wk w40) ≠ .wk w41 by decide), update_self,
          hC1, List.length_cons, List.replicate_succ, List.tail_cons]
      have hS5c2 : S5 (.wk w41) = List.replicate (k2 + 1) .sep := by
        rw [hfr5 (.wk w41) D D D D]
        simp only [S4, S3, S2, S1, update_of_ne (show (CK.wk w41) ≠ .wk w24 by decide),
          update_of_ne (show (CK.wk w41) ≠ .wk w30 by decide), update_self,
          update_of_ne (show (CK.wk w41) ≠ .wk w40 by decide), hC2, List.replicate_succ]
      have hS5adj : S5 (.wk w30) = eMg rem' ++ [Tok.ofBool lastBit] ++ restAdj := by
        rw [hfr5 (.wk w30) D D D D]
        simp only [S4, S3, update_of_ne (show (CK.wk w30) ≠ .wk w24 by decide),
          update_self, hS2a, List.tail_cons]
      have hS5rt2 : S5 (.wk w24) = Tok.ofBool b :: accRT := by
        rw [hfr5 (.wk w24) D D D D]
        simp only [S4, S3, S2, S1, update_self,
          update_of_ne (show (CK.wk w24) ≠ .wk w30 by decide),
          update_of_ne (show (CK.wk w24) ≠ .wk w41 by decide),
          update_of_ne (show (CK.wk w24) ≠ .wk w40 by decide), hR2, hv3b]
      have hpk := ePk (K := CK) (Γ := CΓ) (.wk w40) (fun v o => { v with flag := o.isSome }) v5 S5
      set v6 : Reg := { v5 with flag := (S5 (.wk w40)).head?.isSome }
      have hv6fl : v6.flag = rem'.isEmpty.not := by simp only [v6, hS5c1]; cases rem' <;> simp [List.replicate_succ]
      obtain ⟨v7, S7, ma', hrest, hkc7, hev', hln', h7c1, h7c2, h7a, h7r2, h7ma, h7mb, h7mr, h7mt, hfr7⟩ :=
        ih (k2 + 1) (Tok.ofBool b :: accRT) ma1 v6 S5 (by omega) (by simp at hsum; omega)
          hS5c1 hS5c2 hS5adj hS5rt2 hS5a hS5b hS5r hS5t hv6fl
      have hbody := eS hpop1 (eS hpush1 (eS hpop2 (eS hpush2 (eS hite hpk))))
      have hst : 1 + (1 + (1 + (1 + (1 + (61 + 20 * curMA.length + 1))))) +
          (1 + rem'.length * (70 + 20 * r)) ≤ 1 + (b :: rem').length * (70 + 20 * r) := by
        have : curMA.length ≤ r := by simp at hsum; omega
        simp only [List.length_cons]; nlinarith
      refine ⟨v7, S7, ma', eM (eb_while_true (by simpa using hfl) hbody hrest) hst,
        hkc7.trans hkc5, ?_, hln', h7c1, h7c2, h7a,
        by simpa [eMg, List.reverse_cons, List.append_assoc] using h7r2,
        h7ma, h7mb, h7mr, h7mt, fun k h1 h2 h3 h4 h5 => ?_⟩
      · rw [hev', hev1, List.countP_cons]; cases b <;> (simp; try omega)
      · by_cases hmb : k = .wk w2
        · subst hmb; rw [h7mb, hMb]
        · by_cases hmr : k = .wk w3
          · subst hmr; rw [h7mr, hMr]
          · by_cases hmt : k = .wk w4
            · subst hmt; rw [h7mt, hMt]
            · rw [hfr7 k h1 h2 h3 h4 h5, hfr5 k h5 hmb hmr hmt, hS4_o k h1 h2 h3 h4]
  have hpk0 := ePk (K := CK) (Γ := CΓ) (.wk w40) (fun v o => { v with flag := o.isSome }) v S
  set v0 : Reg := { v with flag := (S (.wk w40)).head?.isSome }
  have hv0fl : v0.flag = rowFirst.isEmpty.not := by simp only [v0, hCC, ← hlen]; cases rowFirst <;> simp [List.replicate_succ]
  obtain ⟨v1, S1, ma1, hw, hkc1, hev1, hln1, h1c1, h1c2, h1adj, h1r2, h1ma, h1mb, h1mr, h1mt, hfr1⟩ :=
    hloop rowFirst 0 [] [] v0 S (by simp) (by simp [hlen])
      (by simpa [hlen] using hCC) (by simpa using hCC2) hAdj hRT2 (by simpa [eMg] using hMA) hMB hMR hMT hv0fl
  rw [List.append_nil] at h1r2
  obtain ⟨v2, S2, hrC, hkc2, _, h2c2, h2c1, hfr2⟩ :=
    rvTs w41 w40 D (List.replicate r .sep) [] v1 S1 h1c2 h1c1
  rw [List.reverse_replicate, List.append_nil] at h2c1
  have hpopL := ePo (K := CK) (Γ := CΓ) (.wk w30)
    (fun v o => { v with bit := (o.getD .b0).toBool }) v2 S2
  set v3 : Reg := { v2 with bit := ((S2 (.wk w30)).head?.getD .b0).toBool }
  set S3 : Stks := update S2 (.wk w30) (S2 (.wk w30)).tail
  have hS2adj : S2 (.wk w30) = Tok.ofBool lastBit :: restAdj := by
    rw [hfr2 (.wk w30) D D, h1adj]
  have hv3b : v3.bit = lastBit := by simp [v3, hS2adj, Tok.toBool_ofBool]
  have hS3adj : S3 (.wk w30) = restAdj := by simp [S3, hS2adj]
  have hincL : ∃ (v4 : Reg) (S4 : Stks) (degBs : List Bool),
      EB (.ite (fun v => v.bit) iMA .nop) (v3, S3) (61 + 20 * ma1.length) (v4, S4) ∧
      KC v4 v3 ∧ vMg degBs = vMg ma1 + (if lastBit then 1 else 0) ∧
      degBs.length ≤ ma1.length + 1 ∧
      S4 (.wk w1) = eMg degBs ∧ S4 (.wk w2) = [] ∧ S4 (.wk w3) = [] ∧ S4 (.wk w4) = [] ∧
      (∀ k, k ≠ .wk w1 → k ≠ .wk w2 → k ≠ .wk w3 → k ≠ .wk w4 → S4 k = S3 k) := by
    cases lastBit with
    | true =>
      obtain ⟨v4, S4, degBs, hi, hkc4, hev, hln, h4a, h4b, h4r, h4t, hfr4⟩ :=
        iMAs ma1 v3 S3
          (by simp only [S3, update_of_ne (show (CK.wk w1) ≠ .wk w30 by decide)]; rw [hfr2 (.wk w1) D D, h1ma])
          (by simp only [S3, update_of_ne (show (CK.wk w2) ≠ .wk w30 by decide)]; rw [hfr2 (.wk w2) D D, h1mb])
          (by simp only [S3, update_of_ne (show (CK.wk w3) ≠ .wk w30 by decide)]; rw [hfr2 (.wk w3) D D, h1mr])
          (by simp only [S3, update_of_ne (show (CK.wk w4) ≠ .wk w30 by decide)]; rw [hfr2 (.wk w4) D D, h1mt])
      exact ⟨v4, S4, degBs, eM (eIT hv3b hi) (by omega), hkc4, by simpa using hev, hln, h4a, h4b, h4r, h4t, hfr4⟩
    | false =>
      exact ⟨v3, S3, ma1, eM (eIF hv3b (eNp v3 S3)) (by omega),
        KC.refl v3, by simp, by omega,
        by simp only [S3, update_of_ne (show (CK.wk w1) ≠ .wk w30 by decide)]; rw [hfr2 (.wk w1) D D, h1ma],
        by simp only [S3, update_of_ne (show (CK.wk w2) ≠ .wk w30 by decide)]; rw [hfr2 (.wk w2) D D, h1mb],
        by simp only [S3, update_of_ne (show (CK.wk w3) ≠ .wk w30 by decide)]; rw [hfr2 (.wk w3) D D, h1mr],
        by simp only [S3, update_of_ne (show (CK.wk w4) ≠ .wk w30 by decide)]; rw [hfr2 (.wk w4) D D, h1mt],
        fun _ _ _ _ _ => rfl⟩
  obtain ⟨v4, S4, degBs, hiteL, hkc4, hevD, hlnD, h4ma, h4mb, h4mr, h4mt, hfr4⟩ := hincL
  obtain ⟨v5, S5, hrRT, hkc5, _, h5rt2, h5rt, hfr5⟩ :=
    rvTs w24 w23 D (eMg rowFirst).reverse [] v4 S4
      (by rw [hfr4 (.wk w24) D D D D]
          simp only [S3, update_of_ne (show (CK.wk w24) ≠ .wk w30 by decide)]
          rw [hfr2 (.wk w24) D D, h1r2])
      (by rw [hfr4 (.wk w23) D D D D]
          simp only [S3, update_of_ne (show (CK.wk w23) ≠ .wk w30 by decide)]
          rw [hfr2 (.wk w23) D D,
            hfr1 (.wk w23) D D D D D, hRT])
  rw [List.reverse_reverse, List.append_nil] at h5rt
  have hBnd : 1 + (1 + rowFirst.length * (70 + 20 * r) +
      (2 + 4 * (List.replicate r Tok.sep).length +
      (1 + (61 + 20 * ma1.length + (2 + 4 * (eMg rowFirst).reverse.length))))) ≤
      100 + 50 * (r + 1) ^ 2 := by
    simp only [List.length_replicate, List.length_reverse, encodeMag_length, hlen]
    nlinarith
  refine ⟨v5, S5, degBs,
    eM (eS hpk0 (eS hw (eS hrC (eS hpopL (eS hiteL hrRT))))) hBnd,
    hkc5.trans (hkc4.trans (hkc2.trans hkc1)),
    by simp [hevD, hev1, vMg], by omega,
    by rw [hfr5 (.wk w30) D D, hfr4 (.wk w30) D D D D, hS3adj],
    h5rt, by rw [hfr5 (.wk w1) D D, h4ma],
    by rw [hfr5 (.wk w40) D D, hfr4 (.wk w40) D D D D]; simp only [S3, update_of_ne (show (CK.wk w40) ≠ .wk w30 by decide), h2c1],
    by rw [hfr5 (.wk w41) D D, hfr4 (.wk w41) D D D D]; simp only [S3, update_of_ne (show (CK.wk w41) ≠ .wk w30 by decide), h2c2],
    h5rt2, by rw [hfr5 (.wk w2) D D, h4mb],
    by rw [hfr5 (.wk w3) D D, h4mr],
    by rw [hfr5 (.wk w4) D D, h4mt],
    fun k ha hb hc => ?_⟩
  by_cases hrt2 : k = .wk w24
  · subst hrt2; rw [h5rt2, hRT2]
  · rw [hfr5 k hrt2 hb]
    by_cases hmb : k = .wk w2
    · subst hmb; rw [h4mb, hMB]
    · by_cases hmr : k = .wk w3
      · subst hmr; rw [h4mr, hMR]
      · by_cases hmt : k = .wk w4
        · subst hmt; rw [h4mt, hMT]
        · rw [hfr4 k hc hmb hmr hmt]; simp only [S3, update_of_ne ha]
          by_cases hc1 : k = .wk w40
          · subst hc1; rw [h2c1, hCC]
          · by_cases hc2 : k = .wk w41
            · subst hc2; rw [h2c2, hCC2]
            · rw [hfr2 k hc2 hc1, hfr1 k hc1 hc2 ha hrt2 hc]
private def buildLapRow : CProg :=
  .seq sAR
  (.seq (eOD w36 w37)
  (.seq (.pop (.wk w23) (fun v _ => v))
  (.seq (pkZ w1 w15 (fun _ => false))
        (eOD w38 w39))))
private def bLM : CProg :=
  .seq (cpT w38 w40 w41)
  (.seq (pkNE w38)
  (.seq (.while (fun v => v.flag)
          (.seq (.pop (.wk w38) (fun v _ => v))
          (.seq buildLapRow
          (.seq (.push (.wk w36) (fun _ => .sep))
                (pkNE w38)))))
  (.seq (clrT w30)
  (.seq (clrT w40)
  (.seq (rvT w36 w38)
        (rvZL w15 w14))))))
private lemma bLMs {r : ℕ} (adj : Fin (r + 1) → Fin (r + 1) → Bool)
    (v : Reg) (S : Stks)
    (hCR : S (.wk w38) = List.replicate r .sep)
    (hAdj : S (.wk w30) = eMg
      (List.ofFn fun i : Fin (r + 1) => List.ofFn fun j : Fin (r + 1) => adj i j).flatten)
    (hPE : ∀ w : WK, w ≠ w32 → w ≠ w33 → w ≠ w38 → w ≠ w30 → S (.wk w) = []) :
    ∃ (v' : Reg) (S' : Stks) (matList : List (Bool × List Bool)),
      EB bLM (v, S) (100 + 120 * (r + 1) ^ 3) (v', S') ∧
      KC v' v ∧
      ZLM matList
        (List.ofFn fun i : Fin r => List.ofFn fun j : Fin r => matOfBits adj i j).flatten (r + 1) ∧
      S' (.wk w14) = eZL matList ∧
      S' (.wk w38) = List.replicate r .sep ∧
      S' (.wk w30) = [] ∧
      BSE S' ∧
      (∀ k, k ≠ .wk w14 → k ≠ .wk w30 → S' k = S k) := by
  let rowList : Fin (r + 1) → List Bool := fun i => List.ofFn fun j : Fin (r + 1) => adj i j
  let rowFirst : Fin r → List Bool := fun i => List.ofFn fun j : Fin r => adj i.castSucc j.castSucc
  have hrowSplit : ∀ i : Fin r, rowList i.castSucc = rowFirst i ++ [adj i.castSucc (Fin.last r)] := by
    intro i
    change List.ofFn (fun j : Fin (r + 1) => adj i.castSucc j) = _
    rw [List.ofFn_succ', List.concat_eq_append]
  have hgetCons : ∀ {α : Type} (x : α) (xs : List α) (m : ℕ) (hm : m < (x :: xs).length) (hpos : 0 < m),
      (x :: xs)[m]'hm = xs[m - 1]'(by simp at hm; omega) := by
    intro α x xs m hm hpos; cases m with | zero => omega | succ m' => rfl
  have hcountRow : ∀ i : Fin r,
      (rowFirst i).countP id + (if adj i.castSucc (Fin.last r) then 1 else 0) =
      (Finset.univ.filter fun k : Fin (r + 1) => adj i.castSucc k).card := by
    intro i
    have h1 : (rowList i.castSucc).countP id =
        (Finset.univ.filter fun k : Fin (r + 1) => adj i.castSucc k).card := by
      simp only [rowList]
      have hgen : ∀ (n : ℕ) (f : Fin n → Bool),
          (List.ofFn f).countP id = (Finset.univ.filter fun k : Fin n => f k = true).card := by
        intro n; induction n with
        | zero => intro f; simp
        | succ n ih =>
          intro f
          rw [List.ofFn_succ, List.countP_cons, ih (fun k => f k.succ), Fin.univ_succ, Finset.filter_cons]
          have hfm : ∀ g : Fin n ↪ Fin (n + 1), (Finset.univ.map g).filter (fun k => f k = true) =
              (Finset.univ.filter fun k : Fin n => f (g k) = true).map g := fun g => Finset.filter_map ..
          cases h0 : f 0
          · simp only [Bool.false_eq_true, ↓reduceIte, id_eq, add_zero, hfm, Finset.card_map]; rfl
          · simp only [↓reduceIte, id_eq, Finset.card_cons, hfm, Finset.card_map]; rfl
      simpa using hgen (r + 1) (adj i.castSucc)
    rw [← h1, hrowSplit i, List.countP_append, List.countP_singleton]
    cases adj i.castSucc (Fin.last r) <;> simp
  have hloop : ∀ (rem s : ℕ) (doneM : List (Bool × List Bool)) (v : Reg) (S : Stks)
      (hsum : s + rem = r),
      S (.wk w38) = List.replicate rem .sep → S (.wk w39) = [] →
      S (.wk w36) = List.replicate s .sep → S (.wk w37) = [] →
      S (.wk w40) = List.replicate r .sep → S (.wk w41) = [] →
      S (.wk w30) = eMg
        ((List.ofFn fun t : Fin rem => rowList ⟨s + t.val, by omega⟩).flatten ++ rowList (Fin.last r)) →
      S (.wk w23) = [] → S (.wk w24) = [] →
      S (.wk w15) = eZL doneM →
      S (.wk w1) = [] → S (.wk w2) = [] → S (.wk w3) = [] → S (.wk w4) = [] →
      v.flag = decide (0 < rem) →
      ∃ (v' : Reg) (S' : Stks) (addedM : List (Bool × List Bool)),
        EB (.while (fun v => v.flag)
            (.seq (.pop (.wk w38) (fun v _ => v))
            (.seq buildLapRow (.seq (.push (.wk w36) (fun _ => .sep)) (pkNE w38)))))
          (v, S) (1 + rem * (140 + 70 * (r + 1) ^ 2)) (v', S') ∧
        KC v' v ∧ addedM.length = rem * r ∧ (∀ z ∈ addedM, z.2.length ≤ r + 1) ∧
        addedM.map vZ =
          (List.ofFn fun t : Fin rem =>
            List.ofFn fun j : Fin r => matOfBits adj ⟨s + t.val, by omega⟩ j).flatten.reverse ∧
        S' (.wk w38) = [] ∧ S' (.wk w39) = [] ∧
        S' (.wk w36) = List.replicate r .sep ∧ S' (.wk w37) = [] ∧
        S' (.wk w40) = List.replicate r .sep ∧ S' (.wk w41) = [] ∧
        S' (.wk w30) = eMg (rowList (Fin.last r)) ∧
        S' (.wk w23) = [] ∧ S' (.wk w24) = [] ∧
        S' (.wk w15) = eZL (addedM ++ doneM) ∧
        S' (.wk w1) = [] ∧ S' (.wk w2) = [] ∧ S' (.wk w3) = [] ∧ S' (.wk w4) = [] ∧
        (∀ k, k ≠ .wk w38 → k ≠ .wk w36 → k ≠ .wk w30 → k ≠ .wk w15 → S' k = S k) := by
    intro rem; induction rem with
    | zero =>
      intro s doneM v S hsum hR hR2 hS1 hS2 hC hC2 hA hRt hRt2 hM2 hMa hMb hMr hMt hfl
      have hsr : s = r := by omega
      subst hsr
      exact ⟨v, S, [], eM (eb_while_false (by simpa using hfl)) (by simp),
        KC.refl v, by simp, fun _ h => (List.not_mem_nil h).elim, by simp,
        by simpa using hR, hR2, hS1, hS2, hC, hC2, by simpa using hA, hRt, hRt2,
        by simpa using hM2, hMa, hMb, hMr, hMt, fun _ _ _ _ _ => rfl⟩
    | succ rem' ih =>
      intro s doneM v S hsum hR hR2 hS1 hS2 hC hC2 hA hRt hRt2 hM2 hMa hMb hMr hMt hfl
      let iFin : Fin r := ⟨s, by omega⟩
      have hpop := ePo (K := CK) (Γ := CΓ) (.wk w38) (fun v _ => v) v S
      set S1 : Stks := update S (.wk w38) (S (.wk w38)).tail
      have hS1r : S1 (.wk w38) = List.replicate rem' .sep := by simp [S1, hR, List.replicate_succ]
      have hS1_o : ∀ k, k ≠ .wk w38 → S1 k = S k := fun k hk => update_of_ne hk _ _
      have hS1adj : S1 (.wk w30) = eMg (rowFirst iFin) ++ [Tok.ofBool (adj iFin.castSucc (Fin.last r))] ++
          eMg ((List.ofFn fun t : Fin rem' => rowList ⟨s + 1 + t.val, by omega⟩).flatten ++ rowList (Fin.last r)) := by
        rw [hS1_o (.wk w30) D, hA, List.ofFn_succ]
        simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ, List.flatten_cons, List.append_assoc,
          show (⟨s, by omega⟩ : Fin (r + 1)) = iFin.castSucc from rfl, hrowSplit iFin]
        simp [eMg, List.map_append, Nat.add_comm, Nat.add_left_comm]
      obtain ⟨v2, S2, degBs, hscan, hkc2, hevDeg, hlenDeg, h2adj, h2rt, h2ma,
              h2cc, h2cc2, h2rt2, h2mb, h2mr, h2mt, hfr2⟩ :=
        sARs (r := r) (rowFirst iFin) (adj iFin.castSucc (Fin.last r)) _ v S1 (by simp [rowFirst])
          (by rw [hS1_o (.wk w40) D, hC]) (by rw [hS1_o (.wk w41) D, hC2])
          hS1adj (by rw [hS1_o (.wk w23) D, hRt]) (by rw [hS1_o (.wk w24) D, hRt2])
          (by rw [hS1_o (.wk w1) D, hMa]) (by rw [hS1_o (.wk w2) D, hMb])
          (by rw [hS1_o (.wk w3) D, hMr]) (by rw [hS1_o (.wk w4) D, hMt])
      let prefB : List Bool := List.ofFn fun j : Fin s => adj iFin.castSucc ⟨j.val, by omega⟩
      let suffB : List Bool := List.ofFn fun j : Fin rem' => adj iFin.castSucc ⟨s + 1 + j.val, by omega⟩
      have hrf_eq : rowFirst iFin = prefB ++ adj iFin.castSucc iFin.castSucc :: suffB := by
        apply List.ext_getElem (by simp [rowFirst, prefB, suffB]; omega)
        intro j hj1 hj2
        simp only [rowFirst, List.getElem_ofFn]
        by_cases hjs : j < s
        · rw [List.getElem_append_left (by simp [prefB, hjs])]; simp [prefB]
        · rw [List.getElem_append_right (by simp [prefB]; omega)]
          simp only [prefB, List.length_ofFn]
          by_cases hjeq : j = s
          · subst hjeq; simp [iFin]
          · rw [hgetCons _ _ (j - s) _ (by omega)]
            simp only [suffB, List.getElem_ofFn]
            congr 1; ext; dsimp; omega
      have h2rt' : S2 (.wk w23) = eMg prefB ++ (Tok.ofBool (adj iFin.castSucc iFin.castSucc) :: eMg suffB) := by
        rw [h2rt, hrf_eq]; simp [eMg, List.map_append]
      obtain ⟨v3, S3, zPref, hem1, hkc3, hlenP, hBP, hmapP, h3cs, h3cs2, h3rt, h3m2, hfr3⟩ :=
        eODs w36 w37 D D D D D
          prefB (Tok.ofBool (adj iFin.castSucc iFin.castSucc) :: eMg suffB) doneM v2 S2
          (by rw [hfr2 (.wk w36) D D D, hS1_o (.wk w36) D, hS1]; simp [prefB])
          (by rw [hfr2 (.wk w37) D D D, hS1_o (.wk w37) D, hS2])
          h2rt' (by rw [hfr2 (.wk w15) D D D, hS1_o (.wk w15) D, hM2])
      have hpopD := ePo (K := CK) (Γ := CΓ) (.wk w23) (fun v _ => v) v3 S3
      set S4 : Stks := update S3 (.wk w23) (S3 (.wk w23)).tail
      have h4rt : S4 (.wk w23) = eMg suffB := by simp [S4, h3rt]
      obtain ⟨v5, S5, hpkD, hkc5, h5ma, h5mt, h5m2, hfr5⟩ :=
        pkZs w1 w15 (fun _ => false) D D D (fun _ _ _ => rfl)
          degBs (eZL (zPref ++ doneM)) v3 S4
          (by simp only [S4, update_of_ne (show (CK.wk w1) ≠ .wk w23 by decide)]; rw [hfr3 (.wk w1) D D, h2ma])
          (by simp only [S4, update_of_ne (show (CK.wk w15) ≠ .wk w23 by decide), h3m2])
          (by simp only [S4, update_of_ne (show (CK.wk w4) ≠ .wk w23 by decide)]; rw [hfr3 (.wk w4) D D, h2mt])
      rw [← encodeZList_cons] at h5m2
      obtain ⟨v6, S6, zSuff, hem2, hkc6, hlenSf, hBSf, hmapSf, h6cr, h6cr2, h6rt, h6m2, hfr6⟩ :=
        eODs w38 w39 D D D D D
          suffB [] ((false, degBs) :: zPref ++ doneM) v5 S5
          (by rw [hfr5 (.wk w38) D D D]
              simp only [S4, update_of_ne (show (CK.wk w38) ≠ .wk w23 by decide)]
              rw [hfr3 (.wk w38) D D, hfr2 (.wk w38) D D D, hS1r]
              simp [suffB])
          (by rw [hfr5 (.wk w39) D D D]
              simp only [S4, update_of_ne (show (CK.wk w39) ≠ .wk w23 by decide)]
              rw [hfr3 (.wk w39) D D, hfr2 (.wk w39) D D D, hS1_o (.wk w39) D, hR2])
          (by rw [hfr5 (.wk w23) D D D, h4rt, List.append_nil]) h5m2
      have hpushS := ePu (K := CK) (Γ := CΓ) (.wk w36) (fun _ => Tok.sep) v6 S6
      set S7 : Stks := update S6 (.wk w36) (.sep :: S6 (.wk w36))
      have h7cs : S7 (.wk w36) = List.replicate (s + 1) .sep := by
        simp only [S7, update_self]
        rw [hfr6 (.wk w36) D D, hfr5 (.wk w36) D D D]
        simp only [S4, update_of_ne (show (CK.wk w36) ≠ .wk w23 by decide), h3cs, prefB, List.length_ofFn, List.replicate_succ]
      have h7cr : S7 (.wk w38) = List.replicate rem' .sep := by
        simp only [S7, update_of_ne (show (CK.wk w38) ≠ .wk w36 by decide), h6cr, suffB, List.length_ofFn]
      have h7_from_S2 : ∀ k, k ≠ .wk w36 → k ≠ .wk w23 → k ≠ .wk w15 →
          k ≠ .wk w1 → k ≠ .wk w4 → S7 k = S2 k := by
        intro k h1 h2 h3 h4 h5
        simp only [S7, update_of_ne h1]
        rw [hfr6 k h2 h3, hfr5 k h4 h3 h5]
        simp only [S4, update_of_ne h2]
        exact hfr3 k h2 h3
      have hpk := ePk (K := CK) (Γ := CΓ) (.wk w38) (fun v o => { v with flag := o.isSome }) v6 S7
      set v7 : Reg := { v6 with flag := (S7 (.wk w38)).head?.isSome }
      have hv7fl : v7.flag = decide (0 < rem') := by simp only [v7, h7cr]; cases rem' <;> simp [List.replicate_succ]
      set rowZ : List (Bool × List Bool) := zSuff ++ (false, degBs) :: zPref
      have h7m2 : S7 (.wk w15) = eZL (rowZ ++ doneM) := by
        simp only [S7, update_of_ne (show (CK.wk w15) ≠ .wk w36 by decide), h6m2, rowZ, List.append_assoc]
      obtain ⟨v8, S8, addedTail, hrest, hkc8, hlenT, hBT, hmapT, h8cr, h8cr2, h8cs, h8cs2,
              h8cc, h8cc2, h8adj, h8rt, h8rt2, h8m2, h8ma, h8mb, h8mr, h8mt, hfr8⟩ :=
        ih (s + 1) (rowZ ++ doneM) v7 S7 (by omega) h7cr
          (by simp only [S7, update_of_ne (show (CK.wk w39) ≠ .wk w36 by decide), h6cr2])
          h7cs (by rw [h7_from_S2 (.wk w37) D D D D D,
            hfr2 (.wk w37) D D D, hS1_o (.wk w37) D, hS2])
          (by rw [h7_from_S2 (.wk w40) D D D D D, h2cc])
          (by rw [h7_from_S2 (.wk w41) D D D D D, h2cc2])
          (by rw [h7_from_S2 (.wk w30) D D D D D, h2adj])
          (by simp only [S7, update_of_ne (show (CK.wk w23) ≠ .wk w36 by decide), h6rt])
          (by rw [h7_from_S2 (.wk w24) D D D D D, h2rt2])
          h7m2
          (by simp only [S7, update_of_ne (show (CK.wk w1) ≠ .wk w36 by decide),
            hfr6 (.wk w1) D D, h5ma])
          (by rw [h7_from_S2 (.wk w2) D D D D D, h2mb])
          (by rw [h7_from_S2 (.wk w3) D D D D D, h2mr])
          (by simp only [S7, update_of_ne (show (CK.wk w4) ≠ .wk w36 by decide),
            hfr6 (.wk w4) D D, h5mt])
          hv7fl
      have hrowZ_map : rowZ.map vZ = (List.ofFn fun j : Fin r => matOfBits adj iFin j).reverse := by
        have hdiag : vZ (false, degBs) = matOfBits adj iFin iFin := by
          simp only [vZ, Bool.false_eq_true, ↓reduceIte, matOfBits, Matrix.of_apply, hevDeg, hcountRow iFin]
        have h1 : rowZ.map vZ =
            (suffB.map fun b => if b then (-1 : ℤ) else 0).reverse ++
            [matOfBits adj iFin iFin] ++
            (prefB.map fun b => if b then (-1 : ℤ) else 0).reverse := by
          simp only [rowZ, List.map_append, List.map_cons, hmapSf, hmapP, hdiag, List.append_assoc, List.singleton_append]
        rw [h1]
        have h2 : (List.ofFn fun j : Fin r => matOfBits adj iFin j) =
            (prefB.map fun b => if b then (-1 : ℤ) else 0) ++
            [matOfBits adj iFin iFin] ++
            (suffB.map fun b => if b then (-1 : ℤ) else 0) := by
          apply List.ext_getElem (by simp [prefB, suffB]; omega)
          intro j hj1 hj2
          simp only [List.getElem_ofFn, List.append_assoc, List.singleton_append]
          by_cases hjs : j < s
          · rw [List.getElem_append_left (by simp [prefB, hjs])]
            simp only [prefB, List.getElem_map, List.getElem_ofFn, matOfBits, Matrix.of_apply]
            have hne : iFin ≠ ⟨j, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp [iFin] at this; omega
            simp [hne]
          · rw [List.getElem_append_right (by simp [prefB]; omega)]
            simp only [prefB, List.length_map, List.length_ofFn]
            by_cases hjeq : j = s
            · subst hjeq; simp [iFin]
            · rw [hgetCons _ _ (j - s) _ (by omega)]
              simp only [suffB, List.getElem_map, List.getElem_ofFn,
                matOfBits, Matrix.of_apply]
              have hjr : j < r := by simpa using hj1
              have hne : iFin ≠ ⟨j, hjr⟩ := fun h => by have := congrArg Fin.val h; dsimp [iFin] at this; omega
              simp only [hne, ↓reduceIte]; congr 1; congr 1; congr 1; ext; dsimp; omega
        rw [h2]; simp [List.reverse_append, List.append_assoc]
      have hbody := eS hpop (eS (eS hscan (eS hem1 (eS hpopD (eS hpkD hem2))))
        (eS hpushS hpk))
      have hst : 1 + (1 + (100 + 50 * (r + 1) ^ 2 + (4 + 13 * prefB.length +
          (1 + (6 + 8 * degBs.length + (4 + 13 * suffB.length)))) + (1 + 1))) +
          (1 + rem' * (140 + 70 * (r + 1) ^ 2)) ≤ 1 + (rem' + 1) * (140 + 70 * (r + 1) ^ 2) := by
        simp only [prefB, suffB, List.length_ofFn]
        have : s + rem' + 1 = r := by omega
        nlinarith
      refine ⟨v8, S8, addedTail ++ rowZ, eM (eb_while_true (by simpa using hfl) hbody hrest) hst,
        hkc8.trans (hkc6.trans (hkc5.trans (hkc3.trans hkc2))),
        by simp [hlenT, rowZ, hlenSf, hlenP, prefB, suffB]; rw [Nat.succ_mul]; omega,
        fun z hz => by
          rcases List.mem_append.mp hz with h | h
          · exact hBT z h
          · rcases List.mem_append.mp h with h1 | h2
            · have := hBSf z h1; omega
            · rcases List.mem_cons.mp h2 with rfl | h3
              · exact hlenDeg
              · have := hBP z h3; omega,
        ?_, h8cr, h8cr2, h8cs, h8cs2, h8cc, h8cc2, h8adj, h8rt, h8rt2,
        by simpa [List.append_assoc] using h8m2, h8ma, h8mb, h8mr, h8mt,
        fun k h1 h2 h3 h4 => ?_⟩
      · rw [List.map_append, hmapT, hrowZ_map, List.ofFn_succ, List.flatten_cons, List.reverse_append]
        simp [iFin, Nat.add_comm, Nat.add_left_comm]
      · rw [hfr8 k h1 h2 h3 h4]
        by_cases hrt : k = .wk w23
        · subst hrt; simp only [S7, update_of_ne (show (CK.wk w23) ≠ .wk w36 by decide), h6rt, hRt]
        · by_cases hma : k = .wk w1
          · subst hma; simp only [S7, update_of_ne (show (CK.wk w1) ≠ .wk w36 by decide)]
            rw [hfr6 (.wk w1) D D, h5ma, hMa]
          · by_cases hmt : k = .wk w4
            · subst hmt; simp only [S7, update_of_ne (show (CK.wk w4) ≠ .wk w36 by decide)]
              rw [hfr6 (.wk w4) D D, h5mt, hMt]
            · rw [h7_from_S2 k h2 hrt h4 hma hmt, hfr2 k h3 hrt hma, hS1_o k h1]
  obtain ⟨v1, S1, hcp, hkc1, h1cr, h1cc, h1cc2, hfr1⟩ :=
    cpTs w38 w40 w41 D D D
      (List.replicate r .sep) [] v S hCR (hPE _ D D D D)
      (hPE _ D D D D)
  rw [List.append_nil] at h1cc
  have hpk0 := ePk (K := CK) (Γ := CΓ) (.wk w38) (fun v o => { v with flag := o.isSome }) v1 S1
  set v2 : Reg := { v1 with flag := (S1 (.wk w38)).head?.isSome }
  have hv2fl : v2.flag = decide (0 < r) := by simp only [v2, h1cr]; cases r <;> simp [List.replicate_succ]
  have hS1adj : S1 (.wk w30) = eMg
      ((List.ofFn fun t : Fin r => rowList ⟨0 + t.val, by omega⟩).flatten ++ rowList (Fin.last r)) := by
    rw [hfr1 (.wk w30) D D D, hAdj, List.ofFn_succ',
        List.concat_eq_append, List.flatten_append, List.flatten_singleton]
    congr 2; congr 1; ext t; simp only [rowList, Nat.zero_add]; rfl
  obtain ⟨v3, S3, addedM, hw, hkc3, hlenM, hBM, hmapM, h3cr, h3cr2, h3cs, h3cs2,
          h3cc, h3cc2, h3adj, h3rt, h3rt2, h3m2, h3ma, h3mb, h3mr, h3mt, hfr3⟩ :=
    hloop r 0 [] v2 S1 (by omega) h1cr
      (by rw [hfr1 (.wk w39) D D D, hPE _ D D D D])
      (by rw [hfr1 (.wk w36) D D D, hPE _ D D D D]; rfl)
      (by rw [hfr1 (.wk w37) D D D, hPE _ D D D D])
      h1cc h1cc2 hS1adj
      (by rw [hfr1 (.wk w23) D D D, hPE _ D D D D])
      (by rw [hfr1 (.wk w24) D D D, hPE _ D D D D])
      (by rw [hfr1 (.wk w15) D D D, hPE _ D D D D]; rfl)
      (by rw [hfr1 (.wk w1) D D D, hPE _ D D D D])
      (by rw [hfr1 (.wk w2) D D D, hPE _ D D D D])
      (by rw [hfr1 (.wk w3) D D D, hPE _ D D D D])
      (by rw [hfr1 (.wk w4) D D D, hPE _ D D D D])
      hv2fl
  rw [List.append_nil] at h3m2
  obtain ⟨v4, S4, hclrA, hkc4, h4adj, hfr4⟩ := clrTs w30 (eMg (rowList (Fin.last r))) v3 S3 h3adj
  obtain ⟨v5, S5, hclrC, hkc5, h5cc, hfr5⟩ :=
    clrTs w40 (List.replicate r .sep) v4 S4 (by rw [hfr4 (.wk w40) D, h3cc])
  obtain ⟨v6, S6, hrS, hkc6, _, h6cs, h6cr, hfr6⟩ :=
    rvTs w36 w38 D (List.replicate r .sep) [] v5 S5
      (by rw [hfr5 (.wk w36) D, hfr4 (.wk w36) D, h3cs])
      (by rw [hfr5 (.wk w38) D, hfr4 (.wk w38) D, h3cr])
  rw [List.reverse_replicate, List.append_nil] at h6cr
  obtain ⟨v7, S7, hrM, hkc7, h7m2, h7m, hfr7⟩ :=
    rvZLs w15 w14 D D D addedM (r + 1) [] v6 S6 hBM
      (by rw [hfr6 (.wk w15) D D, hfr5 (.wk w15) D, hfr4 (.wk w15) D, h3m2])
      (by rw [hfr6 (.wk w14) D D, hfr5 (.wk w14) D, hfr4 (.wk w14) D,
            hfr3 (.wk w14) D D D D,
            hfr1 (.wk w14) D D D, hPE _ D D D D])
  rw [List.append_nil] at h7m
  have hS7all : ∀ k, k ≠ .wk w14 → k ≠ .wk w30 → S7 k = S k := by
    intro k hkm hka
    by_cases hm2 : k = .wk w15
    · subst hm2; rw [h7m2, hPE _ D D D D]
    · rw [hfr7 k hm2 hkm]
      by_cases hcs : k = .wk w36
      · subst hcs; rw [h6cs, hPE _ D D D D]
      · by_cases hcr : k = .wk w38
        · subst hcr; rw [h6cr, hCR]
        · rw [hfr6 k hcs hcr]
          by_cases hcc : k = .wk w40
          · subst hcc; rw [h5cc, hPE _ D D D D]
          · rw [hfr5 k hcc, hfr4 k hka, hfr3 k hcr hcs hka hm2]
            by_cases hcc2 : k = .wk w41
            · subst hcc2; rw [h1cc2, hPE _ D D D D]
            · exact hfr1 k hcr hcc hcc2
  have hS7berk : BSE S7 := by
    have hpe7 : ∀ w : WK, w ≠ w32 → w ≠ w33 → w ≠ w14 → w ≠ w38 → S7 (.wk w) = [] := by
      intro w h1 h2 h3 h4
      by_cases ha : w = w30
      · subst ha; rw [hfr7 (.wk w30) D D, hfr6 (.wk w30) D D,
          hfr5 (.wk w30) D, h4adj]
      · rw [hS7all (.wk w) (fun h => h3 (wi h)) (fun h => ha (wi h))]
        exact hPE w h1 h2 h4 ha
    exact ⟨hpe7 _ D D D D,
      hpe7 _ D D D D, hpe7 _ D D D D,
      hpe7 _ D D D D, hpe7 _ D D D D,
      hpe7 _ D D D D, hpe7 _ D D D D,
      hpe7 _ D D D D, hpe7 _ D D D D,
      hpe7 _ D D D D, hpe7 _ D D D D,
      hpe7 _ D D D D, hpe7 _ D D D D,
      hpe7 _ D D D D, hpe7 _ D D D D,
      hpe7 _ D D D D, hpe7 _ D D D D,
      hpe7 _ D D D D, hpe7 _ D D D D,
      hpe7 _ D D D D, hpe7 _ D D D D,
      hpe7 _ D D D D, hpe7 _ D D D D,
      ⟨hpe7 _ D D D D, hpe7 _ D D D D,
       hpe7 _ D D D D, hpe7 _ D D D D,
       hpe7 _ D D D D, hpe7 _ D D D D,
       hpe7 _ D D D D, hpe7 _ D D D D,
       hpe7 _ D D D D, hpe7 _ D D D D,
       hpe7 _ D D D D, hpe7 _ D D D D⟩⟩
  have hBnd : 4 + 9 * (List.replicate r Tok.sep).length +
      (1 + (1 + r * (140 + 70 * (r + 1) ^ 2) +
      (2 + 3 * (eMg (rowList (Fin.last r))).length +
      (2 + 3 * (List.replicate r Tok.sep).length +
      (2 + 4 * (List.replicate r Tok.sep).length +
      (2 + addedM.length * (14 + 6 * (r + 1)))))))) ≤ 100 + 120 * (r + 1) ^ 3 := by
    simp only [List.length_replicate, encodeMag_length, hlenM, rowList, List.length_ofFn]
    have h1 : r * (r + 1) ^ 2 ≤ (r + 1) ^ 3 := by nlinarith
    have h2 : r * r * (r + 1) ≤ (r + 1) ^ 3 := by nlinarith
    have h3 : r * r ≤ (r + 1) ^ 3 := by nlinarith
    have h4 : r ≤ (r + 1) ^ 3 := by nlinarith
    nlinarith
  refine ⟨v7, S7, addedM.reverse,
    eM (eS hcp (eS hpk0 (eS hw (eS hclrA (eS hclrC (eS hrS hrM)))))) hBnd,
    hkc7.trans (hkc6.trans (hkc5.trans (hkc4.trans (hkc3.trans hkc1)))),
    ⟨by rw [List.map_reverse, hmapM, List.reverse_reverse]; simp,
     fun z hz => hBM z (List.mem_reverse.mp hz)⟩,
    h7m, by rw [hfr7 (.wk w38) D D, h6cr],
    by rw [hfr7 (.wk w30) D D, hfr6 (.wk w30) D D,
          hfr5 (.wk w30) D, h4adj],
    hS7berk, hS7all⟩
private def pOG (resDst : WK) : CProg :=
  .seq rUN
  (.seq (.ite (fun v => v.ok) rAM .nop)
        (.ite (fun v => v.ok)
          (.seq (.pop (.wk w34) (fun v o => { v with flag := o.isSome }))
                (.ite (fun v => v.flag)
                  (.seq (pkNE w34)
                        (.ite (fun v => v.flag)
                          (.seq (rvT w34 w38)
                          (.seq bLM
                          (.seq bDP
                          (.seq (mvZ1 w11 resDst)
                                (clrT w14)))))
                          (.seq (clrT w30) (pZ1 resDst))))
                  (pZ0 resDst)))
          (.seq (clrT w34) (clrT w30))))
private def pOB (L : ℕ) : ℕ :=
  2000 + 110000 * (L + 2) ^ 10
private lemma parseOne_z_bound (r L : ℕ) (hr : r ≤ L) :
    1 + r * ((r + 1) * (r + 1 + r) + r + 2) ≤ 3 * (L + 2) ^ 3 := by
  have hM : 2 ≤ L + 2 := by omega
  have hrM : r + 1 ≤ L + 2 := by omega
  have h1 : (r + 1) * (r + 1 + r) ≤ (L + 2) * (2 * (L + 2)) := Nat.mul_le_mul hrM (by omega)
  have h2 : (L + 2) * (2 * (L + 2)) = 2 * (L + 2) ^ 2 := by ring
  have h3 : L + 2 ≤ (L + 2) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
  have h4 : (r + 1) * (r + 1 + r) + r + 2 ≤ 3 * (L + 2) ^ 2 := by linarith
  have h5 : 1 ≤ 3 * (L + 2) ^ 2 := by have := Nat.one_le_pow 2 (L + 2) (by omega); linarith
  calc 1 + r * ((r + 1) * (r + 1 + r) + r + 2)
      ≤ 3 * (L + 2) ^ 2 + r * (3 * (L + 2) ^ 2) := Nat.add_le_add h5 (Nat.mul_le_mul_left r h4)
    _ = (r + 1) * (3 * (L + 2) ^ 2) := by ring
    _ ≤ (L + 2) * (3 * (L + 2) ^ 2) := Nat.mul_le_mul_right _ hrM
    _ = 3 * (L + 2) ^ 3 := by ring
private lemma parseOne_det_bound (r L : ℕ) (hr : r ≤ L) :
    let Bdet := 1 + r * ((r + 1) * (r + 1 + r) + r + 2)
    (7 + 4 * L) + ((1 + (20 + 25 * (r + 1 + 1) ^ 2)) +
      (1 + (1 + (1 + (1 + (1 + (2 + 4 * r + (100 + 120 * (r + 1) ^ 3 +
      (1000 + (r + 1) ^ 4 * (3500 + 2000 * (Bdet + (r + 1) * (r + 1 + r) + r + 4) ^ 2) +
      (12 + 6 * Bdet + (2 + 3 * (r * r * (r + 1 + 2))))))))))))) ≤ pOB L := by
  intro Bdet
  have hM : 2 ≤ L + 2 := by omega
  have hrM : r + 1 ≤ L + 2 := by omega
  have hQuad : (r + 1) * (r + 1 + r) ≤ 2 * (L + 2) ^ 2 := by
    calc (r + 1) * (r + 1 + r) ≤ (L + 2) * (2 * (L + 2)) := Nat.mul_le_mul hrM (by omega)
      _ = 2 * (L + 2) ^ 2 := by ring
  have hM1le2 : L + 2 ≤ (L + 2) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
  have hM2le3 : (L + 2) ^ 2 ≤ (L + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hBdet : Bdet ≤ 3 * (L + 2) ^ 3 := parseOne_z_bound r L hr
  have hInner : Bdet + (r + 1) * (r + 1 + r) + r + 4 ≤ 7 * (L + 2) ^ 3 := by
    have hr4 : r + 4 ≤ 2 * (L + 2) := by omega
    linarith
  have hSq : (Bdet + (r + 1) * (r + 1 + r) + r + 4) ^ 2 ≤ 49 * (L + 2) ^ 6 := by
    calc (Bdet + (r + 1) * (r + 1 + r) + r + 4) ^ 2 ≤ (7 * (L + 2) ^ 3) ^ 2 := Nat.pow_le_pow_left hInner 2
      _ = 49 * (L + 2) ^ 6 := by ring
  have hr4 : (r + 1) ^ 4 ≤ (L + 2) ^ 4 := Nat.pow_le_pow_left hrM 4
  have hMain : (r + 1) ^ 4 * (3500 + 2000 * (Bdet + (r + 1) * (r + 1 + r) + r + 4) ^ 2) ≤
      102000 * (L + 2) ^ 10 := by
    have h1 : 3500 + 2000 * (Bdet + (r + 1) * (r + 1 + r) + r + 4) ^ 2 ≤ 102000 * (L + 2) ^ 6 := by
      have : 1 ≤ (L + 2) ^ 6 := Nat.one_le_pow 6 (L + 2) (by omega)
      linarith
    calc (r + 1) ^ 4 * (3500 + 2000 * (Bdet + (r + 1) * (r + 1 + r) + r + 4) ^ 2)
        ≤ (L + 2) ^ 4 * (102000 * (L + 2) ^ 6) := Nat.mul_le_mul hr4 h1
      _ = 102000 * (L + 2) ^ 10 := by ring
  have hM3 : (L + 2) ^ 3 ≤ (L + 2) ^ 10 := Nat.pow_le_pow_right (by omega) (by omega)
  have hM2 : (L + 2) ^ 2 ≤ (L + 2) ^ 10 := Nat.pow_le_pow_right (by omega) (by omega)
  have hM1 : L + 2 ≤ (L + 2) ^ 10 := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ L + 2) (by omega : 1 ≤ 10)
  have hRR : r * r * (r + 1 + 2) ≤ 2 * (L + 2) ^ 3 := by
    have ha : r * r ≤ (L + 2) * (L + 2) := Nat.mul_le_mul (by omega) (by omega)
    have hb : r + 1 + 2 ≤ 2 * (L + 2) := by omega
    calc r * r * (r + 1 + 2) ≤ ((L + 2) * (L + 2)) * (2 * (L + 2)) := Nat.mul_le_mul ha hb
      _ = 2 * (L + 2) ^ 3 := by ring
  have h25 : 25 * (r + 1 + 1) ^ 2 ≤ 100 * (L + 2) ^ 2 := by
    calc 25 * (r + 1 + 1) ^ 2 ≤ 25 * (2 * (L + 2)) ^ 2 := Nat.mul_le_mul_left 25 (Nat.pow_le_pow_left (by omega) 2)
      _ = 100 * (L + 2) ^ 2 := by ring
  have h120 : 120 * (r + 1) ^ 3 ≤ 120 * (L + 2) ^ 3 := Nat.mul_le_mul_left 120 (Nat.pow_le_pow_left hrM 3)
  dsimp only [pOB]
  linarith
private lemma flatten_ofFn_length (a b : ℕ) (f : Fin a → Fin b → Bool) :
    (List.ofFn fun i : Fin a => List.ofFn fun j : Fin b => f i j).flatten.length = a * b := by
  rw [List.length_flatten, List.map_ofFn]
  simp only [List.sum_ofFn, Function.comp_apply, List.length_ofFn, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
private lemma flatten_ofFn_getElem? (a b : ℕ) (f : Fin a → Fin b → Bool) (k : ℕ) (hk : k < a * b) :
    (List.ofFn fun i : Fin a => List.ofFn fun j : Fin b => f i j).flatten[k]? =
    some (f ⟨k / b, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
            ⟨k % b, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun hb => by simp [hb] at hk))⟩) := by
  induction a generalizing k with
  | zero => simp at hk
  | succ a ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    by_cases hkb : k < b
    · rw [List.getElem?_append_left (by simp [hkb]), List.getElem?_ofFn, dif_pos hkb]
      have hd0 : k / b = 0 := Nat.div_eq_of_lt hkb
      have hm0 : k % b = k := Nat.mod_eq_of_lt hkb
      congr 1; congr 1 <;> ext <;> simp [hd0, hm0]
    · rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_ofFn]
      have hk' : k - b < a * b := by rw [Nat.succ_mul] at hk; omega
      rw [ih (fun i j => f i.succ j) (k - b) hk']
      have hbpos : 0 < b := Nat.pos_of_ne_zero (fun hb => by simp [hb] at hk)
      have hd : (k - b) / b + 1 = k / b := (Nat.div_eq_sub_div hbpos (by omega)).symm
      have hm : (k - b) % b = k % b := (Nat.mod_eq_sub_mod (by omega)).symm
      congr 1; congr 1 <;> ext <;> simp [hd, hm]
private lemma parseOneDetSub_spec (resDst : WK) (hRes : resDst = w32 ∨ resDst = w33)
    (r : ℕ) (flatB : List Bool) (hflatLen : flatB.length = (r + 1) * (r + 1)) (v4 : Reg) (S3 : Stks)
    (hS3n : S3 (.wk w34) = List.replicate r .sep) (hS3a : S3 (.wk w30) = eMg flatB)
    (hS3r : S3 (.wk resDst) = [])
    (hPE3 : ∀ w : WK, w ≠ w32 → w ≠ w33 → w ≠ w34 → w ≠ w30 → S3 (.wk w) = []) :
    let Bdet := 1 + r * ((r + 1) * (r + 1 + r) + r + 2)
    let adj : Fin (r + 1) → Fin (r + 1) → Bool := fun i j =>
      flatB[i.val * (r + 1) + j.val]'(by rw [hflatLen]; have := i.isLt; have := j.isLt; nlinarith)
    ∃ (v9 : Reg) (S9 : Stks) (zDet : Bool × List Bool),
      EB (.seq (rvT w34 w38) (.seq bLM (.seq bDP
          (.seq (mvZ1 w11 resDst) (clrT w14))))) (v4, S3)
        (2 + 4 * r + (100 + 120 * (r + 1) ^ 3 +
          (1000 + (r + 1) ^ 4 * (3500 + 2000 * (Bdet + (r + 1) * (r + 1 + r) + r + 4) ^ 2) +
          (12 + 6 * Bdet + (2 + 3 * (r * r * (r + 1 + 2))))))) (v9, S9) ∧
      v9.ok = v4.ok ∧ vZ zDet = (matOfBits adj).det ∧ zDet.2.length ≤ Bdet ∧
      S9 (.wk resDst) = eZ zDet ++ [.sep] ∧
      S9 (.wk w34) = [] ∧ S9 (.wk w30) = [] ∧
      (∀ k, k ≠ .wk resDst → k ≠ .wk w34 → k ≠ .wk w30 → S9 k = S3 k) := by
  intro Bdet adj
  have hNotRes : ∀ w : WK, w ≠ w32 → w ≠ w33 → w ≠ resDst := by
    intro w h1 h2; rcases hRes with rfl | rfl <;> assumption
  have hResNe : ∀ w : WK, w ≠ w32 → w ≠ w33 → (CK.wk w) ≠ CK.wk resDst :=
    fun w h1 h2 h => hNotRes w h1 h2 (wi h)
  obtain ⟨v5, S5, hrNR, hkc5, _, h5n, h5rem, hfr5⟩ :=
    rvTs w34 w38 D (List.replicate r .sep) [] v4 S3 hS3n
      (hPE3 _ D D D D)
  rw [List.reverse_replicate, List.append_nil] at h5rem
  have hflatEq : flatB = (List.ofFn fun i : Fin (r + 1) => List.ofFn fun j : Fin (r + 1) => adj i j).flatten := by
    apply List.ext_getElem?
    intro k
    by_cases hk : k < (r + 1) * (r + 1)
    · rw [flatten_ofFn_getElem? (r + 1) (r + 1) adj k hk, List.getElem?_eq_getElem (by omega)]
      have hidx : k / (r + 1) * (r + 1) + k % (r + 1) = k := by rw [mul_comm]; exact Nat.div_add_mod k (r + 1)
      simp only [adj, hidx]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [flatten_ofFn_length]; omega)]
  have hS5adj : S5 (.wk w30) = eMg
      (List.ofFn fun i : Fin (r + 1) => List.ofFn fun j : Fin (r + 1) => adj i j).flatten := by
    rw [hfr5 (.wk w30) D D, hS3a, ← hflatEq]
  have hS5pe : ∀ w : WK, w ≠ w32 → w ≠ w33 → w ≠ w38 → w ≠ w30 → S5 (.wk w) = [] := by
    intro w h1 h2 h3 h4
    by_cases hn : w = w34
    · subst hn; exact h5n
    · rw [hfr5 (.wk w) (fun h => hn (wi h)) (fun h => h3 (wi h))]
      exact hPE3 w h1 h2 hn h4
  obtain ⟨v6, S6, matList, hlap, hkc6, hMatM, h6mat, h6rem, h6adj, h6berk, hfr6⟩ :=
    bLMs adj v5 S5 h5rem hS5adj hS5pe
  obtain ⟨v7, S7, zDet, hdet, hv7ok, hdetVal, hzDetB, h7acc, h7rem, hfr7⟩ :=
    bDPs (matOfBits adj) matList (r + 1) v6 S6 hMatM h6mat h6rem h6berk
  have h7res : S7 (.wk resDst) = [] := by
    rw [hfr7 (.wk resDst) (hResNe w11 D D).symm (hResNe w38 D D).symm,
        hfr6 (.wk resDst) (hResNe w14 D D).symm (hResNe w30 D D).symm,
        hfr5 (.wk resDst) (hResNe w34 D D).symm (hResNe w38 D D).symm, hS3r]
  obtain ⟨v8, S8, hmvR, hkc8, h8acc, h8res, hfr8⟩ :=
    mvZ1s w11 resDst (hNotRes w11 D D)
      D (hNotRes w0 D D).symm
      zDet [] [] v7 S7 (by rw [h7acc, List.append_nil]) h7res
  rw [List.append_nil] at h8res
  have h8mat : S8 (.wk w14) = eZL matList := by
    rw [hfr8 (.wk w14) D (hResNe w14 D D),
        hfr7 (.wk w14) D D, h6mat]
  obtain ⟨v9, S9, hclrM, hkc9, h9mat, hfr9⟩ := clrTs w14 (eZL matList) v8 S8 h8mat
  have hEncMat : (eZL matList).length ≤ r * r * (r + 1 + 2) := by
    have hlenML : matList.length = r * r := by
      have := hMatM.length_eq
      rw [List.length_flatten, List.map_ofFn] at this
      simp only [List.sum_ofFn, Function.comp_apply, List.length_ofFn, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul] at this
      exact this
    simpa [hlenML] using encodeZList_length_le matList (r + 1) hMatM.2
  refine ⟨v9, S9, zDet,
    eM (eS hrNR (eS hlap (eS hdet (eS hmvR hclrM))))
      (by simp only [List.length_replicate]; dsimp only [Bdet]; omega),
    hkc9.2.2.1.trans (hkc8.2.2.1.trans (hv7ok.trans (hkc6.2.2.1.trans hkc5.2.2.1))),
    hdetVal, hzDetB,
    by rw [hfr9 (.wk resDst) (hResNe w14 D D).symm, h8res],
    by rw [hfr9 (.wk w34) D, hfr8 (.wk w34) D (hResNe w34 D D),
          hfr7 (.wk w34) D D, hfr6 (.wk w34) D D, h5n],
    by rw [hfr9 (.wk w30) D, hfr8 (.wk w30) D (hResNe w30 D D),
          hfr7 (.wk w30) D D, h6adj],
    fun k h1 h2 h3 => ?_⟩
  by_cases hm : k = .wk w14
  · subst hm; rw [h9mat, hPE3 _ D D D D]
  · rw [hfr9 k hm]
    by_cases hac : k = .wk w11
    · subst hac; rw [h8acc, hPE3 _ D D D D]
    · rw [hfr8 k hac h1]
      by_cases hcr : k = .wk w38
      · subst hcr; rw [h7rem, hPE3 _ D D D D]
      · rw [hfr7 k hac hcr, hfr6 k hm h3, hfr5 k h2 hcr]
private lemma parseOne_graph_eval (r : ℕ) (xs rest1 : List Bool)
    (hpu : parseUnary xs = some (r + 1, rest1)) (hnn : (r + 1) * (r + 1) ≤ rest1.length)
    (m : ℕ) (G : SimpleGraph (Fin m)) (rest : List Bool) (hEq : xs = encode G ++ rest) :
    rest1.drop ((r + 1) * (r + 1)) = rest ∧
    (matOfBits (r := r) (fun (i j : Fin (r + 1)) =>
      (takePad ((r + 1) * (r + 1)) rest1)[i.val * (r + 1) + j.val]'(by
        rw [takePad_length]; have := i.isLt; have := j.isLt; nlinarith))).det =
      (spanningTrees G : ℤ) := by
  classical
  rw [hEq, encode, List.append_assoc, parseUnary_replicate] at hpu
  have hm : m = r + 1 ∧
      (List.ofFn fun i : Fin m => List.ofFn fun j : Fin m => decide (G.Adj i j)).flatten ++ rest = rest1 := by
    simpa using hpu
  rcases hm with ⟨rfl, hr1⟩
  have hlenG : (List.ofFn fun i : Fin (r + 1) => List.ofFn fun j : Fin (r + 1) =>
      decide (G.Adj i j)).flatten.length = (r + 1) * (r + 1) :=
    flatten_ofFn_length (r + 1) (r + 1) (fun i j => decide (G.Adj i j))
  have hDrop : rest1.drop ((r + 1) * (r + 1)) = rest := by
    rw [← hr1, List.drop_left' hlenG]
  have hTake : takePad ((r + 1) * (r + 1)) rest1 =
      (List.ofFn fun i : Fin (r + 1) => List.ofFn fun j : Fin (r + 1) => decide (G.Adj i j)).flatten := by
    rw [takePad_eq_take hnn, ← hr1, List.take_left' hlenG]
  have hadjEq : (fun (i j : Fin (r + 1)) =>
      (takePad ((r + 1) * (r + 1)) rest1)[i.val * (r + 1) + j.val]'(by
        rw [takePad_length]; have := i.isLt; have := j.isLt; nlinarith)) =
      (fun i j => decide (G.Adj i j)) := by
    funext i j
    have hlt : i.val * (r + 1) + j.val < (r + 1) * (r + 1) := by
      have := i.isLt; have := j.isLt; nlinarith
    have hget1 := flatten_ofFn_getElem? (r + 1) (r + 1) (fun a b => decide (G.Adj a b))
      (i.val * (r + 1) + j.val) hlt
    rw [← hTake, List.getElem?_eq_getElem (by rw [takePad_length]; exact hlt)] at hget1
    have hdiv : (i.val * (r + 1) + j.val) / (r + 1) = i.val := by
      rw [mul_comm i.val (r + 1), Nat.mul_add_div (Nat.succ_pos r), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hmod : (i.val * (r + 1) + j.val) % (r + 1) = j.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
    have hfin : (⟨(i.val * (r + 1) + j.val) / (r + 1), Nat.div_lt_of_lt_mul hlt⟩ : Fin (r + 1)) = i := Fin.ext hdiv
    have hfin2 : (⟨(i.val * (r + 1) + j.val) % (r + 1), Nat.mod_lt _ (Nat.succ_pos r)⟩ : Fin (r + 1)) = j := Fin.ext hmod
    have h2 := Option.some.inj hget1
    simpa only [hfin, hfin2] using h2
  refine ⟨hDrop, ?_⟩
  rw [hadjEq, matOfBits_eq_lapMinor G]
  exact (@spanningTrees_eq_cofactorDet r G (Classical.decRel _)).symm
private lemma pOGs (resDst : WK) (hRes : resDst = w32 ∨ resDst = w33)
    (xs : List Bool) (v : Reg) (S : Stks)
    (hI : S .inp = xs) (hOk : v.ok = true)
    (hResE : S (.wk resDst) = []) (hPE : PE S) :
    ∃ v' S', EB (pOG resDst) (v, S) (pOB xs.length) (v', S') ∧
      (S' .inp).length ≤ xs.length ∧
      PE S' ∧
      (∀ k, k ≠ .inp → k ≠ .wk resDst → (∀ w, k = .wk w → w = w32 ∨ w = w33) → S' k = S k) ∧
      (v'.ok = true → ∃ z : Bool × List Bool,
        z.2.length ≤ 3 * (xs.length + 2) ^ 3 ∧ S' (.wk resDst) = eZ z ++ [.sep] ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (rest : List Bool),
          xs = encode G ++ rest → S' .inp = rest ∧ vZ z = (spanningTrees G : ℤ)) ∧
      (v'.ok = false → S' (.wk resDst) = [] ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (rest : List Bool), xs ≠ encode G ++ rest) := by
  have hNotRes : ∀ w : WK, w ≠ w32 → w ≠ w33 → w ≠ resDst := by
    intro w h1 h2; rcases hRes with rfl | rfl <;> assumption
  have hResNe : ∀ w : WK, w ≠ w32 → w ≠ w33 → (CK.wk w) ≠ CK.wk resDst :=
    fun w h1 h2 h => hNotRes w h1 h2 (wi h)
  let okBody : CProg :=
    .seq (.pop (.wk w34) (fun v o => { v with flag := o.isSome }))
         (.ite (fun v => v.flag)
           (.seq (pkNE w34)
                 (.ite (fun v => v.flag)
                   (.seq (rvT w34 w38)
                   (.seq bLM
                   (.seq bDP
                   (.seq (mvZ1 w11 resDst)
                         (clrT w14)))))
                   (.seq (clrT w30) (pZ1 resDst))))
           (pZ0 resDst))
  obtain ⟨v1, S1, hru, hfr1, hres1⟩ := rUNs xs v S hI (hPE _ D D)
  cases hpu : parseUnary xs with
  | none =>
    rw [hpu] at hres1
    obtain ⟨hv1ok, hS1i, hS1n⟩ := hres1
    have hite1 := eIF (p := rAM) hv1ok (eNp v1 S1)
    obtain ⟨v2, S2, hclrN, hkc2, hS2n, hfr2⟩ := clrTs w34 (List.replicate xs.length .sep) v1 S1 hS1n
    have hS2a : S2 (.wk w30) = [] := by
      rw [hfr2 (.wk w30) D, hfr1 (.wk w30) D D, hPE _ D D]
    obtain ⟨v3, S3, hclrA, hkc3, hS3a, hfr3⟩ := clrTs w30 [] v2 S2 hS2a
    have hite2 := eIF (p := okBody) hv1ok (eS hclrN hclrA)
    have hS3eq : ∀ w : WK, S3 (.wk w) = S (.wk w) := by
      intro w
      by_cases ha : w = w30
      · subst ha; rw [hS3a, hPE _ D D]
      · rw [hfr3 (.wk w) (fun h => ha (wi h))]
        by_cases hn : w = w34
        · subst hn; rw [hS2n, hPE _ D D]
        · rw [hfr2 (.wk w) (fun h => hn (wi h)), hfr1 (.wk w) (fun h => by cases h) (fun h => hn (wi h))]
    have hBnd : 7 + 4 * xs.length + (1 + (1 + (2 + 3 * (List.replicate xs.length Tok.sep).length + (2 + 3 * ([] : List Tok).length)))) ≤
        pOB xs.length := by
      simp only [List.length_replicate, List.length_nil, pOB]
      have : xs.length + 2 ≤ (xs.length + 2) ^ 10 := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ xs.length + 2) (by omega : 1 ≤ 10)
      linarith
    refine ⟨v3, S3, eM (eS hru (eS hite1 hite2)) hBnd,
      by rw [hfr3 .inp D, hfr2 .inp D, hS1i]; simp,
      fun w h1 h2 => by rw [hS3eq w]; exact hPE w h1 h2,
      fun k h1 h2 hk => by cases k with | inp => exact absurd rfl h1 | out => rw [hfr3 .out D, hfr2 .out D, hfr1 .out D D] | wk w => exact hS3eq w,
      fun ht => absurd (hkc3.2.2.1.trans (hkc2.2.2.1.trans hv1ok)) (by simp [ht]),
      fun _ => ⟨by rw [hS3eq resDst, hResE], fun n G rest hEq => by
        rw [hEq, encode, List.append_assoc, parseUnary_replicate] at hpu; simp at hpu⟩⟩
  | some p =>
    rcases p with ⟨n, rest1⟩
    rw [hpu] at hres1
    obtain ⟨hv1ok, hnLen, hS1i, hS1n⟩ := hres1
    have hv1ok' : v1.ok = true := hv1ok.trans hOk
    obtain ⟨v2, S2, hram, hv2ok, hS2i, hS2n, hS2a, hfr2⟩ :=
      rAMs n rest1 v1 S1 hS1i hS1n
        (by rw [hfr1 (.wk w35) D D, hPE _ D D])
        (by rw [hfr1 (.wk w40) D D, hPE _ D D])
        (by rw [hfr1 (.wk w41) D D, hPE _ D D])
        (by rw [hfr1 (.wk w30) D D, hPE _ D D])
        (by rw [hfr1 (.wk w31) D D, hPE _ D D])
    have hite1 := eIT (q := .nop) hv1ok' hram
    rw [hv1ok', Bool.true_and] at hv2ok
    by_cases hnn : n * n ≤ rest1.length
    · have hv2ok' : v2.ok = true := by simp [hv2ok, hnn]
      have hpopN := ePo (K := CK) (Γ := CΓ) (.wk w34) (fun v o => { v with flag := o.isSome }) v2 S2
      set v3 : Reg := { v2 with flag := (S2 (.wk w34)).head?.isSome }
      set S3 : Stks := update S2 (.wk w34) (S2 (.wk w34)).tail
      cases n with
      | zero =>
        have hv3fl : v3.flag = false := by simp [v3, hS2n]
        obtain ⟨v4, S4, hp0, hkc4, hS4r, hfr4⟩ :=
          pZ0s resDst [] v3 S3
            (by simp only [S3, update_of_ne (hResNe w34 D D).symm]
                rw [hfr2 (.wk resDst) (fun h => by cases h) (hResNe w30 D D).symm,
                    hfr1 (.wk resDst) (fun h => by cases h) (hResNe w34 D D).symm, hResE])
        rw [List.append_nil] at hS4r
        have hiteN := eIF (p := .seq (pkNE w34)
          (.ite (fun v => v.flag)
            (.seq (rvT w34 w38)
            (.seq bLM
            (.seq bDP
            (.seq (mvZ1 w11 resDst)
                  (clrT w14)))))
            (.seq (clrT w30) (pZ1 resDst)))) hv3fl hp0
        have hite2 := eIT (q := .seq (clrT w34) (clrT w30)) hv2ok' (eS hpopN hiteN)
        have hS4o : ∀ k, k ≠ .inp → k ≠ .wk resDst → S4 k = S k := by
          intro k h1 h2
          rw [hfr4 k h2]
          by_cases hn : k = .wk w34
          · subst hn; simp [S3, hS2n, hPE w34 D D]
          · simp only [S3, update_of_ne hn]
            by_cases ha : k = .wk w30
            · subst ha; rw [hS2a]; simp [takePad_zero, eMg, hPE w30 D D]
            · rw [hfr2 k h1 ha, hfr1 k h1 hn]
        have hBnd : 7 + 4 * xs.length + (1 + (20 + 25 * (0 + 1) ^ 2) + (1 + (1 + (1 + 2)))) ≤ pOB xs.length := by
          dsimp only [pOB]
          have : xs.length + 2 ≤ (xs.length + 2) ^ 10 := by
            simpa using Nat.pow_le_pow_right (by omega : 1 ≤ xs.length + 2) (by omega : 1 ≤ 10)
          linarith
        refine ⟨v4, S4, eM (eS hru (eS hite1 hite2)) hBnd,
          by rw [hfr4 .inp (fun h => by cases h)]; simp [S3, hS2i]; omega,
          fun w h1 h2 => by rw [hS4o (.wk w) (fun h => by cases h) (hResNe w h1 h2)]; exact hPE w h1 h2,
          fun k h1 h2 _ => hS4o k h1 h2,
          fun _ => ⟨(false, []), by simp, hS4r, fun m G rest hEq => by
            classical
            rw [hEq, encode, List.append_assoc, parseUnary_replicate] at hpu
            have h0 : m = 0 ∧ (List.ofFn fun i : Fin m => List.ofFn fun j : Fin m => decide (G.Adj i j)).flatten ++ rest = rest1 := by
              simpa using hpu
            rcases h0 with ⟨rfl, hr1⟩
            refine ⟨by rw [hfr4 .inp (fun h => by cases h)]; simp [S3, hS2i, ← hr1], ?_⟩
            simp [vZ, vMg, spanningTrees_fin0 G]⟩,
          fun hf => absurd (hkc4.2.2.1.trans hv2ok') (by simp [hf])⟩
      | succ r =>
        have hv3fl : v3.flag = true := by simp [v3, hS2n, List.replicate_succ]
        have hS3n : S3 (.wk w34) = List.replicate r .sep := by simp [S3, hS2n, List.replicate_succ]
        have hpkR := ePk (K := CK) (Γ := CΓ) (.wk w34) (fun v o => { v with flag := o.isSome }) v3 S3
        set v4 : Reg := { v3 with flag := (S3 (.wk w34)).head?.isSome }
        cases r with
        | zero =>
          have hv4fl : v4.flag = false := by simp [v4, hS3n]
          obtain ⟨v5, S5, hclrA, hkc5, h5a, hfr5⟩ :=
            clrTs w30 (eMg (takePad 1 rest1)) v4 S3
              (by simp only [S3, update_of_ne (show (CK.wk w30) ≠ .wk w34 by decide), hS2a])
          obtain ⟨v6, S6, hp1, hkc6, h6r, hfr6⟩ :=
            pZ1s resDst [] v5 S5
              (by rw [hfr5 (.wk resDst) (hResNe w30 D D).symm]
                  simp only [S3, update_of_ne (hResNe w34 D D).symm]
                  rw [hfr2 (.wk resDst) (fun h => by cases h) (hResNe w30 D D).symm,
                      hfr1 (.wk resDst) (fun h => by cases h) (hResNe w34 D D).symm, hResE])
          rw [List.append_nil] at h6r
          have hiteR := eIF (p := .seq (rvT w34 w38)
            (.seq bLM
            (.seq bDP
            (.seq (mvZ1 w11 resDst)
                  (clrT w14))))) hv4fl (eS hclrA hp1)
          have hiteN := eIT (q := pZ0 resDst) hv3fl (eS hpkR hiteR)
          have hite2 := eIT (q := .seq (clrT w34) (clrT w30)) hv2ok' (eS hpopN hiteN)
          have hS6o : ∀ k, k ≠ .inp → k ≠ .wk resDst → S6 k = S k := by
            intro k h1 h2
            rw [hfr6 k h2]
            by_cases ha : k = .wk w30
            · subst ha; rw [h5a, hPE w30 D D]
            · rw [hfr5 k ha]
              by_cases hn : k = .wk w34
              · subst hn; rw [hS3n]; exact (hPE w34 D D).symm
              · simp only [S3, update_of_ne hn]
                rw [hfr2 k h1 ha, hfr1 k h1 hn]
          have hBnd : 7 + 4 * xs.length + (1 + (20 + 25 * (1 + 1) ^ 2) +
              (1 + (1 + (1 + (1 + (1 + (2 + 3 * (eMg (takePad 1 rest1)).length + 3))))))) ≤
              pOB xs.length := by
            simp only [encodeMag_length, takePad_length, pOB]
            have : xs.length + 2 ≤ (xs.length + 2) ^ 10 := by
              simpa using Nat.pow_le_pow_right (by omega : 1 ≤ xs.length + 2) (by omega : 1 ≤ 10)
            linarith
          refine ⟨v6, S6, eM (eS hru (eS hite1 hite2)) hBnd,
            by rw [hfr6 .inp (fun h => by cases h), hfr5 .inp D]; simp [S3, hS2i]; omega,
            fun w h1 h2 => by rw [hS6o (.wk w) (fun h => by cases h) (hResNe w h1 h2)]; exact hPE w h1 h2,
            fun k h1 h2 _ => hS6o k h1 h2,
            fun _ => ⟨(false, [true]),
              by simp; have : 1 ≤ (xs.length + 2) ^ 3 := Nat.one_le_pow _ _ (by omega); linarith,
              h6r, fun m G rest hEq => by
              classical
              rw [hEq, encode, List.append_assoc, parseUnary_replicate] at hpu
              have h1 : m = 1 ∧ (List.ofFn fun i : Fin m => List.ofFn fun j : Fin m => decide (G.Adj i j)).flatten ++ rest = rest1 := by
                simpa using hpu
              rcases h1 with ⟨rfl, hr1⟩
              refine ⟨by rw [hfr6 .inp (fun h => by cases h), hfr5 .inp D]; simp [S3, hS2i, ← hr1], ?_⟩
              have hst : (spanningTrees G : ℤ) = 1 := by
                have := @spanningTrees_eq_cofactorDet 0 G (Classical.decRel _)
                simpa using this
              simp [vZ, vMg, hst]⟩,
            fun hf => absurd (hkc6.2.2.1.trans (hkc5.2.2.1.trans hv2ok')) (by simp [hf])⟩
        | succ r0 =>
          set r := r0 + 1
          have hv4fl : v4.flag = true := by simp [v4, hS3n, r, List.replicate_succ]
          let flatB : List Bool := takePad ((r + 1) * (r + 1)) rest1
          have hflatLen : flatB.length = (r + 1) * (r + 1) := takePad_length _ _
          have hS3a : S3 (.wk w30) = eMg flatB := by
            simp only [S3, update_of_ne (show (CK.wk w30) ≠ .wk w34 by decide), hS2a, flatB]
          have hS3r : S3 (.wk resDst) = [] := by
            simp only [S3, update_of_ne (hResNe w34 D D).symm]
            rw [hfr2 (.wk resDst) (fun h => by cases h) (hResNe w30 D D).symm,
                hfr1 (.wk resDst) (fun h => by cases h) (hResNe w34 D D).symm, hResE]
          have hPE3 : ∀ w : WK, w ≠ w32 → w ≠ w33 → w ≠ w34 → w ≠ w30 → S3 (.wk w) = [] := by
            intro w h1 h2 h3 h4
            simp only [S3, update_of_ne (fun h => h3 (wi h))]
            rw [hfr2 (.wk w) (fun h => by cases h) (fun h => h4 (wi h)),
                hfr1 (.wk w) (fun h => by cases h) (fun h => h3 (wi h))]
            exact hPE w h1 h2
          obtain ⟨v9, S9, zDet, hsub, hv9ok', hdetVal, hzDetB, h9res, h9n, h9a, hfr9⟩ :=
            parseOneDetSub_spec resDst hRes r flatB hflatLen v4 S3 hS3n hS3a hS3r hPE3
          have hiteR := eIT (q := .seq (clrT w30) (pZ1 resDst)) hv4fl hsub
          have hiteN := eIT (q := pZ0 resDst) hv3fl (eS hpkR hiteR)
          have hite2 := eIT (q := .seq (clrT w34) (clrT w30)) hv2ok' (eS hpopN hiteN)
          have hS9o : ∀ k, k ≠ .inp → k ≠ .wk resDst → S9 k = S k := by
            intro k h1 h2
            by_cases hn : k = .wk w34
            · subst hn; rw [h9n, hPE w34 D D]
            · by_cases ha : k = .wk w30
              · subst ha; rw [h9a, hPE w30 D D]
              · rw [hfr9 k h2 hn ha]
                simp only [S3, update_of_ne hn]
                rw [hfr2 k h1 ha, hfr1 k h1 hn]
          have hrLe : r ≤ xs.length := by linarith only [hnLen]
          have hBnd : 7 + 4 * xs.length + (1 + (20 + 25 * (r + 1 + 1) ^ 2) +
              (1 + (1 + (1 + (1 + (1 + (2 + 4 * r + (100 + 120 * (r + 1) ^ 3 +
              (1000 + (r + 1) ^ 4 * (3500 + 2000 *
                (1 + r * ((r + 1) * (r + 1 + r) + r + 2) + (r + 1) * (r + 1 + r) + r + 4) ^ 2) +
              (12 + 6 * (1 + r * ((r + 1) * (r + 1 + r) + r + 2)) +
              (2 + 3 * (r * r * (r + 1 + 2))))))))))))) ≤
              pOB xs.length :=
            parseOne_det_bound r xs.length hrLe
          have hzBnd : zDet.2.length ≤ 3 * (xs.length + 2) ^ 3 :=
            hzDetB.trans (parseOne_z_bound r xs.length hrLe)
          have hv9ok : v9.ok = true := hv9ok'.trans hv2ok'
          refine ⟨v9, S9, eM (eS hru (eS hite1 hite2)) hBnd,
            by rw [hfr9 .inp (fun h => by cases h) D D]
               simp only [S3, update_of_ne (show CK.inp ≠ .wk w34 by decide), hS2i, List.length_drop]
               exact Nat.le_trans (Nat.sub_le _ _) (by linarith only [hnLen]),
            fun w h1 h2 => by rw [hS9o (.wk w) (fun h => by cases h) (hResNe w h1 h2)]; exact hPE w h1 h2,
            fun k h1 h2 _ => hS9o k h1 h2,
            fun _ => ⟨zDet, hzBnd, h9res, fun m G rest hEq => by
              obtain ⟨hDrop, hDetG⟩ := parseOne_graph_eval r xs rest1 hpu hnn m G rest hEq
              refine ⟨by rw [hfr9 .inp (fun h => by cases h) D D]
                         simp only [S3, update_of_ne (show CK.inp ≠ .wk w34 by decide), hS2i, hDrop], ?_⟩
              rw [hdetVal]; exact hDetG⟩,
            fun hf => absurd hv9ok (by simp [hf])⟩
    · -- n * n > rest1.length: ok = false, clear w34 and w30
      have hv2ok' : v2.ok = false := by simp [hv2ok, hnn]
      obtain ⟨v3, S3, hclrN, hkc3, h3n, hfr3⟩ := clrTs w34 (List.replicate n .sep) v2 S2 hS2n
      obtain ⟨v4, S4, hclrA, hkc4, h4a, hfr4⟩ :=
        clrTs w30 (eMg (takePad (n * n) rest1)) v3 S3 (by rw [hfr3 (.wk w30) D, hS2a])
      have hite2 := eIF (p := okBody) hv2ok' (eS hclrN hclrA)
      have hS4eq : ∀ w : WK, S4 (.wk w) = S (.wk w) := by
        intro w
        by_cases ha : w = w30
        · subst ha; rw [h4a, hPE _ D D]
        · rw [hfr4 (.wk w) (fun h => ha (wi h))]
          by_cases hn : w = w34
          · subst hn; rw [h3n, hPE _ D D]
          · rw [hfr3 (.wk w) (fun h => hn (wi h)),
                hfr2 (.wk w) (fun h => by cases h) (fun h => ha (wi h)),
                hfr1 (.wk w) (fun h => by cases h) (fun h => hn (wi h))]
      have hBnd : 7 + 4 * xs.length + (1 + (20 + 25 * (n + 1) ^ 2) +
          (1 + (2 + 3 * (List.replicate n Tok.sep).length + (2 + 3 * (eMg (takePad (n * n) rest1)).length)))) ≤
          pOB xs.length := by
        simp only [List.length_replicate, encodeMag_length, takePad_length, pOB]
        have hM : n + 1 ≤ xs.length + 2 := by omega
        have hn2 : (n + 1) ^ 2 ≤ (xs.length + 2) ^ 2 := Nat.pow_le_pow_left hM 2
        have hnn2 : n * n ≤ (xs.length + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
        have h2 : (xs.length + 2) ^ 2 ≤ (xs.length + 2) ^ 10 := Nat.pow_le_pow_right (by omega) (by omega)
        have h1 : xs.length + 2 ≤ (xs.length + 2) ^ 10 := by
          simpa using Nat.pow_le_pow_right (by omega : 1 ≤ xs.length + 2) (by omega : 1 ≤ 10)
        linarith
      refine ⟨v4, S4, eM (eS hru (eS hite1 hite2)) hBnd,
        by rw [hfr4 .inp D, hfr3 .inp D, hS2i, List.length_drop]
           exact Nat.le_trans (Nat.sub_le _ _) (by linarith only [hnLen]),
        fun w h1 h2 => by rw [hS4eq w]; exact hPE w h1 h2,
        fun k h1 h2 hk => by cases k with | inp => exact absurd rfl h1 | out => rw [hfr4 .out D, hfr3 .out D, hfr2 .out D D, hfr1 .out D D] | wk w => exact hS4eq w,
        fun ht => absurd (hkc4.2.2.1.trans (hkc3.2.2.1.trans hv2ok')) (by simp [ht]),
        fun _ => ⟨by rw [hS4eq resDst, hResE], fun m G rest hEq => by
          classical
          rw [hEq, encode, List.append_assoc, parseUnary_replicate] at hpu
          have hm : m = n ∧
              (List.ofFn fun i : Fin m => List.ofFn fun j : Fin m => decide (G.Adj i j)).flatten ++ rest = rest1 := by
            simpa using hpu
          rcases hm with ⟨rfl, hr1⟩
          have hlenG : (List.ofFn fun i : Fin m => List.ofFn fun j : Fin m =>
              decide (G.Adj i j)).flatten.length = m * m :=
            flatten_ofFn_length m m (fun i j => decide (G.Adj i j))
          have : m * m ≤ rest1.length := by rw [← hr1, List.length_append, hlenG]; exact Nat.le_add_right _ _
          exact hnn this⟩⟩
private def stripLeadingZero : CProg :=
  .seq (.peek (.wk w4) (fun v o => { v with flag := o == some .b0 }))
       (.while (fun v => v.flag)
         (.seq (.pop (.wk w4) (fun v _ => v))
               (.peek (.wk w4) (fun v o => { v with flag := o == some .b0 }))))
private lemma stripLeadingZero_spec (bs : List Bool) (v : Reg) (S : Stks)
    (hT : S (.wk w4) = eMg bs) :
    ∃ v' S', EB stripLeadingZero (v, S) (2 + 3 * bs.length) (v', S') ∧
      KC v' v ∧ S' (.wk w4) = eMg (dLF bs) ∧
      (∀ k, k ≠ .wk w4 → S' k = S k) := by
  have hloop : ∀ (ys : List Bool) (v : Reg) (S : Stks),
      S (.wk w4) = eMg ys → v.flag = ((eMg ys).head? == some .b0) →
      ∃ v' S', EB (.while (fun v => v.flag)
          (.seq (.pop (.wk w4) (fun v _ => v))
                (.peek (.wk w4) (fun v o => { v with flag := o == some .b0 }))))
        (v, S) (1 + 3 * ys.length) (v', S') ∧
        KC v' v ∧ S' (.wk w4) = eMg (dLF ys) ∧
        (∀ k, k ≠ .wk w4 → S' k = S k) := by
    intro ys; induction ys with
    | nil =>
      intro v S hS hfl
      exact ⟨v, S, eM (eb_while_false (by simpa [eMg] using hfl)) (by simp),
        KC.refl v, by simpa [dLF] using hS, fun _ _ => rfl⟩
    | cons b ys' ih =>
      intro v S hS hfl
      cases b with
      | true =>
        have hfl' : v.flag = false := by
          simp only [eMg, List.map_cons, List.head?_cons, Tok.ofBool] at hfl
          exact hfl.trans D
        exact ⟨v, S, eM (eb_while_false hfl') (by simp),
          KC.refl v, by simpa [dLF] using hS, fun _ _ => rfl⟩
      | false =>
        have hfl' : v.flag = true := by simpa [eMg, Tok.ofBool] using hfl
        have hpop := ePo (K := CK) (Γ := CΓ) (.wk w4) (fun v _ => v) v S
        set S1 : Stks := update S (.wk w4) (S (.wk w4)).tail
        have hS1 : S1 (.wk w4) = eMg ys' := by simp [S1, hS, eMg]
        have hpk := ePk (K := CK) (Γ := CΓ) (.wk w4)
          (fun v o => { v with flag := o == some .b0 }) v S1
        set v1 : Reg := { v with flag := (S1 (.wk w4)).head? == some .b0 }
        obtain ⟨v2, S2, hrest, hkc2, hS2, hfr2⟩ := ih v1 S1 hS1 (by simp [v1, hS1])
        refine ⟨v2, S2, eM (eb_while_true hfl' (eS hpop hpk) hrest) (by simp; omega),
          hkc2, by simpa [dLF] using hS2, fun k hk => by rw [hfr2 k hk]; simp [S1, hk]⟩
  have hpk0 := ePk (K := CK) (Γ := CΓ) (.wk w4) (fun v o => { v with flag := o == some .b0 }) v S
  obtain ⟨v1, S1, hw, hkc1, hS1, hfr1⟩ := hloop bs { v with flag := (S (.wk w4)).head? == some .b0 } S hT (by simp [hT])
  exact ⟨v1, S1, eM (eS hpk0 hw) (by omega), hkc1, hS1, hfr1⟩
private def emitToOut : CProg :=
  .seq (pkNE w4)
       (.while (fun v => v.flag)
         (.seq (.pop (.wk w4) (fun v o => { v with bit := (o.getD .b0).toBool }))
         (.seq (.push .out (fun v => v.bit))
               (pkNE w4))))
private lemma emitToOut_spec (ms d0 : List Bool) (v : Reg) (S : Stks)
    (hT : S (.wk w4) = eMg ms) (hO : S .out = d0) :
    ∃ v' S', EB emitToOut (v, S) (2 + 4 * ms.length) (v', S') ∧
      KC v' v ∧ S' (.wk w4) = [] ∧ S' .out = ms.reverse ++ d0 ∧
      (∀ k, k ≠ .wk w4 → k ≠ .out → S' k = S k) := by
  have hloop : ∀ (ys acc : List Bool) (v : Reg) (S : Stks),
      S (.wk w4) = eMg ys → S .out = acc → v.flag = ys.isEmpty.not →
      ∃ v' S', EB (.while (fun v => v.flag)
          (.seq (.pop (.wk w4) (fun v o => { v with bit := (o.getD .b0).toBool }))
          (.seq (.push .out (fun v => v.bit)) (pkNE w4))))
        (v, S) (1 + 4 * ys.length) (v', S') ∧
        KC v' v ∧ S' (.wk w4) = [] ∧ S' .out = ys.reverse ++ acc ∧
        (∀ k, k ≠ .wk w4 → k ≠ .out → S' k = S k) := by
    intro ys; induction ys with
    | nil =>
      intro acc v S hS hA hfl
      exact ⟨v, S, eM (eb_while_false (by simpa using hfl)) (by simp),
        KC.refl v, by simpa [eMg] using hS, by simpa using hA, fun _ _ _ => rfl⟩
    | cons b ys' ih =>
      intro acc v S hS hA hfl
      have hpop := ePo (K := CK) (Γ := CΓ) (.wk w4) (fun v o => { v with bit := (o.getD .b0).toBool }) v S
      set v1 : Reg := { v with bit := ((S (.wk w4)).head?.getD .b0).toBool }
      set S1 : Stks := update S (.wk w4) (S (.wk w4)).tail
      have hv1b : v1.bit = b := by simp [v1, hS, eMg, Tok.toBool_ofBool]
      have hpush := ePu (K := CK) (Γ := CΓ) .out (fun v => v.bit) v1 S1
      set S2 : Stks := update S1 .out (v1.bit :: S1 .out)
      have hS2t : S2 (.wk w4) = eMg ys' := by simp [S2, S1, hS, eMg]
      have hS2o : S2 .out = b :: acc := by simp [S2, S1, hA, hv1b]
      have hpk := ePk (K := CK) (Γ := CΓ) (.wk w4) (fun v o => { v with flag := o.isSome }) v1 S2
      set v2 : Reg := { v1 with flag := (S2 (.wk w4)).head?.isSome }
      have hv2fl : v2.flag = ys'.isEmpty.not := by simp only [v2, hS2t]; cases ys' <;> rfl
      obtain ⟨v3, S3, hrest, hkc3, hS3t, hS3o, hfr3⟩ := ih (b :: acc) v2 S2 hS2t hS2o hv2fl
      refine ⟨v3, S3, eM (eb_while_true (by simpa using hfl) (eS hpop (eS hpush hpk)) hrest) (by simp; omega),
        hkc3, hS3t, by simpa [List.reverse_cons, List.append_assoc] using hS3o,
        fun k h1 h2 => by rw [hfr3 k h1 h2]; simp [S2, S1, h1, h2]⟩
  have hpk0 := ePk (K := CK) (Γ := CΓ) (.wk w4) (fun v o => { v with flag := o.isSome }) v S
  set v0 : Reg := { v with flag := (S (.wk w4)).head?.isSome }
  have hv0fl : v0.flag = ms.isEmpty.not := by simp only [v0, hT]; cases ms <;> rfl
  obtain ⟨v1, S1, hw, hkc1, hS1t, hS1o, hfr1⟩ := hloop ms d0 v0 S hT hO hv0fl
  exact ⟨v1, S1, eM (eS hpk0 hw) (by omega), hkc1, hS1t, hS1o, hfr1⟩
private def mainProg : CProg :=
  .seq (.load (fun _ => { Reg.init with ok := true }))
  (.seq (pOG w32)
  (.seq (.ite (fun v => v.ok) (pOG w33) .nop)
  (.seq clearInp
  (.seq (.ite (fun v => v.ok)
          (.seq (unpZ w32 w1 true)
          (.seq (unpZ w33 w2 false)
          (.seq (addMag w1 w2 w3)
          (.seq (rvT w3 w4)
          (.seq stripLeadingZero emitToOut)))))
          (.seq (clrT w32) (clrT w33)))
        (.load (fun _ => Reg.init))))))
private def mainBound (L : ℕ) : ℕ :=
  5000 + 230000 * (L + 2) ^ 10
private lemma mainProg_spec (xs : List Bool) :
    ∃ out : List Bool,
      EB mainProg (Reg.init, update (fun _ => []) .inp xs) (mainBound xs.length)
        (Reg.init, update (fun _ => []) .out out) ∧
      ∀ (n m : ℕ) (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)),
        xs = encode G ++ encode H → out = (spanningTrees G + spanningTrees H).bits := by
  set S0 : Stks := update (fun _ => []) .inp xs
  have hS0i : S0 .inp = xs := update_self _ _ _
  have hS0o : S0 .out = [] := update_of_ne D _ _
  have hS0w : ∀ w : WK, S0 (.wk w) = [] := fun w => update_of_ne (fun h => by cases h) _ _
  have hPE0 : PE S0 := fun w _ _ => hS0w w
  have hld0 := eLd (K := CK) (Γ := CΓ) (fun _ => { Reg.init with ok := true }) Reg.init S0
  set v0 : Reg := { Reg.init with ok := true }
  obtain ⟨v1, S1, hp1, hS1i_le, hPE1, hfr1, h1ok, h1fail⟩ :=
    pOGs w32 (Or.inl rfl) xs v0 S0 hS0i rfl (hS0w w32) hPE0
  have hS1o : S1 .out = [] := by
    rw [hfr1 .out D D (fun _ h => by cases h), hS0o]
  have hS1r2 : S1 (.wk w33) = [] := by
    rw [hfr1 (.wk w33) D D (fun w h => Or.inr (wi h).symm), hS0w w33]
  have hparseMono : ∀ a b, a ≤ b → pOB a ≤ pOB b := by
    intro a b hab; dsimp only [pOB]
    have := Nat.pow_le_pow_left (by omega : a + 2 ≤ b + 2) 10
    nlinarith
  have hstep2 : ∃ v2 S2,
      EB (.ite (fun v => v.ok) (pOG w33) .nop) (v1, S1)
        (1 + pOB xs.length) (v2, S2) ∧
      (S2 .inp).length ≤ xs.length ∧ S2 .out = [] ∧ PE S2 ∧
      (v2.ok = true → ∃ z1 z2 : Bool × List Bool,
        z1.2.length ≤ 3 * (xs.length + 2) ^ 3 ∧ z2.2.length ≤ 3 * (xs.length + 2) ^ 3 ∧
        S2 (.wk w32) = eZ z1 ++ [.sep] ∧ S2 (.wk w33) = eZ z2 ++ [.sep] ∧
        ∀ (n m : ℕ) (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)),
          xs = encode G ++ encode H →
          vZ z1 = (spanningTrees G : ℤ) ∧ vZ z2 = (spanningTrees H : ℤ)) ∧
      (v2.ok = false →
        (S2 (.wk w32)).length ≤ 3 * (xs.length + 2) ^ 3 + 2 ∧ S2 (.wk w33) = [] ∧
        ∀ (n m : ℕ) (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)),
          xs ≠ encode G ++ encode H) := by
    cases hv1 : v1.ok with
    | false =>
      have hite := eIF (p := pOG w33) hv1 (eNp v1 S1)
      obtain ⟨h1r1, h1no⟩ := h1fail hv1
      refine ⟨v1, S1, eM hite (Nat.add_le_add_left (Nat.zero_le _) 1), hS1i_le, hS1o, hPE1,
        fun ht => absurd ht (by simp [hv1]),
        fun _ => ⟨by simp [h1r1], hS1r2, fun n m G H hEq => h1no n G (encode H) hEq⟩⟩
    | true =>
      obtain ⟨z1, hz1B, h1r1, h1G⟩ := h1ok hv1
      obtain ⟨v2, S2, hp2, hS2i_le, hPE2, hfr2, h2ok, h2fail⟩ :=
        pOGs w33 (Or.inr rfl) (S1 .inp) v1 S1 rfl hv1 hS1r2 hPE1
      have hite := eIT (q := .nop) hv1 hp2
      have hS2o : S2 .out = [] := by
        rw [hfr2 .out D D (fun _ h => by cases h), hS1o]
      have hS2r1 : S2 (.wk w32) = eZ z1 ++ [.sep] := by
        rw [hfr2 (.wk w32) D D (fun w h => Or.inl (wi h).symm), h1r1]
      refine ⟨v2, S2, eM hite (Nat.add_le_add_left (hparseMono _ _ hS1i_le) 1),
        hS2i_le.trans hS1i_le, hS2o, hPE2, ?_, ?_⟩
      · intro hv2
        obtain ⟨z2, hz2B, h2r2, h2H⟩ := h2ok hv2
        have hz2B' : z2.2.length ≤ 3 * (xs.length + 2) ^ 3 :=
          hz2B.trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by omega) 3))
        refine ⟨z1, z2, hz1B, hz2B', hS2r1, h2r2, fun n m G H hEq => ?_⟩
        obtain ⟨hS1eq, hz1Val⟩ := h1G n G (encode H) hEq
        have hS1eq' : S1 .inp = encode H ++ [] := by simp [hS1eq]
        obtain ⟨_, hz2Val⟩ := h2H m H [] hS1eq'
        exact ⟨hz1Val, hz2Val⟩
      · intro hv2
        obtain ⟨h2r2, h2no⟩ := h2fail hv2
        have hlenR1 : (S2 (.wk w32)).length ≤ 3 * (xs.length + 2) ^ 3 + 2 := by
          rw [hS2r1]; simp [eZ, encodeMag_length]; omega
        refine ⟨hlenR1, h2r2, fun n m G H hEq => ?_⟩
        obtain ⟨hS1eq, _⟩ := h1G n G (encode H) hEq
        exact h2no m H [] (by simp [hS1eq])
  obtain ⟨v2, S2, hp2, hS2i_le, hS2o, hPE2, h2ok, h2fail⟩ := hstep2
  obtain ⟨v3, S3, hclrI, hkc3, hS3i, hfr3⟩ := clearInp_spec (S2 .inp) v2 S2 rfl
  have hS3o : S3 .out = [] := by rw [hfr3 .out D, hS2o]
  have hPE3 : PE S3 := fun w h1 h2 => by rw [hfr3 (.wk w) (fun h => by cases h)]; exact hPE2 w h1 h2
  have hM3le : (xs.length + 2) ^ 3 ≤ (xs.length + 2) ^ 10 := Nat.pow_le_pow_right (by omega) (by omega)
  have hM1le : xs.length + 2 ≤ (xs.length + 2) ^ 10 := by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ xs.length + 2) (by omega : 1 ≤ 10)
  cases hv3 : v3.ok with
  | true =>
    have hv2 : v2.ok = true := (hkc3.2.2.1.symm).trans hv3
    obtain ⟨z1, z2, hz1B, hz2B, h2r1, h2r2, h2GH⟩ := h2ok hv2
    have h3r1 : S3 (.wk w32) = eZ z1 ++ [.sep] ++ [] := by
      rw [hfr3 (.wk w32) D, h2r1, List.append_nil]
    have h3r2 : S3 (.wk w33) = eZ z2 ++ [.sep] ++ [] := by
      rw [hfr3 (.wk w33) D, h2r2, List.append_nil]
    obtain ⟨v4, S4, hu1, _, _, _, h4r1, h4ma, h4mt, hfr4⟩ :=
      unpZs w32 w1 true D D D z1 [] v3 S3
        h3r1 (hPE3 _ D D) (hPE3 _ D D)
    obtain ⟨v5, S5, hu2, _, _, _, h5r2, h5mb, h5mt, hfr5⟩ :=
      unpZs w33 w2 false D D D z2 [] v4 S4
        (by rw [hfr4 (.wk w33) D D D, h3r2])
        (by rw [hfr4 (.wk w2) D D D, hPE3 _ D D]) h4mt
    obtain ⟨v6, S6, hadd, _, h6ma, h6mb, h6mt, h6mr, hfr6⟩ :=
      aMgs w1 w2 w3 D D D D D D
        z1.2 z2.2 v5 S5
        (by rw [hfr5 (.wk w1) D D D, h4ma]) h5mb
        (by rw [hfr5 (.wk w3) D D D,
              hfr4 (.wk w3) D D D, hPE3 _ D D]) h5mt
    set sumBits : List Bool := aML false z1.2 z2.2
    obtain ⟨v7, S7, hrev, _, _, h7mr, h7mt, hfr7⟩ :=
      rvTs w3 w4 D (eMg sumBits) [] v6 S6 h6mr h6mt
    rw [List.append_nil] at h7mt
    have h7mt' : S7 (.wk w4) = eMg sumBits.reverse := by
      simpa [eMg, List.map_reverse] using h7mt
    obtain ⟨v8, S8, hstr, _, h8mt, hfr8⟩ := stripLeadingZero_spec sumBits.reverse v7 S7 h7mt'
    set outBits : List Bool := (dLF sumBits.reverse).reverse
    have h8o : S8 .out = [] := by
      rw [hfr8 .out D, hfr7 .out D D,
          hfr6 .out D D D D,
          hfr5 .out D D D,
          hfr4 .out D D D, hS3o]
    obtain ⟨v9, S9, hem, _, h9mt, h9o, hfr9⟩ :=
      emitToOut_spec (dLF sumBits.reverse) [] v8 S8 h8mt h8o
    rw [List.append_nil] at h9o
    have hS9eq : S9 = update (fun _ : CK => ([] : List (CΓ _))) CK.out outBits := by
      funext k
      cases k with
      | inp =>
        simp only [update_of_ne (show CK.inp ≠ .out by decide)]
        rw [hfr9 .inp D D, hfr8 .inp D, hfr7 .inp D D,
            hfr6 .inp D D D D,
            hfr5 .inp D D D,
            hfr4 .inp D D D, hS3i]
      | out => simpa [outBits] using h9o
      | wk w =>
        simp only [update_of_ne (show CK.wk w ≠ .out from fun h => by cases h)]
        by_cases hmt : w = w4
        · subst hmt; exact h9mt
        · rw [hfr9 (.wk w) (fun h => hmt (wi h)) (fun h => by cases h), hfr8 (.wk w) (fun h => hmt (wi h))]
          by_cases hmr : w = w3
          · subst hmr; exact h7mr
          · rw [hfr7 (.wk w) (fun h => hmr (wi h)) (fun h => hmt (wi h))]
            by_cases hma : w = w1
            · subst hma; exact h6ma
            · by_cases hmb : w = w2
              · subst hmb; exact h6mb
              · rw [hfr6 (.wk w) (fun h => hma (wi h)) (fun h => hmb (wi h))
                    (fun h => hmr (wi h)) (fun h => hmt (wi h))]
                by_cases hr2 : w = w33
                · subst hr2; exact h5r2
                · rw [hfr5 (.wk w) (fun h => hr2 (wi h)) (fun h => hmb (wi h))
                      (fun h => hmt (wi h))]
                  by_cases hr1 : w = w32
                  · subst hr1; exact h4r1
                  · rw [hfr4 (.wk w) (fun h => hr1 (wi h)) (fun h => hma (wi h))
                        (fun h => hmt (wi h))]
                    exact hPE3 w hr1 hr2
    rw [hS9eq] at hem
    have hldE := eLd (K := CK) (Γ := CΓ) (fun _ => Reg.init) v9
      (update (fun _ : CK => ([] : List (CΓ _))) CK.out outBits)
    have hite := eIT (q := .seq (clrT w32) (clrT w33)) hv3
      (eS hu1 (eS hu2 (eS hadd (eS hrev (eS hstr hem)))))
    have hsumLen : sumBits.length ≤ 3 * (xs.length + 2) ^ 3 + 1 := by
      have := addMagList_length_le false z1.2 z2.2; dsimp only [sumBits]; omega
    have hdropLen : ∀ l : List Bool, (dLF l).length ≤ l.length := by
      intro l; induction l with
      | nil => simp [dLF]
      | cons b ls ih => cases b <;> simp [dLF]; omega
    have hBnd : 1 + (pOB xs.length + (1 + pOB xs.length +
        (2 + 3 * (S2 .inp).length + (1 + (5 + 7 * z1.2.length + (5 + 7 * z2.2.length +
        (20 + 12 * (max z1.2.length z2.2.length + 1) +
        (2 + 4 * (eMg sumBits).length +
        (2 + 3 * sumBits.reverse.length + (2 + 4 * (dLF sumBits.reverse).length)))))) + 1)))) ≤
        mainBound xs.length := by
      have hdL := hdropLen sumBits.reverse
      have hmax : max z1.2.length z2.2.length ≤ 3 * (xs.length + 2) ^ 3 := max_le hz1B hz2B
      simp only [encodeMag_length, List.length_reverse, pOB, mainBound] at hdL ⊢
      linarith
    refine ⟨outBits,
      eM (eS hld0 (eS hp1 (eS hp2 (eS hclrI (eS hite hldE))))) hBnd,
      fun n m G H hEq => ?_⟩
    obtain ⟨hz1Val, hz2Val⟩ := h2GH n m G H hEq
    have hm1 : vMg z1.2 = spanningTrees G := evalMag_eq_of_evalZ_nat hz1Val
    have hm2 : vMg z2.2 = spanningTrees H := evalMag_eq_of_evalZ_nat hz2Val
    dsimp only [outBits]
    rw [dropLeadingFalse_eq_bits, List.reverse_reverse]
    have hevS : vMg sumBits = spanningTrees G + spanningTrees H := by
      have := evalMag_addMagList false z1.2 z2.2
      simp [sumBits, hm1, hm2] at this ⊢; exact this
    rw [hevS]
  | false =>
    have hv2 : v2.ok = false := (hkc3.2.2.1.symm).trans hv3
    obtain ⟨hlenR1, h2r2, h2no⟩ := h2fail hv2
    have h3r1 : S3 (.wk w32) = S2 (.wk w32) := hfr3 (.wk w32) D
    have h3r2 : S3 (.wk w33) = [] := by rw [hfr3 (.wk w33) D, h2r2]
    obtain ⟨v4, S4, hclr1, _, h4r1, hfr4⟩ := clrTs w32 (S2 (.wk w32)) v3 S3 h3r1
    obtain ⟨v5, S5, hclr2, _, h5r2, hfr5⟩ :=
      clrTs w33 [] v4 S4 (by rw [hfr4 (.wk w33) D, h3r2])
    have hS5eq : S5 = update (fun _ : CK => ([] : List (CΓ _))) CK.out [] := by
      funext k
      cases k with
      | inp =>
        simp only [update_of_ne (show CK.inp ≠ .out by decide)]
        rw [hfr5 .inp D, hfr4 .inp D, hS3i]
      | out =>
        simp only [update_self]
        rw [hfr5 .out D, hfr4 .out D, hS3o]
      | wk w =>
        simp only [update_of_ne (show CK.wk w ≠ .out from fun h => by cases h)]
        by_cases hr2 : w = w33
        · subst hr2; exact h5r2
        · rw [hfr5 (.wk w) (fun h => hr2 (wi h))]
          by_cases hr1 : w = w32
          · subst hr1; exact h4r1
          · rw [hfr4 (.wk w) (fun h => hr1 (wi h))]
            exact hPE3 w hr1 hr2
    rw [hS5eq] at hclr2
    have hldE := eLd (K := CK) (Γ := CΓ) (fun _ => Reg.init) v5
      (update (fun _ : CK => ([] : List (CΓ _))) CK.out [])
    have hite := eIF (p := .seq (unpZ w32 w1 true)
      (.seq (unpZ w33 w2 false)
      (.seq (addMag w1 w2 w3)
      (.seq (rvT w3 w4)
      (.seq stripLeadingZero emitToOut))))) hv3 (eS hclr1 hclr2)
    have hBnd : 1 + (pOB xs.length + (1 + pOB xs.length +
        (2 + 3 * (S2 .inp).length + (1 + (2 + 3 * (S2 (.wk w32)).length + (2 + 3 * ([] : List Tok).length)) + 1)))) ≤
        mainBound xs.length := by
      simp only [List.length_nil, pOB, mainBound]
      linarith
    exact ⟨[], eM (eS hld0 (eS hp1 (eS hp2 (eS hclrI (eS hite hldE))))) hBnd,
      fun n m G H hEq => absurd hEq (h2no n m G H)⟩
private noncomputable def sumCofactors (xs : List Bool) : List Bool :=
  (mainProg_spec xs).choose
private lemma sumCofactors_eq (n m : ℕ) (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)) :
    sumCofactors (encode G ++ encode H) = (spanningTrees G + spanningTrees H).bits :=
  (mainProg_spec (encode G ++ encode H)).choose_spec.2 n m G H rfl
private noncomputable def sumCofactors_poly :
    TM2ComputableInPolyTime id id sumCofactors where
  tm := compileProg CΓ .inp .out Reg.init mainProg
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 5001 + Polynomial.C 230000 * (Polynomial.X + Polynomial.C 2) ^ 10
  outputsFun := fun xs => Classical.choice (by
    have hex : EB mainProg (Reg.init, update (fun _ => []) .inp xs)
        (mainBound xs.length) (Reg.init, update (fun _ => []) .out (sumCofactors xs)) :=
      (mainProg_spec xs).choose_spec.1
    rcases hex with ⟨t, ht, hExec⟩
    let T : ℕ := ((Polynomial.C 5001 + Polynomial.C 230000 * (Polynomial.X + Polynomial.C 2) ^ 10 : Polynomial ℕ).eval xs.length)
    have hEval : T = mainBound xs.length + 1 := by
      dsimp only [T, mainBound]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
      ring
    have hOut := compileProg_outputs CΓ .inp .out Reg.init mainProg xs (sumCofactors xs) t T
      (by omega) hExec
    have h1 : List.map id xs = xs := List.map_id xs
    have h2 : List.map id (sumCofactors xs) = sumCofactors xs := List.map_id (sumCofactors xs)
    have hOut2 : Nonempty (TM2OutputsInTime (compileProg CΓ .inp .out Reg.init mainProg)
        xs (some (List.map id (sumCofactors xs))) T) :=
      (congrArg (fun b : List Bool => Nonempty (TM2OutputsInTime (compileProg CΓ .inp .out Reg.init mainProg)
        xs (some b) T)) h2).mpr hOut
    exact (congrArg (fun a : List Bool => Nonempty (TM2OutputsInTime (compileProg CΓ .inp .out Reg.init mainProg)
        a (some (List.map id (sumCofactors xs))) T)) h1).mpr hOut2)
end CofactorTM2
private theorem H3_proof : OMA.R_mo_415994_R1.H3 := by
  intro build hbuild
  obtain ⟨Mbuild⟩ := hbuild
  refine ⟨build ∘ sumCofactors, ⟨compPolyTM2 sumCofactors_poly Mbuild⟩, ?_⟩
  intro n m G H
  simp only [Function.comp_apply, sumCofactors_eq]
end OMA.P_mo_415994_R1_H3
theorem OMA.solution : OMA.R_mo_415994_R1.H3 := OMA.P_mo_415994_R1_H3.H3_proof
