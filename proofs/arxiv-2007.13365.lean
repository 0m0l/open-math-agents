import OMAStatements.S_arxiv_2007_13365
import Mathlib

open OMA.S_arxiv_2007_13365

private lemma chi_zero {I K : Type} [Fintype I] [DecidableEq I] [CommMonoid K] [DecidableEq K]
    (ζ : I → I → K → K → Kˣ) {v : I → ℕ} (t : Vars K v) :
    chi ζ 0 t = 1 := by
  simp [chi]

private lemma chi_single {I K : Type} [Fintype I] [DecidableEq I] [CommMonoid K] [DecidableEq K]
    (ζ : I → I → K → K → Kˣ) (i : I) (z : K) (e : ℤ) {v : I → ℕ} (t : Vars K v) :
    chi ζ (Finsupp.single (i, z) e) t = (psiRatio ζ i z t) ^ e := by
  unfold chi
  exact Finsupp.prod_single_index (by simp)

private lemma chi_add {I K : Type} [Fintype I] [DecidableEq I] [CommMonoid K] [DecidableEq K]
    (ζ : I → I → K → K → Kˣ) (m₁ m₂ : CartanMon I K) {v : I → ℕ} (t : Vars K v) :
    chi ζ (m₁ + m₂) t = chi ζ m₁ t * chi ζ m₂ t := by
  unfold chi
  exact Finsupp.prod_add_index' (fun _ => zpow_zero _) (fun _ => zpow_add _)

private lemma chi_neg {I K : Type} [Fintype I] [DecidableEq I] [CommMonoid K] [DecidableEq K]
    (ζ : I → I → K → K → Kˣ) (m : CartanMon I K) {v : I → ℕ} (t : Vars K v) :
    chi ζ (-m) t = (chi ζ m t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← chi_add, neg_add_cancel, chi_zero]

private lemma chi_sum {α I K : Type} [Fintype I] [DecidableEq I] [CommMonoid K] [DecidableEq K]
    (ζ : I → I → K → K → Kˣ) (s : Finset α) (f : α → CartanMon I K)
    {v : I → ℕ} (t : Vars K v) :
    chi ζ (∑ x ∈ s, f x) t = ∏ x ∈ s, chi ζ (f x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add, ih]

private lemma chi_psiDeg {I K : Type} [Fintype I] [DecidableEq I] [CommMonoid K] [DecidableEq K]
    (ζ : I → I → K → K → Kˣ) {v₁ v₂ : I → ℕ}
    (t₁ : Vars K v₁) (t₂ : Vars K v₂) :
    chi ζ (psiDeg t₂) t₁ = pairFac ζ t₂ t₁ * (pairFac ζ t₁ t₂)⁻¹ := by
  unfold psiDeg
  rw [chi_sum]
  simp_rw [chi_sum, chi_single, zpow_one, psiRatio, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib]
  congr 1
  · unfold pairFac1L pairFac
    exact Finset.prod_congr rfl fun _ _ => Finset.prod_comm
  · congr 1
    unfold pairFac1R pairFac
    calc ∏ i : I, ∏ a : Fin (v₂ i), ∏ j : I, ∏ b : Fin (v₁ j), ζ j i (t₁ j b) (t₂ i a)
        = ∏ i : I, ∏ j : I, ∏ a : Fin (v₂ i), ∏ b : Fin (v₁ j), ζ j i (t₁ j b) (t₂ i a) :=
          Finset.prod_congr rfl fun _ _ => Finset.prod_comm
      _ = ∏ j : I, ∏ i : I, ∏ a : Fin (v₂ i), ∏ b : Fin (v₁ j), ζ j i (t₁ j b) (t₂ i a) :=
          Finset.prod_comm
      _ = ∏ j : I, ∏ i : I, ∏ b : Fin (v₁ j), ∏ a : Fin (v₂ i), ζ j i (t₁ j b) (t₂ i a) :=
          Finset.prod_congr rfl fun _ _ => Finset.prod_congr rfl fun _ _ => Finset.prod_comm

private lemma twist_single {I K : Type} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K]
    (ζ : I → I → K → K → Kˣ) {v : I → ℕ} (t : Vars K v) (m : CartanMon I K) (c : K) :
    twist ζ t (AddMonoidAlgebra.single m c) =
      AddMonoidAlgebra.single m ((((chi ζ m t)⁻¹ : Kˣ) : K) * c) := by
  unfold twist
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  rfl

private lemma antipodePt_single {I K : Type} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K]
    (ζ : I → I → K → K → Kˣ) (v : I → ℕ) (t : Vars K v) (m : CartanMon I K) (c : K) :
    antipodePt ζ v t (AddMonoidAlgebra.single m c) =
      (-1 : K) ^ totalDeg v •
        AddMonoidAlgebra.single (-(psiDeg t) - m) ((chi ζ m t : K) * c) := by
  unfold antipodePt
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp),
    AddMonoidAlgebra.single_mul_single, one_mul, sub_eq_add_neg]

private lemma psiDeg_zero {I K : Type} [Fintype I] [DecidableEq I] [DecidableEq K]
    (t : Vars K (0 : I → ℕ)) :
    psiDeg t = 0 := by
  simp [psiDeg]

private lemma pairFac_zero_left {I K : Type} [Fintype I] [CommMonoid K]
    (ζ : I → I → K → K → Kˣ) {v₂ : I → ℕ}
    (t₁ : Vars K (0 : I → ℕ)) (t₂ : Vars K v₂) :
    pairFac ζ t₁ t₂ = 1 := by
  simp [pairFac]

private lemma pairFac_zero_right {I K : Type} [Fintype I] [CommMonoid K]
    (ζ : I → I → K → K → Kˣ) {v₁ : I → ℕ}
    (t₁ : Vars K v₁) (t₂ : Vars K (0 : I → ℕ)) :
    pairFac ζ t₁ t₂ = 1 := by
  simp [pairFac]

private lemma psiDeg_left_add_right {I K : Type} [Fintype I] [DecidableEq I] [DecidableEq K]
    {v₁ v₂ : I → ℕ} (σ : ∀ i : I, Equiv.Perm (Fin (v₁ i + v₂ i)))
    (t : Vars K (v₁ + v₂)) :
    psiDeg (leftPart σ t) + psiDeg (rightPart σ t) = psiDeg t := by
  unfold psiDeg leftPart rightPart
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_add (f := fun x => Finsupp.single (i, t i (σ i x)) (1 : ℤ))]
  exact Equiv.sum_comp (σ i) (fun x => Finsupp.single (i, t i x) (1 : ℤ))

private lemma strictMono_perm_eq_refl {m : ℕ} (σ : Equiv.Perm (Fin m)) (h : StrictMono σ) :
    σ = Equiv.refl _ := by
  ext x
  have h1 : x ≤ σ x := h.id_le x
  have hinv : StrictMono σ.symm := fun a b hab => by
    by_contra hba
    push Not at hba
    exact (not_le_of_gt hab) (by simpa using h.monotone hba)
  have h2 : σ x ≤ x := by simpa using hinv.id_le (σ x)
  exact le_antisymm h2 h1

private lemma isShuffle_zero_left {q : ℕ} (σ : Equiv.Perm (Fin (0 + q))) :
    IsShuffle 0 q σ ↔ σ = Equiv.refl _ := by
  constructor
  · intro ⟨_, h₂⟩
    have hsm : StrictMono σ := fun a b hab => by
      have := h₂ (a := ⟨a.val, by omega⟩) (b := ⟨b.val, by omega⟩) (by show a.val < b.val; exact hab)
      dsimp only at this
      have ha : Fin.natAdd 0 ⟨a.val, by omega⟩ = a := Fin.ext (by simp)
      have hb : Fin.natAdd 0 ⟨b.val, by omega⟩ = b := Fin.ext (by simp)
      rwa [ha, hb] at this
    exact strictMono_perm_eq_refl σ hsm
  · rintro rfl
    exact ⟨fun a => Fin.elim0 a, fun a b h => by
      change (0 + a.val) < (0 + b.val); have : a.val < b.val := h; omega⟩

private lemma isShuffle_zero_right {p : ℕ} (σ : Equiv.Perm (Fin (p + 0))) :
    IsShuffle p 0 σ ↔ σ = Equiv.refl _ := by
  constructor
  · intro ⟨h₁, _⟩
    have hsm : StrictMono σ := fun a b hab => by
      have := h₁ (a := ⟨a.val, by omega⟩) (b := ⟨b.val, by omega⟩) (by show a.val < b.val; exact hab)
      dsimp only at this
      have ha : Fin.castAdd 0 ⟨a.val, by omega⟩ = a := Fin.ext (by simp)
      have hb : Fin.castAdd 0 ⟨b.val, by omega⟩ = b := Fin.ext (by simp)
      rwa [ha, hb] at this
    exact strictMono_perm_eq_refl σ hsm
  · rintro rfl
    exact ⟨fun a b h => by change a.val < b.val; exact h, fun a => Fin.elim0 a⟩

private lemma shuffles_zero_left {I : Type} [Fintype I] [DecidableEq I] (v : I → ℕ) :
    Shuffles (0 : I → ℕ) v = {fun i => Equiv.refl (Fin ((0 : ℕ) + v i))} := by
  ext σ
  simp only [Shuffles, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h; funext i; exact (isShuffle_zero_left (σ i)).mp (h i)
  · rintro rfl i; exact (isShuffle_zero_left _).mpr rfl

private lemma shuffles_zero_right {I : Type} [Fintype I] [DecidableEq I] (v : I → ℕ) :
    Shuffles v (0 : I → ℕ) = {fun i => Equiv.refl (Fin (v i + (0 : ℕ)))} := by
  ext σ
  simp only [Shuffles, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h; funext i; exact (isShuffle_zero_right (σ i)).mp (h i)
  · rintro rfl i; exact (isShuffle_zero_right _).mpr rfl

private lemma card_isShuffle (p q : ℕ) :
    (letI := Classical.decPred (IsShuffle p q)
     (Finset.univ.filter (IsShuffle p q)).card) = (p + q).choose p := by
  classical
  let e : {σ : Equiv.Perm (Fin (p + q)) // IsShuffle p q σ} ≃
      {s : Finset (Fin (p + q)) // s.card = p} :=
    { toFun := fun ⟨σ, hσ⟩ =>
        ⟨Finset.univ.image (fun a : Fin p => σ (Fin.castAdd q a)), by
          rw [Finset.card_image_of_injective _
            (fun a b hab => Fin.castAdd_injective p q (σ.injective hab)),
            Finset.card_fin]⟩
      invFun := fun ⟨s, hs⟩ =>
        have hsc : sᶜ.card = q := by
          rw [Finset.card_compl, Fintype.card_fin, hs]; omega
        let f₁ := s.orderIsoOfFin hs
        let f₂ := sᶜ.orderIsoOfFin hsc
        let g : Fin (p + q) → Fin (p + q) :=
          Fin.addCases (fun a => (f₁ a).val) (fun b => (f₂ b).val)
        have hg_inj : Function.Injective g := by
          intro x y hxy
          induction x using Fin.addCases with
          | left a =>
            induction y using Fin.addCases with
            | left a' =>
              simp only [g, Fin.addCases_left] at hxy
              exact congrArg (Fin.castAdd q) (f₁.injective (Subtype.ext hxy))
            | right b' =>
              simp only [g, Fin.addCases_left, Fin.addCases_right] at hxy
              have hm : (f₂ b').val ∈ s := hxy ▸ (f₁ a).2
              exact absurd hm (Finset.mem_compl.mp (f₂ b').2)
          | right b =>
            induction y using Fin.addCases with
            | left a' =>
              simp only [g, Fin.addCases_left, Fin.addCases_right] at hxy
              have hm : (f₂ b).val ∈ s := hxy.symm ▸ (f₁ a').2
              exact absurd hm (Finset.mem_compl.mp (f₂ b).2)
            | right b' =>
              simp only [g, Fin.addCases_right] at hxy
              exact congrArg (Fin.natAdd p) (f₂.injective (Subtype.ext hxy))
        ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj),
         ⟨fun a₁ a₂ h => by
            dsimp only
            rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply]
            simp only [g, Fin.addCases_left]
            exact f₁.lt_iff_lt.mpr h,
          fun b₁ b₂ h => by
            dsimp only
            rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply]
            simp only [g, Fin.addCases_right]
            exact f₂.lt_iff_lt.mpr h⟩⟩
      left_inv := fun ⟨σ, hσ⟩ => by
        apply Subtype.ext; ext x
        set s : Finset (Fin (p + q)) :=
          Finset.univ.image (fun a : Fin p => σ (Fin.castAdd q a))
        have hs : s.card = p := by
          rw [Finset.card_image_of_injective _
            (fun a b hab => Fin.castAdd_injective p q (σ.injective hab)),
            Finset.card_fin]
        have hsc : sᶜ.card = q := by
          rw [Finset.card_compl, Fintype.card_fin, hs]; omega
        let σ₁ : Fin p ≃o s :=
          StrictMono.orderIsoOfSurjective
            (fun a => ⟨σ (Fin.castAdd q a), Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)
            hσ.1
            (fun ⟨y, hy⟩ => by
              rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩
              exact ⟨a, rfl⟩)
        let σ₂ : Fin q ≃o (sᶜ : Finset (Fin (p + q))) :=
          StrictMono.orderIsoOfSurjective
            (fun b => ⟨σ (Fin.natAdd p b), Finset.mem_compl.mpr fun hm => by
              rcases Finset.mem_image.mp hm with ⟨a, _, ha⟩
              have heq := σ.injective ha
              have := congrArg Fin.val heq
              simp only [Fin.val_castAdd, Fin.val_natAdd] at this
              omega⟩)
            hσ.2
            (fun ⟨y, hy⟩ => by
              have hsurj : ∀ x : Fin (p + q), σ x = y → ∃ b : Fin q, σ (Fin.natAdd p b) = y := by
                intro x hx
                induction x using Fin.addCases with
                | left a =>
                  exfalso
                  have : y ∈ s := by
                    rw [← hx]; exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
                  exact Finset.mem_compl.mp hy this
                | right b => exact ⟨b, hx⟩
              rcases hsurj (σ.symm y) (σ.apply_symm_apply y) with ⟨b, hb⟩
              exact ⟨b, Subtype.ext hb⟩)
        have h1 : s.orderIsoOfFin hs = σ₁ := by
          exact Subsingleton.elim _ _
        have h2 : sᶜ.orderIsoOfFin hsc = σ₂ := Subsingleton.elim _ _
        induction x using Fin.addCases with
        | left a =>
          dsimp only
          rw [Equiv.ofBijective_apply]
          simp only [Fin.addCases_left]
          exact congrArg (fun z => (z.val : ℕ)) (DFunLike.congr_fun h1 a)
        | right b =>
          dsimp only
          rw [Equiv.ofBijective_apply]
          simp only [Fin.addCases_right]
          exact congrArg (fun z => (z.val : ℕ)) (DFunLike.congr_fun h2 b)
      right_inv := fun ⟨s, hs⟩ => by
        apply Subtype.ext; ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, rfl⟩
          rw [Equiv.ofBijective_apply]
          simp only [Fin.addCases_left]
          exact (s.orderIsoOfFin hs a).2
        · intro hx
          refine ⟨(s.orderIsoOfFin hs).symm ⟨x, hx⟩, ?_⟩
          rw [Equiv.ofBijective_apply]
          simp only [Fin.addCases_left]
          exact congrArg Subtype.val ((s.orderIsoOfFin hs).apply_symm_apply ⟨x, hx⟩) }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_subtype]
  have hps : (Finset.univ.filter fun s : Finset (Fin (p + q)) => s.card = p) =
      Finset.powersetCard p Finset.univ := by
    ext s; simp [Finset.mem_powersetCard]
  rw [hps, Finset.card_powersetCard, Finset.card_fin]

private lemma card_shuffles {I : Type} [Fintype I] [DecidableEq I] (v₁ v₂ : I → ℕ) :
    (Shuffles v₁ v₂).card = ∏ i : I, (v₁ i + v₂ i).choose (v₁ i) := by
  classical
  let e : {σ : ∀ i : I, Equiv.Perm (Fin (v₁ i + v₂ i)) // ∀ i : I, IsShuffle (v₁ i) (v₂ i) (σ i)} ≃
      ∀ i : I, {τ : Equiv.Perm (Fin (v₁ i + v₂ i)) // IsShuffle (v₁ i) (v₂ i) τ} :=
    { toFun := fun ⟨σ, hσ⟩ i => ⟨σ i, hσ i⟩
      invFun := fun τ => ⟨fun i => (τ i).1, fun i => (τ i).2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  calc (Shuffles v₁ v₂).card
      = Fintype.card {σ : ∀ i : I, Equiv.Perm (Fin (v₁ i + v₂ i)) //
          ∀ i : I, IsShuffle (v₁ i) (v₂ i) (σ i)} := by
        unfold Shuffles
        rw [← Fintype.card_subtype]
    _ = Fintype.card (∀ i : I, {τ : Equiv.Perm (Fin (v₁ i + v₂ i)) //
          IsShuffle (v₁ i) (v₂ i) τ}) := Fintype.card_congr e
    _ = ∏ i : I, Fintype.card {τ : Equiv.Perm (Fin (v₁ i + v₂ i)) //
          IsShuffle (v₁ i) (v₂ i) τ} := Fintype.card_pi
    _ = ∏ i : I, (v₁ i + v₂ i).choose (v₁ i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Fintype.card_subtype]
        exact card_isShuffle (v₁ i) (v₂ i)

private def finSwapAdd (p q : ℕ) : Fin (q + p) ≃ Fin (p + q) :=
  (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin q) (Fin p))).trans finSumFinEquiv

private lemma finSwapAdd_castAdd (p q : ℕ) (b : Fin q) :
    finSwapAdd p q (Fin.castAdd p b) = Fin.natAdd p b := by
  simp [finSwapAdd, ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]

private lemma finSwapAdd_natAdd (p q : ℕ) (a : Fin p) :
    finSwapAdd p q (Fin.natAdd q a) = Fin.castAdd q a := by
  simp [finSwapAdd, ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]

private def swapShuffle {I : Type} {v₁ v₂ : I → ℕ}
    (σ : ∀ i : I, Equiv.Perm (Fin (v₁ i + v₂ i))) :
    ∀ i : I, Equiv.Perm (Fin (v₂ i + v₁ i)) :=
  fun i => (finSwapAdd (v₁ i) (v₂ i)).trans
    ((σ i).trans (Fin.castOrderIso (Nat.add_comm (v₁ i) (v₂ i))).toEquiv)

private lemma swapShuffle_isShuffle {I : Type} {v₁ v₂ : I → ℕ}
    (σ : ∀ i : I, Equiv.Perm (Fin (v₁ i + v₂ i)))
    (hσ : ∀ i : I, IsShuffle (v₁ i) (v₂ i) (σ i)) :
    ∀ i : I, IsShuffle (v₂ i) (v₁ i) (swapShuffle σ i) := by
  intro i
  refine ⟨?_, ?_⟩
  · intro b₁ b₂ hb
    simp only [swapShuffle, Equiv.trans_apply, finSwapAdd_castAdd]
    exact (hσ i).2 hb
  · intro a₁ a₂ ha
    simp only [swapShuffle, Equiv.trans_apply, finSwapAdd_natAdd]
    exact (hσ i).1 ha

private lemma leftPart_swapShuffle {I K : Type} {v₁ v₂ : I → ℕ}
    (σ : ∀ i : I, Equiv.Perm (Fin (v₁ i + v₂ i))) (t : Vars K (v₁ + v₂)) :
    leftPart (swapShuffle σ) (castVarsAdd t) = rightPart σ t := by
  funext i b
  simp only [leftPart, rightPart, castVarsAdd, swapShuffle, Equiv.trans_apply, finSwapAdd_castAdd]
  rfl

private lemma rightPart_swapShuffle {I K : Type} {v₁ v₂ : I → ℕ}
    (σ : ∀ i : I, Equiv.Perm (Fin (v₁ i + v₂ i))) (t : Vars K (v₁ + v₂)) :
    rightPart (swapShuffle σ) (castVarsAdd t) = leftPart σ t := by
  funext i a
  simp only [leftPart, rightPart, castVarsAdd, swapShuffle, Equiv.trans_apply, finSwapAdd_natAdd]
  rfl

private lemma swapShuffle_invol {I : Type} {v₁ v₂ : I → ℕ}
    (σ : ∀ i : I, Equiv.Perm (Fin (v₁ i + v₂ i))) :
    swapShuffle (swapShuffle σ) = σ := by
  funext i
  ext x
  refine Fin.addCases (fun a => ?_) (fun b => ?_) x
  · simp only [swapShuffle, Equiv.trans_apply, finSwapAdd_castAdd, finSwapAdd_natAdd]
    rfl
  · simp only [swapShuffle, Equiv.trans_apply, finSwapAdd_castAdd, finSwapAdd_natAdd]
    rfl

private lemma totalDeg_add {I : Type} [Fintype I] (v₁ v₂ : I → ℕ) :
    totalDeg (v₁ + v₂) = totalDeg v₁ + totalDeg v₂ := by
  unfold totalDeg
  exact Finset.sum_add_distrib

private lemma splitF_left_right {I K : Type} {v : I → ℕ}
    (f : Vars K v → K) (hf : IsSym v f) (s : splitSub v)
    (σ : ∀ i : I, Equiv.Perm (Fin (s.1 i + (v - s.1) i)))
    (t : Vars K v) :
    let hadd : s.1 + (v - s.1) = v := by
      funext i; change s.1 i + (v i - s.1 i) = v i; have := s.2 i; omega
    let t' : Vars K (s.1 + (v - s.1)) := fun i a => t i (a.cast (congrFun hadd i))
    splitF s.2 f (leftPart σ t') (rightPart σ t') = f t := by
  intro hadd t'
  let τ : ∀ i : I, Equiv.Perm (Fin (v i)) := fun i =>
    (Fin.castOrderIso (congrFun hadd i).symm).toEquiv.trans
      ((σ i).trans (Fin.castOrderIso (congrFun hadd i)).toEquiv)
  have heq : (fun i (a : Fin (v i)) =>
      joinVars (leftPart σ t') (rightPart σ t') i
        (a.cast (show v i = s.1 i + (v i - s.1 i) by have := s.2 i; omega))) =
      fun i a => t i (τ i a) := by
    funext i a
    unfold joinVars leftPart rightPart
    set b : Fin (s.1 i + (v - s.1) i) := a.cast (congrFun hadd i).symm
    split_ifs with hb
    · have hcast : b = Fin.castAdd ((v - s.1) i) ⟨b.val, hb⟩ := Fin.ext rfl
      show t i ((σ i (Fin.castAdd ((v - s.1) i) ⟨b.val, hb⟩)).cast (congrFun hadd i)) =
        t i ((σ i b).cast (congrFun hadd i))
      rw [← hcast]
    · have hcast : b = Fin.natAdd (s.1 i)
          ⟨b.val - s.1 i, by
            have hb_lt := b.isLt
            simp only [Pi.sub_apply] at hb_lt ⊢
            omega⟩ :=
        Fin.ext (by simp; omega)
      show t i ((σ i (Fin.natAdd (s.1 i) _)).cast (congrFun hadd i)) =
        t i ((σ i b).cast (congrFun hadd i))
      rw [← hcast]
  unfold splitF
  rw [heq]
  exact hf τ t

private lemma shMul_ofPsi_left {I K : Type} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K]
    (ζ : I → I → K → K → Kˣ) (i : I) (z : K) {v : I → ℕ}
    (F : ExtElem K v) (t : Vars K (0 + v)) :
    shMul ζ (ofPsi i z) F t =
      AddMonoidAlgebra.single (Finsupp.single (i, z) (1 : ℤ)) (1 : K) *
        F (fun j a => t j (Fin.natAdd 0 a)) := by
  unfold shMul
  rw [shuffles_zero_left, Finset.sum_singleton, pairFac_zero_left, Units.val_one,
    show AddMonoidAlgebra.single (0 : CartanMon I K) (1 : K) = 1 from rfl, mul_one]
  have htw : ∀ x : AddMonoidAlgebra K (CartanMon I K),
      twist ζ (leftPart (fun j => Equiv.refl (Fin (0 + v j))) t) x = x := fun x => by
    unfold twist
    have : ∀ m : CartanMon I K, chi ζ m (leftPart (fun j => Equiv.refl (Fin (0 + v j))) t) = 1 :=
      fun m => by
        unfold chi
        exact Finset.prod_eq_one (fun p _ => by
          have h1 : pairFac1L ζ p.1 p.2 (leftPart (fun j => Equiv.refl (Fin (0 + v j))) t) = 1 :=
            Finset.prod_eq_one fun _ _ => Finset.prod_of_isEmpty _
          have h2 : pairFac1R ζ (leftPart (fun j => Equiv.refl (Fin (0 + v j))) t) p.1 p.2 = 1 :=
            Finset.prod_eq_one fun _ _ => Finset.prod_of_isEmpty _
          simp only [psiRatio, h1, h2, inv_one, mul_one, one_zpow])
    have hsum : (x.coeff.sum fun m c =>
        AddMonoidAlgebra.single m (((chi ζ m (leftPart (fun j => Equiv.refl (Fin (0 + v j))) t))⁻¹ : Kˣ) • c)) =
        x.coeff.sum fun m c => AddMonoidAlgebra.single m c :=
      Finset.sum_congr rfl fun m _ => by dsimp only; rw [this m, inv_one, one_smul]
    rw [hsum]; clear hsum this
    cases x with | ofCoeff c =>
    induction c using Finsupp.induction with
    | zero => simp
    | single_add m r c hm hr ih =>
      rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => AddMonoidAlgebra.single_add _ _ _),
        Finsupp.sum_single_index (by simp), ih]
      rfl
  rw [htw]; rfl

private lemma shMul_ofPsiInv_right {I K : Type} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K]
    (ζ : I → I → K → K → Kˣ) (i : I) (z : K) {v : I → ℕ}
    (F : ExtElem K v) (t : Vars K (v + 0)) :
    shMul ζ F (ofPsiInv i z) t =
      F (fun j a => t j (Fin.castAdd 0 a)) *
        AddMonoidAlgebra.single (Finsupp.single (i, z) (-1 : ℤ))
          (psiRatio ζ i z (fun j a => t j (Fin.castAdd 0 a)) : K) := by
  unfold shMul
  rw [shuffles_zero_right, Finset.sum_singleton, pairFac_zero_right, Units.val_one,
    show AddMonoidAlgebra.single (0 : CartanMon I K) (1 : K) = 1 from rfl, mul_one]
  unfold ofPsiInv
  rw [twist_single, chi_single, zpow_neg_one, inv_inv, mul_one]
  rfl

private lemma shMul_ofPsi_right {I K : Type} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K]
    (ζ : I → I → K → K → Kˣ) (i : I) (z : K) {v : I → ℕ}
    (F : ExtElem K v) (t : Vars K (v + 0)) :
    shMul ζ F (ofPsi i z) t =
      F (fun j a => t j (Fin.castAdd 0 a)) *
        AddMonoidAlgebra.single (Finsupp.single (i, z) (1 : ℤ))
          (((psiRatio ζ i z (fun j a => t j (Fin.castAdd 0 a)))⁻¹ : Kˣ) : K) := by
  unfold shMul
  rw [shuffles_zero_right, Finset.sum_singleton, pairFac_zero_right, Units.val_one,
    show AddMonoidAlgebra.single (0 : CartanMon I K) (1 : K) = 1 from rfl, mul_one]
  unfold ofPsi
  rw [twist_single, chi_single, zpow_one, mul_one]
  rfl

private lemma shMul_ofPsiInv_left {I K : Type} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K]
    (ζ : I → I → K → K → Kˣ) (i : I) (z : K) {v : I → ℕ}
    (F : ExtElem K v) (t : Vars K (0 + v)) :
    shMul ζ (ofPsiInv i z) F t =
      AddMonoidAlgebra.single (Finsupp.single (i, z) (-1 : ℤ)) (1 : K) *
        F (fun j a => t j (Fin.natAdd 0 a)) := by
  unfold shMul
  rw [shuffles_zero_left, Finset.sum_singleton, pairFac_zero_left, Units.val_one,
    show AddMonoidAlgebra.single (0 : CartanMon I K) (1 : K) = 1 from rfl, mul_one]
  have htw : ∀ x : AddMonoidAlgebra K (CartanMon I K),
      twist ζ (leftPart (fun j => Equiv.refl (Fin (0 + v j))) t) x = x := fun x => by
    unfold twist
    have : ∀ m : CartanMon I K, chi ζ m (leftPart (fun j => Equiv.refl (Fin (0 + v j))) t) = 1 :=
      fun m => by
        unfold chi
        exact Finset.prod_eq_one (fun p _ => by
          have h1 : pairFac1L ζ p.1 p.2 (leftPart (fun j => Equiv.refl (Fin (0 + v j))) t) = 1 :=
            Finset.prod_eq_one fun _ _ => Finset.prod_of_isEmpty _
          have h2 : pairFac1R ζ (leftPart (fun j => Equiv.refl (Fin (0 + v j))) t) p.1 p.2 = 1 :=
            Finset.prod_eq_one fun _ _ => Finset.prod_of_isEmpty _
          simp only [psiRatio, h1, h2, inv_one, mul_one, one_zpow])
    have hsum : (x.coeff.sum fun m c =>
        AddMonoidAlgebra.single m (((chi ζ m (leftPart (fun j => Equiv.refl (Fin (0 + v j))) t))⁻¹ : Kˣ) • c)) =
        x.coeff.sum fun m c => AddMonoidAlgebra.single m c :=
      Finset.sum_congr rfl fun m _ => by dsimp only; rw [this m, inv_one, one_smul]
    rw [hsum]; clear hsum this
    cases x with | ofCoeff c =>
    induction c using Finsupp.induction with
    | zero => simp
    | single_add m r c hm hr ih =>
      rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => AddMonoidAlgebra.single_add _ _ _),
        Finsupp.sum_single_index (by simp), ih]
      rfl
  rw [htw]; rfl

private lemma single_sum_eq {α K M : Type} [Semiring K] [AddMonoid M]
    (s : Finset α) (m : M) (f : α → K) :
    AddMonoidAlgebra.single m (∑ x ∈ s, f x) = ∑ x ∈ s, AddMonoidAlgebra.single m (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, AddMonoidAlgebra.single_add]

private lemma binom_sum_eq {I K : Type} [Fintype I] [DecidableEq I] [Field K]
    (v : I → ℕ) (inst : Fintype (splitSub v)) (a : K) :
    @Finset.sum (splitSub v) K _ (@Finset.univ (splitSub v) inst)
      (fun s => (∏ i : I, ((v i).choose (s.1 i) : K)) * a ^ (∑ i : I, s.1 i)) =
    ∏ i : I, (a + 1) ^ (v i) := by
  let eSplit : splitSub v ≃ ∀ i : I, Fin (v i + 1) :=
    { toFun := fun s i => ⟨s.1 i, Nat.lt_succ_of_le (s.2 i)⟩
      invFun := fun g => ⟨fun i => (g i).val, fun i => Nat.le_of_lt_succ (g i).isLt⟩
      left_inv := fun s => Subtype.ext (by funext i; rfl)
      right_inv := fun g => by funext i; exact Fin.ext rfl }
  have hsum_eq :
      @Finset.sum (splitSub v) K _ (@Finset.univ (splitSub v) inst)
        (fun s => (∏ i : I, ((v i).choose (s.1 i) : K)) * a ^ (∑ i : I, s.1 i)) =
      ∑ g : ∀ i : I, Fin (v i + 1),
        ∏ i : I, (a ^ (g i).val * ((v i).choose (g i).val : K)) := by
    letI : Fintype (splitSub v) := inst
    refine Fintype.sum_equiv eSplit _ _ fun s => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_comm]
    rfl
  rw [hsum_eq, ← Fintype.prod_sum
    (fun i (k : Fin (v i + 1)) => a ^ k.val * ((v i).choose k.val : K))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun k => a ^ k * ((v i).choose k : K))]
  simpa using (add_pow a (1 : K) (v i)).symm

private lemma prod_neg_one_add_one {I K : Type} [Fintype I] [Field K] (v : I → ℕ) :
    (∏ i : I, ((-1 : K) + 1) ^ (v i)) = if v = 0 then 1 else 0 := by
  simp only [neg_add_cancel]
  split_ifs with hv
  · subst hv; simp
  · have hex : ∃ i : I, v i ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)

private lemma muSLeft_eq {I K : Type} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K]
    (ζ : I → I → K → K → Kˣ) (v : I → ℕ) (f : Vars K v → K) (hf : IsSym v f) (t : Vars K v) :
    muSLeftCoprod ζ v f t = if v = 0 then AddMonoidAlgebra.single 0 (f t) else 0 := by
  unfold muSLeftCoprod
  dsimp only
  set instS : Fintype (splitSub v) := Fintype.ofEquiv (∀ i : I, Fin (v i + 1))
    { toFun := fun g => ⟨fun i => (g i).val, fun i => Nat.le_of_lt_succ (g i).isLt⟩
      invFun := fun s i => ⟨s.1 i, Nat.lt_succ_of_le (s.2 i)⟩
      left_inv := fun g => by funext i; exact Fin.ext rfl
      right_inv := fun s => Subtype.ext (by funext i; rfl) }
  have hsum :
      @Finset.sum (splitSub v) (AddMonoidAlgebra K (CartanMon I K)) _
        (@Finset.univ (splitSub v) instS)
        (fun s =>
          let hadd : s.1 + (v - s.1) = v := by
            funext i; change s.1 i + (v i - s.1 i) = v i; have := s.2 i; omega
          let t' : Vars K (s.1 + (v - s.1)) := fun i a => t i (a.cast (congrFun hadd i))
          ∑ σ ∈ Shuffles s.1 (v - s.1),
            antipodePt ζ s.1 (leftPart σ t')
              (AddMonoidAlgebra.single (psiDeg (rightPart σ t'))
                (splitF s.2 f (leftPart σ t') (rightPart σ t') *
                  (((pairFac ζ (rightPart σ t') (leftPart σ t'))⁻¹ : Kˣ) : K))) *
              twist ζ (leftPart σ t') (AddMonoidAlgebra.single 0 (1 : K)) *
              AddMonoidAlgebra.single 0 (pairFac ζ (leftPart σ t') (rightPart σ t') : K)) =
      (@Finset.sum (splitSub v) K _ (@Finset.univ (splitSub v) instS)
        (fun s => (∏ i : I, ((v i).choose (s.1 i) : K)) * (-1 : K) ^ (∑ i : I, s.1 i))) •
        AddMonoidAlgebra.single (-(psiDeg t)) (f t) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hadd : s.1 + (v - s.1) = v := by
      funext i; change s.1 i + (v i - s.1 i) = v i; have := s.2 i; omega
    let t' : Vars K (s.1 + (v - s.1)) := fun i a => t i (a.cast (congrFun hadd i))
    have hinner : ∀ σ ∈ Shuffles s.1 (v - s.1),
        antipodePt ζ s.1 (leftPart σ t')
          (AddMonoidAlgebra.single (psiDeg (rightPart σ t'))
            (splitF s.2 f (leftPart σ t') (rightPart σ t') *
              (((pairFac ζ (rightPart σ t') (leftPart σ t'))⁻¹ : Kˣ) : K))) *
          twist ζ (leftPart σ t') (AddMonoidAlgebra.single 0 (1 : K)) *
          AddMonoidAlgebra.single 0 (pairFac ζ (leftPart σ t') (rightPart σ t') : K) =
        (-1 : K) ^ (∑ i : I, s.1 i) • AddMonoidAlgebra.single (-(psiDeg t)) (f t) := by
      intro σ _
      set t₁ := leftPart σ t'
      set t₂ := rightPart σ t'
      rw [antipodePt_single, twist_single, chi_zero, inv_one, Units.val_one, one_mul,
        show AddMonoidAlgebra.single (0 : CartanMon I K) (1 : K) = 1 from rfl, mul_one,
        smul_mul_assoc, AddMonoidAlgebra.single_mul_single, add_zero, chi_psiDeg,
        splitF_left_right f hf s σ t]
      have hdeg : -(psiDeg t₁) - psiDeg t₂ = -(psiDeg t) := by
        rw [sub_eq_add_neg, ← neg_add, psiDeg_left_add_right]
        congr 1; unfold psiDeg
        refine Finset.sum_congr rfl fun i _ => ?_
        exact Equiv.sum_comp (Fin.castOrderIso (congrFun hadd i)).toEquiv
          (fun x => Finsupp.single (i, t i x) (1 : ℤ))
      have hfac :
          ((pairFac ζ t₂ t₁ * (pairFac ζ t₁ t₂)⁻¹ : Kˣ) : K) *
            (f t * (((pairFac ζ t₂ t₁)⁻¹ : Kˣ) : K)) * (pairFac ζ t₁ t₂ : K) = f t := by
        simp only [Units.val_mul]
        have h1 : (pairFac ζ t₂ t₁ : K) * (((pairFac ζ t₂ t₁)⁻¹ : Kˣ) : K) = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        have h2 : (((pairFac ζ t₁ t₂)⁻¹ : Kˣ) : K) * (pairFac ζ t₁ t₂ : K) = 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        calc (pairFac ζ t₂ t₁ : K) * (((pairFac ζ t₁ t₂)⁻¹ : Kˣ) : K) *
              (f t * (((pairFac ζ t₂ t₁)⁻¹ : Kˣ) : K)) * (pairFac ζ t₁ t₂ : K)
            = f t * ((pairFac ζ t₂ t₁ : K) * (((pairFac ζ t₂ t₁)⁻¹ : Kˣ) : K)) *
                ((((pairFac ζ t₁ t₂)⁻¹ : Kˣ) : K) * (pairFac ζ t₁ t₂ : K)) := by ring
          _ = f t := by rw [h1, h2, mul_one, mul_one]
      rw [hdeg, hfac]; rfl
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_shuffles,
      ← Nat.cast_smul_eq_nsmul K, smul_smul]
    congr 1; simp only [Nat.cast_prod]
    congr 1; refine Finset.prod_congr rfl fun i _ => ?_
    congr 1; congr 1
    have hi := s.2 i; change s.1 i + (v i - s.1 i) = v i; omega
  rw [hsum, binom_sum_eq v instS (-1), prod_neg_one_add_one]
  split_ifs with hv
  · subst hv; simp [psiDeg_zero]
  · simp

private lemma muSRight_eq {I K : Type} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K]
    (ζ : I → I → K → K → Kˣ) (v : I → ℕ) (f : Vars K v → K) (hf : IsSym v f) (t : Vars K v) :
    muSRightCoprod ζ v f t = if v = 0 then AddMonoidAlgebra.single 0 (f t) else 0 := by
  unfold muSRightCoprod
  dsimp only
  set instS : Fintype (splitSub v) := Fintype.ofEquiv (∀ i : I, Fin (v i + 1))
    { toFun := fun g => ⟨fun i => (g i).val, fun i => Nat.le_of_lt_succ (g i).isLt⟩
      invFun := fun s i => ⟨s.1 i, Nat.lt_succ_of_le (s.2 i)⟩
      left_inv := fun g => by funext i; exact Fin.ext rfl
      right_inv := fun s => Subtype.ext (by funext i; rfl) }
  have hsum :
      @Finset.sum (splitSub v) (AddMonoidAlgebra K (CartanMon I K)) _
        (@Finset.univ (splitSub v) instS)
        (fun s =>
          let hadd : s.1 + (v - s.1) = v := by
            funext i; change s.1 i + (v i - s.1 i) = v i; have := s.2 i; omega
          let t' : Vars K (s.1 + (v - s.1)) := fun i a => t i (a.cast (congrFun hadd i))
          ∑ σ ∈ Shuffles s.1 (v - s.1),
            AddMonoidAlgebra.single (psiDeg (rightPart σ t'))
              (splitF s.2 f (leftPart σ t') (rightPart σ t') *
                (((pairFac ζ (rightPart σ t') (leftPart σ t'))⁻¹ : Kˣ) : K)) *
              twist ζ (leftPart σ t')
                (antipodePt ζ (v - s.1) (rightPart σ t') (AddMonoidAlgebra.single 0 (1 : K))) *
              AddMonoidAlgebra.single 0 (pairFac ζ (leftPart σ t') (rightPart σ t') : K)) =
      (@Finset.sum (splitSub v) K _ (@Finset.univ (splitSub v) instS)
        (fun s =>
          (∏ i : I, ((v i).choose (v i - s.1 i) : K)) * (-1 : K) ^ (∑ i : I, (v i - s.1 i)))) •
        AddMonoidAlgebra.single 0 (f t) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hadd : s.1 + (v - s.1) = v := by
      funext i; change s.1 i + (v i - s.1 i) = v i; have := s.2 i; omega
    let t' : Vars K (s.1 + (v - s.1)) := fun i a => t i (a.cast (congrFun hadd i))
    have hinner : ∀ σ ∈ Shuffles s.1 (v - s.1),
        AddMonoidAlgebra.single (psiDeg (rightPart σ t'))
          (splitF s.2 f (leftPart σ t') (rightPart σ t') *
            (((pairFac ζ (rightPart σ t') (leftPart σ t'))⁻¹ : Kˣ) : K)) *
          twist ζ (leftPart σ t')
            (antipodePt ζ (v - s.1) (rightPart σ t') (AddMonoidAlgebra.single 0 (1 : K))) *
          AddMonoidAlgebra.single 0 (pairFac ζ (leftPart σ t') (rightPart σ t') : K) =
        (-1 : K) ^ (∑ i : I, (v i - s.1 i)) • AddMonoidAlgebra.single 0 (f t) := by
      intro σ _
      set t₁ := leftPart σ t'
      set t₂ := rightPart σ t'
      rw [antipodePt_single, chi_zero, Units.val_one, one_mul, sub_zero,
        AddMonoidAlgebra.smul_single, twist_single, chi_neg, inv_inv, chi_psiDeg,
        show AddMonoidAlgebra.single (-(psiDeg t₂))
          (((pairFac ζ t₂ t₁ * (pairFac ζ t₁ t₂)⁻¹ : Kˣ) : K) * ((-1 : K) ^ totalDeg (v - s.1) • (1 : K))) =
          (-1 : K) ^ totalDeg (v - s.1) •
            AddMonoidAlgebra.single (-(psiDeg t₂)) ((pairFac ζ t₂ t₁ * (pairFac ζ t₁ t₂)⁻¹ : Kˣ) : K) from by
          rw [AddMonoidAlgebra.smul_single]; congr 1; simp only [smul_eq_mul, one_mul, mul_comm],
        mul_smul_comm, smul_mul_assoc, AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.single_mul_single, add_neg_cancel, zero_add,
        splitF_left_right f hf s σ t]
      have hfac :
          f t * (((pairFac ζ t₂ t₁)⁻¹ : Kˣ) : K) *
            ((pairFac ζ t₂ t₁ * (pairFac ζ t₁ t₂)⁻¹ : Kˣ) : K) * (pairFac ζ t₁ t₂ : K) = f t := by
        simp only [Units.val_mul]
        have h1 : (((pairFac ζ t₂ t₁)⁻¹ : Kˣ) : K) * (pairFac ζ t₂ t₁ : K) = 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        have h2 : (((pairFac ζ t₁ t₂)⁻¹ : Kˣ) : K) * (pairFac ζ t₁ t₂ : K) = 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        calc f t * (((pairFac ζ t₂ t₁)⁻¹ : Kˣ) : K) *
              ((pairFac ζ t₂ t₁ : K) * (((pairFac ζ t₁ t₂)⁻¹ : Kˣ) : K)) * (pairFac ζ t₁ t₂ : K)
            = f t * ((((pairFac ζ t₂ t₁)⁻¹ : Kˣ) : K) * (pairFac ζ t₂ t₁ : K)) *
                ((((pairFac ζ t₁ t₂)⁻¹ : Kˣ) : K) * (pairFac ζ t₁ t₂ : K)) := by ring
          _ = f t := by rw [h1, h2, mul_one, mul_one]
      rw [hfac]; rfl
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_shuffles,
      ← Nat.cast_smul_eq_nsmul K, smul_smul]
    congr 1; simp only [Nat.cast_prod]
    congr 1; refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    have hi := s.2 i
    change (s.1 i + (v i - s.1 i)).choose (s.1 i) = (v i).choose (v i - s.1 i)
    rw [show s.1 i + (v i - s.1 i) = v i by omega, Nat.choose_symm hi]
  have hreindex :
      @Finset.sum (splitSub v) K _ (@Finset.univ (splitSub v) instS)
        (fun s =>
          (∏ i : I, ((v i).choose (v i - s.1 i) : K)) * (-1 : K) ^ (∑ i : I, (v i - s.1 i))) =
      @Finset.sum (splitSub v) K _ (@Finset.univ (splitSub v) instS)
        (fun s => (∏ i : I, ((v i).choose (s.1 i) : K)) * (-1 : K) ^ (∑ i : I, s.1 i)) := by
    let _ : Fintype (splitSub v) := instS
    let eComp : splitSub v ≃ splitSub v :=
      { toFun := fun s => ⟨fun i => v i - s.1 i, fun i => Nat.sub_le _ _⟩
        invFun := fun s => ⟨fun i => v i - s.1 i, fun i => Nat.sub_le _ _⟩
        left_inv := fun s => Subtype.ext (funext fun i => by have := s.2 i; dsimp only; omega)
        right_inv := fun s => Subtype.ext (funext fun i => by have := s.2 i; dsimp only; omega) }
    exact Fintype.sum_equiv eComp _ _ fun _ => rfl
  rw [hsum, hreindex, binom_sum_eq v instS (-1), prod_neg_one_add_one]
  split_ifs <;> simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_13365.main := by
  intro I _ _ K _ _ ζ
  refine ⟨?_, ?_, ?_, ?_⟩
  -- Part (1): S(a ★ b) = S(b) ★ S(a)
  · intro v₁ v₂ f g t
    unfold antipode shMul ofH
    have hlhs :
        antipodePt ζ (v₁ + v₂) t
          (∑ σ ∈ Shuffles v₁ v₂,
            AddMonoidAlgebra.single 0 (f (leftPart σ t)) *
              twist ζ (leftPart σ t) (AddMonoidAlgebra.single 0 (g (rightPart σ t))) *
              AddMonoidAlgebra.single 0 (pairFac ζ (leftPart σ t) (rightPart σ t) : K)) =
        (-1 : K) ^ (totalDeg v₁ + totalDeg v₂) •
          ∑ σ ∈ Shuffles v₁ v₂,
            AddMonoidAlgebra.single (-(psiDeg t))
              (f (leftPart σ t) * g (rightPart σ t) *
                (pairFac ζ (leftPart σ t) (rightPart σ t) : K)) := by
      have hterm : ∀ σ ∈ Shuffles v₁ v₂,
          AddMonoidAlgebra.single (0 : CartanMon I K) (f (leftPart σ t)) *
            twist ζ (leftPart σ t) (AddMonoidAlgebra.single 0 (g (rightPart σ t))) *
            AddMonoidAlgebra.single 0 (pairFac ζ (leftPart σ t) (rightPart σ t) : K) =
          AddMonoidAlgebra.single 0
            (f (leftPart σ t) * g (rightPart σ t) *
              (pairFac ζ (leftPart σ t) (rightPart σ t) : K)) := fun σ _ => by
        rw [twist_single, chi_zero, inv_one, Units.val_one, one_mul,
          AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
          zero_add, zero_add]
      rw [Finset.sum_congr rfl hterm, ← single_sum_eq]
      rw [antipodePt_single, chi_zero, Units.val_one, one_mul, sub_zero, totalDeg_add,
        single_sum_eq]
    rw [hlhs]
    have hrhs_term : ∀ τ ∈ Shuffles v₂ v₁,
        antipodePt ζ v₂ (leftPart τ (castVarsAdd t))
            (AddMonoidAlgebra.single 0 (g (leftPart τ (castVarsAdd t)))) *
          twist ζ (leftPart τ (castVarsAdd t))
            (antipodePt ζ v₁ (rightPart τ (castVarsAdd t))
              (AddMonoidAlgebra.single 0 (f (rightPart τ (castVarsAdd t))))) *
          AddMonoidAlgebra.single 0
            (pairFac ζ (leftPart τ (castVarsAdd t)) (rightPart τ (castVarsAdd t)) : K) =
        (-1 : K) ^ (totalDeg v₁ + totalDeg v₂) •
          AddMonoidAlgebra.single (-(psiDeg t))
            (f (rightPart τ (castVarsAdd t)) * g (leftPart τ (castVarsAdd t)) *
              (pairFac ζ (rightPart τ (castVarsAdd t)) (leftPart τ (castVarsAdd t)) : K)) := by
      intro τ _
      set u₁ := leftPart τ (castVarsAdd t)
      set u₂ := rightPart τ (castVarsAdd t)
      rw [antipodePt_single, antipodePt_single, chi_zero, chi_zero, Units.val_one, one_mul,
        one_mul, sub_zero, sub_zero]
      have htw :
          twist ζ u₁ ((-1 : K) ^ totalDeg v₁ •
            AddMonoidAlgebra.single (-(psiDeg u₂)) (f u₂)) =
          (-1 : K) ^ totalDeg v₁ •
            AddMonoidAlgebra.single (-(psiDeg u₂))
              ((pairFac ζ u₂ u₁ : K) * (((pairFac ζ u₁ u₂)⁻¹ : Kˣ) : K) * f u₂) := by
        rw [AddMonoidAlgebra.smul_single, twist_single, AddMonoidAlgebra.smul_single,
          chi_neg, inv_inv, chi_psiDeg, Units.val_mul]
        congr 1; simp only [smul_eq_mul]; ring
      rw [htw, smul_mul_smul_comm, smul_mul_assoc,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, add_zero]
      have hdeg : -(psiDeg u₁) + -(psiDeg u₂) = -(psiDeg t) := by
        rw [← neg_add, psiDeg_left_add_right]
        congr 1; unfold psiDeg castVarsAdd
        refine Finset.sum_congr rfl fun i _ => ?_
        exact Equiv.sum_comp (Fin.castOrderIso (Nat.add_comm (v₂ i) (v₁ i))).toEquiv
          (fun x => Finsupp.single (i, t i x) (1 : ℤ))
      have hpow : (-1 : K) ^ totalDeg v₂ * (-1 : K) ^ totalDeg v₁ =
          (-1 : K) ^ (totalDeg v₁ + totalDeg v₂) := by rw [pow_add, mul_comm]
      have hcoeff : g u₁ * ((pairFac ζ u₂ u₁ : K) * (((pairFac ζ u₁ u₂)⁻¹ : Kˣ) : K) * f u₂) *
          (pairFac ζ u₁ u₂ : K) = f u₂ * g u₁ * (pairFac ζ u₂ u₁ : K) := by
        have hcancel : (((pairFac ζ u₁ u₂)⁻¹ : Kˣ) : K) * (pairFac ζ u₁ u₂ : K) = 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        calc g u₁ * ((pairFac ζ u₂ u₁ : K) * (((pairFac ζ u₁ u₂)⁻¹ : Kˣ) : K) * f u₂) *
              (pairFac ζ u₁ u₂ : K)
            = f u₂ * g u₁ * (pairFac ζ u₂ u₁ : K) *
                ((((pairFac ζ u₁ u₂)⁻¹ : Kˣ) : K) * (pairFac ζ u₁ u₂ : K)) := by ring
          _ = f u₂ * g u₁ * (pairFac ζ u₂ u₁ : K) := by rw [hcancel, mul_one]
      rw [hdeg, hpow, hcoeff]
    rw [Finset.sum_congr rfl hrhs_term, ← Finset.smul_sum]
    congr 1
    refine Finset.sum_bij (fun σ _ => swapShuffle σ)
      (fun σ hσ => by
        simp only [Shuffles, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        exact swapShuffle_isShuffle σ hσ)
      (fun σ₁ _ σ₂ _ h => by
        have := congrArg swapShuffle h
        simpa [swapShuffle_invol] using this)
      (fun τ hτ => ⟨swapShuffle τ, by
        simp only [Shuffles, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        exact swapShuffle_isShuffle τ hτ, swapShuffle_invol τ⟩)
      (fun σ _ => by rw [leftPart_swapShuffle, rightPart_swapShuffle])
  -- Part (2): S respects ψ_i(z) conjugation action
  · intro i z v f t
    set t0 : Vars K v := fun j a => t j (Fin.castAdd 0 (Fin.natAdd 0 a))
    have ht_deg : psiDeg t = psiDeg t0 := by
      unfold psiDeg
      refine Finset.sum_congr rfl fun j _ => ?_
      have heq_idx : ∀ a : Fin (v j),
          (Fin.castOrderIso (show v j = 0 + v j + 0 by omega)).toEquiv a =
          Fin.castAdd 0 (Fin.natAdd 0 a) := fun a => Fin.ext (by simp)
      refine (Equiv.sum_comp (Fin.castOrderIso (show v j = 0 + v j + 0 by omega)).toEquiv
        (fun x => Finsupp.single (j, t j x) (1 : ℤ))).symm.trans ?_
      exact Finset.sum_congr rfl fun a _ => by rw [heq_idx]
    have hdeg0 : totalDeg (0 + v + 0) = totalDeg v := by
      have hd0 : totalDeg (0 : I → ℕ) = 0 := by simp [totalDeg]
      rw [totalDeg_add, totalDeg_add, hd0, zero_add, add_zero]
    have hratio_eq :
        psiRatio ζ i z (fun j a => t j (Fin.castAdd 0 a)) = psiRatio ζ i z t0 := by
      unfold psiRatio pairFac1L pairFac1R
      congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        exact (Equiv.prod_comp (Fin.castOrderIso (Nat.zero_add (v j))).symm.toEquiv
          (fun a => ζ i j z (t j (Fin.castAdd 0 a)))).symm.trans
          (Finset.prod_congr rfl fun a _ => by
            show ζ i j z (t j (Fin.castAdd 0 ((Fin.castOrderIso (Nat.zero_add (v j))).symm a))) =
              ζ i j z (t j (Fin.castAdd 0 (Fin.natAdd 0 a)))
            congr 3; exact Fin.ext (by simp))
      · congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        exact (Equiv.prod_comp (Fin.castOrderIso (Nat.zero_add (v j))).symm.toEquiv
          (fun a => ζ j i (t j (Fin.castAdd 0 a)) z)).symm.trans
          (Finset.prod_congr rfl fun a _ => by
            show ζ j i (t j (Fin.castAdd 0 ((Fin.castOrderIso (Nat.zero_add (v j))).symm a))) z =
              ζ j i (t j (Fin.castAdd 0 (Fin.natAdd 0 a))) z
            congr 3; exact Fin.ext (by simp))
    have hlhs :
        antipode ζ (0 + v + 0)
          (shMul ζ (shMul ζ (ofPsi i z) (ofH v f)) (ofPsiInv i z)) t =
        (-1 : K) ^ totalDeg v •
          AddMonoidAlgebra.single (-(psiDeg t0)) ((psiRatio ζ i z t0 : K) * f t0) := by
      unfold antipode
      rw [shMul_ofPsiInv_right, shMul_ofPsi_left]
      unfold ofH
      rw [mul_assoc, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
        show (0 : CartanMon I K) + Finsupp.single (i, z) (-1 : ℤ) =
          Finsupp.single (i, z) (-1 : ℤ) from zero_add _,
        ← Finsupp.single_add, show (1 : ℤ) + (-1 : ℤ) = 0 by omega, Finsupp.single_zero,
        one_mul, antipodePt_single, chi_zero, Units.val_one,
        one_mul, sub_zero, ht_deg, hdeg0, hratio_eq, mul_comm (f t0)]
    have ha1 : antipode ζ 0 (ofPsiInv i z) = ofPsi i z := by
      funext u; unfold antipode ofPsiInv ofPsi
      rw [antipodePt_single, psiDeg_zero, neg_zero, zero_sub, ← Finsupp.single_neg, neg_neg,
        show totalDeg (0 : I → ℕ) = 0 by simp [totalDeg], pow_zero, one_smul, mul_one]
      have hc : chi ζ (Finsupp.single (i, z) (-1 : ℤ)) u = 1 := by
        rw [chi_single]; simp [psiRatio, pairFac1L, pairFac1R]
      rw [hc, Units.val_one]
    have ha2 : antipode ζ 0 (ofPsi i z) = ofPsiInv i z := by
      funext u; unfold antipode ofPsi ofPsiInv
      rw [antipodePt_single, psiDeg_zero, neg_zero, zero_sub, ← Finsupp.single_neg,
        show totalDeg (0 : I → ℕ) = 0 by simp [totalDeg], pow_zero, one_smul, mul_one]
      have hc : chi ζ (Finsupp.single (i, z) (1 : ℤ)) u = 1 := by
        rw [chi_single]; simp [psiRatio, pairFac1L, pairFac1R]
      rw [hc, Units.val_one]
    have hrhs :
        shMul ζ (shMul ζ (antipode ζ 0 (ofPsiInv i z)) (antipode ζ v (ofH v f)))
          (antipode ζ 0 (ofPsi i z)) t =
        (-1 : K) ^ totalDeg v •
          AddMonoidAlgebra.single (-(psiDeg t0)) ((psiRatio ζ i z t0 : K) * f t0) := by
      rw [ha1, ha2, shMul_ofPsiInv_right, shMul_ofPsi_left]
      unfold antipode ofH
      rw [antipodePt_single, chi_zero, Units.val_one, one_mul, sub_zero, mul_smul_comm,
        smul_mul_assoc, mul_assoc, AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.single_mul_single]
      have hadd_m : Finsupp.single (i, z) (1 : ℤ) +
          (-(psiDeg t0) + Finsupp.single (i, z) (-1 : ℤ)) = -(psiDeg t0) := by
        rw [← add_assoc, add_comm (Finsupp.single (i, z) (1 : ℤ)), add_assoc,
          ← Finsupp.single_add, show (1 : ℤ) + (-1 : ℤ) = 0 by omega, Finsupp.single_zero, add_zero]
      rw [show (fun j a => t j (Fin.castAdd 0 (Fin.natAdd 0 a))) = t0 from rfl,
        hratio_eq, hadd_m, one_mul, mul_comm (f t0)]
    rw [hlhs, hrhs]
  -- Part (3a): S(ψ_i(z)) ψ_i(z) = ψ_i(z) S(ψ_i(z)) = 1
  · intro i z t
    have ha : antipode ζ 0 (ofPsi i z) = ofPsiInv i z := by
      funext u; unfold antipode ofPsi ofPsiInv
      rw [antipodePt_single, psiDeg_zero, neg_zero, zero_sub, ← Finsupp.single_neg,
        show totalDeg (0 : I → ℕ) = 0 by simp [totalDeg], pow_zero, one_smul, mul_one]
      have hc : chi ζ (Finsupp.single (i, z) (1 : ℤ)) u = 1 := by
        rw [chi_single]; simp [psiRatio, pairFac1L, pairFac1R]
      rw [hc, Units.val_one]
    rw [ha]
    constructor
    · rw [shMul_ofPsiInv_left]; unfold ofPsi
      rw [AddMonoidAlgebra.single_mul_single, ← Finsupp.single_add,
        show (-1 : ℤ) + 1 = 0 by omega, Finsupp.single_zero, mul_one]
    · rw [shMul_ofPsi_left]; unfold ofPsiInv
      rw [AddMonoidAlgebra.single_mul_single, ← Finsupp.single_add,
        show (1 : ℤ) + (-1 : ℤ) = 0 by omega, Finsupp.single_zero, mul_one]
  -- Part (3b): μ(S ⊗ 1)Δ(f) = ηε(f) and μ(1 ⊗ S)Δ(f) = ηε(f)
  · intro v f hf t
    exact ⟨muSLeft_eq ζ v f hf t, muSRight_eq ζ v f hf t⟩
