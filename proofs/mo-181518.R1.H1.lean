import OMAReductions.R_mo_181518_R1

open scoped BigOperators
open MvPolynomial

namespace MO181518

/-!
# Module 1: Symmetric Polynomial Reduction

Reduces `OMA.S_mo_181518.main` (`Set.BijOn (rename (blk N m)) (Lam N (N * m)) (Lam (m * N) N)`)
to injectivity of the `m`-th power coefficient map `psiAlg m N` on degree-`N` homogeneous
polynomials in `N * m + 1` variables, and proves the `N = 1` case directly.
-/

section LamSubmodule

lemma degreeOf_le_iff_support {σ R : Type*} [CommSemiring R] {p : MvPolynomial σ R}
    {i : σ} {d : ℕ} : p.degreeOf i ≤ d ↔ ∀ s ∈ p.support, s i ≤ d := by
  classical
  rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]

/-- `Lam d n` as a `ℂ`-submodule of `MvPolynomial (Fin n) ℂ`. -/
def lamSubmodule (d n : ℕ) : Submodule ℂ (MvPolynomial (Fin n) ℂ) where
  carrier := OMA.S_mo_181518.Lam d n
  zero_mem' := by
    refine ⟨?_, fun i => ?_⟩
    · intro σ; simp
    · simp
  add_mem' := by
    intro p q hp hq
    refine ⟨?_, fun i => ?_⟩
    · intro σ
      rw [map_add, hp.1 σ, hq.1 σ]
    · exact le_trans (MvPolynomial.degreeOf_add_le i p q) (max_le (hp.2 i) (hq.2 i))
  smul_mem' := by
    intro c p hp
    refine ⟨?_, fun i => ?_⟩
    · intro σ
      rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.rename_C, hp.1 σ,
        ← MvPolynomial.smul_eq_C_mul]
    · rw [MvPolynomial.smul_eq_C_mul]
      exact le_trans (MvPolynomial.degreeOf_C_mul_le p i c) (hp.2 i)

/-- Lift a permutation of `Fin N` to a permutation of `Fin (N * m)` acting on blocks. -/
def liftBlockPerm (N m : ℕ) (σ : Equiv.Perm (Fin N)) : Equiv.Perm (Fin (N * m)) :=
  finProdFinEquiv.symm.trans ((σ.prodCongr (Equiv.refl (Fin m))).trans finProdFinEquiv)

lemma blk_comp_liftBlockPerm (N m : ℕ) (σ : Equiv.Perm (Fin N)) :
    OMA.S_mo_181518.blk N m ∘ liftBlockPerm N m σ = σ ∘ OMA.S_mo_181518.blk N m := by
  ext k
  simp [OMA.S_mo_181518.blk, liftBlockPerm]

lemma rename_blk_mapsTo (m N : ℕ) :
    Set.MapsTo (rename (OMA.S_mo_181518.blk N m) :
      MvPolynomial (Fin (N * m)) ℂ → MvPolynomial (Fin N) ℂ)
      (OMA.S_mo_181518.Lam N (N * m)) (OMA.S_mo_181518.Lam (m * N) N) := by
  classical
  intro p hp
  refine ⟨?_, ?_⟩
  · intro σ
    rw [MvPolynomial.rename_rename, ← blk_comp_liftBlockPerm,
      ← MvPolynomial.rename_rename, hp.1 (liftBlockPerm N m σ)]
  · intro i
    rw [degreeOf_le_iff_support]
    intro s hs
    have hcoeff : coeff s (rename (OMA.S_mo_181518.blk N m) p) ≠ 0 :=
      MvPolynomial.mem_support_iff.mp hs
    obtain ⟨t, hst, htne⟩ := MvPolynomial.coeff_rename_ne_zero _ p s hcoeff
    have ht : t ∈ p.support := MvPolynomial.mem_support_iff.mpr htne
    rw [← hst]
    have hmd : Finsupp.mapDomain (OMA.S_mo_181518.blk N m) t i =
        ∑ k ∈ t.support with OMA.S_mo_181518.blk N m k = i, t k := by
      rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
      simp only [Finsupp.single_apply]
      rw [Finset.sum_filter]
    rw [hmd]
    have hpre :
        (t.support.filter (fun k => OMA.S_mo_181518.blk N m k = i)) ⊆
          Finset.univ.image (fun j : Fin m => finProdFinEquiv (i, j)) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hk ⊢
      refine ⟨(finProdFinEquiv.symm k).2, ?_⟩
      have h1 : (finProdFinEquiv.symm k).1 = i := hk.2
      rw [← h1, Prod.mk.eta, Equiv.apply_symm_apply]
    calc
      ∑ k ∈ t.support with OMA.S_mo_181518.blk N m k = i, t k
          ≤ ∑ k ∈ Finset.univ.image (fun j : Fin m => finProdFinEquiv (i, j)), t k :=
            Finset.sum_le_sum_of_subset hpre
      _ = ∑ j : Fin m, t (finProdFinEquiv (i, j)) := by
            rw [Finset.sum_image]
            intro a _ b _ hab
            exact congrArg Prod.snd (finProdFinEquiv.injective hab)
      _ ≤ ∑ _j : Fin m, N := Finset.sum_le_sum fun j _ =>
            (degreeOf_le_iff_support.mp (hp.2 (finProdFinEquiv (i, j)))) t ht
      _ = m * N := by simp

/-- The linear restriction of `rename (blk N m)` between `lamSubmodule N (N * m)` and
`lamSubmodule (m * N) N`. -/
noncomputable def renameBlkLinear (m N : ℕ) :
    lamSubmodule N (N * m) →ₗ[ℂ] lamSubmodule (m * N) N where
  toFun p := ⟨rename (OMA.S_mo_181518.blk N m) p.1, rename_blk_mapsTo m N p.2⟩
  map_add' p q := Subtype.ext (map_add _ p.1 q.1)
  map_smul' c p := Subtype.ext (by
    change rename _ (c • p.1) = c • rename _ p.1
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.rename_C,
      ← MvPolynomial.smul_eq_C_mul])

end LamSubmodule

section BoxPartitions

/-- Partitions fitting inside an `n × d` box (antitone tuples of length `n` with entries `≤ d`). -/
abbrev BoxPart (d n : ℕ) := { μ : Fin n → ℕ // Antitone μ ∧ ∀ i, μ i ≤ d }

noncomputable instance instFintypeBoxPart (d n : ℕ) : Fintype (BoxPart d n) := by
  let emb : BoxPart d n ↪ (Fin n → Fin (d + 1)) :=
    ⟨fun μ i => ⟨μ.1 i, Nat.lt_succ_of_le (μ.2.2 i)⟩, by
      intro a b hab
      apply Subtype.ext
      funext i
      exact congrArg Fin.val (congrFun hab i)⟩
  exact Fintype.ofInjective emb emb.injective

/-- Transpose of a partition in the `n × d` box to the `d × n` box. -/
def boxTransposeFun (d n : ℕ) (μ : BoxPart d n) : BoxPart n d :=
  ⟨fun j : Fin d => (Finset.univ.filter (fun i : Fin n => j.1 < μ.1 i)).card,
    by
      intro j₁ j₂ hj
      apply Finset.card_le_card
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact lt_of_le_of_lt hj hi,
    fun j => by
      calc
        (Finset.univ.filter (fun i : Fin n => j.1 < μ.1 i)).card
            ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
        _ = n := Fintype.card_fin n⟩

lemma lt_boxTransposeFun_iff {d n : ℕ} (μ : BoxPart d n) (i : Fin n) (j : Fin d) :
    i.1 < (boxTransposeFun d n μ).1 j ↔ j.1 < μ.1 i := by
  dsimp [boxTransposeFun]
  constructor
  · intro hlt
    by_contra hge
    have hle : μ.1 i ≤ j.1 := Nat.le_of_not_lt hge
    have hsub : Finset.univ.filter (fun k : Fin n => j.1 < μ.1 k) ⊆
        Finset.univ.filter (fun k : Fin n => k.1 < i.1) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      by_contra hki
      have hik : i ≤ k := Nat.le_of_not_lt hki
      have : μ.1 k ≤ μ.1 i := μ.2.1 hik
      omega
    have hcard : (Finset.univ.filter (fun k : Fin n => k.1 < i.1)).card = i.1 := by
      have hbi : (Finset.univ.filter (fun k : Fin n => k.1 < i.1)).image Fin.val =
          Finset.range i.1 := by
        ext m
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact hk
        · intro hm; exact ⟨⟨m, lt_trans hm i.2⟩, hm, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, hbi, Finset.card_range]
    have := le_trans (Finset.card_le_card hsub) (le_of_eq hcard)
    omega
  · intro hlt
    have hsub : Finset.univ.filter (fun k : Fin n => k.1 ≤ i.1) ⊆
        Finset.univ.filter (fun k : Fin n => j.1 < μ.1 k) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact lt_of_lt_of_le hlt (μ.2.1 hk)
    have hcard : (Finset.univ.filter (fun k : Fin n => k.1 ≤ i.1)).card = i.1 + 1 := by
      have hbi : (Finset.univ.filter (fun k : Fin n => k.1 ≤ i.1)).image Fin.val =
          Finset.range (i.1 + 1) := by
        ext m
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range, Nat.lt_succ_iff]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact hk
        · intro hm; exact ⟨⟨m, Nat.lt_of_le_of_lt hm i.2⟩, hm, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, hbi, Finset.card_range]
    have := le_trans (le_of_eq hcard.symm) (Finset.card_le_card hsub)
    omega

def boxTranspose (d n : ℕ) : BoxPart d n ≃ BoxPart n d where
  toFun := boxTransposeFun d n
  invFun := boxTransposeFun n d
  left_inv μ := by
    apply Subtype.ext
    funext i
    change (Finset.univ.filter (fun j : Fin d => i.1 < (boxTransposeFun d n μ).1 j)).card = μ.1 i
    have hfilt : (Finset.univ.filter (fun j : Fin d => i.1 < (boxTransposeFun d n μ).1 j)) =
        Finset.univ.filter (fun j : Fin d => j.1 < μ.1 i) := by
      ext j; simp [lt_boxTransposeFun_iff]
    rw [hfilt]
    have hbi : (Finset.univ.filter (fun j : Fin d => j.1 < μ.1 i)).image Fin.val =
        Finset.range (μ.1 i) := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hm; exact ⟨⟨m, lt_of_lt_of_le hm (μ.2.2 i)⟩, hm, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, hbi, Finset.card_range]
  right_inv ν := by
    apply Subtype.ext
    funext j
    change (Finset.univ.filter (fun i : Fin n => j.1 < (boxTransposeFun n d ν).1 i)).card = ν.1 j
    have hfilt : (Finset.univ.filter (fun i : Fin n => j.1 < (boxTransposeFun n d ν).1 i)) =
        Finset.univ.filter (fun i : Fin n => i.1 < ν.1 j) := by
      ext i; simp [lt_boxTransposeFun_iff]
    rw [hfilt]
    have hbi : (Finset.univ.filter (fun i : Fin n => i.1 < ν.1 j)).image Fin.val =
        Finset.range (ν.1 j) := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hm; exact ⟨⟨m, lt_of_lt_of_le hm (ν.2.2 j)⟩, hm, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, hbi, Finset.card_range]

lemma card_boxPart_symm (m N : ℕ) :
    Fintype.card (BoxPart N (N * m)) = Fintype.card (BoxPart (m * N) N) := by
  rw [mul_comm m N]
  exact Fintype.card_congr (boxTranspose N (N * m))

/-- Two antitone tuples on `Fin n` that are permutations of each other are equal. -/
lemma antitone_eq_of_perm {n : ℕ} {f g : Fin n → ℕ} (hf : Antitone f) (hg : Antitone g)
    (σ : Equiv.Perm (Fin n)) (h : f ∘ σ = g) : f = g := by
  funext i
  by_contra hne
  have hcard : ∀ t : ℕ,
      (Finset.univ.filter (fun k : Fin n => t ≤ f k)).card =
      (Finset.univ.filter (fun k : Fin n => t ≤ g k)).card := by
    intro t
    refine Finset.card_bij (fun k _ => σ.symm k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have : g (σ.symm k) = f k := by
        have := congrFun h (σ.symm k)
        simpa using this.symm
      rw [this]; exact hk
    · intro a _ b _ hab; exact σ.symm.injective hab
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨σ k, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hfk : f (σ k) = g k := congrFun h k
      rw [hfk]; exact hk
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hc := hcard (g i)
    have h1 : (Finset.univ.filter (fun k : Fin n => g i ≤ f k)).card ≤ i.1 := by
      have hsub : Finset.univ.filter (fun k : Fin n => g i ≤ f k) ⊆
          Finset.univ.filter (fun k : Fin n => k.1 < i.1) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        by_contra hge
        have : f k ≤ f i := hf (Nat.le_of_not_lt hge)
        omega
      have hbi : (Finset.univ.filter (fun k : Fin n => k.1 < i.1)).image Fin.val =
          Finset.range i.1 := by
        ext m
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact hk
        · intro hm; exact ⟨⟨m, lt_trans hm i.2⟩, hm, rfl⟩
      calc
        (Finset.univ.filter (fun k : Fin n => g i ≤ f k)).card
            ≤ (Finset.univ.filter (fun k : Fin n => k.1 < i.1)).card := Finset.card_le_card hsub
        _ = i.1 := by rw [← Finset.card_image_of_injective _ Fin.val_injective, hbi, Finset.card_range]
    have h2 : i.1 + 1 ≤ (Finset.univ.filter (fun k : Fin n => g i ≤ g k)).card := by
      have hsub : Finset.univ.filter (fun k : Fin n => k.1 ≤ i.1) ⊆
          Finset.univ.filter (fun k : Fin n => g i ≤ g k) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact hg hk
      have hbi : (Finset.univ.filter (fun k : Fin n => k.1 ≤ i.1)).image Fin.val =
          Finset.range (i.1 + 1) := by
        ext m
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range, Nat.lt_succ_iff]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact hk
        · intro hm; exact ⟨⟨m, Nat.lt_of_le_of_lt hm i.2⟩, hm, rfl⟩
      calc
        i.1 + 1 = (Finset.univ.filter (fun k : Fin n => k.1 ≤ i.1)).card := by
          rw [← Finset.card_image_of_injective _ Fin.val_injective, hbi, Finset.card_range]
        _ ≤ (Finset.univ.filter (fun k : Fin n => g i ≤ g k)).card := Finset.card_le_card hsub
    omega
  · have hc := hcard (f i)
    have h1 : (Finset.univ.filter (fun k : Fin n => f i ≤ g k)).card ≤ i.1 := by
      have hsub : Finset.univ.filter (fun k : Fin n => f i ≤ g k) ⊆
          Finset.univ.filter (fun k : Fin n => k.1 < i.1) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        by_contra hge
        have : g k ≤ g i := hg (Nat.le_of_not_lt hge)
        omega
      have hbi : (Finset.univ.filter (fun k : Fin n => k.1 < i.1)).image Fin.val =
          Finset.range i.1 := by
        ext m
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact hk
        · intro hm; exact ⟨⟨m, lt_trans hm i.2⟩, hm, rfl⟩
      calc
        (Finset.univ.filter (fun k : Fin n => f i ≤ g k)).card
            ≤ (Finset.univ.filter (fun k : Fin n => k.1 < i.1)).card := Finset.card_le_card hsub
        _ = i.1 := by rw [← Finset.card_image_of_injective _ Fin.val_injective, hbi, Finset.card_range]
    have h2 : i.1 + 1 ≤ (Finset.univ.filter (fun k : Fin n => f i ≤ f k)).card := by
      have hsub : Finset.univ.filter (fun k : Fin n => k.1 ≤ i.1) ⊆
          Finset.univ.filter (fun k : Fin n => f i ≤ f k) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact hf hk
      have hbi : (Finset.univ.filter (fun k : Fin n => k.1 ≤ i.1)).image Fin.val =
          Finset.range (i.1 + 1) := by
        ext m
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range, Nat.lt_succ_iff]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact hk
        · intro hm; exact ⟨⟨m, Nat.lt_of_le_of_lt hm i.2⟩, hm, rfl⟩
      calc
        i.1 + 1 = (Finset.univ.filter (fun k : Fin n => k.1 ≤ i.1)).card := by
          rw [← Finset.card_image_of_injective _ Fin.val_injective, hbi, Finset.card_range]
        _ ≤ (Finset.univ.filter (fun k : Fin n => f i ≤ f k)).card := Finset.card_le_card hsub
    omega

/-- Every function `Fin n → ℕ` can be permuted into an antitone function. -/
lemma exists_perm_antitone {n : ℕ} (f : Fin n → ℕ) :
    ∃ σ : Equiv.Perm (Fin n), Antitone (f ∘ σ) := by
  let g : Fin n → OrderDual ℕ := fun i => OrderDual.toDual (f i)
  refine ⟨Tuple.sort g, ?_⟩
  intro i j hij
  exact Tuple.monotone_sort g hij

/-- Orbit of a partition exponent in `Fin n →₀ ℕ` under `Equiv.Perm (Fin n)`. -/
noncomputable def partOrbit {d n : ℕ} (μ : BoxPart d n) : Finset (Fin n →₀ ℕ) := by
  classical
  exact Finset.univ.image (fun σ : Equiv.Perm (Fin n) =>
    Finsupp.equivMapDomain σ (Finsupp.equivFunOnFinite.symm μ.1))

/-- Monomial symmetric polynomial indexed by `μ : BoxPart d n`. -/
noncomputable def monomSymmPoly {d n : ℕ} (μ : BoxPart d n) : MvPolynomial (Fin n) ℂ :=
  ∑ s ∈ partOrbit μ, MvPolynomial.monomial s (1 : ℂ)

lemma mem_partOrbit_self {d n : ℕ} (μ : BoxPart d n) :
    Finsupp.equivFunOnFinite.symm μ.1 ∈ partOrbit μ := by
  classical
  rw [partOrbit, Finset.mem_image]
  refine ⟨Equiv.refl _, Finset.mem_univ _, ?_⟩
  ext i
  simp

lemma monomSymmPoly_mem_lam {d n : ℕ} (μ : BoxPart d n) :
    monomSymmPoly μ ∈ lamSubmodule d n := by
  classical
  refine ⟨?_, ?_⟩
  · intro τ
    dsimp [monomSymmPoly]
    rw [map_sum]
    have hbij : (partOrbit μ).image (Finsupp.equivMapDomain τ) = partOrbit μ := by
      ext s
      simp only [partOrbit, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨σ, rfl⟩, rfl⟩
        refine ⟨σ.trans τ, ?_⟩
        ext i
        simp [Finsupp.equivMapDomain_apply]
      · rintro ⟨σ, rfl⟩
        refine ⟨Finsupp.equivMapDomain (σ.trans τ.symm) (Finsupp.equivFunOnFinite.symm μ.1),
          ⟨σ.trans τ.symm, rfl⟩, ?_⟩
        ext i
        simp [Finsupp.equivMapDomain_apply]
    conv_rhs => rw [← hbij]
    have hinj : Function.Injective (Finsupp.equivMapDomain τ : (Fin n →₀ ℕ) → (Fin n →₀ ℕ)) := by
      intro a b hab
      ext i
      have := DFunLike.congr_fun hab (τ i)
      simpa [Finsupp.equivMapDomain_apply] using this
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [MvPolynomial.rename_monomial]
    have hms : Finsupp.mapDomain τ s = Finsupp.equivMapDomain τ s := by
      ext i
      simp [Finsupp.equivMapDomain_apply, Finsupp.mapDomain_equiv_apply]
    rw [hms]
  · intro i
    rw [degreeOf_le_iff_support]
    intro s hs
    have hmem : s ∈ partOrbit μ := by
      by_contra hns
      have h0 : coeff s (monomSymmPoly μ) = 0 := by
        simp [monomSymmPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hns]
      exact (MvPolynomial.mem_support_iff.mp hs) h0
    rw [partOrbit, Finset.mem_image] at hmem
    rcases hmem with ⟨σ, _, rfl⟩
    simpa [Finsupp.equivMapDomain_apply] using μ.2.2 (σ.symm i)

noncomputable def monomSymm {d n : ℕ} (μ : BoxPart d n) : lamSubmodule d n :=
  ⟨monomSymmPoly μ, monomSymmPoly_mem_lam μ⟩

lemma coeff_monomSymmPoly_box {d n : ℕ} (μ ν : BoxPart d n) :
    coeff (Finsupp.equivFunOnFinite.symm ν.1) (monomSymmPoly μ) =
      if μ = ν then 1 else 0 := by
  classical
  simp only [monomSymmPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  have hiff : Finsupp.equivFunOnFinite.symm ν.1 ∈ partOrbit μ ↔ μ = ν := by
    constructor
    · intro hmem
      rw [partOrbit, Finset.mem_image] at hmem
      rcases hmem with ⟨σ, _, hσ⟩
      have heq : μ.1 ∘ σ.symm = ν.1 := by
        funext i
        have := DFunLike.congr_fun hσ i
        simpa [Finsupp.equivMapDomain_apply] using this
      exact Subtype.ext (antitone_eq_of_perm μ.2.1 ν.2.1 σ.symm heq)
    · rintro rfl
      exact mem_partOrbit_self μ
  by_cases h : μ = ν
  · subst h
    have hm := mem_partOrbit_self μ
    simp [Finset.sum_ite_eq', hm]
  · have hnm : Finsupp.equivFunOnFinite.symm ν.1 ∉ partOrbit μ := fun hm => h (hiff.mp hm)
    simp [Finset.sum_ite_eq', hnm, h]

lemma coeff_symm_perm {n : ℕ} {p : MvPolynomial (Fin n) ℂ} (hp : p.IsSymmetric)
    (σ : Equiv.Perm (Fin n)) (t : Fin n →₀ ℕ) :
    coeff (Finsupp.equivMapDomain σ t) p = coeff t p := by
  have h1 : Finsupp.equivMapDomain σ t = Finsupp.mapDomain σ t := by
    ext i; simp [Finsupp.mapDomain_equiv_apply]
  rw [h1, ← hp σ, MvPolynomial.coeff_rename_mapDomain σ σ.injective]
  rw [hp σ]

lemma linearIndependent_monomSymm (d n : ℕ) :
    LinearIndependent ℂ (monomSymm (d := d) (n := n)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc μ
  have h0 : coeff (Finsupp.equivFunOnFinite.symm μ.1)
      ((∑ ν : BoxPart d n, c ν • monomSymm ν : lamSubmodule d n).1) = 0 := by
    rw [hc]; simp
  rw [Submodule.coe_sum] at h0
  simp only [SetLike.val_smul, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul,
    monomSymm, coeff_monomSymmPoly_box] at h0
  simpa using h0

lemma span_monomSymm_eq_top (d n : ℕ) :
    Submodule.span ℂ (Set.range (monomSymm (d := d) (n := n))) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro p _
  have hp : p = ∑ μ : BoxPart d n,
      (coeff (Finsupp.equivFunOnFinite.symm μ.1) p.1) • monomSymm μ := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    apply MvPolynomial.ext
    intro s
    simp only [SetLike.val_smul, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul,
      monomSymm, monomSymmPoly, MvPolynomial.coeff_monomial]
    by_cases hs : s ∈ p.1.support
    · obtain ⟨σ, hσ⟩ := exists_perm_antitone (fun i => s i)
      let μ₀ : BoxPart d n := ⟨fun i => s (σ i), hσ, fun i =>
        (degreeOf_le_iff_support.mp (p.2.2 (σ i))) s hs⟩
      have hs_in : ∀ μ : BoxPart d n, s ∈ partOrbit μ ↔ μ = μ₀ := by
        intro μ
        constructor
        · intro hmem
          rw [partOrbit, Finset.mem_image] at hmem
          rcases hmem with ⟨τ, _, hτ⟩
          have heq : μ.1 ∘ (σ.trans τ.symm) = μ₀.1 := by
            funext i
            have := DFunLike.congr_fun hτ (σ i)
            simpa [Finsupp.equivMapDomain_apply, μ₀] using this
          exact Subtype.ext (antitone_eq_of_perm μ.2.1 μ₀.2.1 (σ.trans τ.symm) heq)
        · rintro rfl
          rw [partOrbit, Finset.mem_image]
          refine ⟨σ, Finset.mem_univ _, ?_⟩
          ext i
          simp [Finsupp.equivMapDomain_apply, μ₀]
      have hterm : ∀ μ : BoxPart d n,
          (∑ t ∈ partOrbit μ, if t = s then (1 : ℂ) else 0) = if μ = μ₀ then 1 else 0 := by
        intro μ
        rw [Finset.sum_ite_eq']
        simp [hs_in]
      simp only [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hmap : Finsupp.equivMapDomain σ (Finsupp.equivFunOnFinite.symm μ₀.1) = s := by
        ext i; simp [Finsupp.equivMapDomain_apply, μ₀]
      rw [← coeff_symm_perm p.2.1 σ (Finsupp.equivFunOnFinite.symm μ₀.1), hmap]
    · have hs0 : coeff s p.1 = 0 := MvPolynomial.notMem_support_iff.mp hs
      rw [hs0]
      symm
      apply Finset.sum_eq_zero
      intro μ _
      by_cases hmem : s ∈ partOrbit μ
      · rw [partOrbit, Finset.mem_image] at hmem
        rcases hmem with ⟨σ, _, rfl⟩
        rw [← coeff_symm_perm p.2.1 σ (Finsupp.equivFunOnFinite.symm μ.1), hs0, zero_mul]
      · simp [Finset.sum_ite_eq', hmem]
  rw [hp]
  exact Submodule.sum_mem _ fun μ _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ, rfl⟩)

noncomputable def monomSymmBasis (d n : ℕ) : Module.Basis (BoxPart d n) ℂ (lamSubmodule d n) :=
  Module.Basis.mk (linearIndependent_monomSymm d n) (by rw [span_monomSymm_eq_top])

instance instFiniteDimensionalLam (d n : ℕ) : FiniteDimensional ℂ (lamSubmodule d n) :=
  Module.Finite.of_basis (monomSymmBasis d n)

lemma finrank_lam_eq (m N : ℕ) :
    Module.finrank ℂ (lamSubmodule N (N * m)) = Module.finrank ℂ (lamSubmodule (m * N) N) := by
  rw [Module.finrank_eq_card_basis (monomSymmBasis N (N * m)),
      Module.finrank_eq_card_basis (monomSymmBasis (m * N) N),
      card_boxPart_symm]

lemma bijOn_of_injective_renameBlkLinear (m N : ℕ)
    (hinj : Function.Injective (renameBlkLinear m N)) :
    Set.BijOn (rename (OMA.S_mo_181518.blk N m) :
      MvPolynomial (Fin (N * m)) ℂ → MvPolynomial (Fin N) ℂ)
      (OMA.S_mo_181518.Lam N (N * m)) (OMA.S_mo_181518.Lam (m * N) N) := by
  have hsurj : Function.Surjective (renameBlkLinear m N) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (finrank_lam_eq m N)).mp hinj
  refine ⟨rename_blk_mapsTo m N, ?_, ?_⟩
  · intro p hp q hq hpq
    have : renameBlkLinear m N ⟨p, hp⟩ = renameBlkLinear m N ⟨q, hq⟩ := Subtype.ext hpq
    exact congrArg Subtype.val (hinj this)
  · intro q hq
    obtain ⟨⟨p, hp⟩, hpq⟩ := hsurj ⟨q, hq⟩
    exact ⟨p, hp, congrArg Subtype.val hpq⟩

end BoxPartitions

section ElementarySpanning

/-- Elementary symmetric polynomial `esymm (Fin n) ℂ r` is symmetric. -/
lemma esymm_isSymmetric (n r : ℕ) : (MvPolynomial.esymm (Fin n) ℂ r).IsSymmetric := by
  intro σ
  exact MvPolynomial.rename_esymm (Fin n) ℂ r σ

/-- Every `esymm (Fin n) ℂ r` has partial degree `≤ 1` in each variable. -/
lemma degreeOf_esymm_le_one (n r : ℕ) (i : Fin n) :
    (MvPolynomial.esymm (Fin n) ℂ r).degreeOf i ≤ 1 := by
  classical
  rw [degreeOf_le_iff_support]
  intro s hs
  have hcoeff : coeff s (MvPolynomial.esymm (Fin n) ℂ r) ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hs
  rw [MvPolynomial.esymm_eq_sum_subtype, MvPolynomial.coeff_sum] at hcoeff
  obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
  have hprod : (∏ j ∈ t.1, (MvPolynomial.X j : MvPolynomial (Fin n) ℂ)) =
      MvPolynomial.monomial (∑ j ∈ t.1, Finsupp.single j 1) (1 : ℂ) := by
    have : ∀ (u : Finset (Fin n)),
        (∏ j ∈ u, (MvPolynomial.X j : MvPolynomial (Fin n) ℂ)) =
          MvPolynomial.monomial (∑ j ∈ u, Finsupp.single j 1) (1 : ℂ) := by
      intro u
      induction u using Finset.induction_on with
      | empty => simp [MvPolynomial.monomial_zero']
      | insert a u ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
          MvPolynomial.monomial_mul, one_mul]
    exact this t.1
  rw [hprod, MvPolynomial.coeff_monomial] at ht
  split_ifs at ht with hst
  · rw [← hst, Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply]
    by_cases hi : i ∈ t.1
    · rw [Finset.sum_ite_eq' t.1 i]; simp [hi]
    · rw [Finset.sum_ite_eq' t.1 i]; simp [hi]
  · exact absurd rfl ht

/-- Evaluation map sending a degree-`d` homogeneous polynomial `P(w_0, ..., w_n)` to
`P(1, e_1, ..., e_n) ∈ MvPolynomial (Fin n) ℂ`. -/
noncomputable def evalEsymmAlg (n : ℕ) :
    MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  MvPolynomial.aeval (Fin.cons (1 : MvPolynomial (Fin n) ℂ)
    (fun k : Fin n => MvPolynomial.esymm (Fin n) ℂ (k.1 + 1)))

/-- The indicator exponent of `{0, ..., r - 1}` in `Fin n →₀ ℕ`. -/
noncomputable def initExp (n r : ℕ) : Fin n →₀ ℕ :=
  ∑ j ∈ Finset.univ.filter (fun i : Fin n => i.1 < r), Finsupp.single j 1

lemma initExp_apply {n r : ℕ} (i : Fin n) :
    initExp n r i = if i.1 < r then 1 else 0 := by
  classical
  dsimp [initExp]
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

/-- Lexicographic order on `Fin n → ℕ` via `Pi.Lex`. -/
abbrev LexTuple (n : ℕ) := Lex (Fin n → ℕ)

lemma lexTuple_add_le_add {n : ℕ} {a b c d : Fin n → ℕ}
    (hab : (toLex a : LexTuple n) ≤ toLex b)
    (hcd : (toLex c : LexTuple n) ≤ toLex d) :
    (toLex (a + c) : LexTuple n) ≤ toLex (b + d) := by
  rcases eq_or_lt_of_le hab with hab_eq | ⟨i, hi_eq, hi_lt⟩
  · have h1 : a = b := hab_eq
    subst h1
    rcases eq_or_lt_of_le hcd with hcd_eq | ⟨j, hj_eq, hj_lt⟩
    · have h2 : c = d := hcd_eq; subst h2; exact le_rfl
    · refine le_of_lt ⟨j, fun k hk => ?_, ?_⟩
      · exact congrArg (a k + ·) (hj_eq k hk)
      · exact Nat.add_lt_add_left hj_lt (a j)
  · rcases eq_or_lt_of_le hcd with hcd_eq | ⟨j, hj_eq, hj_lt⟩
    · have h2 : c = d := hcd_eq; subst h2
      refine le_of_lt ⟨i, fun k hk => ?_, ?_⟩
      · exact congrArg (· + c k) (hi_eq k hk)
      · exact Nat.add_lt_add_right hi_lt (c i)
    · rcases lt_trichotomy i j with hij | rfl | hji
      · refine le_of_lt ⟨i, fun k hk => ?_, ?_⟩
        · exact congrArg₂ (· + ·) (hi_eq k hk) (hj_eq k (lt_trans hk hij))
        · have hci : c i = d i := hj_eq i hij
          show a i + c i < b i + d i
          rw [hci]
          exact Nat.add_lt_add_right hi_lt (d i)
      · refine le_of_lt ⟨i, fun k hk => ?_, ?_⟩
        · exact congrArg₂ (· + ·) (hi_eq k hk) (hj_eq k hk)
        · exact Nat.add_lt_add hi_lt hj_lt
      · refine le_of_lt ⟨j, fun k hk => ?_, ?_⟩
        · exact congrArg₂ (· + ·) (hi_eq k (lt_trans hk hji)) (hj_eq k hk)
        · have haj : a j = b j := hi_eq j hji
          show a j + c j < b j + d j
          rw [haj]
          exact Nat.add_lt_add_left hj_lt (b j)

lemma lexTuple_add_lt_add_of_lt_of_le {n : ℕ} {a b c d : Fin n → ℕ}
    (hab : (toLex a : LexTuple n) < toLex b)
    (hcd : (toLex c : LexTuple n) ≤ toLex d) :
    (toLex (a + c) : LexTuple n) < toLex (b + d) := by
  rcases hab with ⟨i, hi_eq, hi_lt⟩
  rcases eq_or_lt_of_le hcd with hcd_eq | ⟨j, hj_eq, hj_lt⟩
  · have h2 : c = d := hcd_eq; subst h2
    refine ⟨i, fun k hk => ?_, ?_⟩
    · exact congrArg (· + c k) (hi_eq k hk)
    · exact Nat.add_lt_add_right hi_lt (c i)
  · rcases lt_trichotomy i j with hij | rfl | hji
    · refine ⟨i, fun k hk => ?_, ?_⟩
      · exact congrArg₂ (· + ·) (hi_eq k hk) (hj_eq k (lt_trans hk hij))
      · have hci : c i = d i := hj_eq i hij
        show a i + c i < b i + d i
        rw [hci]
        exact Nat.add_lt_add_right hi_lt (d i)
    · refine ⟨i, fun k hk => ?_, ?_⟩
      · exact congrArg₂ (· + ·) (hi_eq k hk) (hj_eq k hk)
      · exact Nat.add_lt_add hi_lt hj_lt
    · refine ⟨j, fun k hk => ?_, ?_⟩
      · exact congrArg₂ (· + ·) (hi_eq k (lt_trans hk hji)) (hj_eq k hk)
      · have haj : a j = b j := hi_eq j hji
        show a j + c j < b j + d j
        rw [haj]
        exact Nat.add_lt_add_left hj_lt (b j)

/-- Leading monomial property: `p` has lex-leading exponent `m` with coefficient `1`. -/
def HasLexLead {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (m : Fin n →₀ ℕ) : Prop :=
  coeff m p = 1 ∧ ∀ s ∈ p.support, (toLex (fun i => s i) : LexTuple n) ≤ toLex (fun i => m i)

lemma hasLexLead_one (n : ℕ) : HasLexLead (1 : MvPolynomial (Fin n) ℂ) 0 := by
  refine ⟨by simp, fun s hs => ?_⟩
  rw [MvPolynomial.support_one] at hs
  simp only [Finset.mem_singleton] at hs
  subst hs
  exact le_rfl

lemma hasLexLead_mul {n : ℕ} {p q : MvPolynomial (Fin n) ℂ} {m₁ m₂ : Fin n →₀ ℕ}
    (hp : HasLexLead p m₁) (hq : HasLexLead q m₂) :
    HasLexLead (p * q) (m₁ + m₂) := by
  classical
  refine ⟨?_, ?_⟩
  · rw [MvPolynomial.coeff_mul]
    rw [Finset.sum_eq_single (m₁, m₂)]
    · rw [hp.1, hq.1, mul_one]
    · intro x hx hne
      by_cases hx1 : x.1 ∈ p.support
      · by_cases hx2 : x.2 ∈ q.support
        · have hle1 := hp.2 x.1 hx1
          have hle2 := hq.2 x.2 hx2
          have hsum : x.1 + x.2 = m₁ + m₂ := by simpa using hx
          have heq1 : (toLex (fun i => x.1 i) : LexTuple n) = toLex (fun i => m₁ i) := by
            by_contra hne1
            have hlt1 : (toLex (fun i => x.1 i) : LexTuple n) < toLex (fun i => m₁ i) :=
              lt_of_le_of_ne hle1 hne1
            have hlt := lexTuple_add_lt_add_of_lt_of_le hlt1 hle2
            have heq_add : ((fun i => x.1 i) + (fun i => x.2 i)) =
                ((fun i => m₁ i) + (fun i => m₂ i)) := by
              funext i
              exact DFunLike.congr_fun hsum i
            exact (ne_of_lt hlt) (congrArg toLex heq_add)
          have hx1_eq : x.1 = m₁ := by ext i; exact congrFun heq1 i
          have hx2_eq : x.2 = m₂ := by
            have := hsum
            rw [hx1_eq] at this
            exact add_left_cancel this
          exact absurd (Prod.ext hx1_eq hx2_eq) hne
        · rw [MvPolynomial.notMem_support_iff.mp hx2, mul_zero]
      · rw [MvPolynomial.notMem_support_iff.mp hx1, zero_mul]
    · intro hnot
      exact absurd (by simp) hnot
  · intro s hs
    have hcoeff : coeff s (p * q) ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    rw [MvPolynomial.coeff_mul] at hcoeff
    obtain ⟨x, hx, hxne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
    have hx1 : x.1 ∈ p.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hxne)
    have hx2 : x.2 ∈ q.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hxne)
    have hsum : x.1 + x.2 = s := by simpa using hx
    have hfun : (fun i => s i) = (fun i => x.1 i) + (fun i => x.2 i) := by
      funext i; exact (DFunLike.congr_fun hsum i).symm
    have hfun' : (fun i => (m₁ + m₂) i) = (fun i => m₁ i) + (fun i => m₂ i) := by
      funext i; simp
    rw [hfun, hfun']
    exact lexTuple_add_le_add (hp.2 x.1 hx1) (hq.2 x.2 hx2)

lemma hasLexLead_pow {n : ℕ} {p : MvPolynomial (Fin n) ℂ} {m : Fin n →₀ ℕ}
    (hp : HasLexLead p m) (k : ℕ) : HasLexLead (p ^ k) (k • m) := by
  induction k with
  | zero => simpa using hasLexLead_one n
  | succ k ih =>
    rw [pow_succ, succ_nsmul]
    exact hasLexLead_mul ih hp

lemma hasLexLead_finset_prod {ι : Type*} {n : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℂ) (m : ι → (Fin n →₀ ℕ))
    (hf : ∀ i ∈ s, HasLexLead (f i) (m i)) :
    HasLexLead (∏ i ∈ s, f i) (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasLexLead_one n
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact hasLexLead_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma hasLexLead_esymm {n r : ℕ} (hr : r ≤ n) :
    HasLexLead (MvPolynomial.esymm (Fin n) ℂ r) (initExp n r) := by
  classical
  have hprod_eq : ∀ (u : Finset (Fin n)),
      (∏ j ∈ u, (MvPolynomial.X j : MvPolynomial (Fin n) ℂ)) =
        MvPolynomial.monomial (∑ j ∈ u, Finsupp.single j 1) (1 : ℂ) := by
    intro u
    induction u using Finset.induction_on with
    | empty => simp [MvPolynomial.monomial_zero']
    | insert a u ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul, one_mul]
  let I₀ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.1 < r)
  have hI₀_card : I₀.card = r := by
    have hbi : I₀.image Fin.val = Finset.range r := by
      ext m
      simp only [I₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hm; exact ⟨⟨m, lt_of_lt_of_le hm hr⟩, hm, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, hbi, Finset.card_range]
  have hind_inj : ∀ u v : Finset (Fin n),
      (∑ j ∈ u, Finsupp.single j (1 : ℕ)) = (∑ j ∈ v, Finsupp.single j 1) → u = v := by
    intro u v huv
    ext i
    have hi := DFunLike.congr_fun huv i
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq'] at hi
    by_cases hu : i ∈ u <;> by_cases hv : i ∈ v <;> simp [hu, hv] at hi ⊢
  refine ⟨?_, ?_⟩
  · rw [MvPolynomial.esymm_eq_sum_subtype, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single (⟨I₀, hI₀_card⟩ : {t : Finset (Fin n) // t.card = r})]
    · rw [hprod_eq, MvPolynomial.coeff_monomial]; simp [initExp, I₀]
    · intro t _ hne
      rw [hprod_eq, MvPolynomial.coeff_monomial]
      split_ifs with heq
      · exfalso
        apply hne
        exact Subtype.ext (hind_inj t.1 I₀ heq)
      · rfl
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · intro s hs
    have hcoeff : coeff s (MvPolynomial.esymm (Fin n) ℂ r) ≠ 0 :=
      MvPolynomial.mem_support_iff.mp hs
    rw [MvPolynomial.esymm_eq_sum_subtype, MvPolynomial.coeff_sum] at hcoeff
    obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
    rw [hprod_eq, MvPolynomial.coeff_monomial] at ht
    split_ifs at ht with hst
    · subst hst
      have ht_card : t.1.card = r := t.2
      by_cases hteq : t.1 = I₀
      · rw [hteq]; exact le_rfl
      · have hnot_sub : ¬ (I₀ ⊆ t.1) := by
          intro hsub
          exact hteq (Finset.eq_of_subset_of_card_le hsub (by rw [ht_card, hI₀_card])).symm
        have hdiff : (I₀ \ t.1).Nonempty := Finset.sdiff_nonempty.mpr hnot_sub
        let i₀ : Fin n := (I₀ \ t.1).min' hdiff
        have hi₀_mem : i₀ ∈ I₀ \ t.1 := Finset.min'_mem _ hdiff
        have hi₀_I : i₀ ∈ I₀ := (Finset.mem_sdiff.mp hi₀_mem).1
        have hi₀_lt : i₀.1 < r := (Finset.mem_filter.mp hi₀_I).2
        have hi₀_nt : i₀ ∉ t.1 := (Finset.mem_sdiff.mp hi₀_mem).2
        refine le_of_lt ⟨i₀, ?_, ?_⟩
        · intro k hk
          have hk_lt : k.1 < r := lt_trans hk hi₀_lt
          have hk_I : k ∈ I₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_lt⟩
          have hk_t : k ∈ t.1 := by
            by_contra hkn
            have hk_diff : k ∈ I₀ \ t.1 := Finset.mem_sdiff.mpr ⟨hk_I, hkn⟩
            have hle : i₀ ≤ k := Finset.min'_le _ k hk_diff
            exact not_lt_of_ge hle hk
          simp [initExp, Finsupp.finsetSum_apply, Finsupp.single_apply,
            Finset.sum_ite_eq', hk_t, hk_lt]
        · simp [initExp, Finsupp.finsetSum_apply, Finsupp.single_apply,
            Finset.sum_ite_eq', hi₀_nt, hi₀_lt]
    · exact absurd rfl ht

/-- Successive differences `gap μ k = μ_k - μ_{k+1}` (with `μ_n = 0`). -/
def boxGap {d n : ℕ} (μ : BoxPart d n) (k : Fin n) : ℕ :=
  if h : k.1 + 1 < n then μ.1 k - μ.1 ⟨k.1 + 1, h⟩ else μ.1 k

lemma sum_boxGap_from {d n : ℕ} (μ : BoxPart d n) (i : Fin n) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin n => i.1 ≤ k.1), boxGap μ k) = μ.1 i := by
  classical
  suffices ∀ t : ℕ, ∀ (i : Fin n), n - 1 - i.1 = t →
      (∑ k ∈ Finset.univ.filter (fun k : Fin n => i.1 ≤ k.1), boxGap μ k) = μ.1 i by
    exact this (n - 1 - i.1) i rfl
  intro t
  induction t with
  | zero =>
    intro i hi
    have hfilt : Finset.univ.filter (fun k : Fin n => i.1 ≤ k.1) = {i} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hik; ext; omega
      · rintro rfl; exact le_rfl
    rw [hfilt, Finset.sum_singleton, boxGap, dif_neg (by omega)]
  | succ t ih =>
    intro i hi
    have hlt : i.1 + 1 < n := by omega
    let i' : Fin n := ⟨i.1 + 1, hlt⟩
    have hsplit : Finset.univ.filter (fun k : Fin n => i.1 ≤ k.1) =
        insert i (Finset.univ.filter (fun k : Fin n => i'.1 ≤ k.1)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, i']
      constructor
      · intro hik
        by_cases heq : k.1 = i.1
        · left; exact Fin.ext heq
        · right; omega
      · rintro (rfl | hik)
        · exact le_rfl
        · omega
    have hni : i ∉ Finset.univ.filter (fun k : Fin n => i'.1 ≤ k.1) := by
      simp [i']
    rw [hsplit, Finset.sum_insert hni, ih i' (by dsimp [i']; omega), boxGap, dif_pos hlt]
    have hle : μ.1 i' ≤ μ.1 i := μ.2.1 (show i ≤ i' from Nat.le_succ i.1)
    exact Nat.sub_add_cancel hle

lemma sum_boxGap_le {d n : ℕ} (μ : BoxPart d n) :
    (∑ k : Fin n, boxGap μ k) ≤ d := by
  by_cases hn : n = 0
  · subst hn; simp
  · let z : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have hfilt : Finset.univ.filter (fun k : Fin n => z.1 ≤ k.1) = Finset.univ := by
      ext k; simp [z]
    rw [← hfilt, sum_boxGap_from μ z]
    exact μ.2.2 z

/-- The degree-`d` homogeneous monomial in `Fin (n + 1)` variables whose `evalEsymmAlg` image
has lex-leading monomial `μ`. -/
noncomputable def preEsymmMonom {d n : ℕ} (μ : BoxPart d n) : MvPolynomial (Fin (n + 1)) ℂ :=
  MvPolynomial.X 0 ^ (d - ∑ k : Fin n, boxGap μ k) *
    ∏ k : Fin n, MvPolynomial.X k.succ ^ (boxGap μ k)

lemma preEsymmMonom_isHomogeneous {d n : ℕ} (μ : BoxPart d n) :
    (preEsymmMonom μ).IsHomogeneous d := by
  dsimp [preEsymmMonom]
  have h1 : (MvPolynomial.X (0 : Fin (n + 1)) ^ (d - ∑ k : Fin n, boxGap μ k) :
      MvPolynomial (Fin (n + 1)) ℂ).IsHomogeneous (d - ∑ k : Fin n, boxGap μ k) := by
    simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin (n + 1))).pow _
  have h2 : (∏ k : Fin n, (MvPolynomial.X k.succ : MvPolynomial (Fin (n + 1)) ℂ) ^ boxGap μ k).IsHomogeneous
      (∑ k : Fin n, boxGap μ k) :=
    MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun k : Fin n => (MvPolynomial.X k.succ : MvPolynomial (Fin (n + 1)) ℂ) ^ boxGap μ k)
      (fun k : Fin n => boxGap μ k)
      (fun k _ => by simpa using (MvPolynomial.isHomogeneous_X ℂ k.succ).pow (boxGap μ k))
  have hmul := h1.mul h2
  rwa [Nat.sub_add_cancel (sum_boxGap_le μ)] at hmul

lemma evalEsymmAlg_preEsymmMonom_mem_lam {d n : ℕ} (μ : BoxPart d n) :
    evalEsymmAlg n (preEsymmMonom μ) ∈ lamSubmodule d n := by
  have heq : evalEsymmAlg n (preEsymmMonom μ) =
      ∏ k : Fin n, MvPolynomial.esymm (Fin n) ℂ (k.1 + 1) ^ (boxGap μ k) := by
    simp [evalEsymmAlg, preEsymmMonom, map_mul, map_pow, map_prod]
  rw [heq]
  refine ⟨?_, ?_⟩
  · intro σ
    rw [map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_pow, esymm_isSymmetric n (k.1 + 1) σ]
  · intro i
    have hprod_deg : ∀ (s : Finset (Fin n)),
        (∏ k ∈ s, MvPolynomial.esymm (Fin n) ℂ (k.1 + 1) ^ (boxGap μ k)).degreeOf i ≤
          ∑ k ∈ s, boxGap μ k := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        refine le_trans (MvPolynomial.degreeOf_mul_le i _ _) (add_le_add ?_ ih)
        have hpow : ∀ m : ℕ, (MvPolynomial.esymm (Fin n) ℂ (a.1 + 1) ^ m).degreeOf i ≤ m := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [pow_succ]
            exact le_trans (MvPolynomial.degreeOf_mul_le i _ _)
              (add_le_add ihm (degreeOf_esymm_le_one n (a.1 + 1) i))
        exact hpow (boxGap μ a)
    exact le_trans (hprod_deg Finset.univ) (sum_boxGap_le μ)

lemma hasLexLead_evalEsymmAlg_preEsymmMonom {d n : ℕ} (μ : BoxPart d n) :
    HasLexLead (evalEsymmAlg n (preEsymmMonom μ)) (Finsupp.equivFunOnFinite.symm μ.1) := by
  have heq : evalEsymmAlg n (preEsymmMonom μ) =
      ∏ k : Fin n, MvPolynomial.esymm (Fin n) ℂ (k.1 + 1) ^ (boxGap μ k) := by
    simp [evalEsymmAlg, preEsymmMonom, map_mul, map_pow, map_prod]
  rw [heq]
  have hlead := hasLexLead_finset_prod Finset.univ
    (fun k : Fin n => MvPolynomial.esymm (Fin n) ℂ (k.1 + 1) ^ (boxGap μ k))
    (fun k : Fin n => (boxGap μ k) • initExp n (k.1 + 1))
    (fun k _ => hasLexLead_pow (hasLexLead_esymm (Nat.succ_le_of_lt k.2)) (boxGap μ k))
  convert hlead using 1
  ext i
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul, initExp_apply, mul_ite, mul_one, mul_zero]
  have hfilt : (∑ k : Fin n, if i.1 < k.1 + 1 then boxGap μ k else 0) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => i.1 ≤ k.1), boxGap μ k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  rw [hfilt, sum_boxGap_from μ i]
  simp

/-- Every `p ∈ Lam d n` equals `evalEsymmAlg n P` for some degree-`d` homogeneous polynomial `P`. -/
lemma exists_homogeneous_evalEsymmAlg_eq {d n : ℕ} (p : MvPolynomial (Fin n) ℂ)
    (hp : p ∈ OMA.S_mo_181518.Lam d n) :
    ∃ P : MvPolynomial (Fin (n + 1)) ℂ, P.IsHomogeneous d ∧ evalEsymmAlg n P = p := by
  classical
  let imgSub : Submodule ℂ (MvPolynomial (Fin n) ℂ) :=
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d).map (evalEsymmAlg n).toLinearMap
  have hbasis_apply : ∀ ν : BoxPart d n, monomSymmBasis d n ν = monomSymm ν := fun ν => by
    simp [monomSymmBasis]
  have h_mem_img : ∀ μ : BoxPart d n, monomSymmPoly μ ∈ imgSub := by
    suffices ∀ m : ℕ, ∀ μ : BoxPart d n,
        (Finset.univ.filter (fun ν : BoxPart d n =>
          (toLex ν.1 : LexTuple n) < toLex μ.1)).card = m →
        monomSymmPoly μ ∈ imgSub by
      intro μ; exact this _ μ rfl
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro μ hm
      let q : MvPolynomial (Fin n) ℂ := evalEsymmAlg n (preEsymmMonom μ)
      have hq_img : q ∈ imgSub :=
        ⟨preEsymmMonom μ, preEsymmMonom_isHomogeneous μ, rfl⟩
      have hq_lam : q ∈ lamSubmodule d n := evalEsymmAlg_preEsymmMonom_mem_lam μ
      have hq_lead : HasLexLead q (Finsupp.equivFunOnFinite.symm μ.1) :=
        hasLexLead_evalEsymmAlg_preEsymmMonom μ
      have hq_exp : q = ∑ ν : BoxPart d n,
          (coeff (Finsupp.equivFunOnFinite.symm ν.1) q) • monomSymmPoly ν := by
        have hrepr : (⟨q, hq_lam⟩ : lamSubmodule d n) =
            ∑ ν : BoxPart d n, ((monomSymmBasis d n).repr ⟨q, hq_lam⟩ ν) • monomSymm ν := by
          have := ((monomSymmBasis d n).sum_repr ⟨q, hq_lam⟩).symm
          simpa only [hbasis_apply] using this
        have hc_eq : ∀ ν : BoxPart d n,
            (monomSymmBasis d n).repr ⟨q, hq_lam⟩ ν =
              coeff (Finsupp.equivFunOnFinite.symm ν.1) q := by
          intro ν
          have h0 := congrArg (fun (x : lamSubmodule d n) =>
            coeff (Finsupp.equivFunOnFinite.symm ν.1) x.1) hrepr
          rw [Submodule.coe_sum] at h0
          simp only [SetLike.val_smul, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
            smul_eq_mul, monomSymm, coeff_monomSymmPoly_box] at h0
          simpa using h0.symm
        have hval := congrArg Subtype.val hrepr
        simp only [Submodule.coe_sum, SetLike.val_smul, monomSymm] at hval
        conv_lhs => rw [hval]
        exact Finset.sum_congr rfl fun ν _ => by rw [hc_eq ν]
      have hdecomp : monomSymmPoly μ = q -
          ∑ ν ∈ Finset.univ.erase μ,
            (coeff (Finsupp.equivFunOnFinite.symm ν.1) q) • monomSymmPoly ν := by
        have hsplit := (Finset.add_sum_erase Finset.univ
          (fun ν : BoxPart d n => (coeff (Finsupp.equivFunOnFinite.symm ν.1) q) • monomSymmPoly ν)
          (Finset.mem_univ μ)).symm
        have hq' : q = monomSymmPoly μ +
            ∑ ν ∈ Finset.univ.erase μ,
              (coeff (Finsupp.equivFunOnFinite.symm ν.1) q) • monomSymmPoly ν := by
          conv_lhs => rw [hq_exp, hsplit, hq_lead.1, one_smul]
        exact (eq_sub_iff_add_eq.mpr hq'.symm)
      rw [hdecomp]
      refine imgSub.sub_mem hq_img (imgSub.sum_mem fun ν hν => ?_)
      have hν_ne : ν ≠ μ := Finset.ne_of_mem_erase hν
      by_cases hcz : coeff (Finsupp.equivFunOnFinite.symm ν.1) q = 0
      · rw [hcz, zero_smul]; exact imgSub.zero_mem
      · have hle : (toLex ν.1 : LexTuple n) ≤ toLex μ.1 := by
          have hs := hq_lead.2 (Finsupp.equivFunOnFinite.symm ν.1)
            (MvPolynomial.mem_support_iff.mpr hcz)
          simpa using hs
        have hlt : (toLex ν.1 : LexTuple n) < toLex μ.1 :=
          lt_of_le_of_ne hle (fun heq => hν_ne (Subtype.ext heq))
        have hcard_lt : (Finset.univ.filter (fun τ : BoxPart d n =>
            (toLex τ.1 : LexTuple n) < toLex ν.1)).card < m := by
          rw [← hm]
          apply Finset.card_lt_card
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro τ hτ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
            exact lt_trans hτ hlt
          · intro heq
            have hν_in : ν ∈ Finset.univ.filter (fun τ : BoxPart d n =>
                (toLex τ.1 : LexTuple n) < toLex μ.1) := by
              simp [hlt]
            rw [← heq] at hν_in
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hν_in
            exact lt_irrefl _ hν_in
        exact imgSub.smul_mem _ (ih _ hcard_lt ν rfl)
  have hp_span : (⟨p, hp⟩ : lamSubmodule d n) =
      ∑ μ : BoxPart d n, ((monomSymmBasis d n).repr ⟨p, hp⟩ μ) • monomSymm μ := by
    have := ((monomSymmBasis d n).sum_repr ⟨p, hp⟩).symm
    simpa only [hbasis_apply] using this
  have hp_img : p ∈ imgSub := by
    have hval := congrArg Subtype.val hp_span
    simp only [Submodule.coe_sum, SetLike.val_smul, monomSymm] at hval
    rw [hval]
    exact imgSub.sum_mem fun μ _ => imgSub.smul_mem _ (h_mem_img μ)
  rcases hp_img with ⟨P, hP, rfl⟩
  exact ⟨P, hP, rfl⟩

end ElementarySpanning

section PowerEvaluation

/-- Generic degree-`N` binary form `G(T) = ∑_{j=0}^N z_j T^{N - j}` over `R = ℂ[z_0, ..., z_N]`. -/
noncomputable def GPoly (N : ℕ) : Polynomial (MvPolynomial (Fin (N + 1)) ℂ) :=
  ∑ j : Fin (N + 1), Polynomial.C (MvPolynomial.X j) * Polynomial.X ^ (N - j.1)

/-- The coefficient `c_r(z)` of `T^{N * m - r}` in `G(T)^m`. -/
noncomputable def cCoeff (m N : ℕ) (r : Fin (N * m + 1)) : MvPolynomial (Fin (N + 1)) ℂ :=
  ((GPoly N) ^ m).coeff (N * m - r.1)

/-- The `m`-th power specialization algebra homomorphism `ℂ[w_0, ..., w_{N*m}] → ℂ[z_0, ..., z_N]`. -/
noncomputable def psiAlg (m N : ℕ) :
    MvPolynomial (Fin (N * m + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (N + 1)) ℂ :=
  MvPolynomial.aeval (cCoeff m N)

lemma coeff_GPoly_isHomogeneous (N k : ℕ) :
    ((GPoly N).coeff k).IsHomogeneous 1 := by
  dsimp [GPoly]
  rw [Polynomial.finsetSum_coeff]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs
  · exact MvPolynomial.isHomogeneous_X ℂ j
  · exact MvPolynomial.isHomogeneous_zero _ _ _

lemma coeff_GPoly_pow_isHomogeneous (m N k : ℕ) :
    (((GPoly N) ^ m).coeff k).IsHomogeneous m := by
  induction m generalizing k with
  | zero =>
    simp only [pow_zero, Polynomial.coeff_one]
    split_ifs
    · exact MvPolynomial.isHomogeneous_one _ _
    · exact MvPolynomial.isHomogeneous_zero _ _ _
  | succ m ih =>
    rw [pow_succ, Polynomial.coeff_mul]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun x _ => ?_
    exact (ih x.1).mul (coeff_GPoly_isHomogeneous N x.2)

lemma cCoeff_isHomogeneous (m N : ℕ) (r : Fin (N * m + 1)) :
    (cCoeff m N r).IsHomogeneous m :=
  coeff_GPoly_pow_isHomogeneous m N (N * m - r.1)

lemma psiAlg_isHomogeneous (m N d : ℕ) {P : MvPolynomial (Fin (N * m + 1)) ℂ}
    (hP : P.IsHomogeneous d) :
    (psiAlg m N P).IsHomogeneous (d * m) := by
  rw [P.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => ?_
  rw [MvPolynomial.monomial_eq, map_mul, psiAlg, MvPolynomial.aeval_C,
    MvPolynomial.algebraMap_eq, map_finsuppProd]
  have hdeg : (s.sum fun _ e => e) = d := by
    have := hP (MvPolynomial.mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.degree] using this
  have hprod : (s.prod fun r e =>
      (MvPolynomial.aeval (cCoeff m N)) ((MvPolynomial.X r : MvPolynomial (Fin (N * m + 1)) ℂ) ^ e)).IsHomogeneous (d * m) := by
    rw [Finsupp.prod]
    have hmul : (∏ r ∈ s.support, (cCoeff m N r) ^ s r).IsHomogeneous
        (∑ r ∈ s.support, s r * m) :=
      MvPolynomial.IsHomogeneous.prod s.support
        (fun r => (cCoeff m N r) ^ s r)
        (fun r => s r * m)
        (fun r _ => by
          simpa [mul_comm] using (cCoeff_isHomogeneous m N r).pow (s r))
    have hsum : (∑ r ∈ s.support, s r * m) = d * m := by
      rw [← Finset.sum_mul]
      exact congrArg (· * m) hdeg
    simpa [map_pow, MvPolynomial.aeval_X, hsum] using hmul
  simpa using (MvPolynomial.isHomogeneous_C (Fin (N + 1)) (coeff s P)).mul hprod

/-- Applying `evalEsymmAlg N` to `GPoly N` yields `∏ i : Fin N, (T + X_i)`. -/
lemma map_evalEsymmAlg_GPoly (N : ℕ) :
    Polynomial.map (evalEsymmAlg N : MvPolynomial (Fin (N + 1)) ℂ →+* MvPolynomial (Fin N) ℂ)
      (GPoly N) = ∏ i : Fin N, (Polynomial.X + Polynomial.C (MvPolynomial.X i)) := by
  rw [MvPolynomial.prod_C_add_X_eq_sum_esymm, Fintype.card_fin]
  dsimp [GPoly]
  rw [Polynomial.map_sum, ← Fin.sum_univ_eq_sum_range (fun j =>
    Polynomial.C (MvPolynomial.esymm (Fin N) ℂ j) * Polynomial.X ^ (N - j)) (N + 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  congr 1
  cases j using Fin.cases with
  | zero =>
    simp [evalEsymmAlg, MvPolynomial.esymm_zero]
  | succ k =>
    simp [evalEsymmAlg]

lemma rename_blk_esymm_eq (m N : ℕ) (r : Fin (N * m + 1)) :
    rename (OMA.S_mo_181518.blk N m) (MvPolynomial.esymm (Fin (N * m)) ℂ r.1) =
      evalEsymmAlg N (cCoeff m N r) := by
  let renRH : MvPolynomial (Fin (N * m)) ℂ →+* MvPolynomial (Fin N) ℂ :=
    (MvPolynomial.rename (OMA.S_mo_181518.blk N m)).toRingHom
  have hpoly :
      Polynomial.map renRH
        (∏ k : Fin (N * m), (Polynomial.X + Polynomial.C (MvPolynomial.X k))) =
      Polynomial.map (evalEsymmAlg N : MvPolynomial (Fin (N + 1)) ℂ →+* MvPolynomial (Fin N) ℂ)
        ((GPoly N) ^ m) := by
    rw [Polynomial.map_pow, map_evalEsymmAlg_GPoly, Polynomial.map_prod]
    have hprod :
        (∏ k : Fin (N * m),
          Polynomial.map renRH (Polynomial.X + Polynomial.C (MvPolynomial.X k))) =
        ∏ p : Fin N × Fin m, (Polynomial.X + Polynomial.C (MvPolynomial.X p.1)) := by
      rw [← Equiv.prod_comp finProdFinEquiv]
      refine Finset.prod_congr rfl fun p _ => ?_
      simp [renRH, OMA.S_mo_181518.blk]
    rw [hprod, Fintype.prod_prod_type, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Finset.prod_const]
  have hlhs := MvPolynomial.prod_C_add_X_eq_sum_esymm ℂ (Fin (N * m))
  rw [Fintype.card_fin] at hlhs
  rw [hlhs] at hpoly
  have hcoeff := congrArg (fun f => Polynomial.coeff f (N * m - r.1)) hpoly
  rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.finsetSum_coeff] at hcoeff
  have hsingle :
      (∑ j ∈ Finset.range (N * m + 1),
        (Polynomial.C (MvPolynomial.esymm (Fin (N * m)) ℂ j) * Polynomial.X ^ (N * m - j)).coeff
          (N * m - r.1)) =
      MvPolynomial.esymm (Fin (N * m)) ℂ r.1 := by
    rw [Finset.sum_eq_single r.1]
    · simp
    · intro j hj hne
      rw [Polynomial.coeff_C_mul_X_pow]
      have hjle : j ≤ N * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hrle : r.1 ≤ N * m := Nat.lt_succ_iff.mp r.2
      rw [if_neg (by omega)]
    · intro hnot
      exact absurd (Finset.mem_range.mpr r.2) hnot
  rw [hsingle] at hcoeff
  simpa [renRH, cCoeff] using hcoeff

lemma rename_blk_comp_evalEsymmAlg (m N : ℕ) (P : MvPolynomial (Fin (N * m + 1)) ℂ) :
    rename (OMA.S_mo_181518.blk N m) (evalEsymmAlg (N * m) P) =
      evalEsymmAlg N (psiAlg m N P) := by
  let f₁ : MvPolynomial (Fin (N * m + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin N) ℂ :=
    (MvPolynomial.rename (OMA.S_mo_181518.blk N m)).comp (evalEsymmAlg (N * m))
  let f₂ : MvPolynomial (Fin (N * m + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin N) ℂ :=
    (evalEsymmAlg N).comp (psiAlg m N)
  change f₁ P = f₂ P
  have hf : f₁ = f₂ := by
    apply MvPolynomial.algHom_ext
    intro r
    cases r using Fin.cases with
    | zero =>
      have h0 := rename_blk_esymm_eq m N 0
      simpa [f₁, f₂, evalEsymmAlg, psiAlg, MvPolynomial.esymm_zero] using h0
    | succ k =>
      have hk := rename_blk_esymm_eq m N k.succ
      simpa [f₁, f₂, evalEsymmAlg, psiAlg] using hk
  rw [hf]

lemma eval_smul_of_isHomogeneous {σ : Type*} {D : ℕ} {Q : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous D) (c : ℂ) (a : σ → ℂ) :
    MvPolynomial.eval (fun i => c * a i) Q = c ^ D * MvPolynomial.eval a Q := by
  rw [Q.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  have hdeg : (s.sum fun _ e => e) = D := by
    have := hQ (MvPolynomial.mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.degree] using this
  have hprod : (s.prod fun i e => (c * a i) ^ e) = c ^ D * (s.prod fun i e => a i ^ e) := by
    simp_rw [mul_pow, Finsupp.prod_mul, Finsupp.prod]
    rw [Finset.prod_pow_eq_pow_sum]
    have hsum : (∑ i ∈ s.support, s i) = D := hdeg
    rw [hsum]
  rw [hprod]
  ring

/-- Over `ℂ`, evaluating a homogeneous polynomial at `(1, e_1(y), ..., e_N(y))` is injective. -/
lemma eq_zero_of_evalEsymmAlg_eq_zero {N D : ℕ} {Q : MvPolynomial (Fin (N + 1)) ℂ}
    (hQ : Q.IsHomogeneous D) (h0 : evalEsymmAlg N Q = 0) : Q = 0 := by
  have heval_nz : ∀ z : Fin (N + 1) → ℂ, z 0 ≠ 0 → MvPolynomial.eval z Q = 0 := by
    intro z hz0
    let a : Fin (N + 1) → ℂ := fun j => z j / z 0
    have ha0 : a 0 = 1 := div_self hz0
    let f : Polynomial ℂ :=
      ∑ j : Fin (N + 1), Polynomial.C (a j) * Polynomial.X ^ (N - j.1)
    have hdeg_le : f.natDegree ≤ N := by
      refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le N, fun j _ => ?_⟩
      exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (Nat.sub_le N j.1)
    have hcoeffN : f.coeff N = 1 := by
      dsimp [f]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (0 : Fin (N + 1))]
      · simp [ha0]
      · intro j _ hj0
        rw [Polynomial.coeff_C_mul_X_pow, if_neg]
        have : 0 < j.1 := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
        omega
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hnatN : f.natDegree = N :=
      le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeffN]; exact one_ne_zero))
    have hf_monic : f.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hnatN, hcoeffN]
    have hsplits : f.Splits := IsAlgClosed.splits f
    have hcard_roots : f.roots.card = N := by
      rw [← hsplits.natDegree_eq_card_roots, hnatN]
    let yList : List ℂ := f.roots.toList.map Neg.neg
    have hyLen : yList.length = N := by simp [yList, hcard_roots]
    let y : Fin N → ℂ := fun i => yList.get (i.cast hyLen.symm)
    have hprod_f : (∏ i : Fin N, (Polynomial.X + Polynomial.C (y i))) = f := by
      have h1 : f = (f.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod :=
        hsplits.eq_prod_roots_of_monic hf_monic
      rw [h1, ← List.prod_ofFn]
      have hlist : List.ofFn (fun i : Fin N => Polynomial.X + Polynomial.C (y i)) =
          f.roots.toList.map (fun r => Polynomial.X - Polynomial.C r) := by
        apply List.ext_getElem
        · simp [hcard_roots]
        · intro k hk1 hk2
          simp [y, yList, sub_eq_add_neg]
      rw [hlist, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    have ha_eq : ∀ j : Fin (N + 1),
        MvPolynomial.eval y ((Fin.cons (1 : MvPolynomial (Fin N) ℂ)
          (fun k : Fin N => MvPolynomial.esymm (Fin N) ℂ (k.1 + 1)) :
            Fin (N + 1) → MvPolynomial (Fin N) ℂ) j) = a j := by
      intro j
      have hmap : Polynomial.map (MvPolynomial.eval y)
          (∏ i : Fin N, (Polynomial.X + Polynomial.C (MvPolynomial.X i))) = f := by
        rw [Polynomial.map_prod, ← hprod_f]
        refine Finset.prod_congr rfl fun i _ => by simp
      rw [MvPolynomial.prod_C_add_X_eq_sum_esymm, Fintype.card_fin] at hmap
      have hc := congrArg (fun p => p.coeff (N - j.1)) hmap
      rw [Polynomial.map_sum, Polynomial.finsetSum_coeff,
        Finset.sum_eq_single j.1] at hc
      · have hfr : f.coeff (N - j.1) = a j := by
          dsimp [f]
          rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
          · simp
          · intro k _ hkj
            rw [Polynomial.coeff_C_mul_X_pow, if_neg]
            have hkj' : k.1 ≠ j.1 := fun h => hkj (Fin.ext h)
            omega
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        rw [hfr] at hc
        cases j using Fin.cases with
        | zero => simp [ha0]
        | succ k => simpa [Polynomial.coeff_C_mul_X_pow] using hc
      · intro k hk hkj
        rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.coeff_C_mul_X_pow, if_neg]
        have hkle : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hjle : j.1 ≤ N := Nat.lt_succ_iff.mp j.2
        omega
      · intro hnot; exact absurd (Finset.mem_range.mpr j.2) hnot
    have heval_a : MvPolynomial.eval a Q = 0 := by
      have hcomp : MvPolynomial.eval y (evalEsymmAlg N Q) = MvPolynomial.eval a Q := by
        dsimp [evalEsymmAlg]
        have : (MvPolynomial.eval y).comp (MvPolynomial.aeval (Fin.cons (1 : MvPolynomial (Fin N) ℂ)
            (fun k : Fin N => MvPolynomial.esymm (Fin N) ℂ (k.1 + 1)))).toRingHom =
            MvPolynomial.eval a := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp
          · intro j; simpa using ha_eq j
        exact DFunLike.congr_fun this Q
      rw [← hcomp, h0, map_zero]
    have hscale : z = fun j => z 0 * a j := by
      funext j
      simp [a, mul_div_cancel₀ _ hz0]
    rw [hscale, eval_smul_of_isHomogeneous hQ, heval_a, mul_zero]
  rw [MvPolynomial.funext_iff]
  intro z
  rw [map_zero]
  by_cases hz0 : z 0 = 0
  · let q1 : Polynomial ℂ :=
      MvPolynomial.aeval (Function.update (fun j : Fin (N + 1) => Polynomial.C (z j)) 0 Polynomial.X) Q
    have hq1_eval : ∀ t : ℂ, q1.eval t = MvPolynomial.eval (Function.update z 0 t) Q := by
      intro t
      have : (Polynomial.evalRingHom t).comp
          (MvPolynomial.aeval (Function.update (fun j : Fin (N + 1) => Polynomial.C (z j)) 0 Polynomial.X)).toRingHom =
          MvPolynomial.eval (Function.update z 0 t) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro j
          by_cases hj : j = 0
          · subst hj; simp
          · simp [hj]
      exact DFunLike.congr_fun this Q
    have hq1_zero : q1 = 0 := by
      by_contra hne
      obtain ⟨t, _, ht⟩ := Set.Infinite.exists_notMem_finset
        (Set.infinite_univ : (Set.univ : Set ℂ).Infinite) (q1.roots.toFinset ∪ {0})
      have ht0 : t ≠ 0 := by
        intro h0'; exact ht (Finset.mem_union_right _ (Finset.mem_singleton.mpr h0'))
      have ht_not_root : t ∉ q1.roots := by
        intro hr; exact ht (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hr))
      have hev0 : q1.eval t = 0 := by
        rw [hq1_eval]
        exact heval_nz (Function.update z 0 t) (by simpa using ht0)
      exact ht_not_root ((Polynomial.mem_roots hne).mpr hev0)
    have h0' := hq1_eval 0
    rw [hq1_zero, Polynomial.eval_zero] at h0'
    have hupd : Function.update z 0 0 = z := by
      ext j
      by_cases hj : j = 0
      · subst hj; simp [hz0]
      · simp [hj]
    rw [hupd] at h0'
    exact h0'.symm
  · exact heval_nz z hz0

/-- Master reduction theorem: injectivity of `psiAlg m N` on degree-`N` homogeneous polynomials
implies `Set.BijOn (rename (blk N m)) (Lam N (N * m)) (Lam (m * N) N)`. -/
theorem bijOn_of_psiAlg_inj (m N : ℕ)
    (hinj : ∀ P : MvPolynomial (Fin (N * m + 1)) ℂ,
      P.IsHomogeneous N → psiAlg m N P = 0 → P = 0) :
    Set.BijOn (rename (OMA.S_mo_181518.blk N m) :
      MvPolynomial (Fin (N * m)) ℂ → MvPolynomial (Fin N) ℂ)
      (OMA.S_mo_181518.Lam N (N * m)) (OMA.S_mo_181518.Lam (m * N) N) := by
  apply bijOn_of_injective_renameBlkLinear
  rw [injective_iff_map_eq_zero]
  intro p hp
  apply Subtype.ext
  obtain ⟨P, hP, hPp⟩ := exists_homogeneous_evalEsymmAlg_eq p.1 p.2
  have h0 : rename (OMA.S_mo_181518.blk N m) (evalEsymmAlg (N * m) P) = 0 := by
    rw [hPp]
    exact congrArg Subtype.val hp
  rw [rename_blk_comp_evalEsymmAlg] at h0
  have hpsi : psiAlg m N P = 0 :=
    eq_zero_of_evalEsymmAlg_eq_zero (psiAlg_isHomogeneous m N N hP) h0
  rw [← hPp, hinj P hP hpsi, map_zero]
  rfl

/-- Direct proof of `psiAlg` injectivity for `N = 1`. -/
theorem psiAlg_inj_one (m : ℕ) (P : MvPolynomial (Fin (1 * m + 1)) ℂ)
    (hP : P.IsHomogeneous 1) (h0 : psiAlg m 1 P = 0) : P = 0 := by
  classical
  have hc : ∀ r : Fin (1 * m + 1),
      cCoeff m 1 r = ((m.choose r.1 : ℂ)) •
        (MvPolynomial.X (0 : Fin 2) ^ (m - r.1) * MvPolynomial.X (1 : Fin 2) ^ r.1) := by
    intro r
    have hG : GPoly 1 = Polynomial.C (MvPolynomial.X (0 : Fin 2)) * Polynomial.X +
        Polynomial.C (MvPolynomial.X (1 : Fin 2)) := by
      simp [GPoly, Fin.sum_univ_two]
    dsimp [cCoeff]
    rw [hG, add_pow, Polynomial.finsetSum_coeff]
    have hrm : r.1 ≤ m := by omega
    rw [Finset.sum_eq_single (m - r.1)]
    · have h1 : (Polynomial.C (MvPolynomial.X (0 : Fin 2)) * Polynomial.X) ^ (m - r.1) *
          Polynomial.C (MvPolynomial.X (1 : Fin 2)) ^ (m - (m - r.1)) *
          ((m.choose (m - r.1) : ℕ) : Polynomial (MvPolynomial (Fin 2) ℂ)) =
          Polynomial.C (((m.choose r.1 : ℂ)) •
            (MvPolynomial.X (0 : Fin 2) ^ (m - r.1) * MvPolynomial.X (1 : Fin 2) ^ r.1)) *
            Polynomial.X ^ (m - r.1) := by
        rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, Nat.sub_sub_self hrm,
          Nat.choose_symm hrm, MvPolynomial.smul_eq_C_mul, Polynomial.C_mul, Polynomial.C_mul,
          ← Polynomial.C_eq_natCast]
        have hcn : (m.choose r.1 : MvPolynomial (Fin 2) ℂ) = MvPolynomial.C (m.choose r.1 : ℂ) := by
          simp
        rw [← hcn]
        ring
      rw [h1, Polynomial.coeff_C_mul_X_pow]
      simp [one_mul]
    · intro k _ hne
      have h1 : (Polynomial.C (MvPolynomial.X (0 : Fin 2)) * Polynomial.X) ^ k *
          Polynomial.C (MvPolynomial.X (1 : Fin 2)) ^ (m - k) *
          ((m.choose k : ℕ) : Polynomial (MvPolynomial (Fin 2) ℂ)) =
          Polynomial.C (MvPolynomial.X (0 : Fin 2) ^ k * MvPolynomial.X (1 : Fin 2) ^ (m - k) *
            (m.choose k : MvPolynomial (Fin 2) ℂ)) * Polynomial.X ^ k := by
        rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, Polynomial.C_mul, Polynomial.C_mul,
          ← Polynomial.C_eq_natCast]
        ring
      rw [h1, Polynomial.coeff_C_mul_X_pow, if_neg]
      simpa [one_mul] using hne.symm
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hP_eq : P = ∑ r : Fin (1 * m + 1),
      (coeff (Finsupp.single r 1) P) • MvPolynomial.X r := by
    apply MvPolynomial.ext
    intro s
    by_cases hs : s ∈ P.support
    · have hsum1 : (s.sum fun _ e => e) = 1 := by
        have := hP (MvPolynomial.mem_support_iff.mp hs)
        simpa [Finsupp.weight_apply, Finsupp.degree] using this
      obtain ⟨r, hr⟩ : ∃ r : Fin (1 * m + 1), s = Finsupp.single r 1 := by
        have hcard : (∑ i : Fin (1 * m + 1), s i) = 1 := by
          simpa [Finsupp.sum_fintype] using hsum1
        obtain ⟨r, _, hrpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hcard]; exact one_ne_zero)
        refine ⟨r, ?_⟩
        ext i
        by_cases hir : i = r
        · subst hir
          have hle : s i ≤ 1 := calc
            s i ≤ ∑ j : Fin (1 * m + 1), s j :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            _ = 1 := hcard
          have hge : 1 ≤ s i := Nat.pos_of_ne_zero hrpos
          simp [le_antisymm hle hge]
        · have hle : s r + s i ≤ 1 := by
            have h2 : s r + s i = ∑ j ∈ ({r, i} : Finset (Fin (1 * m + 1))), s j := by
              rw [Finset.sum_pair (Ne.symm hir)]
            calc
              s r + s i = ∑ j ∈ ({r, i} : Finset (Fin (1 * m + 1))), s j := h2
              _ ≤ ∑ j : Fin (1 * m + 1), s j :=
                Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
              _ = 1 := hcard
          have hge : 1 ≤ s r := Nat.pos_of_ne_zero hrpos
          simp [hir]
          omega
      subst hr
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single r]
      · simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_X]
      · intro k _ hkr
        rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_X, if_neg]
        · simp
        · intro heq
          have := DFunLike.congr_fun heq k
          simp [hkr] at this
      · intro hnot; exact absurd (Finset.mem_univ r) hnot
    · have hs0 : coeff s P = 0 := MvPolynomial.notMem_support_iff.mp hs
      rw [hs0]
      symm
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_X]
      split_ifs with hsr
      · subst hsr; simp [hs0]
      · simp
  rw [hP_eq]
  apply Finset.sum_eq_zero
  intro r _
  have hpsi_eq : psiAlg m 1 P =
      ∑ k : Fin (1 * m + 1),
        (coeff (Finsupp.single k 1) P * (m.choose k.1 : ℂ)) •
          MvPolynomial.monomial
            (Finsupp.single (0 : Fin 2) (m - k.1) + Finsupp.single (1 : Fin 2) k.1) (1 : ℂ) := by
    conv_lhs => rw [hP_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, psiAlg, MvPolynomial.aeval_X, hc k, smul_smul]
    congr 1
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_pow, MvPolynomial.monomial_pow,
      MvPolynomial.monomial_mul, one_pow, one_pow]
    have hm1 : (1 : ℂ) * 1 = 1 := one_mul 1
    rw [hm1]
    apply congrArg (fun d => MvPolynomial.monomial d (1 : ℂ))
    ext i
    fin_cases i <;> simp
  have hcoeff0 := congrArg (coeff (Finsupp.single (0 : Fin 2) (m - r.1) + Finsupp.single (1 : Fin 2) r.1)) h0
  rw [hpsi_eq, MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hcoeff0
  rw [Finset.sum_eq_single r] at hcoeff0
  · simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, ↓reduceIte,
      smul_eq_mul, mul_one] at hcoeff0
    have hch : (m.choose r.1 : ℂ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
    have hc0 : coeff (Finsupp.single r 1) P = 0 := (mul_eq_zero.mp hcoeff0).resolve_right hch
    rw [hc0, zero_smul]
  · intro k _ hkr
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, if_neg]
    · simp
    · intro heq
      have h1 := DFunLike.congr_fun heq (1 : Fin 2)
      simp at h1
      exact hkr (Fin.ext h1)
  · intro hnot; exact absurd (Finset.mem_univ r) hnot

end PowerEvaluation


/-- Standard-order generic degree-`b` binary form `∑_{j=0}^b z_j T^j`. -/
noncomputable def GPolyStd (b : ℕ) : Polynomial (MvPolynomial (Fin (b + 1)) ℂ) :=
  ∑ j : Fin (b + 1), Polynomial.C (MvPolynomial.X j) * Polynomial.X ^ j.1

/-- `r`-th coefficient of `(GPolyStd b)^a` (`0 ≤ r ≤ b * a`). -/
noncomputable def cStd (a b : ℕ) (r : Fin (b * a + 1)) : MvPolynomial (Fin (b + 1)) ℂ :=
  ((GPolyStd b) ^ a).coeff r.1

/-- Standard-order power evaluation algebra homomorphism `ℂ[w_0,…,w_d] → ℂ[z_0,…,z_b]`. -/
noncomputable def psiStd (a b : ℕ) :
    MvPolynomial (Fin (b * a + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (b + 1)) ℂ :=
  MvPolynomial.aeval (cStd a b)

lemma GPolyStd_map_rev (b : ℕ) :
    Polynomial.map (MvPolynomial.rename (Fin.rev : Fin (b + 1) → Fin (b + 1))).toRingHom
      (GPolyStd b) = GPoly b := by
  dsimp [GPolyStd, GPoly]
  rw [Polynomial.map_sum]
  refine Fintype.sum_equiv (Fin.revPerm (n := b + 1)) _ _ fun j => ?_
  simp only [Fin.revPerm_apply, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, RingHom.coe_coe, MvPolynomial.rename_X]
  congr 2
  simp [Fin.val_rev]
  omega

lemma rename_rev_cStd (a b : ℕ) (r : Fin (b * a + 1)) :
    MvPolynomial.rename (Fin.rev : Fin (b + 1) → Fin (b + 1)) (cStd a b r) =
      cCoeff a b (Fin.rev r) := by
  change MvPolynomial.rename Fin.rev (((GPolyStd b) ^ a).coeff r.1) =
    ((GPoly b) ^ a).coeff (b * a - (Fin.rev r).1)
  have hmap := congrArg (fun f : Polynomial (MvPolynomial (Fin (b + 1)) ℂ) => f.coeff r.1)
    (congrArg (· ^ a) (GPolyStd_map_rev b))
  rw [← Polynomial.map_pow, Polynomial.coeff_map] at hmap
  have hrev : b * a - (Fin.rev r).1 = r.1 := by simp [Fin.val_rev]; omega
  rw [hrev]
  exact hmap

lemma rename_rev_psiStd (a b : ℕ) (Q : MvPolynomial (Fin (b * a + 1)) ℂ) :
    MvPolynomial.rename (Fin.rev : Fin (b + 1) → Fin (b + 1)) (psiStd a b Q) =
      psiAlg a b (MvPolynomial.rename (Fin.rev : Fin (b * a + 1) → Fin (b * a + 1)) Q) := by
  let f₁ : MvPolynomial (Fin (b * a + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (b + 1)) ℂ :=
    (MvPolynomial.rename Fin.rev).comp (psiStd a b)
  let f₂ : MvPolynomial (Fin (b * a + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (b + 1)) ℂ :=
    (psiAlg a b).comp (MvPolynomial.rename Fin.rev)
  change f₁ Q = f₂ Q
  have hf : f₁ = f₂ := by
    apply MvPolynomial.algHom_ext
    intro r
    simp only [f₁, f₂, AlgHom.comp_apply, psiStd, psiAlg, MvPolynomial.aeval_X,
      MvPolynomial.rename_X]
    exact rename_rev_cStd a b r
  rw [hf]

lemma isHomogeneous_rename_rev {n d : ℕ} {P : MvPolynomial (Fin n) ℂ} (hP : P.IsHomogeneous d) :
    (MvPolynomial.rename (Fin.rev : Fin n → Fin n) P).IsHomogeneous d := by
  intro s hs
  obtain ⟨t, ht_eq, ht_ne⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hs
  have hdeg := hP ht_ne
  have hsum : ∀ u : Fin n →₀ ℕ, (Finsupp.weight (1 : Fin n → ℕ)) u = ∑ i : Fin n, u i := by
    intro u; simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  rw [hsum] at hdeg ⊢
  rw [← ht_eq, ← Equiv.sum_comp (Fin.revPerm (n := n))]
  simpa [Fin.revPerm_apply, Finsupp.mapDomain_apply Fin.rev_injective] using hdeg

lemma rename_rev_involutive {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.rename (Fin.rev : Fin n → Fin n) (MvPolynomial.rename Fin.rev P) = P := by
  rw [MvPolynomial.rename_rename]
  have hcomp : (Fin.rev : Fin n → Fin n) ∘ Fin.rev = id := by
    funext i; exact Fin.rev_rev i
  rw [hcomp, MvPolynomial.rename_id]
  rfl

lemma psiAlg_inj_of_psiStd_inj {a b : ℕ}
    (hstd : ∀ Q : MvPolynomial (Fin (b * a + 1)) ℂ,
      Q.IsHomogeneous b → psiStd a b Q = 0 → Q = 0) :
    ∀ P : MvPolynomial (Fin (b * a + 1)) ℂ,
      P.IsHomogeneous b → psiAlg a b P = 0 → P = 0 := by
  intro P hP h0
  let Q := MvPolynomial.rename (Fin.rev : Fin (b * a + 1) → Fin (b * a + 1)) P
  have hQ : Q.IsHomogeneous b := isHomogeneous_rename_rev hP
  have hQ0 : psiStd a b Q = 0 := by
    have hren : MvPolynomial.rename (Fin.rev : Fin (b + 1) → Fin (b + 1)) (psiStd a b Q) = 0 := by
      rw [rename_rev_psiStd]
      dsimp [Q]
      rw [rename_rev_involutive, h0]
    have hinv := congrArg (MvPolynomial.rename (Fin.rev : Fin (b + 1) → Fin (b + 1))) hren
    rw [rename_rev_involutive, map_zero] at hinv
    exact hinv
  have hQz := hstd Q hQ hQ0
  have hP0 := congrArg (MvPolynomial.rename (Fin.rev : Fin (b * a + 1) → Fin (b * a + 1))) hQz
  dsimp [Q] at hP0
  rw [rename_rev_involutive] at hP0
  exact hP0


end MO181518

theorem OMA.solution : OMA.R_mo_181518_R1.H1 := by
  intro hstd m N hm hN
  apply MO181518.bijOn_of_psiAlg_inj
  by_cases hN1 : N = 1
  · subst hN1
    exact MO181518.psiAlg_inj_one m
  · exact MO181518.psiAlg_inj_of_psiStd_inj
      (fun Q hQ h0 => hstd m N (by omega) (by omega) Q hQ h0)
