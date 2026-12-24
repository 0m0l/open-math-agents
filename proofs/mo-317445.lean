import OMAStatements.S_mo_317445
import Mathlib

/-!
# Disproof of MO 317445 (Degeneracy of the Serre Spectral Sequence)

We construct a Kan fibration `p_proj : E_tot ⟶ B_RP2` with connected base, total space,
and fibers over `ℚ` such that `H*(E_tot; ℚ)` is a graded-free `H*(B_RP2; ℚ)`-module, yet
the differential `d₂ : E₂^{0,2} → E₂^{2,1}` in the cohomological Serre spectral sequence
does not vanish.

* `B_RP2` is the 2-skeleton of the nerve of `ℤ/2ℤ` (a 1-vertex, 1-edge, 1-triangle
  simplicial model of `ℝP²`), whose rational cohomology is `ℚ` in degree 0 and `0` in all
  positive degrees. Hence `H*(E_tot; ℚ)` is automatically graded-free over `H*(B_RP2; ℚ)`.
* `E_tot` is the twisted `K(ℤ², 1)`-bundle over `B_RP2` with sign monodromy
  `φ(a, b) = (-1)^{a - b}` and twisted 2-cocycle `ω(a, b, c) = [a ≠ b ∧ b ≠ c]` in the
  second coordinate.
* The normalized 2-cochain `c(x) = φ(b₀, b₁) · a₁(0, 1) · a₂(1, 2)` represents a class in
  `E₂^{0,2}` whose coboundary `dc(x) = -φ(b₀, b₁) · a₁(0, 1) · ω(b₁, b₂, b₃)` evaluates to
  `-1` on an explicit 3-simplex relative cycle `Γ = sig1 + sig2 + sig3` mod `p⁻¹(sk₀ B)`,
  whereas every `dg` with `g ∈ F¹ N²(E_tot; ℚ)` vanishes on `Γ`.
-/

namespace OMA.P_mo_317445

open CategoryTheory Simplicial Opposite OMA.S_mo_317445

/-! ### Part 1: Simplicial cochain algebra lemmas -/

lemma isNormCochain_zero (X : SSet.{0}) (k : Type) [Field k] (n : ℕ) :
    IsNormCochain X k n 0 := fun _ _ => rfl

lemma isNormCochain_add {X : SSet.{0}} {k : Type} [Field k] {n : ℕ}
    {f g : X _⦋n⦌ → k} (hf : IsNormCochain X k n f) (hg : IsNormCochain X k n g) :
    IsNormCochain X k n (f + g) := fun σ hσ => by
  simp [hf σ hσ, hg σ hσ]

lemma isNormCochain_sub {X : SSet.{0}} {k : Type} [Field k] {n : ℕ}
    {f g : X _⦋n⦌ → k} (hf : IsNormCochain X k n f) (hg : IsNormCochain X k n g) :
    IsNormCochain X k n (f - g) := fun σ hσ => by
  simp [hf σ hσ, hg σ hσ]

lemma isNormCochain_neg {X : SSet.{0}} {k : Type} [Field k] {n : ℕ}
    {f : X _⦋n⦌ → k} (hf : IsNormCochain X k n f) :
    IsNormCochain X k n (-f) := fun σ hσ => by
  simp [hf σ hσ]

lemma isNormCochain_smul {X : SSet.{0}} {k : Type} [Field k] {n : ℕ} (c : k)
    {f : X _⦋n⦌ → k} (hf : IsNormCochain X k n f) :
    IsNormCochain X k n (c • f) := fun σ hσ => by
  simp [hf σ hσ]

lemma isNormCochain_sum {X : SSet.{0}} {k : Type} [Field k] {n : ℕ} {ι : Type*}
    (S : Finset ι) (f : ι → X _⦋n⦌ → k) (hf : ∀ i ∈ S, IsNormCochain X k n (f i)) :
    IsNormCochain X k n (∑ i ∈ S, f i) := fun σ hσ => by
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi => hf i hi σ hσ

lemma coboundary_zero (X : SSet.{0}) (k : Type) [Field k] (n : ℕ) :
    coboundary X k n 0 = 0 := by
  ext σ; simp [coboundary]

lemma coboundary_add {X : SSet.{0}} {k : Type} [Field k] {n : ℕ} (f g : X _⦋n⦌ → k) :
    coboundary X k n (f + g) = coboundary X k n f + coboundary X k n g := by
  ext σ
  simp only [coboundary, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma coboundary_sub {X : SSet.{0}} {k : Type} [Field k] {n : ℕ} (f g : X _⦋n⦌ → k) :
    coboundary X k n (f - g) = coboundary X k n f - coboundary X k n g := by
  ext σ
  simp only [coboundary, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma coboundary_neg {X : SSet.{0}} {k : Type} [Field k] {n : ℕ} (f : X _⦋n⦌ → k) :
    coboundary X k n (-f) = -coboundary X k n f := by
  ext σ
  simp only [coboundary, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

lemma coboundary_smul {X : SSet.{0}} {k : Type} [Field k] {n : ℕ} (c : k) (f : X _⦋n⦌ → k) :
    coboundary X k n (c • f) = c • coboundary X k n f := by
  ext σ
  simp only [coboundary, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma isCoboundary_zero (X : SSet.{0}) (k : Type) [Field k] (n : ℕ) :
    IsCoboundary X k n 0 := by
  cases n with
  | zero => rfl
  | succ m =>
    exact ⟨isNormCochain_zero X k (m + 1), 0, isNormCochain_zero X k m, coboundary_zero X k m⟩

lemma isCoboundary_add {X : SSet.{0}} {k : Type} [Field k] {n : ℕ} {f g : X _⦋n⦌ → k}
    (hf : IsCoboundary X k n f) (hg : IsCoboundary X k n g) :
    IsCoboundary X k n (f + g) := by
  cases n with
  | zero => simp_all [IsCoboundary]
  | succ m =>
    rcases hf with ⟨hfN, u, huN, rfl⟩
    rcases hg with ⟨hgN, v, hvN, rfl⟩
    exact ⟨isNormCochain_add hfN hgN, u + v, isNormCochain_add huN hvN, coboundary_add u v⟩

lemma isCoboundary_sub {X : SSet.{0}} {k : Type} [Field k] {n : ℕ} {f g : X _⦋n⦌ → k}
    (hf : IsCoboundary X k n f) (hg : IsCoboundary X k n g) :
    IsCoboundary X k n (f - g) := by
  cases n with
  | zero => simp_all [IsCoboundary]
  | succ m =>
    rcases hf with ⟨hfN, u, huN, rfl⟩
    rcases hg with ⟨hgN, v, hvN, rfl⟩
    exact ⟨isNormCochain_sub hfN hgN, u - v, isNormCochain_sub huN hvN, coboundary_sub u v⟩

lemma isCoboundary_smul {X : SSet.{0}} {k : Type} [Field k] {n : ℕ} (c : k) {f : X _⦋n⦌ → k}
    (hf : IsCoboundary X k n f) : IsCoboundary X k n (c • f) := by
  cases n with
  | zero => simp_all [IsCoboundary]
  | succ m =>
    rcases hf with ⟨hfN, u, huN, rfl⟩
    exact ⟨isNormCochain_smul c hfN, c • u, isNormCochain_smul c huN, coboundary_smul c u⟩

lemma isCoboundary_sum {X : SSet.{0}} {k : Type} [Field k] {n : ℕ} {ι : Type*}
    (S : Finset ι) (f : ι → X _⦋n⦌ → k) (hf : ∀ i ∈ S, IsCoboundary X k n (f i)) :
    IsCoboundary X k n (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using isCoboundary_zero X k n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isCoboundary_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma eqToHom_mk_val {a b : ℕ} (h : a = b) (i : Fin (a + 1)) :
    ((eqToHom (congrArg SimplexCategory.mk h)).toOrderHom i).1 = i.1 := by
  subst h; rfl

lemma eqToHom_mk_apply {a b : ℕ} (h : a = b) (i : Fin (a + 1)) :
    (eqToHom (congrArg SimplexCategory.mk h)).toOrderHom i = ⟨i.1, h ▸ i.2⟩ := by
  subst h; rfl

lemma map_cast_eq {X : SSet.{0}} {a b c : ℕ} (h : a = b)
    (u : (⦋c⦌ : SimplexCategory) ⟶ ⦋a⦌) (σ : X _⦋b⦌) :
    X.map u.op (h.symm ▸ σ) =
      X.map (u ≫ eqToHom (congrArg SimplexCategory.mk h)).op σ := by
  subst h; simp

lemma coboundary_coboundary (X : SSet.{0}) (k : Type) [Field k] (n : ℕ) (f : X _⦋n⦌ → k) :
    coboundary X k (n + 1) (coboundary X k n f) = 0 := by
  ext σ
  simp only [coboundary, Pi.zero_apply, Finset.mul_sum]
  have hterm : ∀ (j : Fin (n + 3)) (i : Fin (n + 2)),
      (-1 : k) ^ (j : ℕ) * ((-1 : k) ^ (i : ℕ) * f (X.δ i (X.δ j σ))) =
        (-1 : k) ^ ((j : ℕ) + (i : ℕ)) * f (X.δ i (X.δ j σ)) := by
    intro j i; rw [pow_add]; ring
  simp_rw [hterm]
  rw [← Finset.sum_product']
  let S : Finset (Fin (n + 3) × Fin (n + 2)) := Finset.univ ×ˢ Finset.univ
  change ∑ x ∈ S, (-1 : k) ^ ((x.1 : ℕ) + (x.2 : ℕ)) * f (X.δ x.2 (X.δ x.1 σ)) = 0
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p.2.castSucc < p.1)]
  have hbij :
      ∑ x ∈ S.filter (fun p => p.2.castSucc < p.1),
        (-1 : k) ^ ((x.1 : ℕ) + (x.2 : ℕ)) * f (X.δ x.2 (X.δ x.1 σ)) =
      -(∑ x ∈ S.filter (fun p => ¬ p.2.castSucc < p.1),
        (-1 : k) ^ ((x.1 : ℕ) + (x.2 : ℕ)) * f (X.δ x.2 (X.δ x.1 σ))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun x hx =>
      (x.2.castSucc, x.1.pred (by
        have hlt : x.2.castSucc < x.1 := (Finset.mem_filter.mp hx).2
        intro h0; rw [h0] at hlt; exact not_lt_of_ge (Fin.zero_le _) hlt))) ?_ ?_ ?_ ?_
    · intro x hx
      have hlt : x.2.castSucc < x.1 := (Finset.mem_filter.mp hx).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
      change ¬ (x.1.pred (by
        intro h0; rw [h0] at hlt; exact not_lt_of_ge (Fin.zero_le _) hlt)).castSucc < x.2.castSucc
      rw [Fin.lt_def] at hlt ⊢
      simp only [Fin.val_castSucc, Fin.val_pred] at hlt ⊢
      omega
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 : x₁.2.castSucc = x₂.2.castSucc := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp only at h2
      have hx2 : x₁.2 = x₂.2 := Fin.castSucc_injective _ h1
      have hx1 : x₁.1 = x₂.1 := by
        have := congrArg Fin.succ h2
        simpa using this
      exact Prod.ext hx1 hx2
    · intro y hy
      have hle : y.1 ≤ y.2.castSucc := le_of_not_gt (Finset.mem_filter.mp hy).2
      refine ⟨(y.2.succ, y.1.castPred (by
        intro hlast
        have : (y.1 : ℕ) = n + 2 := by rw [hlast]; rfl
        have : (y.1 : ℕ) ≤ (y.2 : ℕ) := hle
        omega)), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
        rw [Fin.lt_def]
        simp only [Fin.val_castSucc, Fin.coe_castPred, Fin.val_succ]
        have : (y.1 : ℕ) ≤ (y.2 : ℕ) := hle
        omega
      · ext <;> simp
    · intro x hx
      have hlt : x.2.castSucc < x.1 := (Finset.mem_filter.mp hx).2
      set j : Fin (n + 2) :=
        x.1.pred (by intro h0; rw [h0] at hlt; exact not_lt_of_ge (Fin.zero_le _) hlt)
      have hj : j.succ = x.1 := Fin.succ_pred _ _
      have hle : x.2 ≤ j := by
        rw [Fin.le_def]; simp only [j, Fin.val_pred]
        rw [Fin.lt_def] at hlt; simp only [Fin.val_castSucc] at hlt; omega
      have hδ : X.δ x.2 (X.δ x.1 σ) = X.δ j (X.δ x.2.castSucc σ) := by
        rw [← hj]
        change (X.map (SimplexCategory.δ j.succ).op ≫
          X.map (SimplexCategory.δ x.2).op) σ =
          (X.map (SimplexCategory.δ x.2.castSucc).op ≫
            X.map (SimplexCategory.δ j).op) σ
        rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
          SimplexCategory.δ_comp_δ hle]
      rw [hδ]
      have hval : (x.1 : ℕ) + (x.2 : ℕ) = (x.2.castSucc : ℕ) + (j : ℕ) + 1 := by
        rw [← hj]; simp [Fin.val_succ, Fin.val_castSucc]; omega
      rw [hval, pow_succ]
      ring
  rw [hbij, neg_add_cancel]

lemma isNormCochain_coboundary {X : SSet.{0}} {k : Type} [Field k] {n : ℕ}
    {f : X _⦋n⦌ → k} (hf : IsNormCochain X k n f) :
    IsNormCochain X k (n + 1) (coboundary X k n f) := by
  intro σ hσ
  rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hσ
  rcases hσ with ⟨j, τ, rfl⟩
  simp only [coboundary]
  have hkill : ∀ i : Fin (n + 2), i ≠ j.castSucc → i ≠ j.succ →
      f (X.δ i (X.σ j τ)) = 0 := by
    intro i hi1 hi2
    rcases lt_or_gt_of_ne (show (i : ℕ) ≠ (j : ℕ) from fun h => hi1 (Fin.ext h)) with hlt | hgt
    · cases n with
      | zero => omega
      | succ m =>
        have hj0 : j ≠ 0 := by intro h0; subst h0; simp at hlt
        set j' : Fin (m + 1) := j.pred hj0
        have hj' : j'.succ = j := Fin.succ_pred j hj0
        set i' : Fin (m + 2) := ⟨i.1, by omega⟩
        have hi' : i'.castSucc = i := Fin.ext rfl
        have hle : i' ≤ j'.castSucc := by
          rw [Fin.le_def]; simp only [i', j', Fin.val_castSucc, Fin.val_pred]; omega
        have hcomp : (SimplexCategory.δ i : ⦋m + 1⦌ ⟶ ⦋m + 2⦌) ≫ SimplexCategory.σ j =
            SimplexCategory.σ j' ≫ SimplexCategory.δ i' := by
          rw [← hi', ← hj']
          exact SimplexCategory.δ_comp_σ_of_le hle
        have hdeg : X.δ i (X.σ j τ) = X.σ j' (X.δ i' τ) := by
          change (X.map (SimplexCategory.σ j).op ≫ X.map (SimplexCategory.δ i).op) τ =
            (X.map (SimplexCategory.δ i').op ≫ X.map (SimplexCategory.σ j').op) τ
          rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, hcomp]
        rw [hdeg]
        exact hf _ (X.σ_mem_degenerate _ _)
    · have hgt2 : (j : ℕ) + 1 < (i : ℕ) := by
        have hne : (i : ℕ) ≠ (j : ℕ) + 1 := fun h => hi2 (Fin.ext h)
        omega
      cases n with
      | zero => omega
      | succ m =>
        have hi0 : i ≠ 0 := by intro h0; rw [h0] at hgt2; simp at hgt2
        set i' : Fin (m + 2) := i.pred hi0
        have hi' : i'.succ = i := Fin.succ_pred i hi0
        set j' : Fin (m + 1) := ⟨j.1, by omega⟩
        have hj' : j'.castSucc = j := Fin.ext rfl
        have hlt' : j'.castSucc < i' := by
          rw [Fin.lt_def]; simp only [i', j', Fin.val_castSucc, Fin.val_pred]; omega
        have hcomp : (SimplexCategory.δ i : ⦋m + 1⦌ ⟶ ⦋m + 2⦌) ≫ SimplexCategory.σ j =
            SimplexCategory.σ j' ≫ SimplexCategory.δ i' := by
          rw [← hi', ← hj']
          exact SimplexCategory.δ_comp_σ_of_gt hlt'
        have hdeg : X.δ i (X.σ j τ) = X.σ j' (X.δ i' τ) := by
          change (X.map (SimplexCategory.σ j).op ≫ X.map (SimplexCategory.δ i).op) τ =
            (X.map (SimplexCategory.δ i').op ≫ X.map (SimplexCategory.σ j').op) τ
          rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, hcomp]
        rw [hdeg]
        exact hf _ (X.σ_mem_degenerate _ _)
  have hid1 : X.δ j.castSucc (X.σ j τ) = τ := by
    change (X.map (SimplexCategory.σ j).op ≫ X.map (SimplexCategory.δ j.castSucc).op) τ = τ
    rw [← Functor.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_self, op_id, X.map_id]; rfl
  have hid2 : X.δ j.succ (X.σ j τ) = τ := by
    change (X.map (SimplexCategory.σ j).op ≫ X.map (SimplexCategory.δ j.succ).op) τ = τ
    rw [← Functor.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_succ, op_id, X.map_id]; rfl
  have hne : j.castSucc ≠ j.succ := by
    intro h; have := congrArg Fin.val h; simp at this
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j.castSucc),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j.succ⟩)]
  have hrest : ∑ i ∈ (Finset.univ.erase j.castSucc).erase j.succ,
      (-1 : k) ^ (i : ℕ) * f (X.δ i (X.σ j τ)) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hi
    rw [hkill i hi.2.1 hi.1, mul_zero]
  rw [hrest, add_zero, hid1, hid2]
  simp only [Fin.val_castSucc, Fin.val_succ, pow_succ]
  ring

lemma isNormCochain_pullback {B E : SSet.{0}} (p : E ⟶ B) {k : Type} [Field k] {n : ℕ}
    {f : B _⦋n⦌ → k} (hf : IsNormCochain B k n f) :
    IsNormCochain E k n (pullback p k n f) := fun _ hσ =>
  hf _ (SSet.degenerate_app_apply hσ p)

lemma coboundary_pullback {B E : SSet.{0}} (p : E ⟶ B) (k : Type) [Field k] (n : ℕ)
    (f : B _⦋n⦌ → k) :
    coboundary E k n (pullback p k n f) = pullback p k (n + 1) (coboundary B k n f) := by
  ext σ
  simp only [coboundary, pullback]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hnat := ConcreteCategory.congr_hom (p.naturality (SimplexCategory.δ i).op) σ
  change (-1 : k) ^ (i : ℕ) * f ((p.app (op ⦋n⦌)) ((E.map (SimplexCategory.δ i).op) σ)) =
    (-1 : k) ^ (i : ℕ) * f ((B.map (SimplexCategory.δ i).op) ((p.app (op ⦋n + 1⦌)) σ))
  rw [show p.app (op ⦋n⦌) (E.map (SimplexCategory.δ i).op σ) =
    B.map (SimplexCategory.δ i).op (p.app (op ⦋n + 1⦌) σ) from hnat]

lemma fin_predAbove_val {n : ℕ} (p : Fin n) (i : Fin (n + 1)) :
    (p.predAbove i).1 = if p.1 < i.1 then i.1 - 1 else i.1 := by
  by_cases h : p.castSucc < i
  · have h' : p.1 < i.1 := h
    rw [Fin.predAbove_of_castSucc_lt p i h, if_pos h', Fin.val_pred]
  · have h' : ¬ p.1 < i.1 := h
    rw [Fin.predAbove_of_le_castSucc p i (le_of_not_gt h), if_neg h', Fin.coe_castPred]

lemma fin_succAbove_val {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i).1 = if i.1 < p.1 then i.1 else i.1 + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> rfl

lemma isNormCochain_cup {X : SSet.{0}} {k : Type} [Field k] {p q : ℕ}
    {f : X _⦋p⦌ → k} {g : X _⦋q⦌ → k}
    (hf : IsNormCochain X k p f) (hg : IsNormCochain X k q g) :
    IsNormCochain X k (p + q) (cup X k p q f g) := by
  intro σ hσ
  have hex : ∀ (m : ℕ) (hm : p + q = m) (σ' : X _⦋m⦌),
      σ' ∈ X.degenerate m → cup X k p q f g (hm.symm ▸ σ') = 0 := by
    intro m hm σ' h0
    cases m with
    | zero =>
      rw [SSet.degenerate_zero] at h0; exact False.elim h0
    | succ m' =>
      rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at h0
      rcases h0 with ⟨j, τ, rfl⟩
      simp only [cup]
      rw [map_cast_eq hm (frontHom p q) (X.σ j τ), map_cast_eq hm (backHom p q) (X.σ j τ)]
      by_cases hj : (j : ℕ) < p
      · cases p with
        | zero => omega
        | succ p' =>
          have hcomp : frontHom (p' + 1) q ≫
              eqToHom (congrArg SimplexCategory.mk hm) ≫ SimplexCategory.σ j =
              SimplexCategory.σ ⟨j.1, hj⟩ ≫
                (SimplexCategory.Hom.mk
                  ⟨fun r => ⟨r.1, by have := r.2; dsimp at *; omega⟩, fun _ _ h => h⟩ :
                  (⦋p'⦌ : SimplexCategory) ⟶ ⦋m'⦌) := by
            ext r
            simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
            rw [eqToHom_mk_apply hm]
            have hr := r.2; dsimp at hr
            change (Fin.predAbove j ⟨r.1, by omega⟩).1 = (Fin.predAbove ⟨j.1, hj⟩ r).1
            rw [fin_predAbove_val, fin_predAbove_val]
          have hfront : X.map (frontHom (p' + 1) q ≫
              eqToHom (congrArg SimplexCategory.mk hm)).op (X.σ j τ) ∈ X.degenerate (p' + 1) := by
            change (X.map (SimplexCategory.σ j).op ≫ X.map (frontHom (p' + 1) q ≫
              eqToHom (congrArg SimplexCategory.mk hm)).op) τ ∈ X.degenerate (p' + 1)
            rw [← Functor.map_comp, ← op_comp, Category.assoc, hcomp, op_comp, Functor.map_comp]
            exact X.σ_mem_degenerate ⟨j.1, hj⟩ _
          rw [hf _ hfront, zero_mul]
      · cases q with
        | zero => omega
        | succ q' =>
          have hj' : (j : ℕ) - p < q' + 1 := by omega
          have hcomp : backHom p (q' + 1) ≫
              eqToHom (congrArg SimplexCategory.mk hm) ≫ SimplexCategory.σ j =
              SimplexCategory.σ ⟨j.1 - p, hj'⟩ ≫
                (SimplexCategory.Hom.mk
                  ⟨fun r => ⟨p + r.1, by have := r.2; dsimp at *; omega⟩,
                    fun _ _ h => Nat.add_le_add_left h p⟩ :
                  (⦋q'⦌ : SimplexCategory) ⟶ ⦋m'⦌) := by
            ext r
            simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
            rw [eqToHom_mk_apply hm]
            have hr := r.2; dsimp at hr
            change (Fin.predAbove j ⟨p + r.1, by omega⟩).1 =
              p + (Fin.predAbove ⟨j.1 - p, hj'⟩ r).1
            rw [fin_predAbove_val, fin_predAbove_val]
            dsimp only
            split_ifs <;> omega
          have hback : X.map (backHom p (q' + 1) ≫
              eqToHom (congrArg SimplexCategory.mk hm)).op (X.σ j τ) ∈ X.degenerate (q' + 1) := by
            change (X.map (SimplexCategory.σ j).op ≫ X.map (backHom p (q' + 1) ≫
              eqToHom (congrArg SimplexCategory.mk hm)).op) τ ∈ X.degenerate (q' + 1)
            rw [← Functor.map_comp, ← op_comp, Category.assoc, hcomp, op_comp, Functor.map_comp]
            exact X.σ_mem_degenerate ⟨j.1 - p, hj'⟩ _
          rw [hg _ hback, mul_zero]
  exact hex (p + q) rfl σ hσ

lemma castCochain_apply (X : SSet.{0}) (k : Type) {m n : ℕ} (h : m = n)
    (f : X _⦋m⦌ → k) (σ : X _⦋n⦌) :
    castCochain X k h f σ = f (h.symm ▸ σ) := by
  subst h; rfl

lemma cup_coboundary_left {X : SSet.{0}} {k : Type} [Field k] {p q : ℕ}
    (f : X _⦋p⦌ → k) (g : X _⦋q⦌ → k) (hg : coboundary X k q g = 0) :
    castCochain X k (show p + 1 + q = p + q + 1 by omega)
      (cup X k (p + 1) q (coboundary X k p f) g) =
      coboundary X k (p + q) (cup X k p q f g) := by
  ext σ
  have hpq : p + 1 + q = p + q + 1 := by omega
  rw [castCochain_apply]
  simp only [cup]
  rw [map_cast_eq hpq (frontHom (p + 1) q) σ, map_cast_eq hpq (backHom (p + 1) q) σ]
  have h1 : ∀ (a : Fin (p + 2)), (a : ℕ) ≤ p →
      SimplexCategory.δ a ≫ frontHom (p + 1) q ≫
          eqToHom (congrArg SimplexCategory.mk hpq) =
        frontHom p q ≫ SimplexCategory.δ ⟨a.1, by omega⟩ := by
    intro a ha
    ext r
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
    rw [eqToHom_mk_val hpq]
    have hr := r.2; dsimp at hr
    change (Fin.succAbove a r).1 =
      (Fin.succAbove (⟨a.1, by omega⟩ : Fin (p + q + 2)) ⟨r.1, by omega⟩).1
    rw [fin_succAbove_val, fin_succAbove_val]
  have h2 : ∀ (a : Fin (p + 2)), (a : ℕ) ≤ p →
      backHom (p + 1) q ≫ eqToHom (congrArg SimplexCategory.mk hpq) =
        backHom p q ≫ SimplexCategory.δ ⟨a.1, by omega⟩ := by
    intro a ha
    ext r
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
    rw [eqToHom_mk_val hpq]
    have hr := r.2; dsimp at hr
    change p + 1 + r.1 =
      (Fin.succAbove (⟨a.1, by omega⟩ : Fin (p + q + 2)) ⟨p + r.1, by omega⟩).1
    rw [fin_succAbove_val]; dsimp only
    split_ifs <;> omega
  have hlast_f :
      SimplexCategory.δ (Fin.last (p + 1)) ≫ frontHom (p + 1) q ≫
          eqToHom (congrArg SimplexCategory.mk hpq) =
        frontHom p (q + 1) := by
    ext r
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
    rw [eqToHom_mk_val hpq]
    have hr := r.2; dsimp at hr
    change (Fin.succAbove (Fin.last (p + 1)) r).1 = r.1
    rw [fin_succAbove_val]; simp only [Fin.val_last]
    split_ifs <;> omega
  have hlast_b :
      backHom (p + 1) q ≫ eqToHom (congrArg SimplexCategory.mk hpq) =
        SimplexCategory.δ (0 : Fin (q + 2)) ≫ backHom p (q + 1) := by
    ext r
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
    rw [eqToHom_mk_val hpq]
    have hr := r.2; dsimp at hr
    change p + 1 + r.1 = p + (Fin.succAbove (0 : Fin (q + 2)) r).1
    rw [fin_succAbove_val]; simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte]
    omega
  have h3 : ∀ (b : Fin (q + 2)), 1 ≤ (b : ℕ) →
      frontHom p (q + 1) = frontHom p q ≫ SimplexCategory.δ ⟨p + b.1, by omega⟩ := by
    intro b hb
    ext r
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
    have hr := r.2; dsimp at hr
    change r.1 =
      (Fin.succAbove (⟨p + b.1, by omega⟩ : Fin (p + q + 2)) ⟨r.1, by omega⟩).1
    rw [fin_succAbove_val]; dsimp only
    split_ifs <;> omega
  have h4 : ∀ (b : Fin (q + 2)), 1 ≤ (b : ℕ) →
      SimplexCategory.δ b ≫ backHom p (q + 1) =
        backHom p q ≫ SimplexCategory.δ ⟨p + b.1, by omega⟩ := by
    intro b hb
    ext r
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
    have hr := r.2; dsimp at hr
    change p + (Fin.succAbove b r).1 =
      (Fin.succAbove (⟨p + b.1, by omega⟩ : Fin (p + q + 2)) ⟨p + r.1, by omega⟩).1
    rw [fin_succAbove_val, fin_succAbove_val]; dsimp only
    split_ifs <;> omega
  have hdg0 : (-1 : k) ^ p * f (X.map (frontHom p (q + 1)).op σ) *
      (coboundary X k q g) (X.map (backHom p (q + 1)).op σ) = 0 := by
    rw [hg]; simp
  have hlhs :
      (coboundary X k p f) (X.map (frontHom (p + 1) q ≫
          eqToHom (congrArg SimplexCategory.mk hpq)).op σ) *
        g (X.map (backHom (p + 1) q ≫
          eqToHom (congrArg SimplexCategory.mk hpq)).op σ) =
      (∑ a : Fin (p + 1),
        (-1 : k) ^ (a : ℕ) * cup X k p q f g (X.δ ⟨a.1, by omega⟩ σ)) +
      (-1 : k) ^ (p + 1) * f (X.map (frontHom p (q + 1)).op σ) *
        g (X.δ 0 (X.map (backHom p (q + 1)).op σ)) := by
    rw [coboundary, Fin.sum_univ_castSucc, add_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      have ha : (a.castSucc : ℕ) ≤ p := by simp; omega
      simp only [cup, mul_assoc, Fin.val_castSucc]
      congr 1
      have hf' : X.δ a.castSucc (X.map (frontHom (p + 1) q ≫
            eqToHom (congrArg SimplexCategory.mk hpq)).op σ) =
          X.map (frontHom p q).op (X.δ ⟨a.1, by omega⟩ σ) := by
        simp only [SimplicialObject.δ_def, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
          ← op_comp, h1 a.castSucc ha, Fin.val_castSucc]
      have hg' : X.map (backHom (p + 1) q ≫
            eqToHom (congrArg SimplexCategory.mk hpq)).op σ =
          X.map (backHom p q).op (X.δ ⟨a.1, by omega⟩ σ) := by
        simp only [SimplicialObject.δ_def, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
          ← op_comp, h2 a.castSucc ha, Fin.val_castSucc]
      rw [hf', hg']
    · have hf' : X.δ (Fin.last (p + 1)) (X.map (frontHom (p + 1) q ≫
            eqToHom (congrArg SimplexCategory.mk hpq)).op σ) =
          X.map (frontHom p (q + 1)).op σ := by
        simp only [SimplicialObject.δ_def, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
          ← op_comp, hlast_f]
      have hg' : X.map (backHom (p + 1) q ≫
            eqToHom (congrArg SimplexCategory.mk hpq)).op σ =
          X.δ 0 (X.map (backHom p (q + 1)).op σ) := by
        simp only [SimplicialObject.δ_def, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
          ← op_comp, hlast_b]
      rw [hf', hg', Fin.val_last]
  have hrhs0 :
      (-1 : k) ^ p * f (X.map (frontHom p (q + 1)).op σ) *
        (coboundary X k q g) (X.map (backHom p (q + 1)).op σ) =
      (-1 : k) ^ p * f (X.map (frontHom p (q + 1)).op σ) *
        g (X.δ 0 (X.map (backHom p (q + 1)).op σ)) +
      ∑ b : Fin (q + 1),
        (-1 : k) ^ (p + (b.1 + 1)) * cup X k p q f g (X.δ ⟨p + (b.1 + 1), by omega⟩ σ) := by
    rw [coboundary, Fin.sum_univ_succ, mul_add, Finset.mul_sum]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun b _ => ?_
      have hb : 1 ≤ (b.succ : ℕ) := by simp
      simp only [cup]
      have hf' : X.map (frontHom p (q + 1)).op σ =
          X.map (frontHom p q).op (X.δ ⟨p + (b.1 + 1), by omega⟩ σ) := by
        simp only [SimplicialObject.δ_def, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
          ← op_comp, h3 b.succ hb, Fin.val_succ]
      have hg' : X.δ b.succ (X.map (backHom p (q + 1)).op σ) =
          X.map (backHom p q).op (X.δ ⟨p + (b.1 + 1), by omega⟩ σ) := by
        simp only [SimplicialObject.δ_def, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
          ← op_comp, h4 b.succ hb, Fin.val_succ]
      rw [hf', hg', pow_add]
      simp only [Fin.val_succ]; ring
  have hsum_split :
      coboundary X k (p + q) (cup X k p q f g) σ =
        (∑ a : Fin (p + 1),
          (-1 : k) ^ (a : ℕ) * cup X k p q f g (X.δ ⟨a.1, by omega⟩ σ)) +
        (∑ b : Fin (q + 1),
          (-1 : k) ^ (p + (b.1 + 1)) * cup X k p q f g (X.δ ⟨p + (b.1 + 1), by omega⟩ σ)) := by
    simp only [coboundary]
    have hcard : (p + 1) + (q + 1) = p + q + 2 := by omega
    rw [← Equiv.sum_comp (finCongr hcard), Fin.sum_univ_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun a _ => ?_
      have hidx : (finCongr hcard) (Fin.castAdd (q + 1) a) = ⟨a.1, by omega⟩ := by
        ext; simp [finCongr]
      rw [hidx]
    · refine Finset.sum_congr rfl fun b _ => ?_
      have hidx : (finCongr hcard) (Fin.natAdd (p + 1) b) = ⟨p + (b.1 + 1), by omega⟩ := by
        ext; simp [finCongr]; omega
      rw [hidx]
  rw [hlhs, hsum_split]
  have hzero : (-1 : k) ^ (p + 1) * f (X.map (frontHom p (q + 1)).op σ) *
      g (X.δ 0 (X.map (backHom p (q + 1)).op σ)) +
      (-1 : k) ^ p * f (X.map (frontHom p (q + 1)).op σ) *
        g (X.δ 0 (X.map (backHom p (q + 1)).op σ)) = 0 := by
    rw [pow_succ]; ring
  rw [hrhs0] at hdg0
  linear_combination hzero - hdg0

/-! ### Part 2: Base simplicial set `B_RP2 = sk₂(N(ℤ/2))` -/

def NoThreeJumps {n : ℕ} (f : Fin (n + 1) → ZMod 2) : Prop :=
  ∀ i₀ i₁ i₂ i₃ : Fin (n + 1), i₀ < i₁ → i₁ < i₂ → i₂ < i₃ →
    ¬(f i₀ ≠ f i₁ ∧ f i₁ ≠ f i₂ ∧ f i₂ ≠ f i₃)

abbrev B_obj (n : ℕ) : Type :=
  { f : Fin (n + 1) → ZMod 2 // f 0 = 0 ∧ NoThreeJumps f }

lemma B_obj_ext {n : ℕ} {x y : B_obj n} (h : ∀ i, x.1 i = y.1 i) : x = y :=
  Subtype.ext (funext h)

def B_map {m n : SimplexCategory} (u : m ⟶ n) (x : B_obj n.len) : B_obj m.len :=
  ⟨fun j => x.1 (u.toOrderHom j) - x.1 (u.toOrderHom 0),
    sub_self _,
    fun j₀ j₁ j₂ j₃ h01 h12 h23 ⟨hne01, hne12, hne23⟩ => by
      have hu01 : x.1 (u.toOrderHom j₀) ≠ x.1 (u.toOrderHom j₁) := fun h =>
        hne01 (by dsimp only; rw [h])
      have hu12 : x.1 (u.toOrderHom j₁) ≠ x.1 (u.toOrderHom j₂) := fun h =>
        hne12 (by dsimp only; rw [h])
      have hu23 : x.1 (u.toOrderHom j₂) ≠ x.1 (u.toOrderHom j₃) := fun h =>
        hne23 (by dsimp only; rw [h])
      exact x.2.2 (u.toOrderHom j₀) (u.toOrderHom j₁) (u.toOrderHom j₂) (u.toOrderHom j₃)
        (lt_of_le_of_ne (u.toOrderHom.monotone h01.le) fun h => hu01 (by rw [h]))
        (lt_of_le_of_ne (u.toOrderHom.monotone h12.le) fun h => hu12 (by rw [h]))
        (lt_of_le_of_ne (u.toOrderHom.monotone h23.le) fun h => hu23 (by rw [h]))
        ⟨hu01, hu12, hu23⟩⟩

def B_RP2 : SSet.{0} where
  obj m := B_obj m.unop.len
  map u := TypeCat.ofHom (B_map u.unop)
  map_id m := by
    ext x j
    simp [B_map, x.2.1]
  map_comp u v := by
    ext x j
    simp [B_map, sub_sub_sub_cancel_right]

def b0 : B_RP2 _⦋0⦌ :=
  ⟨fun _ => 0, rfl, fun i₀ i₁ _ _ h01 => absurd h01 (by fin_cases i₀; fin_cases i₁; decide)⟩

instance : Unique (B_RP2 _⦋0⦌) where
  default := b0
  uniq x := B_obj_ext fun i => by
    have : i = 0 := Fin.eq_zero i
    subst this; exact x.2.1

lemma isConnected_of_unique_zero (X : SSet.{0}) [Unique (X _⦋0⦌)] : X.IsConnected := by
  rw [SSet.isConnected_iff]
  refine ⟨⟨fun a b => ?_⟩, ⟨default⟩⟩
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
  exact congrArg SSet.π₀.mk (Subsingleton.elim x y)

lemma B_RP2_isConnected : B_RP2.IsConnected := isConnected_of_unique_zero B_RP2

lemma B_mem_degenerate_of_adj_eq {m : ℕ} (x : B_RP2 _⦋m + 1⦌)
    (i : Fin (m + 1)) (h : x.1 i.castSucc = x.1 i.succ) :
    x ∈ B_RP2.degenerate (m + 1) := by
  have hx : B_RP2.σ i (B_RP2.δ i.succ x) = x := by
    apply B_obj_ext
    intro j
    change (x.1 (Fin.succAbove i.succ (Fin.predAbove i j)) -
        x.1 (Fin.succAbove i.succ (Fin.predAbove i 0))) -
      (x.1 (Fin.succAbove i.succ (Fin.predAbove i 0)) -
        x.1 (Fin.succAbove i.succ (Fin.predAbove i 0))) = x.1 j
    rw [sub_self, sub_zero]
    have h0 : Fin.succAbove i.succ (Fin.predAbove i (0 : Fin (m + 2))) = 0 := by
      simp [Fin.predAbove, Fin.succAbove, Fin.lt_def]
    rw [h0, x.2.1, sub_zero]
    by_cases hj1 : j.1 ≤ i.1
    · have hp : Fin.predAbove i j = ⟨j.1, by omega⟩ := by
        have hlt : ¬ i.castSucc < j := by rw [Fin.lt_def]; simp; omega
        ext; simp [Fin.predAbove, hlt]
      rw [hp]
      have hs' : j < i.succ := by rw [Fin.lt_def]; simp; omega
      simp [Fin.succAbove, hs']
    · by_cases hj2 : j.1 = i.1 + 1
      · have hp : Fin.predAbove i j = i := by
          have hlt : i.castSucc < j := by rw [Fin.lt_def]; simp; omega
          ext; simp [Fin.predAbove, hlt, hj2]
        rw [hp]
        have hs : i.castSucc < i.succ := by rw [Fin.lt_def]; simp
        simp only [Fin.succAbove, hs, ↓reduceIte]
        rw [h]
        exact congrArg x.1 (Fin.ext hj2.symm)
      · have hlt : i.castSucc < j := by rw [Fin.lt_def]; simp; omega
        have hjlt := j.2; dsimp at hjlt
        have hp : Fin.predAbove i j = ⟨j.1 - 1, by omega⟩ := by
          ext; simp [Fin.predAbove, hlt]
        rw [hp]
        have hs : ¬ (⟨j.1 - 1, by omega⟩ : Fin (m + 1)).castSucc < i.succ := by
          rw [Fin.lt_def]; simp; omega
        simp only [Fin.succAbove, hs, ↓reduceIte]
        exact congrArg x.1 (Fin.ext (by simp; omega))
  rw [← hx]
  exact B_RP2.σ_mem_degenerate i (B_RP2.δ i.succ x)

lemma B_degenerate_of_ge_three {n : ℕ} (hn : 3 ≤ n) (x : B_RP2 _⦋n⦌) :
    x ∈ B_RP2.degenerate n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  by_contra hnot
  have hadj : ∀ i : Fin (m + 1), x.1 i.castSucc ≠ x.1 i.succ := fun i hi =>
    hnot (B_mem_degenerate_of_adj_eq x i hi)
  exact x.2.2 ⟨0, by dsimp; omega⟩ ⟨1, by dsimp; omega⟩ ⟨2, by dsimp; omega⟩ ⟨3, by dsimp; omega⟩
    (Fin.mk_lt_mk.mpr (by omega))
    (Fin.mk_lt_mk.mpr (by omega))
    (Fin.mk_lt_mk.mpr (by omega))
    ⟨hadj ⟨0, by omega⟩, hadj ⟨1, by omega⟩, hadj ⟨2, by omega⟩⟩

lemma B_mem_skeleton_three {n : ℕ} (x : B_RP2 _⦋n⦌) :
    x ∈ (B_RP2.skeleton 3).obj (op ⦋n⦌) := by
  obtain ⟨j, f, _, y, rfl⟩ := B_RP2.exists_nonDegenerate x
  have hj : j < 3 := by
    by_contra hge
    exact y.2 (B_degenerate_of_ge_three (by omega) y.1)
  have hy : y.1 ∈ (B_RP2.skeleton 3).obj (op ⦋j⦌) := B_RP2.mem_skeleton y.1 hj
  exact (B_RP2.skeleton 3).map f.op hy

def b_edge : B_RP2 _⦋1⦌ :=
  ⟨fun i => if i = 0 then 0 else 1, rfl, fun i₀ i₁ i₂ i₃ h01 h12 h23 => by
    have := Fin.lt_def.mp h01; have := Fin.lt_def.mp h12
    have := Fin.lt_def.mp h23; have h3 := i₃.2; dsimp at h3; omega⟩

def b_tri : B_RP2 _⦋2⦌ :=
  ⟨fun i => if i.1 = 1 then 1 else 0, rfl, fun i₀ i₁ i₂ i₃ h01 h12 h23 => by
    have := Fin.lt_def.mp h01; have := Fin.lt_def.mp h12
    have := Fin.lt_def.mp h23; have h3 := i₃.2; dsimp at h3; omega⟩

lemma zmod2_eq_zero_or_one (v : ZMod 2) : v = 0 ∨ v = 1 := by
  fin_cases v
  · left; rfl
  · right; rfl

lemma B_one_eq_or_deg (x : B_RP2 _⦋1⦌) : x = b_edge ∨ x ∈ B_RP2.degenerate 1 := by
  rcases zmod2_eq_zero_or_one (x.1 1) with h1 | h1
  · right
    exact B_mem_degenerate_of_adj_eq x 0 (by
      change x.1 0 = x.1 1; rw [x.2.1, h1])
  · left
    apply B_obj_ext; intro i; fin_cases i
    · exact x.2.1
    · exact h1

lemma B_two_eq_or_deg (x : B_RP2 _⦋2⦌) : x = b_tri ∨ x ∈ B_RP2.degenerate 2 := by
  by_cases h01 : x.1 0 = x.1 1
  · right; exact B_mem_degenerate_of_adj_eq x 0 h01
  · by_cases h12 : x.1 1 = x.1 2
    · right; exact B_mem_degenerate_of_adj_eq x 1 h12
    · left
      have hv1 : x.1 1 = 1 := by
        rcases zmod2_eq_zero_or_one (x.1 1) with h | h
        · exact False.elim (h01 (x.2.1.trans h.symm))
        · exact h
      have hv2 : x.1 2 = 0 := by
        rcases zmod2_eq_zero_or_one (x.1 2) with h | h
        · exact h
        · exact False.elim (h12 (hv1.trans h.symm))
      apply B_obj_ext; intro i; fin_cases i
      · exact x.2.1
      · exact hv1
      · exact hv2

lemma B_tri_faces :
    B_RP2.δ 0 b_tri = b_edge ∧
    B_RP2.δ 1 b_tri ∈ B_RP2.degenerate 1 ∧
    B_RP2.δ 2 b_tri = b_edge := by
  refine ⟨?_, ?_, ?_⟩
  · apply B_obj_ext; intro i; fin_cases i <;> decide
  · apply B_mem_degenerate_of_adj_eq _ 0; decide
  · apply B_obj_ext; intro i; fin_cases i <;> decide

lemma B_cohomology_vanishes {n : ℕ} (hn : 1 ≤ n) (f : B_RP2 _⦋n⦌ → ℚ)
    (hf : IsCocycle B_RP2 ℚ n f) : IsCoboundary B_RP2 ℚ n f := by
  classical
  rcases hf with ⟨hfN, hfd⟩
  match n with
  | 0 => omega
  | 1 =>
    refine ⟨hfN, 0, isNormCochain_zero _ _ _, ?_⟩
    rw [coboundary_zero]
    ext x
    rcases B_one_eq_or_deg x with rfl | hdeg
    · have h0 : coboundary B_RP2 ℚ 1 f b_tri = 0 := congrFun hfd b_tri
      rw [coboundary, Fin.sum_univ_three] at h0
      rw [B_tri_faces.1, hfN _ B_tri_faces.2.1, B_tri_faces.2.2] at h0
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, one_mul, pow_one, mul_zero,
        neg_one_sq] at h0
      have : f b_edge = 0 := by linarith
      exact this.symm
    · exact (hfN x hdeg).symm
  | 2 =>
    let g : B_RP2 _⦋1⦌ → ℚ := fun x => if x = b_edge then f b_tri / 2 else 0
    have hgN : IsNormCochain B_RP2 ℚ 1 g := by
      intro x hx
      simp only [g]
      have hne : x ≠ b_edge := by
        rintro rfl
        rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hx
        rcases hx with ⟨j, τ, hτ⟩
        have hval := congrArg (fun z : B_RP2 _⦋1⦌ => z.1 1) hτ
        have hj0 : j = 0 := Fin.eq_zero j
        subst hj0
        have hσ0 : (B_RP2.σ 0 τ).1 1 = 0 := by
          change τ.1 (Fin.predAbove 0 1) - τ.1 (Fin.predAbove 0 0) = 0
          have h1 : Fin.predAbove (0 : Fin 1) (1 : Fin 2) = 0 := by decide
          have h0 : Fin.predAbove (0 : Fin 1) (0 : Fin 2) = 0 := by decide
          rw [h1, h0, sub_self]
        rw [hσ0] at hval
        exact absurd hval (by decide)
      simp [hne]
    refine ⟨hfN, g, hgN, ?_⟩
    ext x
    rcases B_two_eq_or_deg x with rfl | hdeg
    · rw [coboundary, Fin.sum_univ_three]
      rw [B_tri_faces.1, hgN _ B_tri_faces.2.1, B_tri_faces.2.2]
      simp only [g, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, one_mul,
        pow_one, mul_zero, neg_one_sq]
      ring
    · rw [isNormCochain_coboundary hgN x hdeg, hfN x hdeg]
  | m + 3 =>
    refine ⟨hfN, 0, isNormCochain_zero _ _ _, ?_⟩
    rw [coboundary_zero]
    ext x
    exact (hfN x (B_degenerate_of_ge_three (by omega) x)).symm

lemma B_zero_mem_skeleton_one :
    (⟨fun _ => 0, rfl, fun _ _ _ _ _ _ _ ⟨h, _⟩ => h rfl⟩ : B_RP2 _⦋2⦌) ∈
      (B_RP2.skeleton 1).obj (op ⦋2⦌) := by
  have hb0 : b0 ∈ (B_RP2.skeleton 1).obj (op ⦋0⦌) := B_RP2.mem_skeleton b0 (by omega)
  have hmap : B_RP2.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op b0 ∈
      (B_RP2.skeleton 1).obj (op ⦋2⦌) :=
    (B_RP2.skeleton 1).map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op hb0
  have heq : B_RP2.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op b0 =
      (⟨fun _ => 0, rfl, fun _ _ _ _ _ _ _ ⟨h, _⟩ => h rfl⟩ : B_RP2 _⦋2⦌) := by
    apply B_obj_ext; intro _; change (0 : ZMod 2) - 0 = 0; exact sub_self 0
  rwa [← heq]

/-! ### Part 3: Twisted cocycle `(φ, ω)` and total space `E_tot` -/

def phi (a b : ZMod 2) : ℤ := if a = b then 1 else -1

def omega (a b c : ZMod 2) : ℤ := if a ≠ b ∧ b ≠ c then 1 else 0

lemma phi_self (a : ZMod 2) : phi a a = 1 := if_pos rfl

lemma phi_mul (a b c : ZMod 2) : phi a b * phi b c = phi a c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

lemma phi_sq (a b : ZMod 2) : phi a b * phi a b = 1 := by
  fin_cases a <;> fin_cases b <;> decide

lemma phi_shift (a b c : ZMod 2) : phi (a - c) (b - c) = phi a b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

lemma omega_shift (a b c d : ZMod 2) : omega (a - d) (b - d) (c - d) = omega a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

lemma omega_cocycle (a b c d : ZMod 2) (h : ¬(a ≠ b ∧ b ≠ c ∧ c ≠ d)) :
    phi a b * omega b c d - omega a c d + omega a b d - omega a b c = 0 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one d with rfl | rfl <;>
    simp [phi, omega] at h ⊢

lemma omega_eq_zero_of_mem_skeleton_two (x : B_RP2 _⦋3⦌)
    (hx : x ∈ (B_RP2.skeleton 2).obj (op ⦋3⦌)) :
    omega (x.1 1) (x.1 2) (x.1 3) = 0 := by
  rcases hx with ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, hS⟩
  rcases hS with ⟨_, ⟨_, ⟨y, rfl⟩, rfl⟩, hy⟩
  rw [SSet.Subcomplex.mem_ofSimplex_obj_iff] at hy
  rcases hy with ⟨u, rfl⟩
  have hlt : j.1 < 2 := j.2
  have hpig : u.toOrderHom 1 = u.toOrderHom 2 ∨ u.toOrderHom 2 = u.toOrderHom 3 := by
    have h12 : (u.toOrderHom 1).1 ≤ (u.toOrderHom 2).1 := u.toOrderHom.monotone (by decide)
    have h23 : (u.toOrderHom 2).1 ≤ (u.toOrderHom 3).1 := u.toOrderHom.monotone (by decide)
    have hb1 := (u.toOrderHom 1).2; dsimp at hb1
    have hb3 := (u.toOrderHom 3).2; dsimp at hb3
    by_cases h1 : (u.toOrderHom 1).1 = (u.toOrderHom 2).1
    · left; exact Fin.ext h1
    · right; exact Fin.ext (by omega)
  change omega ((B_map u y.1).1 1) ((B_map u y.1).1 2) ((B_map u y.1).1 3) = 0
  simp only [B_map, omega_shift]
  rcases hpig with h12 | h23
  · simp [omega, h12]
  · simp [omega, h23]

structure E_obj (n : ℕ) where
  base : B_obj n
  a1 : Fin (n + 1) → Fin (n + 1) → ℤ
  a2 : Fin (n + 1) → Fin (n + 1) → ℤ
  a1_diag : ∀ i, a1 i i = 0
  a2_diag : ∀ i, a2 i i = 0
  a1_gt : ∀ i j, j < i → a1 i j = 0
  a2_gt : ∀ i j, j < i → a2 i j = 0
  cocycle1 : ∀ i j k, i ≤ j → j ≤ k →
    phi (base.1 i) (base.1 j) * a1 j k - a1 i k + a1 i j = 0
  cocycle2 : ∀ i j k, i ≤ j → j ≤ k →
    phi (base.1 i) (base.1 j) * a2 j k - a2 i k + a2 i j =
      omega (base.1 i) (base.1 j) (base.1 k)

lemma E_obj_ext {n : ℕ} {x y : E_obj n}
    (hb : x.base = y.base)
    (h1 : ∀ i j, i < j → x.a1 i j = y.a1 i j)
    (h2 : ∀ i j, i < j → x.a2 i j = y.a2 i j) : x = y := by
  have ha1 : x.a1 = y.a1 := by
    funext i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact h1 i j hij
    · rw [x.a1_diag, y.a1_diag]
    · rw [x.a1_gt _ _ hij, y.a1_gt _ _ hij]
  have ha2 : x.a2 = y.a2 := by
    funext i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact h2 i j hij
    · rw [x.a2_diag, y.a2_diag]
    · rw [x.a2_gt _ _ hij, y.a2_gt _ _ hij]
  cases x; cases y; simp_all

def E_map {m n : SimplexCategory} (u : m ⟶ n) (x : E_obj n.len) : E_obj m.len where
  base := B_map u x.base
  a1 i j := if i ≤ j then x.a1 (u.toOrderHom i) (u.toOrderHom j) else 0
  a2 i j := if i ≤ j then x.a2 (u.toOrderHom i) (u.toOrderHom j) else 0
  a1_diag i := by simp [x.a1_diag]
  a2_diag i := by simp [x.a2_diag]
  a1_gt i j hij := if_neg (not_le_of_gt hij)
  a2_gt i j hij := if_neg (not_le_of_gt hij)
  cocycle1 i j k hij hjk := by
    simp only [hij, hjk, le_trans hij hjk, ↓reduceIte, B_map, phi_shift]
    exact x.cocycle1 _ _ _ (u.toOrderHom.monotone hij) (u.toOrderHom.monotone hjk)
  cocycle2 i j k hij hjk := by
    simp only [hij, hjk, le_trans hij hjk, ↓reduceIte, B_map, phi_shift, omega_shift]
    exact x.cocycle2 _ _ _ (u.toOrderHom.monotone hij) (u.toOrderHom.monotone hjk)

def E_tot : SSet.{0} where
  obj m := E_obj m.unop.len
  map u := TypeCat.ofHom (E_map u.unop)
  map_id m := by
    ext x
    apply E_obj_ext
    · exact ConcreteCategory.congr_hom (B_RP2.map_id m) x.base
    · intro i j hij; simp [E_map, hij.le]
    · intro i j hij; simp [E_map, hij.le]
  map_comp u v := by
    ext x
    apply E_obj_ext
    · exact ConcreteCategory.congr_hom (B_RP2.map_comp u v) x.base
    · intro i j hij
      simp [E_map, hij.le, v.unop.toOrderHom.monotone hij.le]
    · intro i j hij
      simp [E_map, hij.le, v.unop.toOrderHom.monotone hij.le]

def p_proj : E_tot ⟶ B_RP2 where
  app _ := TypeCat.ofHom fun x => x.base
  naturality _ _ _ := rfl

def e0 : E_tot _⦋0⦌ where
  base := b0
  a1 _ _ := 0
  a2 _ _ := 0
  a1_diag _ := rfl
  a2_diag _ := rfl
  a1_gt _ _ _ := rfl
  a2_gt _ _ _ := rfl
  cocycle1 _ _ _ _ _ := by simp
  cocycle2 _ _ _ _ _ := by simp [omega, b0]

instance : Unique (E_tot _⦋0⦌) where
  default := e0
  uniq x := E_obj_ext (B_obj_ext fun i => by rw [Fin.eq_zero i, x.base.2.1]; rfl)
    (fun i j hij => absurd hij (by fin_cases i; fin_cases j; decide))
    (fun i j hij => absurd hij (by fin_cases i; fin_cases j; decide))

lemma E_tot_isConnected : E_tot.IsConnected := isConnected_of_unique_zero E_tot

lemma fiber_isConnected (b : B_RP2 _⦋0⦌) : (fiber p_proj b).IsConnected := by
  have hb : b = b0 := Subsingleton.elim b b0
  subst hb
  have : Unique ((fiber p_proj b0) _⦋0⦌) :=
    { default := ⟨e0, SSet.Subcomplex.mem_ofSimplex_obj b0⟩
      uniq := fun x => Subtype.ext (Subsingleton.elim x.1 e0) }
  exact isConnected_of_unique_zero (fiber p_proj b0)

/-! ### Part 4: Kan fibration proof `SSet.modelCategoryQuillen.J.rlp p_proj` -/

lemma horn_face_map_edge {n : ℕ} (hn : 2 ≤ n) (k j : Fin (n + 2)) (hj : j ≠ k)
    (a b : Fin (n + 1)) (hab : a ≤ b) :
    (Λ[n + 1, k] : SSet.{0}).map
        (Quiver.Hom.op (SimplexCategory.Hom.mk
          ⟨fun t : Fin 2 => if t = 0 then a else b,
            fun t₁ t₂ ht => by fin_cases t₁ <;> fin_cases t₂ <;> simp_all⟩ :
          (⦋1⦌ : SimplexCategory) ⟶ ⦋n⦌))
        (SSet.horn.face k j hj) =
      SSet.horn.edge₃ (n + 1) k (Fin.succAbove j a) (Fin.succAbove j b)
        (Fin.succAbove_le_succAbove_iff.mpr hab) (by omega) := by
  apply Subtype.ext
  apply SSet.stdSimplex.objEquiv.injective
  ext t
  fin_cases t <;> rfl

lemma yonedaEquiv_horn_face_apply {X : SSet.{0}} {n : ℕ} (k j : Fin (n + 2)) (hj : j ≠ k)
    (v : Δ[n + 1] ⟶ X) :
    (Λ[n + 1, k].ι ≫ v).app (op ⦋n⦌) (SSet.horn.face k j hj) =
      X.δ j (SSet.yonedaEquiv v) := by
  have h1 : SSet.horn.ι k j hj ≫ (Λ[n + 1, k].ι ≫ v) = SSet.stdSimplex.δ j ≫ v := by
    rw [← Category.assoc, SSet.horn.ι_ι]
  have h2 := congrArg SSet.yonedaEquiv h1
  rw [SSet.yonedaEquiv_comp, SSet.horn.yonedaEquiv_ι] at h2
  rw [h2, ← SSet.yonedaEquiv.symm_apply_apply v, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

lemma E_delta_a1 {n : ℕ} (e : E_obj (n + 1)) (j : Fin (n + 2)) (r s : Fin (n + 1)) (hrs : r ≤ s) :
    (E_tot.δ j e).a1 r s = e.a1 (Fin.succAbove j r) (Fin.succAbove j s) := by
  change (E_map (SimplexCategory.δ j) e).a1 r s = _
  simp only [E_map, hrs, ↓reduceIte]
  rfl

lemma E_delta_a2 {n : ℕ} (e : E_obj (n + 1)) (j : Fin (n + 2)) (r s : Fin (n + 1)) (hrs : r ≤ s) :
    (E_tot.δ j e).a2 r s = e.a2 (Fin.succAbove j r) (Fin.succAbove j s) := by
  change (E_map (SimplexCategory.δ j) e).a2 r s = _
  simp only [E_map, hrs, ↓reduceIte]
  rfl

def mkA2 (x01 x12 x02 : ℤ) (r s : Fin 3) : ℤ :=
  if r = 0 ∧ s = 1 then x01
  else if r = 1 ∧ s = 2 then x12
  else if r = 0 ∧ s = 2 then x02
  else 0

def mkE2 (b : B_obj 2) (c1_01 c1_12 c1_02 c2_01 c2_12 c2_02 : ℤ)
    (hc1 : phi (b.1 0) (b.1 1) * c1_12 - c1_02 + c1_01 = 0)
    (hc2 : phi (b.1 0) (b.1 1) * c2_12 - c2_02 + c2_01 = omega (b.1 0) (b.1 1) (b.1 2)) :
    E_obj 2 :=
  { base := b
    a1 := mkA2 c1_01 c1_12 c1_02
    a2 := mkA2 c2_01 c2_12 c2_02
    a1_diag := fun i => by fin_cases i <;> simp [mkA2]
    a2_diag := fun i => by fin_cases i <;> simp [mkA2]
    a1_gt := fun i j hij => by fin_cases i <;> fin_cases j <;> simp [mkA2] at hij ⊢
    a2_gt := fun i j hij => by fin_cases i <;> fin_cases j <;> simp [mkA2] at hij ⊢
    cocycle1 := fun i j l hij hjl => by
      fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [mkA2, phi_self] at hij hjl ⊢
      exact hc1
    cocycle2 := fun i j l hij hjl => by
      fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [mkA2, phi_self, omega] at hij hjl ⊢
      exact hc2 }

lemma p_proj_lift_0 (k : Fin 2) (u : Λ[1, k].toSSet ⟶ E_tot) (b : B_RP2 _⦋1⦌) :
    ∃ e : E_obj 1, e.base = b ∧
      ∀ (j : Fin 2) (hj : j ≠ k), E_tot.δ j e = u.app (op ⦋0⦌) (SSet.horn.face k j hj) :=
  ⟨{ base := b
     a1 := fun _ _ => 0
     a2 := fun _ _ => 0
     a1_diag := fun _ => rfl
     a2_diag := fun _ => rfl
     a1_gt := fun _ _ _ => rfl
     a2_gt := fun _ _ _ => rfl
     cocycle1 := fun _ _ _ _ _ => by simp
     cocycle2 := fun i j l hij hjl => by
       fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [omega] at hij hjl ⊢ },
    rfl, fun _ _ => Subsingleton.elim _ _⟩

lemma fin2_lt_eq {r s : Fin 2} (h : r < s) : r = 0 ∧ s = 1 := by
  revert h; fin_cases r <;> fin_cases s <;> decide

lemma p_proj_lift_1 (k : Fin 3) (u : Λ[2, k].toSSet ⟶ E_tot) (b : B_RP2 _⦋2⦌)
    (hface_base : ∀ (j : Fin 3) (hj : j ≠ k),
      (u.app (op ⦋1⦌) (SSet.horn.face k j hj)).base = B_RP2.δ j b) :
    ∃ e : E_obj 2, e.base = b ∧
      ∀ (j : Fin 3) (hj : j ≠ k), E_tot.δ j e = u.app (op ⦋1⦌) (SSet.horn.face k j hj) := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases hk with rfl | rfl | rfl
  · let f1 := u.app (op ⦋1⦌) (SSet.horn.face 0 1 (by decide))
    let f2 := u.app (op ⦋1⦌) (SSet.horn.face 0 2 (by decide))
    let e := mkE2 b (f2.a1 0 1) (phi (b.1 0) (b.1 1) * (f1.a1 0 1 - f2.a1 0 1)) (f1.a1 0 1)
      (f2.a2 0 1)
      (phi (b.1 0) (b.1 1) * (f1.a2 0 1 - f2.a2 0 1 + omega (b.1 0) (b.1 1) (b.1 2)))
      (f1.a2 0 1)
      (by linear_combination (f1.a1 0 1 - f2.a1 0 1) * phi_sq (b.1 0) (b.1 1))
      (by linear_combination (f1.a2 0 1 - f2.a2 0 1 + omega (b.1 0) (b.1 1) (b.1 2)) *
        phi_sq (b.1 0) (b.1 1))
    refine ⟨e, rfl, fun j hj => ?_⟩
    have hj' : j = 1 ∨ j = 2 := by
      fin_cases j
      · exact absurd rfl hj
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hj' with rfl | rfl
    · apply E_obj_ext (hface_base 1 hj).symm
      · intro r s hrs; rcases fin2_lt_eq hrs with ⟨rfl, rfl⟩
        rw [E_delta_a1 e 1 0 1 (by decide)]; rfl
      · intro r s hrs; rcases fin2_lt_eq hrs with ⟨rfl, rfl⟩
        rw [E_delta_a2 e 1 0 1 (by decide)]; rfl
    · apply E_obj_ext (hface_base 2 hj).symm
      · intro r s hrs; rcases fin2_lt_eq hrs with ⟨rfl, rfl⟩
        rw [E_delta_a1 e 2 0 1 (by decide)]; rfl
      · intro r s hrs; rcases fin2_lt_eq hrs with ⟨rfl, rfl⟩
        rw [E_delta_a2 e 2 0 1 (by decide)]; rfl
  · let f0 := u.app (op ⦋1⦌) (SSet.horn.face 1 0 (by decide))
    let f2 := u.app (op ⦋1⦌) (SSet.horn.face 1 2 (by decide))
    let e := mkE2 b (f2.a1 0 1) (f0.a1 0 1) (f2.a1 0 1 + phi (b.1 0) (b.1 1) * f0.a1 0 1)
      (f2.a2 0 1) (f0.a2 0 1)
      (f2.a2 0 1 + phi (b.1 0) (b.1 1) * f0.a2 0 1 - omega (b.1 0) (b.1 1) (b.1 2))
      (by ring) (by ring)
    refine ⟨e, rfl, fun j hj => ?_⟩
    have hj' : j = 0 ∨ j = 2 := by
      fin_cases j
      · exact Or.inl rfl
      · exact absurd rfl hj
      · exact Or.inr rfl
    rcases hj' with rfl | rfl
    · apply E_obj_ext (hface_base 0 hj).symm
      · intro r s hrs; rcases fin2_lt_eq hrs with ⟨rfl, rfl⟩
        rw [E_delta_a1 e 0 0 1 (by decide)]; rfl
      · intro r s hrs; rcases fin2_lt_eq hrs with ⟨rfl, rfl⟩
        rw [E_delta_a2 e 0 0 1 (by decide)]; rfl
    · apply E_obj_ext (hface_base 2 hj).symm
      · intro r s hrs; rcases fin2_lt_eq hrs with ⟨rfl, rfl⟩
        rw [E_delta_a1 e 2 0 1 (by decide)]; rfl
      · intro r s hrs; rcases fin2_lt_eq hrs with ⟨rfl, rfl⟩
        rw [E_delta_a2 e 2 0 1 (by decide)]; rfl
  · let f0 := u.app (op ⦋1⦌) (SSet.horn.face 2 0 (by decide))
    let f1 := u.app (op ⦋1⦌) (SSet.horn.face 2 1 (by decide))
    let e := mkE2 b (f1.a1 0 1 - phi (b.1 0) (b.1 1) * f0.a1 0 1) (f0.a1 0 1) (f1.a1 0 1)
      (f1.a2 0 1 - phi (b.1 0) (b.1 1) * f0.a2 0 1 + omega (b.1 0) (b.1 1) (b.1 2))
      (f0.a2 0 1) (f1.a2 0 1)
      (by ring) (by ring)
    refine ⟨e, rfl, fun j hj => ?_⟩
    have hj' : j = 0 ∨ j = 1 := by
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hj
    rcases hj' with rfl | rfl
    · apply E_obj_ext (hface_base 0 hj).symm
      · intro r s hrs; rcases fin2_lt_eq hrs with ⟨rfl, rfl⟩
        rw [E_delta_a1 e 0 0 1 (by decide)]; rfl
      · intro r s hrs; rcases fin2_lt_eq hrs with ⟨rfl, rfl⟩
        rw [E_delta_a2 e 0 0 1 (by decide)]; rfl
    · apply E_obj_ext (hface_base 1 hj).symm
      · intro r s hrs; rcases fin2_lt_eq hrs with ⟨rfl, rfl⟩
        rw [E_delta_a1 e 1 0 1 (by decide)]; rfl
      · intro r s hrs; rcases fin2_lt_eq hrs with ⟨rfl, rfl⟩
        rw [E_delta_a2 e 1 0 1 (by decide)]; rfl

lemma p_proj_lift_ge2 (m : ℕ) (k : Fin (m + 4)) (u : Λ[m + 3, k].toSSet ⟶ E_tot)
    (b : B_RP2 _⦋m + 3⦌)
    (hface_base : ∀ (j : Fin (m + 4)) (hj : j ≠ k),
      (u.app (op ⦋m + 2⦌) (SSet.horn.face k j hj)).base = B_RP2.δ j b) :
    ∃ e : E_obj (m + 3), e.base = b ∧
      ∀ (j : Fin (m + 4)) (hj : j ≠ k),
        E_tot.δ j e = u.app (op ⦋m + 2⦌) (SSet.horn.face k j hj) := by
  let edgeE (r s : Fin (m + 4)) (hrs : r ≤ s) : E_obj 1 :=
    u.app (op ⦋1⦌) (SSet.horn.edge₃ (m + 3) k r s hrs (by omega))
  have hedge_face : ∀ (j : Fin (m + 4)) (hj : j ≠ k) (a b : Fin (m + 3)) (hab : a ≤ b),
      (u.app (op ⦋m + 2⦌) (SSet.horn.face k j hj)).a1 a b =
        (edgeE (Fin.succAbove j a) (Fin.succAbove j b)
          (Fin.succAbove_le_succAbove_iff.mpr hab)).a1 0 1 ∧
      (u.app (op ⦋m + 2⦌) (SSet.horn.face k j hj)).a2 a b =
        (edgeE (Fin.succAbove j a) (Fin.succAbove j b)
          (Fin.succAbove_le_succAbove_iff.mpr hab)).a2 0 1 := by
    intro j hj a b hab
    let w : (⦋1⦌ : SimplexCategory) ⟶ ⦋m + 2⦌ :=
      SimplexCategory.Hom.mk ⟨fun t => if t = 0 then a else b,
        fun t₁ t₂ ht => by fin_cases t₁ <;> fin_cases t₂ <;> simp_all⟩
    have hnat := ConcreteCategory.congr_hom (u.naturality w.op) (SSet.horn.face k j hj)
    simp only [ConcreteCategory.comp_apply] at hnat
    have hmap := horn_face_map_edge (by omega) k j hj a b hab
    have heq : E_map w (u.app (op ⦋m + 2⦌) (SSet.horn.face k j hj)) =
        edgeE (Fin.succAbove j a) (Fin.succAbove j b)
          (Fin.succAbove_le_succAbove_iff.mpr hab) := by
      change E_tot.map w.op (u.app (op ⦋m + 2⦌) (SSet.horn.face k j hj)) = _
      rw [hnat.symm, hmap]
    have hw0 : w.toOrderHom 0 = a := rfl
    have hw1 : w.toOrderHom 1 = b := rfl
    constructor
    · have := congrArg (fun z : E_obj 1 => z.a1 0 1) heq
      simpa [E_map, hw0, hw1, show (0 : Fin 2) ≤ 1 by decide] using this
    · have := congrArg (fun z : E_obj 1 => z.a2 0 1) heq
      simpa [E_map, hw0, hw1, show (0 : Fin 2) ≤ 1 by decide] using this
  let A1 (r s : Fin (m + 4)) : ℤ := if hrs : r ≤ s then (edgeE r s hrs).a1 0 1 else 0
  let A2 (r s : Fin (m + 4)) : ℤ := if hrs : r ≤ s then (edgeE r s hrs).a2 0 1 else 0
  have hdiag : ∀ r : Fin (m + 4), A1 r r = 0 ∧ A2 r r = 0 := by
    intro r
    have hex : ∃ j : Fin (m + 4), j ≠ k ∧ j ≠ r := by
      have hlt : ({k, r} : Finset (Fin (m + 4))).card <
          (Finset.univ : Finset (Fin (m + 4))).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact lt_of_le_of_lt Finset.card_le_two (by omega)
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact ⟨j, hj.1, hj.2⟩
    rcases hex with ⟨j, hjk, hjr⟩
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hjr.symm
    have hf := hedge_face j hjk a a le_rfl
    simp only [A1, A2, le_refl, ↓reduceDIte]
    rw [← ha, ← hf.1, ← hf.2]
    exact ⟨(u.app (op ⦋m + 2⦌) (SSet.horn.face k j hjk)).a1_diag a,
      (u.app (op ⦋m + 2⦌) (SSet.horn.face k j hjk)).a2_diag a⟩
  have hcoc_miss : ∀ (r s t : Fin (m + 4)), r ≤ s → s ≤ t →
      (∃ j : Fin (m + 4), j ≠ k ∧ j ≠ r ∧ j ≠ s ∧ j ≠ t) →
      phi (b.1 r) (b.1 s) * A1 s t - A1 r t + A1 r s = 0 ∧
      phi (b.1 r) (b.1 s) * A2 s t - A2 r t + A2 r s = omega (b.1 r) (b.1 s) (b.1 t) := by
    intro r s t hrs hst ⟨j, hjk, hjr, hjs, hjt⟩
    obtain ⟨r', rfl⟩ := Fin.exists_succAbove_eq hjr.symm
    obtain ⟨s', rfl⟩ := Fin.exists_succAbove_eq hjs.symm
    obtain ⟨t', rfl⟩ := Fin.exists_succAbove_eq hjt.symm
    have hrs' : r' ≤ s' := Fin.succAbove_le_succAbove_iff.mp hrs
    have hst' : s' ≤ t' := Fin.succAbove_le_succAbove_iff.mp hst
    have hrt' : r' ≤ t' := le_trans hrs' hst'
    let z := u.app (op ⦋m + 2⦌) (SSet.horn.face k j hjk)
    have hzb : z.base = B_RP2.δ j b := hface_base j hjk
    have h1rs := hedge_face j hjk r' s' hrs'
    have h1st := hedge_face j hjk s' t' hst'
    have h1rt := hedge_face j hjk r' t' hrt'
    have hbr : z.base.1 r' = b.1 (Fin.succAbove j r') - b.1 (Fin.succAbove j 0) := by
      rw [hzb]; rfl
    have hbs : z.base.1 s' = b.1 (Fin.succAbove j s') - b.1 (Fin.succAbove j 0) := by
      rw [hzb]; rfl
    have hbt : z.base.1 t' = b.1 (Fin.succAbove j t') - b.1 (Fin.succAbove j 0) := by
      rw [hzb]; rfl
    have c1 := z.cocycle1 r' s' t' hrs' hst'
    have c2 := z.cocycle2 r' s' t' hrs' hst'
    rw [hbr, hbs, phi_shift] at c1
    rw [hbr, hbs, hbt, phi_shift, omega_shift] at c2
    simp only [A1, A2, hrs, hst, le_trans hrs hst, ↓reduceDIte]
    rw [← h1rs.1, ← h1st.1, ← h1rt.1, ← h1rs.2, ← h1st.2, ← h1rt.2]
    exact ⟨c1, c2⟩
  have hcoc_all : ∀ (r s t : Fin (m + 4)), r ≤ s → s ≤ t →
      phi (b.1 r) (b.1 s) * A1 s t - A1 r t + A1 r s = 0 ∧
      phi (b.1 r) (b.1 s) * A2 s t - A2 r t + A2 r s = omega (b.1 r) (b.1 s) (b.1 t) := by
    intro r s t hrs hst
    by_cases hex : ∃ j : Fin (m + 4), j ≠ k ∧ j ≠ r ∧ j ≠ s ∧ j ≠ t
    · exact hcoc_miss r s t hrs hst hex
    · push Not at hex
      have hcard : ({k, r, s, t} : Finset (Fin (m + 4))) = Finset.univ := by
        ext j; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
        by_contra h
        push Not at h
        exact h.2.2.2 (hex j h.1 h.2.1 h.2.2.1)
      have hm0 : m = 0 := by
        have := congrArg Finset.card hcard
        rw [Finset.card_univ, Fintype.card_fin] at this
        have hle : ({k, r, s, t} : Finset (Fin (m + 4))).card ≤ 4 := by
          calc _ ≤ ({r, s, t} : Finset _).card + 1 := Finset.card_insert_le _ _
            _ ≤ 3 + 1 := by gcongr; exact Finset.card_le_three
            _ = 4 := rfl
        omega
      subst hm0
      have hdistinct : k ≠ r ∧ k ≠ s ∧ k ≠ t ∧ r ≠ s ∧ s ≠ t ∧ r ≠ t := by
        have h4 : ({k, r, s, t} : Finset (Fin 4)).card = 4 := by
          rw [hcard, Finset.card_univ, Fintype.card_fin]
        have : ∀ (a b c d : Fin 4), ({a, b, c, d} : Finset (Fin 4)).card = 4 →
            a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ c ≠ d ∧ b ≠ d := by decide
        exact this k r s t h4
      have h0123 : ¬(b.1 0 ≠ b.1 1 ∧ b.1 1 ≠ b.1 2 ∧ b.1 2 ≠ b.1 3) :=
        b.2.2 0 1 2 3 (by decide) (by decide) (by decide)
      have hom := omega_cocycle (b.1 0) (b.1 1) (b.1 2) (b.1 3) h0123
      have hpm := phi_mul (b.1 0) (b.1 1) (b.1 2)
      have hpsq := phi_sq (b.1 0) (b.1 1)
      have hface : ∀ (a c d : Fin 4), a < c → c < d → (k = a ∨ k = c ∨ k = d) →
          phi (b.1 a) (b.1 c) * A1 c d - A1 a d + A1 a c = 0 ∧
          phi (b.1 a) (b.1 c) * A2 c d - A2 a d + A2 a c = omega (b.1 a) (b.1 c) (b.1 d) := by
        intro a c d hac hcd hk
        apply hcoc_miss a c d hac.le hcd.le
        have hlt3 : ({a, c, d} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          exact lt_of_le_of_lt Finset.card_le_three (by decide)
        obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt3
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        refine ⟨j, ?_, hj.1, hj.2.1, hj.2.2⟩
        rcases hk with rfl | rfl | rfl <;> tauto
      have h4cases : (k = 0 ∧ r = 1 ∧ s = 2 ∧ t = 3) ∨
          (k = 1 ∧ r = 0 ∧ s = 2 ∧ t = 3) ∨
          (k = 2 ∧ r = 0 ∧ s = 1 ∧ t = 3) ∨
          (k = 3 ∧ r = 0 ∧ s = 1 ∧ t = 2) := by
        have : ∀ (k r s t : Fin 4), r ≤ s → s ≤ t →
            (k ≠ r ∧ k ≠ s ∧ k ≠ t ∧ r ≠ s ∧ s ≠ t ∧ r ≠ t) →
            (k = 0 ∧ r = 1 ∧ s = 2 ∧ t = 3) ∨
            (k = 1 ∧ r = 0 ∧ s = 2 ∧ t = 3) ∨
            (k = 2 ∧ r = 0 ∧ s = 1 ∧ t = 3) ∨
            (k = 3 ∧ r = 0 ∧ s = 1 ∧ t = 2) := by decide
        exact this k r s t hrs hst hdistinct
      rcases h4cases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · have f023 := hface 0 2 3 (by decide) (by decide) (Or.inl rfl)
        have f013 := hface 0 1 3 (by decide) (by decide) (Or.inl rfl)
        have f012 := hface 0 1 2 (by decide) (by decide) (Or.inl rfl)
        constructor
        · linear_combination (phi (b.1 0) (b.1 1)) * (f023.1 - f013.1 + f012.1 + A1 2 3 * hpm) +
            (phi (b.1 1) (b.1 2) * A1 2 3 - A1 1 3 + A1 1 2) * (-hpsq)
        · linear_combination
            (phi (b.1 0) (b.1 1)) * (f023.2 - f013.2 + f012.2 + A2 2 3 * hpm - hom) +
            (phi (b.1 1) (b.1 2) * A2 2 3 - A2 1 3 + A2 1 2 -
              omega (b.1 1) (b.1 2) (b.1 3)) * (-hpsq)
      · have f123 := hface 1 2 3 (by decide) (by decide) (Or.inl rfl)
        have f013 := hface 0 1 3 (by decide) (by decide) (Or.inr (Or.inl rfl))
        have f012 := hface 0 1 2 (by decide) (by decide) (Or.inr (Or.inl rfl))
        constructor
        · linear_combination phi (b.1 0) (b.1 1) * f123.1 + f013.1 - f012.1 - A1 2 3 * hpm
        · linear_combination phi (b.1 0) (b.1 1) * f123.2 + f013.2 - f012.2 - A2 2 3 * hpm + hom
      · have f123 := hface 1 2 3 (by decide) (by decide) (Or.inr (Or.inl rfl))
        have f023 := hface 0 2 3 (by decide) (by decide) (Or.inr (Or.inl rfl))
        have f012 := hface 0 1 2 (by decide) (by decide) (Or.inr (Or.inr rfl))
        constructor
        · linear_combination -phi (b.1 0) (b.1 1) * f123.1 + f023.1 + f012.1 + A1 2 3 * hpm
        · linear_combination -phi (b.1 0) (b.1 1) * f123.2 + f023.2 + f012.2 + A2 2 3 * hpm - hom
      · have f123 := hface 1 2 3 (by decide) (by decide) (Or.inr (Or.inr rfl))
        have f023 := hface 0 2 3 (by decide) (by decide) (Or.inr (Or.inr rfl))
        have f013 := hface 0 1 3 (by decide) (by decide) (Or.inr (Or.inr rfl))
        constructor
        · linear_combination phi (b.1 0) (b.1 1) * f123.1 - f023.1 + f013.1 - A1 2 3 * hpm
        · linear_combination phi (b.1 0) (b.1 1) * f123.2 - f023.2 + f013.2 - A2 2 3 * hpm + hom
  let e : E_obj (m + 3) := {
    base := b
    a1 := A1
    a2 := A2
    a1_diag := fun r => (hdiag r).1
    a2_diag := fun r => (hdiag r).2
    a1_gt := fun r s hrs => dif_neg (not_le_of_gt hrs)
    a2_gt := fun r s hrs => dif_neg (not_le_of_gt hrs)
    cocycle1 := fun r s t hrs hst => (hcoc_all r s t hrs hst).1
    cocycle2 := fun r s t hrs hst => (hcoc_all r s t hrs hst).2
  }
  refine ⟨e, rfl, fun j hj => ?_⟩
  apply E_obj_ext (hface_base j hj).symm
  · intro r s hrs
    rw [E_delta_a1 e j r s hrs.le]
    have hf := hedge_face j hj r s hrs.le
    simp only [e, A1, Fin.succAbove_le_succAbove_iff.mpr hrs.le, ↓reduceDIte]
    exact hf.1.symm
  · intro r s hrs
    rw [E_delta_a2 e j r s hrs.le]
    have hf := hedge_face j hj r s hrs.le
    simp only [e, A2, Fin.succAbove_le_succAbove_iff.mpr hrs.le, ↓reduceDIte]
    exact hf.2.symm

lemma p_proj_is_kan : SSet.modelCategoryQuillen.J.rlp p_proj := by
  intro X Y i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  rcases hi with ⟨n, ⟨k⟩⟩
  constructor
  intro u v sq
  constructor
  let b : B_RP2 _⦋n + 1⦌ := SSet.yonedaEquiv v
  have hface_base : ∀ (j : Fin (n + 2)) (hj : j ≠ k),
      (u.app (op ⦋n⦌) (SSet.horn.face k j hj)).base = B_RP2.δ j b := by
    intro j hj
    have hsq := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋n⦌))
      (SSet.horn.face k j hj)
    have hv := yonedaEquiv_horn_face_apply k j hj v
    change (u ≫ p_proj).app (op ⦋n⦌) (SSet.horn.face k j hj) = B_RP2.δ j b
    rw [hsq, hv]
  have hlift : ∃ e : E_obj (n + 1), e.base = b ∧
      ∀ (j : Fin (n + 2)) (hj : j ≠ k), E_tot.δ j e = u.app (op ⦋n⦌) (SSet.horn.face k j hj) := by
    cases n with
    | zero => exact p_proj_lift_0 k u b
    | succ n' =>
      cases n' with
      | zero => exact p_proj_lift_1 k u b hface_base
      | succ m => exact p_proj_lift_ge2 m k u b hface_base
  rcases hlift with ⟨e, heb, hfaces⟩
  let e' : E_tot _⦋n + 1⦌ := e
  refine ⟨⟨SSet.yonedaEquiv.symm e', ?_, ?_⟩⟩
  · apply SSet.horn.hom_ext
    intro j hj
    rw [yonedaEquiv_horn_face_apply k j hj (SSet.yonedaEquiv.symm e'),
      Equiv.apply_symm_apply, hfaces j hj]
  · rw [SSet.yonedaEquiv_symm_comp]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact heb

/-! ### Part 5: Graded-free `H*(B_RP2; ℚ)`-module structure on `H*(E_tot; ℚ)` -/

lemma actionTerm_eq_smul {n : ℕ} (b : B_RP2 _⦋n - n⦌ → ℚ) (e : E_tot _⦋n⦌ → ℚ) :
    actionTerm p_proj ℚ n n b e = b ((Nat.sub_self n).symm ▸ b0) • e := by
  ext σ
  simp only [actionTerm, le_refl, ↓reduceDIte, castCochain_apply, cup, pullback,
    Pi.smul_apply, smul_eq_mul]
  have hb : p_proj.app (op ⦋n - n⦌) (E_tot.map (frontHom (n - n) n).op
      ((Nat.sub_add_cancel (le_refl n)).symm ▸ σ)) =
      (Nat.sub_self n).symm ▸ b0 := by
    have hsub : ∀ (m : ℕ) (hm : m = 0) (y : B_RP2 _⦋m⦌), y = hm.symm ▸ b0 := by
      rintro _ rfl y; exact Subsingleton.elim y b0
    exact hsub (n - n) (Nat.sub_self n) _
  have he : E_tot.map (backHom (n - n) n).op ((Nat.sub_add_cancel (le_refl n)).symm ▸ σ) = σ := by
    have hback : backHom 0 n ≫ eqToHom (congrArg SimplexCategory.mk (zero_add n)) = 𝟙 ⦋n⦌ := by
      ext i
      simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
        SimplexCategory.id_toOrderHom, OrderHom.id_coe, id_eq]
      rw [eqToHom_mk_val (zero_add n)]
      simp [backHom]
    have hcast : ∀ (m : ℕ) (hm : m = 0) (h : m + n = n),
        E_tot.map (backHom m n).op (h.symm ▸ σ) = σ := by
      rintro _ rfl h
      rw [map_cast_eq h (backHom 0 n) σ, hback, op_id, E_tot.map_id]; rfl
    exact hcast (n - n) (Nat.sub_self n) (Nat.sub_add_cancel (le_refl n))
  rw [hb, he]

lemma actionTerm_isCoboundary_of_lt {n d : ℕ} (hd : d < n)
    (b : B_RP2 _⦋n - d⦌ → ℚ) (hb : IsCocycle B_RP2 ℚ (n - d) b)
    (e : E_tot _⦋d⦌ → ℚ) (he : IsCocycle E_tot ℚ d e) :
    IsCoboundary E_tot ℚ n (actionTerm p_proj ℚ n d b e) := by
  have haux : ∀ (k m : ℕ) (hnd : n - d = k) (hkm : k = m + 1)
      (b' : B_RP2 _⦋k⦌ → ℚ), IsCocycle B_RP2 ℚ k b' →
      IsCoboundary E_tot ℚ n (actionTerm p_proj ℚ n d (hnd.symm ▸ b') e) := by
    rintro _ m hnd rfl b' hb'
    have hcobB : IsCoboundary B_RP2 ℚ (m + 1) b' := B_cohomology_vanishes (by omega) b' hb'
    rcases hcobB with ⟨_, g, hgN, hgd⟩
    have hle : d ≤ n := hd.le
    have hmd : m + d + 1 = n := by omega
    have hterm : actionTerm p_proj ℚ n d (hnd.symm ▸ b') e =
        castCochain E_tot ℚ hmd
          (coboundary E_tot ℚ (m + d) (cup E_tot ℚ m d (pullback p_proj ℚ m g) e)) := by
      have hcup := cup_coboundary_left (pullback p_proj ℚ m g) e he.2
      rw [coboundary_pullback, hgd] at hcup
      ext σ
      simp only [actionTerm, hle, ↓reduceDIte]
      rw [castCochain_apply, castCochain_apply, ← hcup, castCochain_apply]
      have hsub : ∀ (a : ℕ) (ha : a = m + 1) (f : B_RP2 _⦋m + 1⦌ → ℚ)
          (h1 : a + d = n) (h2 : m + 1 + d = m + d + 1) (h3 : m + d + 1 = n),
          cup E_tot ℚ a d (pullback p_proj ℚ a (ha.symm ▸ f)) e (h1.symm ▸ σ) =
            cup E_tot ℚ (m + 1) d (pullback p_proj ℚ (m + 1) f) e
              (h2.symm ▸ h3.symm ▸ σ) := by
        rintro _ rfl f h1 h2 h3
        cases h3
        rfl
      exact hsub (n - d) hnd b' (Nat.sub_add_cancel hle) (by omega) hmd
    rw [hterm]
    have hnorm := isNormCochain_cup (isNormCochain_pullback p_proj hgN) he.1
    have hfinal : ∀ (a : ℕ) (ha : a + 1 = n) (u : E_tot _⦋a⦌ → ℚ),
        IsNormCochain E_tot ℚ a u →
        IsCoboundary E_tot ℚ n (castCochain E_tot ℚ ha (coboundary E_tot ℚ a u)) := by
      rintro a rfl u hu
      exact ⟨isNormCochain_coboundary hu, u, hu, rfl⟩
    exact hfinal (m + d) hmd _ hnorm
  exact haux (n - d) (n - d - 1) rfl (by omega) b hb

def cocycleSubmodule (n : ℕ) : Submodule ℚ (E_tot _⦋n⦌ → ℚ) where
  carrier := { f | IsCocycle E_tot ℚ n f }
  add_mem' hf hg := ⟨isNormCochain_add hf.1 hg.1, by rw [coboundary_add, hf.2, hg.2, add_zero]⟩
  zero_mem' := ⟨isNormCochain_zero _ _ _, coboundary_zero _ _ _⟩
  smul_mem' c _ hf := ⟨isNormCochain_smul c hf.1, by rw [coboundary_smul, hf.2, smul_zero]⟩

def coboundarySubmodule (n : ℕ) : Submodule ℚ (E_tot _⦋n⦌ → ℚ) where
  carrier := { f | IsCoboundary E_tot ℚ n f }
  add_mem' hf hg := isCoboundary_add hf hg
  zero_mem' := isCoboundary_zero _ _ _
  smul_mem' c _ hf := isCoboundary_smul c hf

lemma coboundary_le_cocycle (n : ℕ) : coboundarySubmodule n ≤ cocycleSubmodule n := by
  intro f hf
  cases n with
  | zero =>
    have hf0 : f = 0 := hf
    subst hf0
    exact (cocycleSubmodule 0).zero_mem
  | succ m =>
    rcases hf with ⟨hfN, g, _, rfl⟩
    exact ⟨hfN, coboundary_coboundary E_tot ℚ m g⟩

abbrev CohomQ (n : ℕ) : Type :=
  cocycleSubmodule n ⧸ (coboundarySubmodule n).comap (cocycleSubmodule n).subtype

lemma gradedFree_E_tot : IsGradedFreeCohomologyModule p_proj ℚ := by
  let I_deg (n : ℕ) : Type := Module.Basis.ofVectorSpaceIndex ℚ (CohomQ n)
  let bas (n : ℕ) : Module.Basis (I_deg n) ℚ (CohomQ n) := Module.Basis.ofVectorSpace ℚ (CohomQ n)
  let I : Type := Σ n : ℕ, I_deg n
  let deg : I → ℕ := fun i => i.1
  let e : ∀ i : I, E_tot _⦋deg i⦌ → ℚ := fun i => (Quotient.out (bas i.1 i.2)).1
  have he_coc : ∀ i : I, IsCocycle E_tot ℚ (deg i) (e i) := fun i =>
    (Quotient.out (bas i.1 i.2)).2
  have he_mk : ∀ (n : ℕ) (j : I_deg n),
      Submodule.Quotient.mk ⟨e ⟨n, j⟩, he_coc ⟨n, j⟩⟩ = bas n j := fun n j =>
    Quotient.out_eq (bas n j)
  refine ⟨I, deg, e, he_coc, ?_, ?_⟩
  · -- Spanning in degree n
    intro n x hx
    let qx : CohomQ n := Submodule.Quotient.mk ⟨x, hx⟩
    let repr := (bas n).repr qx
    let S : Finset I := repr.support.map
      ⟨fun j => ⟨n, j⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩
    let b : ∀ i : I, B_RP2 _⦋n - deg i⦌ → ℚ := fun i _ =>
      if h : i.1 = n then repr (h ▸ i.2) else 0
    refine ⟨S, b, ?_, ?_, ?_⟩
    · intro i hi
      simp only [S, Finset.mem_map] at hi
      rcases hi with ⟨j, _, rfl⟩
      exact le_rfl
    · intro i hi
      simp only [S, Finset.mem_map] at hi
      rcases hi with ⟨j, _, rfl⟩
      have hsub : n - n = 0 := Nat.sub_self n
      have h0 : ∀ (m : ℕ) (hm : m = 0) (c : ℚ), IsCocycle B_RP2 ℚ m (fun _ => c) := by
        rintro _ rfl c
        refine ⟨fun σ hσ => by rw [SSet.degenerate_zero] at hσ; exact False.elim hσ, ?_⟩
        ext σ
        simp [coboundary, Fin.sum_univ_two]
      change IsCocycle B_RP2 ℚ (n - n) (fun _ => if h : n = n then repr (h ▸ j) else 0)
      simp only [↓reduceDIte]
      exact h0 (n - n) hsub (repr j)
    · have hsum : ∑ i ∈ S, actionTerm p_proj ℚ n (deg i) (b i) (e i) =
          ∑ j ∈ repr.support, repr j • e ⟨n, j⟩ := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun j _ => ?_
        change actionTerm p_proj ℚ n n (b ⟨n, j⟩) (e ⟨n, j⟩) = repr j • e ⟨n, j⟩
        rw [actionTerm_eq_smul]
        simp [b]
      rw [hsum]
      let Q := (coboundarySubmodule n).comap (cocycleSubmodule n).subtype
      have hq : Submodule.mkQ Q
          (⟨x, hx⟩ - ∑ j ∈ repr.support,
            repr j • (⟨e ⟨n, j⟩, he_coc ⟨n, j⟩⟩ : cocycleSubmodule n)) = 0 := by
        rw [map_sub, map_sum]
        have hlin := (bas n).linearCombination_repr qx
        rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
        simp_rw [map_smul]
        change qx - ∑ j ∈ repr.support,
          repr j • Submodule.Quotient.mk (⟨e ⟨n, j⟩, he_coc ⟨n, j⟩⟩ : cocycleSubmodule n) = 0
        simp_rw [he_mk]
        rw [hlin, sub_self]
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hq
      have hval : ((cocycleSubmodule n).subtype (⟨x, hx⟩ - ∑ j ∈ repr.support,
          repr j • (⟨e ⟨n, j⟩, he_coc ⟨n, j⟩⟩ : cocycleSubmodule n))) =
          x - ∑ j ∈ repr.support, repr j • e ⟨n, j⟩ := by
        simp [AddSubmonoidClass.coe_finsetSum]
      change IsCoboundary E_tot ℚ n _ at hq
      rwa [hval] at hq
  · -- Linear independence in degree n
    intro n S b hdeg hbcoc hcob
    classical
    have hsplit : S = S.filter (fun i => deg i = n) ∪ S.filter (fun i => deg i < n) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hi
        have hle := hdeg i hi
        rcases eq_or_lt_of_le hle with h | h
        · exact Or.inl ⟨hi, h⟩
        · exact Or.inr ⟨hi, h⟩
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    have hdisj : Disjoint (S.filter fun i => deg i = n) (S.filter fun i => deg i < n) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hlt_cob : IsCoboundary E_tot ℚ n
        (∑ i ∈ S.filter (fun i => deg i < n), actionTerm p_proj ℚ n (deg i) (b i) (e i)) := by
      refine isCoboundary_sum _ _ fun i hi => ?_
      rw [Finset.mem_filter] at hi
      exact actionTerm_isCoboundary_of_lt hi.2 (b i) (hbcoc i hi.1) (e i) (he_coc i)
    rw [hsplit, Finset.sum_union hdisj] at hcob
    have heq_cob : IsCoboundary E_tot ℚ n
        (∑ i ∈ S.filter (fun i => deg i = n), actionTerm p_proj ℚ n (deg i) (b i) (e i)) := by
      have := isCoboundary_sub hcob hlt_cob
      simpa using this
    intro i hi
    rcases eq_or_lt_of_le (hdeg i hi) with hdn | hlt
    · -- deg i = n: use ℚ-linear independence of bas n
      let S0 : Finset I := S.filter (fun j => deg j = n)
      let T : Finset (I_deg n) := S0.attach.image fun (x : { y // y ∈ S0 }) =>
        (Finset.mem_filter.mp x.2).2 ▸ x.1.2
      let coeff : I_deg n → ℚ := fun j =>
        b ⟨n, j⟩ (by change B_RP2 _⦋n - n⦌; exact (Nat.sub_self n).symm ▸ b0)
      have hsum_eq :
          (∑ x ∈ S0, actionTerm p_proj ℚ n (deg x) (b x) (e x)) =
            ∑ j ∈ T, coeff j • e ⟨n, j⟩ := by
        have hbij : ∑ x ∈ S0, actionTerm p_proj ℚ n (deg x) (b x) (e x) =
            ∑ x ∈ S0.attach, actionTerm p_proj ℚ n (deg x.1) (b x.1) (e x.1) :=
          (Finset.sum_attach S0 _).symm
        rw [hbij]
        refine Finset.sum_bij (fun (x : { y // y ∈ S0 }) _ =>
            (Finset.mem_filter.mp x.2).2 ▸ x.1.2) ?_ ?_ ?_ ?_
        · intro x hx; exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
        · intro x₁ _ x₂ _ heq
          apply Subtype.ext
          rcases x₁ with ⟨⟨d₁, j₁⟩, hx₁⟩
          rcases x₂ with ⟨⟨d₂, j₂⟩, hx₂⟩
          have hd1 : d₁ = n := (Finset.mem_filter.mp hx₁).2
          have hd2 : d₂ = n := (Finset.mem_filter.mp hx₂).2
          rcases hd1 with rfl
          rcases hd2 with rfl
          exact Sigma.ext rfl (heq_of_eq (by simpa using heq))
        · intro j hj
          rcases Finset.mem_image.mp hj with ⟨x, hx, rfl⟩
          exact ⟨x, hx, rfl⟩
        · intro x _
          rcases x with ⟨⟨d, j⟩, hx⟩
          have hd : d = n := (Finset.mem_filter.mp hx).2
          rcases hd.symm with rfl
          change actionTerm p_proj ℚ n n (b ⟨n, j⟩) (e ⟨n, j⟩) = coeff j • e ⟨n, j⟩
          rw [actionTerm_eq_smul]
          rfl
      rw [hsum_eq] at heq_cob
      let Q := (coboundarySubmodule n).comap (cocycleSubmodule n).subtype
      have hq0 : ∑ j ∈ T, coeff j • bas n j = 0 := by
        have hmk : Submodule.mkQ Q
            (∑ j ∈ T, coeff j • (⟨e ⟨n, j⟩, he_coc ⟨n, j⟩⟩ : cocycleSubmodule n)) = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
          have hval : ((cocycleSubmodule n).subtype
              (∑ j ∈ T, coeff j • (⟨e ⟨n, j⟩, he_coc ⟨n, j⟩⟩ : cocycleSubmodule n))) =
              ∑ j ∈ T, coeff j • e ⟨n, j⟩ := by
            simp
          change IsCoboundary E_tot ℚ n _
          rwa [hval]
        rw [map_sum] at hmk
        simp_rw [map_smul] at hmk
        change ∑ j ∈ T,
          coeff j • Submodule.Quotient.mk
            (⟨e ⟨n, j⟩, he_coc ⟨n, j⟩⟩ : cocycleSubmodule n) = 0 at hmk
        simp_rw [he_mk] at hmk
        exact hmk
      have hlin := linearIndependent_iff'.mp (bas n).linearIndependent T coeff hq0
      rcases i with ⟨d, j⟩
      change d = n at hdn
      rcases hdn.symm with rfl
      have hjT : j ∈ T :=
        Finset.mem_image.mpr ⟨⟨⟨n, j⟩, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩, Finset.mem_attach _ _, rfl⟩
      have hcj : coeff j = 0 := hlin j hjT
      have hzero_fn : ∀ (m : ℕ) (hm : m = 0) (f : B_RP2 _⦋m⦌ → ℚ),
          f (hm.symm ▸ b0) = 0 → IsCoboundary B_RP2 ℚ m f := by
        rintro _ rfl f hf0
        ext y
        rw [Subsingleton.elim y b0]
        exact hf0
      exact hzero_fn (n - n) (Nat.sub_self n) (b ⟨n, j⟩) hcj
    · exact B_cohomology_vanishes (by omega) (b i) (hbcoc i hi)

/-! ### Part 6: Non-degeneracy of `d₂ : E₂^{0,2} → E₂^{2,1}` -/

def c_coch : E_tot _⦋2⦌ → ℚ :=
  fun x => ((phi (x.base.1 0) (x.base.1 1) * x.a1 0 1 * x.a2 1 2 : ℤ) : ℚ)

lemma c_coch_isNorm : IsNormCochain E_tot ℚ 2 c_coch := by
  intro x hx
  rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hx
  rcases hx with ⟨j, τ, rfl⟩
  simp only [c_coch]
  have hj : j = 0 ∨ j = 1 := by
    fin_cases j
    · left; rfl
    · right; rfl
  rcases hj with rfl | rfl
  · have h01 : (E_tot.σ 0 τ).a1 0 1 = 0 := by
      change (E_map (SimplexCategory.σ 0) τ).a1 0 1 = 0
      simp only [E_map, show (0 : Fin 3) ≤ 1 by decide, ↓reduceIte]
      have h0 : (SimplexCategory.σ (0 : Fin 2)).toOrderHom 0 = 0 := by decide
      have h1 : (SimplexCategory.σ (0 : Fin 2)).toOrderHom 1 = 0 := by decide
      rw [h0, h1, τ.a1_diag]
    rw [h01]; simp
  · have h12 : (E_tot.σ 1 τ).a2 1 2 = 0 := by
      change (E_map (SimplexCategory.σ 1) τ).a2 1 2 = 0
      simp only [E_map, show (1 : Fin 3) ≤ 2 by decide, ↓reduceIte]
      have h1 : (SimplexCategory.σ (1 : Fin 2)).toOrderHom 1 = 1 := by decide
      have h2 : (SimplexCategory.σ (1 : Fin 2)).toOrderHom 2 = 1 := by decide
      rw [h1, h2, τ.a2_diag]
    rw [h12]; simp

lemma coboundary_c_coch (x : E_tot _⦋3⦌) :
    coboundary E_tot ℚ 2 c_coch x =
      -((phi (x.base.1 0) (x.base.1 1) * x.a1 0 1 *
        omega (x.base.1 1) (x.base.1 2) (x.base.1 3) : ℤ) : ℚ) := by
  rw [coboundary, Fin.sum_univ_four]
  simp only [c_coch]
  have hd0 : (E_tot.δ 0 x).base.1 0 = x.base.1 1 - x.base.1 1 ∧
      (E_tot.δ 0 x).base.1 1 = x.base.1 2 - x.base.1 1 ∧
      (E_tot.δ 0 x).a1 0 1 = x.a1 1 2 ∧ (E_tot.δ 0 x).a2 1 2 = x.a2 2 3 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have hd1 : (E_tot.δ 1 x).base.1 0 = x.base.1 0 - x.base.1 0 ∧
      (E_tot.δ 1 x).base.1 1 = x.base.1 2 - x.base.1 0 ∧
      (E_tot.δ 1 x).a1 0 1 = x.a1 0 2 ∧ (E_tot.δ 1 x).a2 1 2 = x.a2 2 3 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have hd2 : (E_tot.δ 2 x).base.1 0 = x.base.1 0 - x.base.1 0 ∧
      (E_tot.δ 2 x).base.1 1 = x.base.1 1 - x.base.1 0 ∧
      (E_tot.δ 2 x).a1 0 1 = x.a1 0 1 ∧ (E_tot.δ 2 x).a2 1 2 = x.a2 1 3 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have hd3 : (E_tot.δ 3 x).base.1 0 = x.base.1 0 - x.base.1 0 ∧
      (E_tot.δ 3 x).base.1 1 = x.base.1 1 - x.base.1 0 ∧
      (E_tot.δ 3 x).a1 0 1 = x.a1 0 1 ∧ (E_tot.δ 3 x).a2 1 2 = x.a2 1 2 :=
    ⟨rfl, rfl, rfl, rfl⟩
  rw [hd0.1, hd0.2.1, hd0.2.2.1, hd0.2.2.2,
    hd1.1, hd1.2.1, hd1.2.2.1, hd1.2.2.2,
    hd2.1, hd2.2.1, hd2.2.2.1, hd2.2.2.2,
    hd3.1, hd3.2.1, hd3.2.2.1, hd3.2.2.2,
    phi_shift, phi_shift, phi_shift]
  have hc1 := x.cocycle1 0 1 2 (by decide) (by decide)
  have hc2 := x.cocycle2 1 2 3 (by decide) (by decide)
  have hpm := phi_mul (x.base.1 0) (x.base.1 1) (x.base.1 2)
  have hpsq := phi_sq (x.base.1 0) (x.base.1 1)
  have hint :
      phi (x.base.1 1) (x.base.1 2) * x.a1 1 2 * x.a2 2 3 -
      phi (x.base.1 0) (x.base.1 2) * x.a1 0 2 * x.a2 2 3 +
      phi (x.base.1 0) (x.base.1 1) * x.a1 0 1 * x.a2 1 3 -
      phi (x.base.1 0) (x.base.1 1) * x.a1 0 1 * x.a2 1 2 =
      -(phi (x.base.1 0) (x.base.1 1) * x.a1 0 1 *
        omega (x.base.1 1) (x.base.1 2) (x.base.1 3)) := by
    linear_combination
      phi (x.base.1 0) (x.base.1 2) * x.a2 2 3 * hc1 -
      phi (x.base.1 0) (x.base.1 1) * x.a1 0 1 * hc2 +
      (x.a1 0 1 + phi (x.base.1 0) (x.base.1 1) * x.a1 1 2) * x.a2 2 3 * hpm -
      phi (x.base.1 1) (x.base.1 2) * x.a1 1 2 * x.a2 2 3 * hpsq
  have hcast : ((phi (x.base.1 1) (x.base.1 2) * x.a1 1 2 * x.a2 2 3 -
      phi (x.base.1 0) (x.base.1 2) * x.a1 0 2 * x.a2 2 3 +
      phi (x.base.1 0) (x.base.1 1) * x.a1 0 1 * x.a2 1 3 -
      phi (x.base.1 0) (x.base.1 1) * x.a1 0 1 * x.a2 1 2 : ℤ) : ℚ) =
      -((phi (x.base.1 0) (x.base.1 1) * x.a1 0 1 *
        omega (x.base.1 1) (x.base.1 2) (x.base.1 3) : ℤ) : ℚ) := by
    exact_mod_cast hint
  push_cast at hcast
  change (-1 : ℚ) ^ (0 : ℕ) * _ + (-1 : ℚ) ^ (1 : ℕ) * _ +
    (-1 : ℚ) ^ (2 : ℕ) * _ + (-1 : ℚ) ^ (3 : ℕ) * _ = _
  norm_num at *
  linarith

lemma c_coch_mem_serreZ : serreZ p_proj ℚ 2 0 2 c_coch := by
  refine ⟨⟨c_coch_isNorm, fun σ hσ => ?_⟩,
    ⟨isNormCochain_coboundary c_coch_isNorm, fun σ hσ => ?_⟩⟩
  · rw [B_RP2.skeleton_zero] at hσ
    exact False.elim hσ
  · have hω := omega_eq_zero_of_mem_skeleton_two σ.base hσ
    rw [coboundary_c_coch, hω]
    simp

/-- Helper to construct a 3-simplex of `E_tot` from `b : B_obj 3` and adjacent edge values. -/
def mkE3 (b : B_obj 3) (u1 v1 w1 u2 v2 w2 : ℤ) : E_obj 3 :=
  let a02_1 := u1 + phi (b.1 0) (b.1 1) * v1
  let a13_1 := v1 + phi (b.1 1) (b.1 2) * w1
  let a03_1 := u1 + phi (b.1 0) (b.1 1) * a13_1
  let a02_2 := u2 + phi (b.1 0) (b.1 1) * v2 - omega (b.1 0) (b.1 1) (b.1 2)
  let a13_2 := v2 + phi (b.1 1) (b.1 2) * w2 - omega (b.1 1) (b.1 2) (b.1 3)
  let a03_2 := u2 + phi (b.1 0) (b.1 1) * a13_2 - omega (b.1 0) (b.1 1) (b.1 3)
  let tbl (x01 x12 x23 x02 x13 x03 : ℤ) (i j : Fin 4) : ℤ :=
    if i = 0 ∧ j = 1 then x01
    else if i = 1 ∧ j = 2 then x12
    else if i = 2 ∧ j = 3 then x23
    else if i = 0 ∧ j = 2 then x02
    else if i = 1 ∧ j = 3 then x13
    else if i = 0 ∧ j = 3 then x03
    else 0
  { base := b
    a1 := tbl u1 v1 w1 a02_1 a13_1 a03_1
    a2 := tbl u2 v2 w2 a02_2 a13_2 a03_2
    a1_diag := fun i => by fin_cases i <;> simp [tbl]
    a2_diag := fun i => by fin_cases i <;> simp [tbl]
    a1_gt := fun i j hij => by fin_cases i <;> fin_cases j <;> simp [tbl] at hij ⊢
    a2_gt := fun i j hij => by fin_cases i <;> fin_cases j <;> simp [tbl] at hij ⊢
    cocycle1 := fun i j k hij hjk => by
      have hpm := phi_mul (b.1 0) (b.1 1) (b.1 2)
      by_cases h023 : i = 0 ∧ j = 2 ∧ k = 3
      · rcases h023 with ⟨rfl, rfl, rfl⟩
        simp [tbl, a02_1, a13_1, a03_1]
        linear_combination -w1 * hpm
      · fin_cases i <;> fin_cases j <;> fin_cases k <;>
          (try exact absurd hij (by decide)) <;>
          (try exact absurd hjk (by decide)) <;>
          (try exact absurd ⟨rfl, rfl, rfl⟩ h023) <;>
          simp [tbl, a02_1, a13_1, a03_1, phi_self] <;> ring
    cocycle2 := fun i j k hij hjk => by
      have hpm := phi_mul (b.1 0) (b.1 1) (b.1 2)
      have hom := omega_cocycle (b.1 0) (b.1 1) (b.1 2) (b.1 3)
        (b.2.2 0 1 2 3 (by decide) (by decide) (by decide))
      by_cases h023 : i = 0 ∧ j = 2 ∧ k = 3
      · rcases h023 with ⟨rfl, rfl, rfl⟩
        simp [tbl, a02_2, a13_2, a03_2]
        linear_combination -w2 * hpm + hom
      · fin_cases i <;> fin_cases j <;> fin_cases k <;>
          (try exact absurd hij (by decide)) <;>
          (try exact absurd hjk (by decide)) <;>
          (try exact absurd ⟨rfl, rfl, rfl⟩ h023) <;>
          simp [tbl, a02_2, a13_2, a03_2, phi_self] <;>
          (try (simp [omega]; done)) <;> ring }

def b3_1 : B_obj 3 :=
  ⟨![0, 0, 1, 0], rfl, fun i₀ i₁ i₂ i₃ h01 h12 h23 => by
    revert h01 h12 h23
    fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;> decide⟩

def b3_2 : B_obj 3 :=
  ⟨![0, 1, 0, 0], rfl, fun i₀ i₁ i₂ i₃ h01 h12 h23 => by
    revert h01 h12 h23
    fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;> decide⟩

def b3_3 : B_obj 3 :=
  ⟨![0, 1, 1, 0], rfl, fun i₀ i₁ i₂ i₃ h01 h12 h23 => by
    revert h01 h12 h23
    fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;> decide⟩

def sig1 : E_tot _⦋3⦌ := mkE3 b3_1 1 0 1 0 0 0
def sig2 : E_tot _⦋3⦌ := mkE3 b3_2 0 1 1 0 0 0
def sig3 : E_tot _⦋3⦌ := mkE3 b3_3 1 1 0 0 0 0

lemma gamma_faces_cancel :
    E_tot.δ 0 sig1 = E_tot.δ 3 sig2 ∧
    E_tot.δ 1 sig1 = E_tot.δ 2 sig3 ∧
    E_tot.δ 3 sig1 = E_tot.δ 0 sig3 ∧
    E_tot.δ 0 sig2 = E_tot.δ 3 sig3 ∧
    E_tot.δ 2 sig2 = E_tot.δ 1 sig3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply E_obj_ext
     · apply B_obj_ext; intro i; fin_cases i <;> decide
     · intro i j hij; fin_cases i <;> fin_cases j <;> first | omega | decide
     · intro i j hij; fin_cases i <;> fin_cases j <;> first | omega | decide)

lemma gamma_faces_in_sk0 :
    p_proj.app (op ⦋2⦌) (E_tot.δ 2 sig1) ∈ (B_RP2.skeleton 1).obj (op ⦋2⦌) ∧
    p_proj.app (op ⦋2⦌) (E_tot.δ 1 sig2) ∈ (B_RP2.skeleton 1).obj (op ⦋2⦌) := by
  constructor
  · have h : p_proj.app (op ⦋2⦌) (E_tot.δ 2 sig1) =
        ⟨fun _ => 0, rfl, fun _ _ _ _ _ _ _ => by simp⟩ := by
      apply B_obj_ext; intro i; fin_cases i <;> decide
    rw [h]; exact B_zero_mem_skeleton_one
  · have h : p_proj.app (op ⦋2⦌) (E_tot.δ 1 sig2) =
        ⟨fun _ => 0, rfl, fun _ _ _ _ _ _ _ => by simp⟩ := by
      apply B_obj_ext; intro i; fin_cases i <;> decide
    rw [h]; exact B_zero_mem_skeleton_one

lemma not_serreDegeneratesAtE2 : ¬ SerreDegeneratesAtE2 p_proj ℚ := by
  intro hdeg
  obtain ⟨z, b, hz, hb, hsum⟩ := hdeg 2 0 2 (le_refl 2) c_coch c_coch_mem_serreZ
  have hz0 : z = 0 := by
    ext x
    exact hz.1.2 x (B_mem_skeleton_three x.base)
  rw [hz0, zero_add] at hsum
  rcases hb with ⟨_, g, hg, hgb⟩
  rw [← hgb] at hsum
  have h1 := congrFun hsum sig1
  have h2 := congrFun hsum sig2
  have h3 := congrFun hsum sig3
  have hdc1 : coboundary E_tot ℚ 2 c_coch sig1 = -1 := by
    rw [coboundary_c_coch]; decide
  have hdc2 : coboundary E_tot ℚ 2 c_coch sig2 = 0 := by
    rw [coboundary_c_coch]; decide
  have hdc3 : coboundary E_tot ℚ 2 c_coch sig3 = 0 := by
    rw [coboundary_c_coch]; decide
  have hdg : coboundary E_tot ℚ 2 g sig1 + coboundary E_tot ℚ 2 g sig2 +
      coboundary E_tot ℚ 2 g sig3 = 0 := by
    rw [coboundary, coboundary, coboundary,
      Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
    rw [gamma_faces_cancel.1, gamma_faces_cancel.2.1, gamma_faces_cancel.2.2.1,
      gamma_faces_cancel.2.2.2.1, gamma_faces_cancel.2.2.2.2,
      hg.2 _ gamma_faces_in_sk0.1, hg.2 _ gamma_faces_in_sk0.2]
    change ((-1 : ℚ) ^ (0 : ℕ) * _ + (-1 : ℚ) ^ (1 : ℕ) * _ +
        (-1 : ℚ) ^ (2 : ℕ) * 0 + (-1 : ℚ) ^ (3 : ℕ) * _) +
      ((-1 : ℚ) ^ (0 : ℕ) * _ + (-1 : ℚ) ^ (1 : ℕ) * 0 +
        (-1 : ℚ) ^ (2 : ℕ) * _ + (-1 : ℚ) ^ (3 : ℕ) * _) +
      ((-1 : ℚ) ^ (0 : ℕ) * _ + (-1 : ℚ) ^ (1 : ℕ) * _ +
        (-1 : ℚ) ^ (2 : ℕ) * _ + (-1 : ℚ) ^ (3 : ℕ) * _) = 0
    ring
  linarith

end OMA.P_mo_317445

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_317445.main) := by
  intro h
  exact OMA.P_mo_317445.not_serreDegeneratesAtE2
    (h ℚ OMA.P_mo_317445.B_RP2 OMA.P_mo_317445.E_tot OMA.P_mo_317445.p_proj
      OMA.P_mo_317445.B_RP2_isConnected
      OMA.P_mo_317445.E_tot_isConnected
      OMA.P_mo_317445.fiber_isConnected
      OMA.P_mo_317445.p_proj_is_kan
      OMA.P_mo_317445.gradedFree_E_tot)
