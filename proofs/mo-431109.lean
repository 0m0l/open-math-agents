import OMAStatements.S_mo_431109
import Mathlib

-- Credit: @pankajarm
-- Parts 1a, 1b (kernel), 1c (injectivity), 2a and the 2b kernel lemma reuse earlier work from a previous wave.

open OMA.S_mo_431109

namespace OMA.X431

variable {k : Type} [CommRing k] {m r : ℕ}

theorem conv_assoc (Δ : Fin m → Fin m → Fin m → k) (ε u : Fin m → k) (hC : isCoalg Δ ε u)
    (φ ψ χ : Fin m → k) : convMul Δ (convMul Δ φ ψ) χ = convMul Δ φ (convMul Δ ψ χ) := by
  funext c
  obtain ⟨hco, -, -, -, -⟩ := hC
  have L : convMul Δ (convMul Δ φ ψ) χ c =
      ∑ x, ∑ y, ∑ z, (∑ s, Δ c s z * Δ s x y) * (φ x * ψ y * χ z) := by
    simp only [convMul, Finset.mul_sum, Finset.sum_mul]
    -- order (b, a, b', a') → (b', a', a, b)
    rw [Finset.sum_congr rfl (fun b _ => Finset.sum_comm)]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun b' _ => Finset.sum_congr rfl (fun b _ => Finset.sum_comm))]
    rw [Finset.sum_congr rfl (fun b' _ => Finset.sum_comm)]
    rw [Finset.sum_congr rfl (fun b' _ => Finset.sum_congr rfl (fun a' _ => Finset.sum_comm))]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ =>
      Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun s _ => by ring))))
  have R : convMul Δ φ (convMul Δ ψ χ) c =
      ∑ x, ∑ y, ∑ z, (∑ s, Δ c x s * Δ s y z) * (φ x * ψ y * χ z) := by
    simp only [convMul, Finset.mul_sum, Finset.sum_mul]
    -- order (x, s, y, z) → (x, y, z, s)
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun s _ => by ring))
  rw [L, R]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ =>
    Finset.sum_congr rfl (fun z _ => by rw [hco c x y z])))

theorem conv_unit (Δ : Fin m → Fin m → Fin m → k) (ε u : Fin m → k) (hC : isCoalg Δ ε u)
    (φ : Fin m → k) : convMul Δ ε φ = φ ∧ convMul Δ φ ε = φ := by
  obtain ⟨-, h1, h2, -, -⟩ := hC
  constructor
  · funext c
    simp only [convMul]
    rw [Finset.sum_comm]
    have : ∀ a, ∑ b, Δ c b a * ε b * φ a = (if c = a then 1 else 0) * φ a := by
      intro a; rw [← h1 c a, Finset.sum_mul]
    simp only [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · funext c
    simp only [convMul]
    have : ∀ b, ∑ a, Δ c b a * φ b * ε a = (if c = b then 1 else 0) * φ b := by
      intro b; rw [← h2 c b, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => by ring)
    simp only [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem dual_inj (n : ℕ) (c₁ c₂ : (Fin n → Fin m) → Fin r → k)
    (h : dualEvalMap n c₁ = dualEvalMap n c₂) : c₁ = c₂ := by
  funext α s
  have key : ∀ c : (Fin n → Fin m) → Fin r → k,
      dualEvalMap n c (fun t i => if i = α t then 1 else 0) s = c α s := by
    intro c
    simp only [dualEvalMap]
    rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hβ
      have : ∃ t, β t ≠ α t := by
        by_contra hc; push Not at hc; exact hβ (funext hc)
      obtain ⟨t, ht⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht]), zero_mul]
    · simp
  rw [← key c₁, ← key c₂, h]

theorem ker0 (Δ : Fin m → Fin m → Fin m → k) (u : Fin m → k) (ρ : Fin r → Fin r → Fin m → k)
    (v : Fin r → k) :
    cobarDiff Δ u ρ 0 (fun _ => v) = 0 ↔
      ∀ (a : Fin m) (s : Fin r), ∑ p : Fin r, ρ p s a * v p = u a * v s := by
  constructor
  · intro h a s
    have := congrFun (congrFun h (fun _ => a)) s
    simp [cobarDiff] at this
    linear_combination this
  · intro h
    funext β s
    simp only [cobarDiff, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Pi.zero_apply]
    rw [h]
    have : Fin.last 0 = 0 := rfl
    rw [this]; ring

theorem act_comp (Δ : Fin m → Fin m → Fin m → k) (ε : Fin m → k) (ρ : Fin r → Fin r → Fin m → k)
    (hM : isRightComod Δ ε ρ) (φ ψ : Fin m → k) (v : Fin r → k) :
    leftDualAct ρ (convMul Δ φ ψ) v = leftDualAct ρ φ (leftDualAct ρ ψ v) := by
  funext s
  obtain ⟨hco, -⟩ := hM
  have L : leftDualAct ρ (convMul Δ φ ψ) v s =
      ∑ q, ∑ b, ∑ a', (∑ c, ρ q s c * Δ c b a') * (φ b * ψ a' * v q) := by
    simp only [leftDualAct, convMul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a' _ => Finset.sum_congr rfl (fun c _ => by ring))
  have R : leftDualAct ρ φ (leftDualAct ρ ψ v) s =
      ∑ q, ∑ b, ∑ a', (∑ p, ρ q p a' * ρ p s b) * (φ b * ψ a' * v q) := by
    simp only [leftDualAct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun b _ => Finset.sum_comm)]
    rw [Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun q _ => Finset.sum_comm))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun a' _ => Finset.sum_congr rfl (fun p _ => by ring))))
  rw [L, R]
  refine Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun b _ =>
    Finset.sum_congr rfl (fun a' _ => by rw [hco q s a' b])))

theorem act_unit (Δ : Fin m → Fin m → Fin m → k) (ε : Fin m → k) (ρ : Fin r → Fin r → Fin m → k)
    (hM : isRightComod Δ ε ρ) (v : Fin r → k) : leftDualAct ρ ε v = v := by
  funext s
  obtain ⟨-, hu⟩ := hM
  simp only [leftDualAct]
  have : ∀ p, ∑ a, ε a * ρ p s a * v p = (if p = s then 1 else 0) * v p := by
    intro p; rw [← hu p s, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun a _ => by ring)
  simp only [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem gm_ker {K : Type} [Field K] (I : Type) (wt : I → ℤ) (v : I → K) :
    gmCobarDiff wt 0 (fun _ => v) = 0 ↔ ∀ i : I, wt i ≠ 0 → v i = 0 := by
  constructor
  · intro h i hi
    have := congrFun (congrFun h (fun _ => wt i)) i
    simp [gmCobarDiff, hi] at this
    exact this
  · intro h
    funext β i
    simp only [gmCobarDiff, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Pi.zero_apply]
    have hl : Fin.last 0 = 0 := rfl
    rw [hl]
    by_cases h1 : β 0 = wt i
    · by_cases h2 : β 0 = 0
      · have h3 : wt i = 0 := by rw [← h1, h2]
        simp [h1, h3]
      · have : wt i ≠ 0 := by rw [← h1]; exact h2
        simp [h1, h2, h i this]
    · by_cases h2 : β 0 = 0
      · have : wt i ≠ 0 := by rw [← h2]; exact Ne.symm h1
        simp [h1, h2, h i this]
      · simp [h1, h2]

end OMA.X431


namespace OMA.X431b
open LaurentPolynomial
variable {k : Type} [Field k]

noncomputable def Dlp : LaurentPolynomial k →ₗ[k] LaurentPolynomial k :=
  (Finsupp.linearCombination k (fun n : ℤ => (n : k) • (T n : LaurentPolynomial k))) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap

theorem Dlp_CT (a : k) (n : ℤ) : Dlp (C a * T n) = (n : k) • (C a * T n) := by
  rw [← single_eq_C_mul_T]
  change (Finsupp.linearCombination k _) (Finsupp.single n a) = _
  rw [Finsupp.linearCombination_single, single_eq_C_mul_T, ← smul_eq_C_mul, smul_comm]

theorem Dlp_leibniz (f g : LaurentPolynomial k) : Dlp (f * g) = f * Dlp g + Dlp f * g := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_mul, map_add, hp, hq, map_add]; ring
  | C_mul_T m a =>
    induction g using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add]; ring
    | C_mul_T n b =>
      have e : C a * T m * (C b * T n) = C (a * b) * T (m + n) := by
        rw [T_add, map_mul]; ring
      rw [e, Dlp_CT, Dlp_CT, Dlp_CT]
      simp only [smul_eq_C_mul, T_add, map_mul, Int.cast_add, map_add]
      ring

theorem part2a : (∃ D : LaurentPolynomial k → LaurentPolynomial k,
          (∀ f g, D (f + g) = D f + D g) ∧
          (∀ (c : k) f, D (c • f) = c • D f) ∧
          (∀ f g, D (f * g) = f * D g + D f * g) ∧
          D (LaurentPolynomial.T (1 : ℤ)) ≠ 0) ∧
        (∀ h f : LaurentPolynomial k, h * f - f * h = 0) := by
  refine ⟨⟨Dlp, fun f g => map_add _ _ _, fun c f => map_smul _ _ _, Dlp_leibniz, ?_⟩,
    fun h f => by rw [mul_comm, sub_self]⟩
  have := Dlp_CT (1 : k) 1
  rw [map_one, one_mul] at this
  rw [this, Int.cast_one, one_smul]
  exact (isUnit_T 1).ne_zero

end OMA.X431b


namespace OMA.X314

section Gen
variable {k : Type*} [CommRing k]

theorem alt_sq {M : ℕ → Type*} [∀ n, AddCommGroup (M n)] [∀ n, Module k (M n)]
    (δ : ∀ n, Fin (n + 2) → M n →ₗ[k] M (n + 1))
    (h : ∀ n (i j : Fin (n + 2)) (c : M n), i ≤ j →
      δ (n + 1) j.succ (δ n i c) = δ (n + 1) i.castSucc (δ n j c))
    (n : ℕ) (c : M n) :
    ∑ j : Fin (n + 3), ((-1 : k) ^ (j : ℕ)) •
      δ (n + 1) j (∑ i : Fin (n + 2), ((-1 : k) ^ (i : ℕ)) • δ n i c) = 0 := by
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [← Finset.sum_product']
  let S : Finset (Fin (n + 3) × Fin (n + 2)) := {ji | (ji.1 : ℕ) ≤ (ji.2 : ℕ)}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_bij' (fun ji _ => (ji.2.succ, ji.1.castLT (by
      have := ji.2.isLt; simp [S] at *; omega)))
    (fun ji _ => (ji.2.castSucc, ji.1.pred (by
      intro h0; simp [S, h0] at *)))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j, i⟩ hji
    simp [S] at hji ⊢; omega
  · rintro ⟨j, i⟩ hji
    simp [S] at hji ⊢
    have : j ≠ 0 := fun h0 => by simp [h0] at hji
    have := Fin.pos_iff_ne_zero.mpr this
    rw [Fin.lt_def] at this; simp at this
    omega
  · rintro ⟨j, i⟩ hji
    simp
  · rintro ⟨j, i⟩ hji
    simp
  · rintro ⟨j, i⟩ hji
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hji
    have hji' : j.castLT (by have := i.isLt; omega) ≤ i := by
      rw [Fin.le_iff_val_le_val]; simpa using hji
    simp only
    rw [h n _ _ c hji', Fin.castSucc_castLT, ← neg_smul]
    congr 1
    simp only [Fin.val_succ, Fin.val_castLT, pow_add, pow_one]
    ring

end Gen

section Abs
variable {k : Type*} [CommRing k] {ι V : Type*} [AddCommGroup V] [Module k V]

/-- abstract coface maps -/
def cfF (L : ι → V →ₗ[k] V) (Φ : ι → ι → (ι → V) →ₗ[k] V) (U : ι → k) (n : ℕ)
    (i : Fin (n + 2)) (c : (Fin n → ι) → V) (β : Fin (n + 1) → ι) : V :=
  if h0 : (i : ℕ) = 0 then L (β 0) (c (fun t => β t.succ))
  else if hl : (i : ℕ) = n + 1 then U (β (Fin.last n)) • c (fun t => β t.castSucc)
  else Φ (β ⟨i - 1, by omega⟩) (β ⟨i, by omega⟩)
    (fun a => c (contractIdx ⟨(i : ℕ) - 1, by omega⟩ β a))

def cf (L : ι → V →ₗ[k] V) (Φ : ι → ι → (ι → V) →ₗ[k] V) (U : ι → k) (n : ℕ)
    (i : Fin (n + 2)) : ((Fin n → ι) → V) →ₗ[k] ((Fin (n + 1) → ι) → V) where
  toFun c := cfF L Φ U n i c
  map_add' c₁ c₂ := by
    funext β
    simp only [cfF, Pi.add_apply]
    split_ifs
    · exact map_add _ _ _
    · exact smul_add _ _ _
    · exact map_add (Φ _ _) (fun a => c₁ _) (fun a => c₂ _)
  map_smul' r c := by
    funext β
    simp only [cfF, Pi.smul_apply, RingHom.id_apply]
    split_ifs
    · exact map_smul _ _ _
    · exact smul_comm _ _ _
    · exact map_smul (Φ _ _) r (fun a => c _)

variable (L : ι → V →ₗ[k] V) (Φ : ι → ι → (ι → V) →ₗ[k] V) (U : ι → k)

theorem cf_zero (n : ℕ) (c : (Fin n → ι) → V) (β : Fin (n + 1) → ι) :
    cf L Φ U n 0 c β = L (β 0) (c (fun t => β t.succ)) := by
  simp [cf, cfF]

theorem cf_zero' (n : ℕ) (i : Fin (n + 2)) (hi : (i : ℕ) = 0) (c : (Fin n → ι) → V)
    (β : Fin (n + 1) → ι) : cf L Φ U n i c β = L (β 0) (c (fun t => β t.succ)) := by
  have : i = 0 := Fin.ext hi
  subst this; exact cf_zero L Φ U n c β

theorem cf_last (n : ℕ) (c : (Fin n → ι) → V) (β : Fin (n + 1) → ι) :
    cf L Φ U n (Fin.last (n + 1)) c β = U (β (Fin.last n)) • c (fun t => β t.castSucc) := by
  simp [cf, cfF]

theorem cf_mid (n : ℕ) (j : Fin n) (c : (Fin n → ι) → V) (β : Fin (n + 1) → ι) :
    cf L Φ U n j.castSucc.succ c β =
      Φ (β j.castSucc) (β j.succ) (fun a => c (contractIdx j β a)) := by
  have h1 : ((j.castSucc.succ : Fin (n + 2)) : ℕ) ≠ 0 := by simp
  have h2 : ((j.castSucc.succ : Fin (n + 2)) : ℕ) ≠ n + 1 := by simp; omega
  simp only [cf, LinearMap.coe_mk, AddHom.coe_mk, cfF, h1, h2, dif_neg, not_false_eq_true]
  have e1 : (⟨(j.castSucc.succ : Fin (n + 2)) - 1, by simp⟩ : Fin n) = j := by
    ext; simp
  have e2 : (⟨(j.castSucc.succ : Fin (n + 2)) - 1, by simp⟩ : Fin (n + 1)) = j.castSucc := by
    ext; simp
  have e3 : (⟨(j.castSucc.succ : Fin (n + 2)), by simp⟩ : Fin (n + 1)) = j.succ := by
    ext; simp
  rw [e2, e3, e1]

end Abs

section Ident
variable {k : Type*} [CommRing k] {ι V : Type*} [AddCommGroup V] [Module k V]
variable (L : ι → V →ₗ[k] V) (Φ : ι → ι → (ι → V) →ₗ[k] V) (U : ι → k)

theorem cI_eq {n : ℕ} (j : Fin n) (β : Fin (n + 1) → ι) (a : ι) (t : Fin n) :
    contractIdx j β a t = if (t : ℕ) < j then β ⟨t, by omega⟩ else if (t : ℕ) = j then a
      else β ⟨t + 1, by omega⟩ := by
  simp only [contractIdx]; split_ifs <;> rfl

theorem cf_ident
    (hLL : ∀ x y v, L x (L y v) = Φ x y (fun a => L a v))
    (hLΦ : ∀ x y z g, L x (Φ y z g) = Φ y z (fun a => L x (g a)))
    (hΦΦ : ∀ x y z w (g : ι → ι → V),
      Φ x y (fun a => Φ z w (fun b => g a b)) = Φ z w (fun b => Φ x y (fun a => g a b)))
    (hco : ∀ x y z g, Φ y z (fun a => Φ x a g) = Φ x y (fun a => Φ a z g))
    (hΦU : ∀ x y v, Φ x y (fun a => U a • v) = (U x * U y) • v)
    (n : ℕ) (i j : Fin (n + 2)) (c : (Fin n → ι) → V) (hij : i ≤ j) :
    cf L Φ U (n + 1) j.succ (cf L Φ U n i c) = cf L Φ U (n + 1) i.castSucc (cf L Φ U n j c) := by
  funext γ
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero =>
      rw [show (0 : Fin (n + 2)).succ = (0 : Fin (n + 1)).castSucc.succ from rfl, cf_mid,
        cf_zero' L Φ U (n + 1) (Fin.castSucc 0) (by simp), cf_zero, hLL]
      congr 1
    | succ j' =>
      induction j' using Fin.lastCases with
      | last =>
        rw [show (Fin.last n).succ.succ = Fin.last (n + 2) from rfl, cf_last,
          cf_zero' L Φ U (n + 1) (Fin.castSucc 0) (by simp), cf_zero,
          show (Fin.last n).succ = Fin.last (n + 1) from rfl, cf_last, map_smul]
        rfl
      | cast t =>
        rw [show t.castSucc.succ.succ = t.succ.castSucc.succ from rfl, cf_mid,
          cf_zero' L Φ U (n + 1) (Fin.castSucc 0) (by simp), cf_mid, hLΦ]
        congr 1
        funext a
        rw [cf_zero]
        congr 1
        all_goals first | (simp [cI_eq]; done) | (congr 1; funext u; (simp only [cI_eq, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last, Fin.val_mk]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega) | (congr 1; ext; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_last]; omega))) | (funext u; (simp only [cI_eq, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last, Fin.val_mk]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega) | (congr 1; ext; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_last]; omega)))
  | succ i' =>
    induction i' using Fin.lastCases with
    | last =>
      have hj : j = Fin.last (n + 1) := by
        apply le_antisymm (Fin.le_last j); exact hij
      subst hj
      rw [show (Fin.last (n + 1)).succ = Fin.last (n + 2) from rfl, cf_last,
        show (Fin.last n).succ.castSucc = (Fin.last n).castSucc.succ from rfl, cf_mid,
        show (Fin.last n).succ = Fin.last (n + 1) from rfl, cf_last]
      have : (fun a => cf L Φ U n (Fin.last (n + 1)) c (contractIdx (Fin.last n) γ a)) =
          fun a => U a • c (fun t => γ t.castSucc.castSucc) := by
        funext a
        rw [cf_last]
        congr 1
        all_goals first | (simp [cI_eq]; done) | (congr 1; funext u; (simp only [cI_eq, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last, Fin.val_mk]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega) | (congr 1; ext; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_last]; omega))) | (funext u; (simp only [cI_eq, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last, Fin.val_mk]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega) | (congr 1; ext; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_last]; omega)))
      rw [this, hΦU, smul_smul, mul_comm]
    | cast s =>
      induction j using Fin.cases with
      | zero => exact absurd hij (by simp [Fin.le_def])
      | succ j' =>
        induction j' using Fin.lastCases with
        | last =>
          rw [show (Fin.last n).succ.succ = Fin.last (n + 2) from rfl, cf_last,
            show s.castSucc.succ.castSucc = s.castSucc.castSucc.succ from rfl, cf_mid,
            show (Fin.last n).succ = Fin.last (n + 1) from rfl, cf_mid]
          have : (fun a => cf L Φ U n (Fin.last (n + 1)) c (contractIdx s.castSucc γ a)) =
              fun a => U (γ (Fin.last (n + 1))) • c (contractIdx s (fun t => γ t.castSucc) a) := by
            funext a
            rw [cf_last]
            congr 1
            all_goals first | ((simp only [cI_eq, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last, Fin.val_mk]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega) | (congr 1; ext; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_last]; omega)); done) | (congr 1; funext u; (simp only [cI_eq, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last, Fin.val_mk]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega) | (congr 1; ext; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_last]; omega))) | (funext u; (simp only [cI_eq, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last, Fin.val_mk]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega) | (congr 1; ext; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_last]; omega)))
          rw [this, ← LinearMap.map_smul]
          rfl
        | cast t =>
          have hst : (s : ℕ) ≤ t := by
            have := Fin.le_def.mp hij
            simp only [Fin.val_succ, Fin.val_castSucc] at this; omega
          rw [show t.castSucc.succ.succ = t.succ.castSucc.succ from rfl, cf_mid,
            show s.castSucc.succ.castSucc = s.castSucc.castSucc.succ from rfl, cf_mid]
          simp only [cf_mid]
          rcases Nat.lt_or_ge (s : ℕ) t with hlt | hge
          · have e1 : ∀ a, contractIdx t.succ γ a s.castSucc = γ s.castSucc.castSucc := by
              intro a; (simp only [cI_eq, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last, Fin.val_mk]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega) | (congr 1; ext; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_last]; omega))
            have e2 : ∀ a, contractIdx t.succ γ a s.succ = γ s.castSucc.succ := by
              intro a; (simp only [cI_eq, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last, Fin.val_mk]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega) | (congr 1; ext; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_last]; omega))
            have e3 : ∀ b, contractIdx s.castSucc γ b t.castSucc = γ t.succ.castSucc := by
              intro b; (simp only [cI_eq, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last, Fin.val_mk]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega) | (congr 1; ext; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_last]; omega))
            have e4 : ∀ b, contractIdx s.castSucc γ b t.succ = γ t.succ.succ := by
              intro b; (simp only [cI_eq, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last, Fin.val_mk]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega) | (congr 1; ext; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_last]; omega))
            have e5 : ∀ a b, contractIdx s (contractIdx t.succ γ a) b =
                contractIdx t (contractIdx s.castSucc γ b) a := by
              intro a b; funext u; (simp only [cI_eq, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last, Fin.val_mk]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega) | (congr 1; ext; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_last]; omega))
            simp only [e1, e2, e3, e4, e5]
            rw [hΦΦ]
          · have hst' : s = t := Fin.ext (by omega)
            subst hst'
            have e1 : ∀ a, contractIdx s.succ γ a s.castSucc = γ s.castSucc.castSucc := by
              intro a; (simp only [cI_eq, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last, Fin.val_mk]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega) | (congr 1; ext; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_last]; omega))
            have e2 : ∀ a, contractIdx s.succ γ a s.succ = a := by
              intro a; (simp only [cI_eq, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last, Fin.val_mk]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega) | (congr 1; ext; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_last]; omega))
            have e3 : ∀ b, contractIdx s.castSucc γ b s.castSucc = b := by
              intro b; (simp only [cI_eq, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last, Fin.val_mk]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega) | (congr 1; ext; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_last]; omega))
            have e4 : ∀ b, contractIdx s.castSucc γ b s.succ = γ s.succ.succ := by
              intro b; (simp only [cI_eq, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last, Fin.val_mk]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega) | (congr 1; ext; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_last]; omega))
            have e5 : ∀ a b, contractIdx s (contractIdx s.succ γ a) b =
                contractIdx s (contractIdx s.castSucc γ (γ s.castSucc.castSucc)) b := by
              intro a b; funext u; (simp only [cI_eq, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last, Fin.val_mk]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega) | (congr 1; ext; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_last]; omega))
            have e6 : ∀ a b, contractIdx s (contractIdx s.castSucc γ a) b =
                contractIdx s (contractIdx s.castSucc γ (γ s.castSucc.castSucc)) b := by
              intro a b; funext u; (simp only [cI_eq, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last, Fin.val_mk]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega) | (congr 1; ext; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_last]; omega))
            simp only [e1, e2, e3, e4, e5, e6]
            rw [hco]
            rfl

end Ident

section Hom
variable {k : Type*} [CommRing k] {ι V : Type*} [AddCommGroup V] [Module k V]
variable (L : ι → V →ₗ[k] V) (Φ : ι → ι → (ι → V) →ₗ[k] V) (U : ι → k)

def absD (n : ℕ) (c : (Fin n → ι) → V) : (Fin (n + 1) → ι) → V :=
  ∑ i : Fin (n + 2), ((-1 : k) ^ (i : ℕ)) • cf L Φ U n i c

theorem absD_sq
    (hLL : ∀ x y v, L x (L y v) = Φ x y (fun a => L a v))
    (hLΦ : ∀ x y z g, L x (Φ y z g) = Φ y z (fun a => L x (g a)))
    (hΦΦ : ∀ x y z w (g : ι → ι → V),
      Φ x y (fun a => Φ z w (fun b => g a b)) = Φ z w (fun b => Φ x y (fun a => g a b)))
    (hco : ∀ x y z g, Φ y z (fun a => Φ x a g) = Φ x y (fun a => Φ a z g))
    (hΦU : ∀ x y v, Φ x y (fun a => U a • v) = (U x * U y) • v)
    (n : ℕ) (c : (Fin n → ι) → V) : absD L Φ U (n + 1) (absD L Φ U n c) = 0 := by
  unfold absD
  have := alt_sq (k := k) (M := fun n => (Fin n → ι) → V) (fun n i => cf L Φ U n i)
    (fun n i j c h => cf_ident L Φ U hLL hLΦ hΦΦ hco hΦU n i j c h) n c
  rw [← this]

variable (I : (ι → V) →ₗ[k] V)

def Hc (n : ℕ) (c : (Fin (n + 1) → ι) → V) (β : Fin n → ι) : V := I (fun b => c (snocIdx β b))

theorem I_sum {α : Type*} (s : Finset α) (F : α → ι → V) :
    I (fun b => ∑ i ∈ s, F i b) = ∑ i ∈ s, I (F i) := by
  rw [← map_sum]; congr 1; funext b; simp [Finset.sum_apply]

theorem I_smul (r : k) (F : ι → V) : I (fun b => r • F b) = r • I F := by
  rw [← map_smul]; rfl

theorem hom_term
    (hIL : ∀ x g, I (fun b => L x (g b)) = L x (I g))
    (hIΦ1 : ∀ x y (g : ι → ι → V), I (fun b => Φ x y (fun a => g a b)) = Φ x y (fun a => I (g a)))
    (n : ℕ) (i : Fin (n + 1)) (c : (Fin (n + 1) → ι) → V) (α : Fin (n + 1) → ι) :
    I (fun b => cf L Φ U (n + 1) i.castSucc.castSucc c (snocIdx α b)) =
      cf L Φ U n i.castSucc (Hc I n c) α := by
  induction i using Fin.cases with
  | zero =>
    rw [cf_zero' L Φ U n (Fin.castSucc 0) (by simp)]
    simp only [cf_zero' L Φ U (n + 1) (Fin.castSucc (Fin.castSucc 0)) (by simp)]
    have e1 : ∀ b, snocIdx α b 0 = α 0 := by intro b; (simp only [cI_eq, snocIdx, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last, Fin.val_mk]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega) | (congr 1; ext; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_last]; omega))
    have e2 : ∀ b, (fun t => snocIdx α b t.succ) = snocIdx (fun t => α t.succ) b := by
      intro b; funext t; (simp only [cI_eq, snocIdx, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last, Fin.val_mk]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega) | (congr 1; ext; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_last]; omega))
    simp only [e1, e2]
    rw [hIL]
    rfl
  | succ j =>
    rw [show j.succ.castSucc.castSucc = j.castSucc.castSucc.succ from rfl,
      show j.succ.castSucc = j.castSucc.succ from rfl]
    simp only [cf_mid]
    have e1 : ∀ b, snocIdx α b j.castSucc.castSucc = α j.castSucc := by intro b; (simp only [cI_eq, snocIdx, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last, Fin.val_mk]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega) | (congr 1; ext; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_last]; omega))
    have e2 : ∀ b, snocIdx α b j.castSucc.succ = α j.succ := by intro b; (simp only [cI_eq, snocIdx, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last, Fin.val_mk]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega) | (congr 1; ext; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_last]; omega))
    have e3 : ∀ a b, contractIdx j.castSucc (snocIdx α b) a = snocIdx (contractIdx j α a) b := by
      intro a b; funext t; (simp only [cI_eq, snocIdx, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last, Fin.val_mk]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega) | (congr 1; ext; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_last]; omega))
    simp only [e1, e2, e3]
    rw [hIΦ1]
    rfl

theorem hom_ident
    (hIL : ∀ x g, I (fun b => L x (g b)) = L x (I g))
    (hIΦ1 : ∀ x y (g : ι → ι → V), I (fun b => Φ x y (fun a => g a b)) = Φ x y (fun a => I (g a)))
    (hIΦ2 : ∀ x g, I (fun b => Φ x b g) = U x • I g)
    (hIU : ∀ v, I (fun b => U b • v) = v)
    (n : ℕ) (c : (Fin (n + 1) → ι) → V) :
    absD L Φ U n (fun β => ((-1 : k) ^ (n + 1)) • Hc I n c β) +
      (fun α => ((-1 : k) ^ (n + 2)) • Hc I (n + 1) (absD L Φ U (n + 1) c) α) = c := by
  funext α
  have hX : (fun β => ((-1 : k) ^ (n + 1)) • Hc I n c β) = ((-1 : k) ^ (n + 1)) • Hc I n c := rfl
  simp only [Pi.add_apply, hX, absD, Finset.sum_apply, Pi.smul_apply, map_smul]
  rw [Hc]
  simp only [Finset.sum_apply, Pi.smul_apply]
  rw [I_sum]
  simp only [I_smul]
  rw [Fin.sum_univ_castSucc (fun i : Fin (n + 3) => _), Fin.sum_univ_castSucc (fun i : Fin (n + 2) => _),
    Fin.sum_univ_castSucc (fun i : Fin (n + 2) => _)]
  simp only [hom_term L Φ U I hIL hIΦ1]
  rw [show (Fin.last (n + 1)).castSucc = (Fin.last n).castSucc.succ from rfl]
  simp only [cf_mid, cf_last]
  have e1 : ∀ b, snocIdx α b (Fin.last n).castSucc = α (Fin.last n) := by intro b; (simp only [cI_eq, snocIdx, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last, Fin.val_mk]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega) | (congr 1; ext; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_last]; omega))
  have e2 : ∀ b, snocIdx α b (Fin.last n).succ = b := by intro b; (simp only [cI_eq, snocIdx, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last, Fin.val_mk]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega) | (congr 1; ext; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_last]; omega))
  have e3 : ∀ a b, contractIdx (Fin.last n) (snocIdx α b) a =
      snocIdx (fun t => α t.castSucc) a := by intro a b; funext t; (simp only [cI_eq, snocIdx, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last, Fin.val_mk]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega) | (congr 1; ext; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_last]; omega))
  have e4 : ∀ b, snocIdx α b (Fin.last (n + 1)) = b := by intro b; (simp only [cI_eq, snocIdx, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last, Fin.val_mk]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega) | (congr 1; ext; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_last]; omega))
  have e5 : ∀ b, (fun t => snocIdx α b t.castSucc) = α := by intro b; funext t; (simp only [cI_eq, snocIdx, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last, Fin.val_mk]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega) | (congr 1; ext; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_last]; omega))
  simp only [e1, e2, e3, e4, e5, hIΦ2, hIU]
  rw [show Hc I n c (fun t => α t.castSucc) = I (fun a => c (snocIdx (fun t => α t.castSucc) a))
    from rfl]
  simp only [Fin.val_castSucc, Fin.val_last, Fin.val_succ]
  have hsc : ∀ i : Fin (n + 1), ((-1 : k) ^ (i : ℕ)) • ((-1 : k) ^ (n + 1)) •
      cf L Φ U n i.castSucc (Hc I n c) α = ((-1 : k) ^ (n + 1)) • ((-1 : k) ^ (i : ℕ)) •
      cf L Φ U n i.castSucc (Hc I n c) α := fun i => smul_comm _ _ _
  simp only [hsc]
  rw [← Finset.smul_sum]
  generalize (∑ i : Fin (n + 1), ((-1 : k) ^ (i : ℕ)) • cf L Φ U n i.castSucc (Hc I n c) α) = S
  generalize U (α (Fin.last n)) • I (fun a => c (snocIdx (fun t => α t.castSucc) a)) = W
  have h2 : (-1 : k) ^ (n + 2) = -(-1) ^ (n + 1) := by rw [pow_succ]; ring
  have hrr : (-1 : k) ^ (n + 1) * (-1) ^ (n + 1) = 1 := by rw [← mul_pow]; simp
  rw [h2]
  generalize (-1 : k) ^ (n + 1) = r at hrr ⊢
  simp only [smul_add, smul_smul, neg_smul, smul_neg, neg_mul, mul_neg, neg_neg, hrr, one_smul]
  abel

end Hom

section Inst
variable {k : Type*} [CommRing k] {m r : ℕ}

def Lρ (ρ : Fin r → Fin r → Fin m → k) (x : Fin m) : (Fin r → k) →ₗ[k] (Fin r → k) where
  toFun v s := ∑ p, ρ p s x * v p
  map_add' v w := by
    funext s; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext s; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

def ΦΔ (Δ : Fin m → Fin m → Fin m → k) (x y : Fin m) :
    (Fin m → Fin r → k) →ₗ[k] (Fin r → k) where
  toFun g s := ∑ a, Δ a x y * g a s
  map_add' v w := by
    funext s; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext s; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem cobar_eq (Δ : Fin m → Fin m → Fin m → k) (u : Fin m → k) (ρ : Fin r → Fin r → Fin m → k)
    (n : ℕ) (c : (Fin n → Fin m) → Fin r → k) :
    cobarDiff Δ u ρ n c = absD (Lρ ρ) (ΦΔ (r := r) Δ) u n c := by
  funext β s
  simp only [absD, Finset.sum_apply, Pi.smul_apply]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  rw [show (Fin.last n).succ = Fin.last (n + 1) from rfl]
  simp only [cf_zero, cf_mid, cf_last]
  simp only [cobarDiff, Lρ, ΦΔ, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_zero, pow_zero, one_smul,
    Fin.val_succ, Fin.val_castSucc, Fin.val_last, smul_eq_mul, Pi.smul_apply]
  ring

theorem i_hLL (Δ : Fin m → Fin m → Fin m → k) (ε : Fin m → k) (ρ : Fin r → Fin r → Fin m → k)
    (hM : isRightComod Δ ε ρ) (x y : Fin m) (v : Fin r → k) :
    Lρ ρ x (Lρ ρ y v) = ΦΔ Δ x y (fun a => Lρ ρ a v) := by
  funext s
  simp only [Lρ, ΦΔ, LinearMap.coe_mk, AddHom.coe_mk]
  have L1 : ∑ p, ρ p s x * ∑ q, ρ q p y * v q = ∑ q, (∑ p, ρ q p y * ρ p s x) * v q := by
    simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have R1 : ∑ a, Δ a x y * ∑ q, ρ q s a * v q = ∑ q, (∑ a, ρ q s a * Δ a x y) * v q := by
    simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [L1, R1]
  exact Finset.sum_congr rfl fun q _ => by rw [hM.1 q s y x]

theorem i_hLΦ (Δ : Fin m → Fin m → Fin m → k) (ρ : Fin r → Fin r → Fin m → k)
    (x y z : Fin m) (g : Fin m → Fin r → k) :
    Lρ ρ x (ΦΔ Δ y z g) = ΦΔ Δ y z (fun a => Lρ ρ x (g a)) := by
  funext s
  simp only [Lρ, ΦΔ, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem i_hΦΦ (Δ : Fin m → Fin m → Fin m → k) (x y z w : Fin m) (g : Fin m → Fin m → Fin r → k) :
    ΦΔ Δ x y (fun a => ΦΔ Δ z w (fun b => g a b)) = ΦΔ Δ z w (fun b => ΦΔ Δ x y (fun a => g a b)) := by
  funext s
  simp only [ΦΔ, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem i_hco (Δ : Fin m → Fin m → Fin m → k) (ε u : Fin m → k) (hC : isCoalg Δ ε u)
    (x y z : Fin m) (g : Fin m → Fin r → k) :
    ΦΔ Δ y z (fun a => ΦΔ Δ x a g) = ΦΔ Δ x y (fun a => ΦΔ Δ a z g) := by
  funext s
  simp only [ΦΔ, LinearMap.coe_mk, AddHom.coe_mk]
  have L1 : ∑ a, Δ a y z * ∑ b, Δ b x a * g b s = ∑ b, (∑ a, Δ b x a * Δ a y z) * g b s := by
    simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have R1 : ∑ a, Δ a x y * ∑ b, Δ b a z * g b s = ∑ b, (∑ a, Δ b a z * Δ a x y) * g b s := by
    simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [L1, R1]
  exact Finset.sum_congr rfl fun b _ => by rw [hC.1 b x y z]

theorem i_hΦU (Δ : Fin m → Fin m → Fin m → k) (ε u : Fin m → k) (hC : isCoalg Δ ε u)
    (x y : Fin m) (v : Fin r → k) :
    ΦΔ Δ x y (fun a => u a • v) = (u x * u y) • v := by
  funext s
  simp only [ΦΔ, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
  rw [← hC.2.2.2.1 x y, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

def Iint (intg : Fin m → k) : (Fin m → Fin r → k) →ₗ[k] (Fin r → k) where
  toFun g := ∑ b, intg b • g b
  map_add' v w := by simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem part1b (Δ : Fin m → Fin m → Fin m → k) (ε u : Fin m → k) (ρ : Fin r → Fin r → Fin m → k)
    (hC : isCoalg Δ ε u) (hM : isRightComod Δ ε ρ) (n : ℕ) (c : (Fin n → Fin m) → Fin r → k) :
    cobarDiff Δ u ρ (n + 1) (cobarDiff Δ u ρ n c) = 0 := by
  rw [cobar_eq, cobar_eq]
  exact absD_sq _ _ _ (i_hLL Δ ε ρ hM) (i_hLΦ Δ ρ) (i_hΦΦ Δ) (i_hco Δ ε u hC) (i_hΦU Δ ε u hC) n c

theorem part1d (Δ : Fin m → Fin m → Fin m → k) (ε u : Fin m → k) (ρ : Fin r → Fin r → Fin m → k)
    (hC : isCoalg Δ ε u) (intg : Fin m → k) (hI : isRightIntegral Δ u intg)
    (n : ℕ) (c : (Fin (n + 1) → Fin m) → Fin r → k) :
    cobarDiff Δ u ρ n (cobarHomotopy intg n c) +
      cobarHomotopy intg (n + 1) (cobarDiff Δ u ρ (n + 1) c) = c := by
  have hH : ∀ n (c : (Fin (n + 1) → Fin m) → Fin r → k),
      cobarHomotopy intg n c = fun β => ((-1 : k) ^ (n + 1)) • Hc (Iint intg) n c β := by
    intro n c; funext β s
    simp only [cobarHomotopy, Hc, Iint, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
  rw [hH, hH, cobar_eq, cobar_eq]
  refine hom_ident (Lρ ρ) (ΦΔ Δ) u (Iint intg) ?_ ?_ ?_ ?_ n c
  · intro x g
    simp only [Iint, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
  · intro x y g
    simp only [Iint, LinearMap.coe_mk, AddHom.coe_mk]
    funext s
    simp only [ΦΔ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · intro x g
    funext s
    simp only [Iint, ΦΔ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := hI.2 a x
    calc ∑ b, intg b * (Δ a x b * g a s) = (∑ b, Δ a x b * intg b) * g a s := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [this]; ring
  · intro v
    funext s
    simp only [Iint, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    have := hI.1
    calc ∑ b, intg b * (u b * v s) = (∑ b, u b * intg b) * v s := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = v s := by rw [this, one_mul]

end Inst

section Gm
variable {k : Type*} [CommRing k] {J : Type*} (wt : J → ℤ)

def Lg (x : ℤ) : (J → k) →ₗ[k] (J → k) where
  toFun v i := if x = wt i then v i else 0
  map_add' v w := by funext i; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := by funext i; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

def Φg (x y : ℤ) : (ℤ → J → k) →ₗ[k] (J → k) where
  toFun g i := if x = y then g x i else 0
  map_add' v w := by funext i; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := by funext i; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

def Ug (x : ℤ) : k := if x = 0 then 1 else 0

def Igm : (ℤ → J → k) →ₗ[k] (J → k) where
  toFun g := g 0
  map_add' v w := rfl
  map_smul' c v := rfl

theorem gm_eq (n : ℕ) (c : (Fin n → ℤ) → J → k) :
    gmCobarDiff wt n c = absD (Lg (k := k) wt) Φg Ug n c := by
  funext β i
  simp only [absD, Finset.sum_apply, Pi.smul_apply]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  rw [show (Fin.last n).succ = Fin.last (n + 1) from rfl]
  simp only [cf_zero, cf_mid, cf_last]
  simp only [gmCobarDiff, Lg, Φg, Ug, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_zero, pow_zero,
    Fin.val_succ, Fin.val_castSucc, Fin.val_last, smul_eq_mul, Pi.smul_apply, one_mul, ite_mul,
    zero_mul]
  ring

theorem part2b_sq (n : ℕ) (c : (Fin n → ℤ) → J → k) :
    gmCobarDiff wt (n + 1) (gmCobarDiff wt n c) = 0 := by
  rw [gm_eq, gm_eq]
  refine absD_sq _ _ _ ?_ ?_ ?_ ?_ ?_ n c
  · intro x y v; funext i
    simp only [Lg, Φg, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs <;> simp_all
  · intro x y z g; funext i
    simp only [Lg, Φg, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs <;> simp_all
  · intro x y z w g; funext i
    simp only [Φg, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs <;> simp_all
  · intro x y z g; funext i
    simp only [Φg, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs <;> simp_all
  · intro x y v; funext i
    simp only [Φg, Ug, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp_all

theorem part2b_hom (n : ℕ) (c : (Fin (n + 1) → ℤ) → J → k) :
    gmCobarDiff wt n (gmHomotopy n c) + gmHomotopy (n + 1) (gmCobarDiff wt (n + 1) c) = c := by
  have hH : ∀ n (c : (Fin (n + 1) → ℤ) → J → k),
      gmHomotopy n c = fun β => ((-1 : k) ^ (n + 1)) • Hc (Igm (k := k) (J := J)) n c β := by
    intro n c; funext β i
    simp only [gmHomotopy, Hc, Igm, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
  rw [hH, hH, gm_eq, gm_eq]
  refine hom_ident (Lg (k := k) wt) (Φg (k := k) (J := J)) (Ug (k := k)) (Igm (k := k) (J := J))
    ?_ ?_ ?_ ?_ n c
  · intro x g; simp only [Igm, LinearMap.coe_mk, AddHom.coe_mk]
  · intro x y g; simp only [Igm, LinearMap.coe_mk, AddHom.coe_mk]
  · intro x g; funext i
    simp only [Igm, Φg, Ug, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp_all
  · intro v
    show (Ug 0 : k) • v = v
    simp [Ug]

end Gm

section Dual
variable {k : Type*} [CommRing k] {m r : ℕ}

def insF {X : Type*} {n : ℕ} (q : ℕ) (hq : q ≤ n) (y : X) (γ : Fin n → X) (t : Fin (n + 1)) : X :=
  if h : (t : ℕ) < q then γ ⟨t, by omega⟩ else if h' : (t : ℕ) = q then y else γ ⟨t - 1, by omega⟩

def delF {X : Type*} {n : ℕ} (q : ℕ) (β : Fin (n + 1) → X) (t : Fin n) : X :=
  if (t : ℕ) < q then β ⟨t, by omega⟩ else β ⟨t + 1, by omega⟩

def shF {n : ℕ} (q : ℕ) (t : Fin n) : Fin (n + 1) :=
  if (t : ℕ) < q then ⟨t, by omega⟩ else ⟨t + 1, by omega⟩

def insEquiv (X : Type*) (n q : ℕ) (hq : q ≤ n) : X × (Fin n → X) ≃ (Fin (n + 1) → X) where
  toFun yg := insF q hq yg.1 yg.2
  invFun β := (β ⟨q, by omega⟩, delF q β)
  left_inv yg := by
    obtain ⟨y, γ⟩ := yg
    ext
    · simp [insF]
    · simp only [delF, insF]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega)
  right_inv β := by
    funext t
    simp only [delF, insF]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega)

theorem sum_ins {X : Type*} [Fintype X] {n : ℕ} (q : ℕ) (hq : q ≤ n) (F : (Fin (n + 1) → X) → k) :
    ∑ β, F β = ∑ y : X, ∑ γ : Fin n → X, F (insF q hq y γ) := by
  rw [← (insEquiv X n q hq).sum_comp, Fintype.sum_prod_type]
  rfl

theorem prod_ins {X : Type*} {n : ℕ} (q : ℕ) (hq : q ≤ n) (y : X) (γ : Fin n → X)
    (φs : Fin (n + 1) → X → k) :
    ∏ t, φs t (insF q hq y γ t) = φs ⟨q, by omega⟩ y * ∏ t, φs (shF q t) (γ t) := by
  rw [Fin.prod_univ_succAbove _ ⟨q, by omega⟩]
  congr 1
  · simp [insF]
  · refine Finset.prod_congr rfl fun t _ => ?_
    have e : (⟨q, by omega⟩ : Fin (n + 1)).succAbove t = shF q t := by
      simp only [shF]
      split_ifs with h
      · rw [Fin.succAbove_of_castSucc_lt]; · rfl
        rw [Fin.lt_def]; simpa using h
      · rw [Fin.succAbove_of_le_castSucc]; · rfl
        rw [Fin.le_def]; simp; omega
    rw [e]
    congr 1
    simp only [insF, shF]
    split_ifs <;> first | rfl | (exfalso; simp_all; omega) | (congr 1; ext; simp_all) | (simp_all; omega)

theorem sum_insN {n : ℕ} (p : Fin (n + 1)) (F : (Fin (n + 1) → Fin m) → k) :
    ∑ β, F β = ∑ y : Fin m, ∑ γ : Fin n → Fin m, F (Fin.insertNth p y γ) := by
  rw [← (Fin.insertNthEquiv (fun _ => Fin m) p).sum_comp, Fintype.sum_prod_type]
  rfl

theorem piece0 (ρ : Fin r → Fin r → Fin m → k) (n : ℕ) (c : (Fin n → Fin m) → Fin r → k)
    (φs : Fin (n + 1) → Fin m → k) (s : Fin r) :
    ∑ β : Fin (n + 1) → Fin m, (∏ t, φs t (β t)) * ∑ p, ρ p s (β 0) * c (fun t => β t.succ) p =
      leftDualAct ρ (φs 0) (dualEvalMap n c (fun t => φs t.succ)) s := by
  rw [sum_insN 0]
  simp only [Fin.insertNth_zero', Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, leftDualAct,
    dualEvalMap]
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring


theorem pieceL (u : Fin m → k) (n : ℕ) (c : (Fin n → Fin m) → Fin r → k)
    (φs : Fin (n + 1) → Fin m → k) (s : Fin r) :
    ∑ β : Fin (n + 1) → Fin m, (∏ t, φs t (β t)) * (u (β (Fin.last n)) * c (fun t => β t.castSucc) s) =
      rightTrivAct u (dualEvalMap n c (fun t => φs t.castSucc)) (φs (Fin.last n)) s := by
  rw [sum_insN (Fin.last n)]
  simp only [Fin.insertNth_last', Fin.prod_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc,
    rightTrivAct, dualEvalMap]
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem pieceM (Δ : Fin m → Fin m → Fin m → k) (n : ℕ) (j : Fin n)
    (c : (Fin n → Fin m) → Fin r → k)
    (φs : Fin (n + 1) → Fin m → k) (s : Fin r) :
    ∑ β : Fin (n + 1) → Fin m, (∏ t, φs t (β t)) *
        ∑ a, Δ a (β j.castSucc) (β j.succ) * c (contractIdx j β a) s =
      dualEvalMap n c (contractIdx j φs (convMul Δ (φs j.castSucc) (φs j.succ))) s := by
  have hj : (j : ℕ) + 1 ≤ n := j.isLt
  rw [sum_ins ((j : ℕ) + 1) hj]
  simp only [prod_ins]
  have h1 : ∀ y (γ : Fin n → Fin m), insF ((j : ℕ) + 1) hj y γ j.castSucc = γ j := by
    intro y γ; (simp only [cI_eq, snocIdx, insF, shF, Function.update_apply, Fin.ext_iff, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last, Fin.val_mk]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega) | (congr 1; ext; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_last]; omega) | omega)
  have h2 : ∀ y (γ : Fin n → Fin m), insF ((j : ℕ) + 1) hj y γ j.succ = y := by
    intro y γ; (simp only [cI_eq, snocIdx, insF, shF, Function.update_apply, Fin.ext_iff, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last, Fin.val_mk]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega) | (congr 1; ext; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_last]; omega) | omega)
  have h3 : ∀ y a (γ : Fin n → Fin m), contractIdx j (insF ((j : ℕ) + 1) hj y γ) a =
      Function.update γ j a := by
    intro y a γ; funext t; (simp only [cI_eq, snocIdx, insF, shF, Function.update_apply, Fin.ext_iff, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last, Fin.val_mk]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega) | (congr 1; ext; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_last]; omega) | omega)
  have h4 : (⟨(j : ℕ) + 1, by omega⟩ : Fin (n + 1)) = j.succ := by ext; simp
  simp only [h1, h2, h3, h4]
  cases n with
  | zero => exact j.elim0
  | succ n' =>
  have hj' : (j : ℕ) ≤ n' := by omega
  simp only [dualEvalMap]
  rw [sum_ins (j : ℕ) hj']
  simp only [prod_ins]
  conv_lhs => enter [2, y]; rw [sum_ins (j : ℕ) hj']
  have g1 : ∀ b (δ : Fin n' → Fin m), insF (j : ℕ) hj' b δ j = b := by intro b δ; (simp only [cI_eq, snocIdx, insF, shF, Function.update_apply, Fin.ext_iff, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last, Fin.val_mk]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega) | (congr 1; ext; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_last]; omega) | omega)
  have g2 : ∀ a b (δ : Fin n' → Fin m), Function.update (insF (j : ℕ) hj' b δ) j a =
      insF (j : ℕ) hj' a δ := by intro a b δ; funext t; (simp only [cI_eq, snocIdx, insF, shF, Function.update_apply, Fin.ext_iff, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last, Fin.val_mk]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega) | (congr 1; ext; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_last]; omega) | omega)
  have g3 : shF ((j : ℕ) + 1) (⟨j, by omega⟩ : Fin (n' + 1)) = j.castSucc := by
    simp only [shF]; split_ifs <;> first | rfl | (exfalso; omega) | (ext; simp)
  have g4 : contractIdx j φs (convMul Δ (φs j.castSucc) (φs j.succ)) ⟨j, by omega⟩ =
      convMul Δ (φs j.castSucc) (φs j.succ) := by (simp only [cI_eq, snocIdx, insF, shF, Function.update_apply, Fin.ext_iff, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last, Fin.val_mk]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ext; simp; omega) | (congr 1; ext; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_last]; omega) | omega)
  have g5 : ∀ t, contractIdx j φs (convMul Δ (φs j.castSucc) (φs j.succ)) (shF j t) =
      φs (shF ((j : ℕ) + 1) (shF j t)) := by
    intro t
    by_cases h : (t : ℕ) < j
    · have e1 : shF j t = ⟨t, by omega⟩ := by simp [shF, h]
      have e2 : shF ((j : ℕ) + 1) (⟨t, by omega⟩ : Fin (n' + 1)) = ⟨t, by omega⟩ := by
        simp only [shF]; rw [if_pos (by simp; omega)]
      rw [e1, e2, cI_eq, if_pos (by simpa using h)]
    · have e1 : shF j t = ⟨t + 1, by omega⟩ := by simp [shF, h]
      have e2 : shF ((j : ℕ) + 1) (⟨t + 1, by omega⟩ : Fin (n' + 1)) = ⟨t + 2, by omega⟩ := by
        simp only [shF]; rw [if_neg (by simp; omega)]
      rw [e1, e2, cI_eq, if_neg (by simp; omega), if_neg (by simp; omega)]
  simp only [g1, g2, g3, g4, g5, prod_ins]
  simp only [convMul, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => enter [2, y, 2, b]; rw [Finset.sum_comm]
  conv_lhs => enter [2, y]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  conv_lhs => enter [2, a, 2, b]; rw [Finset.sum_comm]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem part1c (Δ : Fin m → Fin m → Fin m → k) (u : Fin m → k) (ρ : Fin r → Fin r → Fin m → k)
    (n : ℕ) (c : (Fin n → Fin m) → Fin r → k) :
    dualEvalMap (n + 1) (cobarDiff Δ u ρ n c) = assocHochDiff Δ u ρ n (dualEvalMap n c) := by
  funext φs s
  show ∑ β, (∏ t, φs t (β t)) * cobarDiff Δ u ρ n c β s = _
  simp only [cobarDiff, assocHochDiff]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [piece0]
  congr 1
  · congr 1
    rw [Finset.sum_congr rfl (fun β _ => Finset.mul_sum _ _ _)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← pieceM Δ n j c φs s, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · rw [← pieceL u n c φs s, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

end Dual

end OMA.X314


namespace OMA.X314c

open Polynomial

section E
variable {S : Type*} [CommRing S]

theorem lin_pow_eq (α β : S) (i : ℕ) :
    (C α * X + C β) ^ i = ∑ r ∈ Finset.range (i + 1), C (α ^ r * β ^ (i - r) * (i.choose r : S)) * X ^ r := by
  rw [add_pow]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [mul_pow, ← C_pow, C_mul, map_natCast]
  ring

theorem coeff_lin_pow (α β : S) (i r : ℕ) :
    ((C α * X + C β) ^ i).coeff r = if r ≤ i then (i.choose r : S) * α ^ r * β ^ (i - r) else 0 := by
  rw [lin_pow_eq, finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]
  split_ifs <;> first | (exfalso; omega) | ring

theorem coeff_prod (α β γ δ : S) (i e j : ℕ) :
    ((C α * X + C β) ^ i * (C γ * X + C δ) ^ e).coeff j =
      ∑ r ∈ Finset.range (j + 1), if r ≤ i ∧ j - r ≤ e then
        ((i.choose r * e.choose (j - r) : ℕ) : S) * α ^ r * β ^ (i - r) * γ ^ (j - r) * δ ^ (e - (j - r))
      else 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [coeff_lin_pow]
  split_ifs <;> first | (exfalso; omega) | (push_cast; ring) | simp_all

theorem natfact (p i j r : ℕ) (h1 : r ≤ i) (h2 : j - r ≤ p - i) (hj : j < p + 1) (hr : r ≤ j) (hi : i ≤ p) :
    p - j = (i - r) + (p - i - (j - r)) := by omega

theorem expand (p : ℕ) (a b c d x y : S) (i : ℕ) (hi : i ≤ p) :
    (a * x + c * y) ^ i * (b * x + d * y) ^ (p - i) =
      ∑ j : Fin (p + 1), symPMat p a b c d j ⟨i, by omega⟩ * x ^ (j : ℕ) * y ^ (p - j) := by
  set F : S[X] := (C a * X + C (c * y)) ^ i * (C b * X + C (d * y)) ^ (p - i) with hF
  have hev : F.eval x = (a * x + c * y) ^ i * (b * x + d * y) ^ (p - i) := by
    simp [hF, eval_mul, eval_pow, eval_add, eval_C, eval_X]
  have hdeg : F.natDegree < p + 1 := by
    have h1 := natDegree_mul_le (p := (C a * X + C (c * y)) ^ i) (q := (C b * X + C (d * y)) ^ (p - i))
    have h2 : ((C a * X + C (c * y)) ^ i).natDegree ≤ i := by
      refine (natDegree_pow_le).trans ?_
      have := natDegree_linear_le (a := a) (b := c * y)
      nlinarith
    have h3 : ((C b * X + C (d * y)) ^ (p - i)).natDegree ≤ p - i := by
      refine (natDegree_pow_le).trans ?_
      have := natDegree_linear_le (a := b) (b := d * y)
      nlinarith
    rw [hF]; omega
  rw [← hev, eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hF, coeff_prod]
  simp only [symPMat, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r hrm => ?_
  rw [Finset.mem_range] at hrm
  split_ifs with h
  · have hy : y ^ (p - (j : ℕ)) = y ^ (i - r) * y ^ (p - i - ((j : ℕ) - r)) := by
      have := j.isLt
      obtain ⟨h1, h2⟩ := h
      have he : p - (j : ℕ) = (i - r) + (p - i - ((j : ℕ) - r)) := natfact p i j r h1 h2 (by omega) (by simpa [Nat.lt_succ_iff] using hrm) hi
      rw [he, pow_add]
    rw [hy, mul_pow, mul_pow]
    ring
  · simp

end E

section Mult
variable {R : Type*} [CommRing R]

theorem symP_map {S : Type*} [CommRing S] (f : R →+* S) (p : ℕ) (a b c d : R) (j i : Fin (p + 1)) :
    symPMat p (f a) (f b) (f c) (f d) j i = f (symPMat p a b c d j i) := by
  simp only [symPMat, map_sum, apply_ite f, map_mul, map_pow, map_natCast, map_zero]

theorem extract (p : ℕ) (A : Fin (p + 1) → R) (j0 : Fin (p + 1)) :
    MvPolynomial.coeff (Finsupp.single 0 (j0 : ℕ) + Finsupp.single 1 (p - j0))
      (∑ j : Fin (p + 1), MvPolynomial.C (A j) * MvPolynomial.X (0 : Fin 2) ^ (j : ℕ) *
        MvPolynomial.X (1 : Fin 2) ^ (p - j)) = A j0 := by
  rw [MvPolynomial.coeff_sum]
  have hm : ∀ j : Fin (p + 1), MvPolynomial.C (A j) * MvPolynomial.X (0 : Fin 2) ^ (j : ℕ) *
      MvPolynomial.X (1 : Fin 2) ^ (p - j) =
      MvPolynomial.monomial (Finsupp.single 0 (j : ℕ) + Finsupp.single 1 (p - j)) (A j) := by
    intro j
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
      MvPolynomial.monomial_mul]
    simp
  simp only [hm, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single j0]
  · simp
  · intro j _ hj
    rw [if_neg]
    intro h
    apply hj
    have := congrArg (fun f => f 0) h
    simp at this
    exact Fin.ext this
  · simp

theorem mult (p : ℕ) (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    symPMat p (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
      (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) =
    symPMat p a₁ b₁ c₁ d₁ * symPMat p a₂ b₂ c₂ d₂ := by
  ext j i
  set x : MvPolynomial (Fin 2) R := MvPolynomial.X 0
  set y : MvPolynomial (Fin 2) R := MvPolynomial.X 1
  set C := (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R)
  have hi : (i : ℕ) ≤ p := Nat.lt_succ_iff.mp i.isLt
  have E1 := expand p (C (a₁ * a₂ + b₁ * c₂)) (C (a₁ * b₂ + b₁ * d₂))
    (C (c₁ * a₂ + d₁ * c₂)) (C (c₁ * b₂ + d₁ * d₂)) x y i hi
  have E2 := expand p (C a₂) (C b₂) (C c₂) (C d₂) (C a₁ * x + C c₁ * y) (C b₁ * x + C d₁ * y) i hi
  have E3 : ∀ l : Fin (p + 1), (C a₁ * x + C c₁ * y) ^ (l : ℕ) * (C b₁ * x + C d₁ * y) ^ (p - l) =
      ∑ j : Fin (p + 1), C (symPMat p a₁ b₁ c₁ d₁ j l) * x ^ (j : ℕ) * y ^ (p - j) := by
    intro l
    rw [expand p _ _ _ _ x y l (Nat.lt_succ_iff.mp l.isLt)]
    simp only [symP_map]
  have hlhs : (C (a₁ * a₂ + b₁ * c₂) * x + C (c₁ * a₂ + d₁ * c₂) * y) ^ (i : ℕ) *
      (C (a₁ * b₂ + b₁ * d₂) * x + C (c₁ * b₂ + d₁ * d₂) * y) ^ (p - i) =
      (C a₂ * (C a₁ * x + C c₁ * y) + C c₂ * (C b₁ * x + C d₁ * y)) ^ (i : ℕ) *
      (C b₂ * (C a₁ * x + C c₁ * y) + C d₂ * (C b₁ * x + C d₁ * y)) ^ (p - i) := by
    simp only [map_add, map_mul]; ring_nf
  rw [hlhs, E2] at E1
  simp only [symP_map] at E1
  have E4 : ∑ l : Fin (p + 1), C (symPMat p a₂ b₂ c₂ d₂ l ⟨i, by omega⟩) *
      (C a₁ * x + C c₁ * y) ^ (l : ℕ) * (C b₁ * x + C d₁ * y) ^ (p - l) =
      ∑ j : Fin (p + 1), C ((symPMat p a₁ b₁ c₁ d₁ * symPMat p a₂ b₂ c₂ d₂) j i) *
        x ^ (j : ℕ) * y ^ (p - j) := by
    simp only [mul_assoc, E3, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.mul_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [map_mul]; ring
  rw [E4] at E1
  have := congrArg (MvPolynomial.coeff (Finsupp.single 0 (j : ℕ) + Finsupp.single 1 (p - j))) E1
  rw [extract, extract] at this
  exact this.symm

end Mult

section Blocks
variable {R : Type*} [CommRing R]

theorem ident (p : ℕ) : symPMat (R := R) p 1 0 0 1 = 1 := by
  ext j i
  set x : MvPolynomial (Fin 2) R := MvPolynomial.X 0
  set y : MvPolynomial (Fin 2) R := MvPolynomial.X 1
  set C := (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R)
  have hi : (i : ℕ) ≤ p := Nat.lt_succ_iff.mp i.isLt
  have E1 := expand p (C 1) (C 0) (C 0) (C 1) x y i hi
  simp only [symP_map] at E1
  have E2 : (C 1 * x + C 0 * y) ^ (i : ℕ) * (C 0 * x + C 1 * y) ^ (p - i) =
      ∑ j : Fin (p + 1), C ((1 : Matrix (Fin (p + 1)) (Fin (p + 1)) R) j i) * x ^ (j : ℕ) * y ^ (p - j) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [Matrix.one_apply, hb]
    · simp
  have hii : (⟨i, by omega⟩ : Fin (p + 1)) = i := rfl
  rw [hii] at E1
  rw [E1] at E2
  have := congrArg (MvPolynomial.coeff (Finsupp.single 0 (j : ℕ) + Finsupp.single 1 (p - j))) E2
  rw [extract, extract] at this
  exact this

variable (p : ℕ) (hp : 2 ≤ p)
include hp

theorem Z0 (hz : ∀ m, 0 < m → m < p → ((p.choose m : ℕ) : R) = 0) (a b c d : R) (j : Fin (p - 1)) :
    symPMat p a b c d ⟨j + 1, by omega⟩ ⟨0, by omega⟩ = 0 := by
  simp only [symPMat]
  refine Finset.sum_eq_zero fun r hr => ?_
  rw [Finset.mem_range] at hr
  split_ifs with h
  · have hr0 : r = 0 := by omega
    subst hr0
    have := hz (j + 1) (by omega) (by omega)
    simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero, Nat.cast_mul, Nat.cast_one] at this ⊢
    rw [this]; ring
  · rfl

theorem ZP (hz : ∀ m, 0 < m → m < p → ((p.choose m : ℕ) : R) = 0) (a b c d : R) (j : Fin (p - 1)) :
    symPMat p a b c d ⟨j + 1, by omega⟩ ⟨p, by omega⟩ = 0 := by
  simp only [symPMat]
  refine Finset.sum_eq_zero fun r hr => ?_
  rw [Finset.mem_range] at hr
  split_ifs with h
  · have hr0 : r = j + 1 := by omega
    subst hr0
    have := hz (j + 1) (by omega) (by omega)
    simp only [Nat.sub_self, Nat.choose_zero_right, mul_one, Nat.cast_mul, Nat.cast_one] at this ⊢
    rw [this]; ring
  · rfl

theorem sum_split (h : Fin (p + 1) → R) :
    ∑ l, h l = h 0 + h (Fin.last p) + ∑ i : Fin (p - 1), h ⟨i + 1, by omega⟩ := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  show _ = _ + _ + ∑ i : Fin (q + 1), h ⟨i + 1, by omega⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have e1 : h (Fin.last (q + 1)).succ = h (Fin.last (q + 2)) := rfl
  have e2 : ∑ i : Fin (q + 1), h i.castSucc.succ = ∑ i : Fin (q + 1), h ⟨i + 1, by omega⟩ := rfl
  rw [e1, e2]; abel

end Blocks

section Blk
variable {R : Type*} [CommRing R]

def rowI (p : ℕ) (r : Fin 2) : Fin (p + 1) := if (r : ℕ) = 0 then 0 else Fin.last p

theorem F_eq (p : ℕ) (a b c d : R) (r s : Fin 2) :
    frobTwistMat p a b c d r s = symPMat p a b c d (rowI p r) (rowI p s) := by
  fin_cases r <;> fin_cases s
  · simp [frobTwistMat, symPMat, rowI]
  · simp [frobTwistMat, symPMat, rowI]
  · simp only [frobTwistMat, symPMat, rowI]
    simp only [Fin.isValue, Fin.mk_one, Fin.val_one, one_ne_zero, if_false, Fin.val_zero,
      if_true, Fin.val_last]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb; rw [if_neg]; omega
    · simp
  · simp only [frobTwistMat, symPMat, rowI]
    simp only [Fin.isValue, Fin.mk_one, Fin.val_one, one_ne_zero, if_false, Fin.val_last]
    rw [Finset.sum_eq_single p]
    · simp
    · intro b hb hb'; rw [Finset.mem_range] at hb; rw [if_neg]; omega
    · simp

theorem B_eq (p : ℕ) (hp : 2 ≤ p) (a b c d : R) (r : Fin 2) (i : Fin (p - 1)) :
    extBlockMat p a b c d r i = symPMat p a b c d (rowI p r) ⟨i + 1, by omega⟩ := by
  fin_cases r
  · simp [extBlockMat, symPMat, rowI]
  · simp only [extBlockMat, symPMat, rowI]
    simp only [Fin.isValue, Fin.mk_one, Fin.val_one, one_ne_zero, if_false, Fin.val_last]
    rw [Finset.sum_eq_single ((i : ℕ) + 1)]
    · rw [if_pos (by omega)]
      simp
    · intro b hb hb'; rw [Finset.mem_range] at hb; rw [if_neg]; omega
    · intro h; simp at h; omega

end Blk

section ThreeB
variable {R : Type*} [CommRing R] (p : ℕ) (hp : 2 ≤ p)
  (hz : ∀ m, 0 < m → m < p → ((p.choose m : ℕ) : R) = 0)
include hp hz

theorem midzero (a b c d : R) (s : Fin 2) (l : Fin (p - 1)) :
    symPMat p a b c d ⟨l + 1, by omega⟩ (rowI p s) = 0 := by
  fin_cases s
  · exact Z0 p hp hz a b c d l
  · exact ZP p hp hz a b c d l

theorem frob_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    frobTwistMat p (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
      (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) =
    frobTwistMat p a₁ b₁ c₁ d₁ * frobTwistMat p a₂ b₂ c₂ d₂ := by
  ext r s
  rw [F_eq, mult, Matrix.mul_apply, sum_split p hp, Matrix.mul_apply, Fin.sum_univ_two,
    F_eq, F_eq, F_eq, F_eq]
  simp only [midzero p hp hz, mul_zero, Finset.sum_const_zero, add_zero]
  rfl

theorem quot_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    quotSymMat p (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
      (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) =
    quotSymMat p a₁ b₁ c₁ d₁ * quotSymMat p a₂ b₂ c₂ d₂ := by
  ext j i
  simp only [quotSymMat]
  rw [mult, Matrix.mul_apply, sum_split p hp, Matrix.mul_apply]
  have h0 := Z0 p hp hz a₁ b₁ c₁ d₁ j
  have h1 := ZP p hp hz a₁ b₁ c₁ d₁ j
  rw [show (0 : Fin (p + 1)) = ⟨0, by omega⟩ from rfl, h0,
    show Fin.last p = ⟨p, by omega⟩ from rfl, h1]
  simp only [mul_zero, zero_mul, zero_add]
  rfl

omit hz in
theorem block_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    extBlockMat p (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
      (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) =
    frobTwistMat p a₁ b₁ c₁ d₁ * extBlockMat p a₂ b₂ c₂ d₂ +
      extBlockMat p a₁ b₁ c₁ d₁ * quotSymMat p a₂ b₂ c₂ d₂ := by
  ext r i
  rw [B_eq p hp, mult, Matrix.mul_apply, sum_split p hp, Matrix.add_apply, Matrix.mul_apply,
    Matrix.mul_apply, Fin.sum_univ_two, F_eq, F_eq, B_eq p hp, B_eq p hp]
  simp only [B_eq p hp, quotSymMat]
  rfl

theorem quot_inv (a b c d : R) (h : a * d - b * c = 1) :
    quotSymMat p a b c d * quotSymMat p d (-b) (-c) a = 1 := by
  rw [← quot_mul p hp hz]
  have e1 : a * d + b * -c = 1 := by linear_combination h
  have e2 : a * -b + b * a = 0 := by ring
  have e3 : c * d + d * -c = 0 := by ring
  have e4 : c * -b + d * a = 1 := by linear_combination h
  rw [e1, e2, e3, e4]
  ext j i
  simp only [quotSymMat, ident, Matrix.one_apply, Fin.ext_iff]
  simp

theorem cocycle (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) (h₂ : a₂ * d₂ - b₂ * c₂ = 1) :
    sl2Cocycle p (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
      (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) =
    frobTwistMat p a₁ b₁ c₁ d₁ * sl2Cocycle p a₂ b₂ c₂ d₂ *
      quotSymMat p d₁ (-b₁) (-c₁) a₁ + sl2Cocycle p a₁ b₁ c₁ d₁ := by
  simp only [sl2Cocycle]
  have hadj : quotSymMat p (c₁ * b₂ + d₁ * d₂) (-(a₁ * b₂ + b₁ * d₂)) (-(c₁ * a₂ + d₁ * c₂))
      (a₁ * a₂ + b₁ * c₂) = quotSymMat p d₂ (-b₂) (-c₂) a₂ * quotSymMat p d₁ (-b₁) (-c₁) a₁ := by
    rw [← quot_mul p hp hz]
    congr 1 <;> ring
  rw [block_mul p hp, hadj, Matrix.add_mul]
  congr 1
  · simp only [Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (quotSymMat p a₂ b₂ c₂ d₂),
      quot_inv p hp hz a₂ b₂ c₂ d₂ h₂, Matrix.one_mul]

end ThreeB

section ThreeC

theorem hz_of {k : Type} [Field k] (p : ℕ) [CharP k p] (hp : p.Prime) (R : Type) [CommRing R]
    [Algebra k R] : ∀ m, 0 < m → m < p → ((p.choose m : ℕ) : R) = 0 := by
  intro m hm hmp
  rw [← map_natCast (algebraMap k R), (CharP.cast_eq_zero_iff k p _).mpr
    (hp.dvd_choose_self hm.ne' hmp), map_zero]

theorem Qcoeff {k : Type} [Field k] (p : ℕ) (hp : 2 ≤ p) (l : Fin (p - 1)) :
    (quotSymMat p (1 : k[X]) X 0 1 l ⟨0, by omega⟩).coeff (p - 1) = 0 := by
  simp only [quotSymMat, symPMat]
  rw [finset_sum_coeff]
  refine Finset.sum_eq_zero fun r hr => ?_
  rw [Finset.mem_range] at hr
  split_ifs with hc
  · rcases Nat.lt_or_ge r 1 with h | h
    · have : r = 0 := by omega
      subst this
      simp
    · have : r = 1 := by omega
      subst this
      have hl := l.isLt
      simp only [one_pow, Nat.sub_self, pow_zero, mul_one, Nat.add_sub_cancel]
      rw [← map_natCast C, coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  · simp

theorem part3c {k : Type} [Field k] (p : ℕ) [CharP k p] (hp : p.Prime) :
    ¬ ∃ Φ : Matrix (Fin 2) (Fin (p - 1)) k,
        ∀ (R : Type) [CommRing R] [Algebra k R] (a b c d : R),
          a * d - b * c = 1 →
          sl2Cocycle p a b c d =
            frobTwistMat p a b c d * Φ.map (algebraMap k R) *
              quotSymMat p d (-b) (-c) a -
            Φ.map (algebraMap k R) := by
  rintro ⟨Φ, hΦ⟩
  have hp2 := hp.two_le
  have hz := hz_of (k := k) p hp k[X]
  have h := hΦ k[X] 1 X 0 1 (by ring)
  simp only [neg_zero] at h
  have hinv := quot_inv p hp2 hz (1 : k[X]) (-X) 0 1 (by ring)
  simp only [neg_neg, neg_zero] at hinv
  have key : extBlockMat p (1 : k[X]) (X : k[X]) (0 : k[X]) (1 : k[X]) =
      frobTwistMat p (1 : k[X]) (X : k[X]) (0 : k[X]) (1 : k[X]) * Φ.map (algebraMap k k[X]) -
        Φ.map (algebraMap k k[X]) * quotSymMat p (1 : k[X]) (X : k[X]) (0 : k[X]) (1 : k[X]) := by
    have e : extBlockMat p (1 : k[X]) (X : k[X]) (0 : k[X]) (1 : k[X]) =
        sl2Cocycle p (1 : k[X]) (X : k[X]) (0 : k[X]) (1 : k[X]) *
          quotSymMat p (1 : k[X]) (X : k[X]) (0 : k[X]) (1 : k[X]) := by
      simp only [sl2Cocycle, neg_zero]
      rw [Matrix.mul_assoc, hinv, Matrix.mul_one]
    rw [e, h, Matrix.sub_mul, Matrix.mul_assoc _ (quotSymMat p 1 (-X) 0 1), hinv, Matrix.mul_one]
  have := congrArg (fun M => (M 1 ⟨0, by omega⟩).coeff (p - 1)) key
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, coeff_sub, coeff_add,
    finset_sum_coeff] at this
  have hF10 : frobTwistMat p (1 : k[X]) X 0 1 1 0 = X ^ p := by simp [frobTwistMat]
  have hF11 : frobTwistMat p (1 : k[X]) X 0 1 1 1 = 1 := by simp [frobTwistMat]
  have hB : extBlockMat p (1 : k[X]) X 0 1 1 ⟨0, by omega⟩ = X ^ (p - 1) := by simp [extBlockMat]
  rw [hF10, hF11, hB] at this
  simp only [Matrix.map_apply, Polynomial.algebraMap_eq, coeff_C_mul, Qcoeff p hp2, mul_zero,
    Finset.sum_const_zero, sub_zero, one_mul, coeff_X_pow_self, coeff_C] at this
  rw [mul_comm, coeff_C_mul, coeff_X_pow, if_neg (by omega), if_neg (by omega)] at this
  simp at this

end ThreeC

end OMA.X314c

theorem OMA.solution : type_of% @OMA.S_mo_431109.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ m r Δ ε u ρ hC hM
    exact ⟨OMA.X431.conv_assoc Δ ε u hC, OMA.X431.conv_unit Δ ε u hC,
      OMA.X431.act_comp Δ ε ρ hM, OMA.X431.act_unit Δ ε ρ hM,
      OMA.X314.part1b Δ ε u ρ hC hM, OMA.X431.ker0 Δ u ρ,
      fun n c₁ c₂ h => OMA.X431.dual_inj n c₁ c₂ h, OMA.X314.part1c Δ u ρ,
      fun intg hI n c => OMA.X314.part1d Δ ε u ρ hC intg hI n c⟩
  · intro k _
    exact ⟨OMA.X431b.part2a, fun I wt => ⟨OMA.X314.part2b_sq wt, OMA.X431.gm_ker I wt,
      OMA.X314.part2b_hom wt⟩⟩
  · intro k _ p _ hp
    have hp2 := hp.two_le
    refine ⟨fun R _ _ => ⟨OMA.X314c.ident p, OMA.X314c.mult p⟩, ?_, OMA.X314c.part3c p hp⟩
    intro R _ _ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ h₁ h₂
    have hz := OMA.X314c.hz_of (k := k) p hp R
    exact ⟨fun j => ⟨OMA.X314c.Z0 p hp2 hz a₁ b₁ c₁ d₁ j, OMA.X314c.ZP p hp2 hz a₁ b₁ c₁ d₁ j⟩,
      OMA.X314c.frob_mul p hp2 hz a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂,
      OMA.X314c.quot_mul p hp2 hz a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂,
      OMA.X314c.quot_inv p hp2 hz a₁ b₁ c₁ d₁ h₁,
      OMA.X314c.cocycle p hp2 hz a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ h₂⟩
