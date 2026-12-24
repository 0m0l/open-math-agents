import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @xdaybreakerx

/-!
# Reduction R1.H2.R1.H1.R1.H2.R1.H2.R1 of `KaplanskyUInvariant.u_invariant_values.variants.nine.R1.H2.R1.H1.R1.H2.R1.H2`

The parent is Izhboldin's Lemma 7.9(1) [Izhboldin 2001, §7]: over `E = K(x₀, …, x₈)` the
anisotropic ten-form `b` splits as `⟨c⟩ ⊥ w` with `w` not similar to `a` modulo `I^4(E)`.
We follow Izhboldin's proof with `t = c = b(x, 1)`:
* `E` is the function field over `K(c)` of the ten-form `⟨b₀, …, b₈, b₉ - c⟩`, and in the Witt
  ring of `E` the hyperplane `w` equals `ψ̃ = b ⊥ ⟨-c⟩`, since `⟨c, -c⟩` is hyperbolic;
* `H2` (Izhboldin's Corollary 7.7 with Corollary 4.5: `W/I^4` acquires no new relations over the
  function field of a form of dimension at least nine) moves a relation `a ∼ ψ̃ mod I^4` from `E`
  down to `K(c)`;
* `H1` (the residue computation in Izhboldin's proof of Lemma 7.9, with Pfister's theorem that an
  anisotropic ten-form is not in `I^3`) says no such relation exists over `K(t)`.
Proved here: the explicit orthogonal basis of the hyperplane `v^⊥`, `v = (x₀, …, x₈, 1)`, built
from partial sums `Sₖ = ∑_{i<k} bᵢ vᵢ²`, the hyperbolic-plane bookkeeping, the transcendence of
`c` over `K`, and `K(c) = K⟮c⟯`.
-/

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-- Izhboldin's claim in the proof of Lemma 7.9: over `K(t)`, the form `b ⊥ ⟨-t⟩` is not similar
to any nine-form from `K` modulo `I^4`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NeZero (2 : K)] (a : Fin 9 → K), (∀ i, a i ≠ 0) →
    ∀ b : Fin 10 → K, (∀ y : Fin 10 → K, (∑ j, b j * y j ^ 2) = 0 → y = 0) →
    ∀ (F : Type) [Field F] [Algebra K F] (t : F), Transcendental K t →
      IntermediateField.adjoin K {t} = ⊤ →
      ∀ lam : F, lam ≠ 0 → ∀ (n r s : ℕ) (cp : Fin n → F) (u : Fin n → Fin 4 → F),
        (∀ k, cp k ≠ 0) → (∀ k j, u k j ≠ 0) →
        ∀ e : ((Fin 9 → F) × (Fin 11 → F) × (Fin r → F × F)) ≃ₗ[F]
          ((Fin n → (Fin 4 → Bool) → F) × (Fin s → F × F)),
          ¬ ∀ x, (∑ i, algebraMap K F (a i) * (x.1 i) ^ 2) -
              lam * ((∑ j : Fin 10, algebraMap K F (b j) * (x.2.1 j.castSucc) ^ 2) -
                t * (x.2.1 (Fin.last 10)) ^ 2) + ∑ j, (x.2.2 j).1 * (x.2.2 j).2 =
            (∑ k, cp k * ∑ v : Fin 4 → Bool, (∏ j, if v j then u k j else 1) * ((e x).1 k v) ^ 2) +
              ∑ j, ((e x).2 j).1 * ((e x).2 j).2

/-- Izhboldin's Corollary 7.7 with Corollary 4.5, for `E = K(x₀, …, x₈)`, which is the function
field over `K(c)`, `c = b(x, 1)`, of the ten-form `⟨b₀, …, b₈, b₉ - c⟩`: similarity of `a` and
`b ⊥ ⟨-c⟩` modulo `I^4` descends from `E` to `K(c)`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NeZero (2 : K)] (a : Fin 9 → K) (b : Fin 10 → K),
    (∀ y : Fin 10 → K, (∑ j, b j * y j ^ 2) = 0 → y = 0) →
    let E := FractionRing (MvPolynomial (Fin 9) K)
    let c : E := algebraMap K E (b 9) + ∑ i : Fin 9, algebraMap K E (b i.castSucc) *
      (algebraMap (MvPolynomial (Fin 9) K) E (MvPolynomial.X i)) ^ 2
    let F := IntermediateField.adjoin K ({c} : Set E)
    let t : F := ⟨c, IntermediateField.mem_adjoin_simple_self K c⟩
    (∃ lam : E, lam ≠ 0 ∧ ∃ (n r s : ℕ) (cp : Fin n → E) (u : Fin n → Fin 4 → E),
      (∀ k, cp k ≠ 0) ∧ (∀ k j, u k j ≠ 0) ∧
      ∃ e : ((Fin 9 → E) × (Fin 11 → E) × (Fin r → E × E)) ≃ₗ[E]
          ((Fin n → (Fin 4 → Bool) → E) × (Fin s → E × E)),
        ∀ x, (∑ i, algebraMap K E (a i) * (x.1 i) ^ 2) -
            lam * ((∑ j : Fin 10, algebraMap K E (b j) * (x.2.1 j.castSucc) ^ 2) -
              c * (x.2.1 (Fin.last 10)) ^ 2) + ∑ j, (x.2.2 j).1 * (x.2.2 j).2 =
          (∑ k, cp k * ∑ v : Fin 4 → Bool, (∏ j, if v j then u k j else 1) * ((e x).1 k v) ^ 2) +
            ∑ j, ((e x).2 j).1 * ((e x).2 j).2) →
    ∃ lam : F, lam ≠ 0 ∧ ∃ (n r s : ℕ) (cp : Fin n → F) (u : Fin n → Fin 4 → F),
      (∀ k, cp k ≠ 0) ∧ (∀ k j, u k j ≠ 0) ∧
      ∃ e : ((Fin 9 → F) × (Fin 11 → F) × (Fin r → F × F)) ≃ₗ[F]
          ((Fin n → (Fin 4 → Bool) → F) × (Fin s → F × F)),
        ∀ x, (∑ i, algebraMap K F (a i) * (x.1 i) ^ 2) -
            lam * ((∑ j : Fin 10, algebraMap K F (b j) * (x.2.1 j.castSucc) ^ 2) -
              t * (x.2.1 (Fin.last 10)) ^ 2) + ∑ j, (x.2.2 j).1 * (x.2.2 j).2 =
          (∑ k, cp k * ∑ v : Fin 4 → Bool, (∏ j, if v j then u k j else 1) * ((e x).1 k v) ^ 2) +
            ∑ j, ((e x).2 j).1 * ((e x).2 j).2


section Glue

/-! ### An orthogonal basis of the hyperplane orthogonal to a vector -/

variable {E : Type*} [Field E]

/-- Partial sums `S k = ∑_{s < k} β s v s²`. -/
private def S (β v : Fin 10 → E) (k : ℕ) : E :=
  ∑ s : Fin 10, if s.val < k then β s * v s ^ 2 else 0

/-- The columns: `v` itself, and for `1 ≤ k ≤ 9` the vector
`(v₀, …, v_{k-1}, -S_k/(β_k v_k), 0, …, 0)`. -/
private def col (β v : Fin 10 → E) (k : Fin 10) (s : Fin 10) : E :=
  if k = 0 then v s
  else if s.val < k.val then v s
  else if s = k then -(S β v k.val) / (β k * v k)
  else 0

/-- Pairing a column `k ≥ 1` with any vector. -/
theorem pair_col (β v g : Fin 10 → E) (k : Fin 10) (hk : k ≠ 0) (hβ : β k ≠ 0) (hv : v k ≠ 0) :
    (∑ s, β s * col β v k s * g s) =
      (∑ s : Fin 10, if s.val < k.val then β s * v s * g s else 0) - S β v k.val / v k * g k := by
  classical
  have hsplit : ∀ s : Fin 10, β s * col β v k s * g s =
      (if s.val < k.val then β s * v s * g s else 0) +
        (if s = k then -(S β v k.val / v k * g k) else 0) := by
    intro s
    simp only [col, hk, if_false]
    by_cases h1 : s.val < k.val
    · have hne : s ≠ k := fun h => by subst h; exact lt_irrefl _ h1
      simp [h1, hne]
    · by_cases h2 : s = k
      · subst h2
        simp only [lt_irrefl, if_false, if_true]
        field_simp
        ring
      · simp [h1, h2]
  rw [Finset.sum_congr rfl (fun s _ => hsplit s), Finset.sum_add_distrib]
  simp [sub_eq_add_neg]

theorem sum_lt_eq_S (β v g : Fin 10 → E) (k : ℕ) (hg : ∀ s : Fin 10, s.val < k → g s = v s) :
    (∑ s : Fin 10, if s.val < k then β s * v s * g s else 0) = S β v k := by
  unfold S
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : s.val < k
  · simp [h, hg s h, pow_two, mul_assoc]
  · simp [h]

/-- Diagonal values of the Gram matrix of the columns. -/
private def D (β v : Fin 10 → E) (k : Fin 10) : E :=
  if k = 0 then S β v 10 else S β v k.val + S β v k.val ^ 2 / (β k * v k ^ 2)

theorem gram (β v : Fin 10 → E) (hβ : ∀ i, β i ≠ 0) (hv : ∀ i, v i ≠ 0) (j k : Fin 10) :
    (∑ s, β s * col β v j s * col β v k s) = if j = k then D β v j else 0 := by
  classical
  have col0 : ∀ s, col β v 0 s = v s := fun s => by simp [col]
  -- columns `k ≥ 1` agree with `v` below `k`
  have below : ∀ k : Fin 10, ∀ s : Fin 10, s.val < k.val → col β v k s = v s := by
    intro k s hs
    by_cases hk : k = 0
    · subst hk; exact col0 s
    · simp [col, hk, hs]
  have atk : ∀ k : Fin 10, k ≠ 0 → col β v k k = -(S β v k.val) / (β k * v k) := by
    intro k hk; simp [col, hk]
  by_cases hj : j = 0
  · subst hj
    by_cases hk : k = 0
    · subst hk
      simp only [col0, if_true, D]
      unfold S
      apply Finset.sum_congr rfl
      intro s _
      simp [s.isLt, pow_two, mul_assoc]
    · have h := pair_col β v v k hk (hβ k) (hv k)
      have h' : (∑ s, β s * col β v 0 s * col β v k s) = ∑ s, β s * col β v k s * v s := by
        apply Finset.sum_congr rfl; intro s _; rw [col0]; ring
      rw [h', h, sum_lt_eq_S β v v k.val (fun _ _ => rfl), if_neg (Ne.symm hk)]
      field_simp [hv k]
      ring
  · by_cases hk0 : k = 0
    · subst hk0
      have h := pair_col β v v j hj (hβ j) (hv j)
      have h' : (∑ s, β s * col β v j s * col β v 0 s) = ∑ s, β s * col β v j s * v s := by
        apply Finset.sum_congr rfl; intro s _; rw [col0]
      rw [h', h, sum_lt_eq_S β v v j.val (fun _ _ => rfl), if_neg hj]
      field_simp [hv j]
      ring
    have h := pair_col β v (col β v k) j hj (hβ j) (hv j)
    by_cases hjk : j = k
    · subst hjk
      rw [h, sum_lt_eq_S β v _ j.val (below j), atk j hj, if_pos rfl]
      simp only [D, hj, if_false]
      field_simp [hβ j, hv j]
      ring
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
      · rw [h, sum_lt_eq_S β v _ j.val (fun s hs => below k s (lt_trans hs hlt)),
          below k j hlt, if_neg hjk]
        field_simp [hv j]
        ring
      · have hk : k ≠ 0 := hk0
        have h2 := pair_col β v (col β v j) k hk (hβ k) (hv k)
        have hsym : (∑ s, β s * col β v j s * col β v k s) = ∑ s, β s * col β v k s * col β v j s := by
          apply Finset.sum_congr rfl; intro s _; ring
        rw [hsym, h2, sum_lt_eq_S β v _ k.val (fun s hs => below j s (lt_trans hs hgt)),
          below j k hgt, if_neg hjk]
        field_simp [hv k]
        ring


theorem form_of_gram {F ι σ : Type*} [CommRing F]
    [Fintype ι] [DecidableEq ι] [Fintype σ]
    (a : ι → F) (w : σ → F) (c : F) (M : σ → ι → F)
    (h : ∀ j k, (∑ s, w s * M s j * M s k) = if j = k then c * a j else 0)
    (x : ι → F) :
    (∑ s, w s * (∑ j, M s j * x j) ^ 2) = c * ∑ j, a j * (x j) ^ 2 := by
  classical
  calc
    _ = ∑ s, ∑ j, ∑ k, w s * M s j * M s k * (x j * x k) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = ∑ j, ∑ k, (∑ s, w s * M s j * M s k) * (x j * x k) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by
      simp only [h, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- The linear map with the columns as images of the standard basis. -/
private def colMap (β v : Fin 10 → E) : (Fin 10 → E) →ₗ[E] (Fin 10 → E) where
  toFun x s := ∑ j, col β v j s * x j
  map_add' x y := by funext s; simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    funext s; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring

theorem colMap_form (β v : Fin 10 → E) (hβ : ∀ i, β i ≠ 0) (hv : ∀ i, v i ≠ 0) (x : Fin 10 → E) :
    (∑ s, β s * (colMap β v x s) ^ 2) = ∑ j, D β v j * x j ^ 2 := by
  have := form_of_gram
    (D β v) β 1 (fun s j => col β v j s) (fun j k => by rw [gram β v hβ hv j k]; simp) x
  simpa [colMap] using this

theorem colMap_pair (β v : Fin 10 → E) (hβ : ∀ i, β i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (x : Fin 10 → E) (k : Fin 10) :
    (∑ s, β s * colMap β v x s * col β v k s) = D β v k * x k := by
  classical
  simp only [colMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ j, (∑ s, β s * (col β v j s * x j) * col β v k s) =
      x j * (∑ s, β s * col β v j s * col β v k s) := by
    intro j; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring
  simp only [this, gram β v hβ hv, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem colMap_injective (β v : Fin 10 → E) (hβ : ∀ i, β i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hD : ∀ k, D β v k ≠ 0) : Function.Injective (colMap β v) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  funext k
  have h := colMap_pair β v hβ hv x k
  rw [hx] at h
  simp only [Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (hD k)

theorem S_succ (β v : Fin 10 → E) (k : Fin 10) : S β v (k.val + 1) = S β v k.val + β k * v k ^ 2 := by
  classical
  unfold S
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  simp only [lt_irrefl, if_false, zero_add, Nat.lt_succ_self, if_true]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  have hne : s ≠ k := Finset.ne_of_mem_erase hs
  have : s.val < k.val + 1 ↔ s.val < k.val := by
    constructor
    · intro h; rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
      · exact h
      · exact absurd (Fin.ext h) hne
    · intro h; exact Nat.lt_succ_of_lt h
  simp only [this]

theorem S_ne_zero (β v : Fin 10 → E) (hv : ∀ i, v i ≠ 0)
    (hβ : ∀ y : Fin 10 → E, (∑ j, β j * y j ^ 2) = 0 → y = 0) (k : ℕ) (hk : 1 ≤ k) :
    S β v k ≠ 0 := by
  intro h0
  have := hβ (fun s => if s.val < k then v s else 0) (by
    unfold S at h0
    convert h0 using 1
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : s.val < k <;> simp [h])
  have h1 := congrFun this 0
  simp only [Fin.val_zero, Pi.zero_apply] at h1
  rw [if_pos (by omega)] at h1
  exact hv 0 h1

theorem D_ne_zero (β v : Fin 10 → E) (hv : ∀ i, v i ≠ 0) (hβ0 : ∀ i, β i ≠ 0)
    (hβ : ∀ y : Fin 10 → E, (∑ j, β j * y j ^ 2) = 0 → y = 0) (k : Fin 10) : D β v k ≠ 0 := by
  unfold D
  split_ifs with hk
  · exact S_ne_zero β v hv hβ 10 (by norm_num)
  · have hk1 : 1 ≤ k.val := by
      rcases Nat.eq_zero_or_pos k.val with h | h
      · exact absurd (Fin.ext h) hk
      · exact h
    have hS := S_ne_zero β v hv hβ k.val hk1
    have hS' := S_ne_zero β v hv hβ (k.val + 1) (by omega)
    rw [S_succ] at hS'
    have hden : β k * v k ^ 2 ≠ 0 := mul_ne_zero (hβ0 k) (pow_ne_zero _ (hv k))
    have hβk := hβ0 k
    have hvk := hv k
    rw [show S β v k.val + S β v k.val ^ 2 / (β k * v k ^ 2) =
      S β v k.val * (S β v k.val + β k * v k ^ 2) / (β k * v k ^ 2) by field_simp; ring]
    exact div_ne_zero (mul_ne_zero hS (by rwa [add_comm] at hS' ⊢)) hden

/-- The hyperplane orthogonal to `v` in a diagonal anisotropic ten-form is diagonal. -/
theorem hyperplane_split (β v : Fin 10 → E) (hv : ∀ i, v i ≠ 0) (hβ0 : ∀ i, β i ≠ 0)
    (hβ : ∀ y : Fin 10 → E, (∑ j, β j * y j ^ 2) = 0 → y = 0) :
    ∃ (w : Fin 9 → E) (T : (Fin 10 → E) ≃ₗ[E] (Fin 10 → E)),
      (∀ i, w i ≠ 0) ∧
      (∀ x : Fin 9 → E, (∑ i, w i * x i ^ 2) = 0 → x = 0) ∧
      (∀ x : Fin 10 → E, (∑ j, β j * (T x j) ^ 2) =
        (∑ j, β j * v j ^ 2) * (x 0) ^ 2 + ∑ i : Fin 9, w i * (x i.succ) ^ 2) := by
  have hD := D_ne_zero β v hv hβ0 hβ
  let T := LinearEquiv.ofInjectiveEndo (colMap β v) (colMap_injective β v hβ0 hv hD)
  have hTx : ∀ x, T x = colMap β v x := fun x => rfl
  have hS10 : D β v 0 = ∑ j, β j * v j ^ 2 := by
    simp only [D, if_true, S]
    apply Finset.sum_congr rfl; intro s _; simp [s.isLt]
  have hform : ∀ x : Fin 10 → E, (∑ j, β j * (T x j) ^ 2) =
      (∑ j, β j * v j ^ 2) * (x 0) ^ 2 + ∑ i : Fin 9, D β v i.succ * (x i.succ) ^ 2 := by
    intro x
    rw [hTx, colMap_form β v hβ0 hv x, Fin.sum_univ_succ, hS10]
  refine ⟨fun i => D β v i.succ, T, fun i => hD _, ?_, hform⟩
  intro y hy
  have h0 : T (Fin.cons 0 y) = 0 := by
    apply hβ
    rw [hform]
    simpa using hy
  have := T.injective (h0.trans (map_zero T).symm)
  funext i
  have := congrFun this i.succ
  simpa using this

/-- An `I^4` relation between `a` and a hyperplane `w` of `β = ⟨c⟩ ⊥ w` gives one between
`a` and `β ⊥ ⟨-c⟩`, after adding the hyperbolic plane `⟨c, -c⟩`. -/
theorem add_hyperbolic [NeZero (2 : E)] (a : Fin 9 → E) (β : Fin 10 → E) (c lam : E)
    (hc : c ≠ 0) (hlam : lam ≠ 0) (w : Fin 9 → E) (T : (Fin 10 → E) ≃ₗ[E] (Fin 10 → E))
    (hT : ∀ x, (∑ j, β j * (T x j) ^ 2) = c * (x 0) ^ 2 + ∑ i : Fin 9, w i * (x i.succ) ^ 2)
    {n r s : ℕ} (cp : Fin n → E) (u : Fin n → Fin 4 → E)
    (e : ((Fin 9 → E) × (Fin 9 → E) × (Fin r → E × E)) ≃ₗ[E]
      ((Fin n → (Fin 4 → Bool) → E) × (Fin s → E × E)))
    (he : ∀ x, (∑ i, a i * (x.1 i) ^ 2) - lam * (∑ i, w i * (x.2.1 i) ^ 2) +
        ∑ j, (x.2.2 j).1 * (x.2.2 j).2 =
      (∑ k, cp k * ∑ v : Fin 4 → Bool, (∏ j, if v j then u k j else 1) * ((e x).1 k v) ^ 2) +
        ∑ j, ((e x).2 j).1 * ((e x).2 j).2) :
    ∃ e' : ((Fin 9 → E) × (Fin 11 → E) × (Fin r → E × E)) ≃ₗ[E]
        ((Fin n → (Fin 4 → Bool) → E) × (Fin (s + 1) → E × E)),
      ∀ x, (∑ i, a i * (x.1 i) ^ 2) -
          lam * ((∑ j : Fin 10, β j * (x.2.1 j.castSucc) ^ 2) - c * (x.2.1 (Fin.last 10)) ^ 2) +
          ∑ j, (x.2.2 j).1 * (x.2.2 j).2 =
        (∑ k, cp k * ∑ v : Fin 4 → Bool, (∏ j, if v j then u k j else 1) * ((e' x).1 k v) ^ 2) +
          ∑ j, ((e' x).2 j).1 * ((e' x).2 j).2 := by
  classical
  let Z : (Fin 11 → E) →ₗ[E] (Fin 10 → E) :=
    T.symm.toLinearMap ∘ₗ LinearMap.funLeft E E Fin.castSucc
  let core : ((Fin 9 → E) × (Fin 11 → E) × (Fin r → E × E)) →ₗ[E]
      ((Fin 9 → E) × (Fin 9 → E) × (Fin r → E × E)) :=
    LinearMap.prod (LinearMap.fst _ _ _)
      (LinearMap.prod (LinearMap.funLeft E E Fin.succ ∘ₗ Z ∘ₗ LinearMap.fst _ _ _ ∘ₗ LinearMap.snd _ _ _)
        (LinearMap.snd _ _ _ ∘ₗ LinearMap.snd _ _ _))
  let last : ((Fin 9 → E) × (Fin 11 → E) × (Fin r → E × E)) →ₗ[E] E × E :=
    LinearMap.prod
      ((-(lam * c)) • ((LinearMap.proj 0 ∘ₗ Z - LinearMap.proj (Fin.last 10)) ∘ₗ
        LinearMap.fst _ _ _ ∘ₗ LinearMap.snd _ _ _))
      ((LinearMap.proj 0 ∘ₗ Z + LinearMap.proj (Fin.last 10)) ∘ₗ
        LinearMap.fst _ _ _ ∘ₗ LinearMap.snd _ _ _)
  let snocL : ((E × E) × (Fin s → E × E)) →ₗ[E] (Fin (s + 1) → E × E) :=
    { toFun := fun p => Fin.snoc (α := fun _ => E × E) p.2 p.1
      map_add' := fun p q => by
        funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      map_smul' := fun a p => by
        funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp }
  let Φ : ((Fin 9 → E) × (Fin 11 → E) × (Fin r → E × E)) →ₗ[E]
      ((Fin n → (Fin 4 → Bool) → E) × (Fin (s + 1) → E × E)) :=
    LinearMap.prod (LinearMap.fst _ _ _ ∘ₗ e.toLinearMap ∘ₗ core)
      (snocL ∘ₗ LinearMap.prod last (LinearMap.snd _ _ _ ∘ₗ e.toLinearMap ∘ₗ core))
  have hΦ1 : ∀ X, (Φ X).1 = (e (core X)).1 := fun X => rfl
  have hΦ2 : ∀ X, (Φ X).2 = Fin.snoc (α := fun _ => E × E) (e (core X)).2 (last X) :=
    fun X => rfl
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X hX
    have h1 : (e (core X)).1 = 0 := by rw [← hΦ1, hX]; rfl
    have h2 : Fin.snoc (α := fun _ => E × E) (e (core X)).2 (last X) = 0 := by
      rw [← hΦ2, hX]; rfl
    have h2a : (e (core X)).2 = 0 := by
      funext j; have := congrFun h2 j.castSucc; simpa using this
    have h2b : last X = 0 := by have := congrFun h2 (Fin.last s); simpa using this
    have hcore : core X = 0 := e.injective (by rw [map_zero]; exact Prod.ext h1 h2a)
    have hx1 : X.1 = 0 := congrArg Prod.fst hcore
    have hzs : (fun i : Fin 9 => Z X.2.1 i.succ) = 0 := congrArg (fun p => p.2.1) hcore
    have hx3 : X.2.2 = 0 := congrArg (fun p => p.2.2) hcore
    have hl1 : -(lam * c) * (Z X.2.1 0 - X.2.1 (Fin.last 10)) = 0 := by
      have := congrArg Prod.fst h2b; simpa [last] using this
    have hl2 : Z X.2.1 0 + X.2.1 (Fin.last 10) = 0 := by
      have := congrArg Prod.snd h2b; simpa [last] using this
    have hd : Z X.2.1 0 - X.2.1 (Fin.last 10) = 0 :=
      (mul_eq_zero.mp hl1).resolve_left (neg_ne_zero.mpr (mul_ne_zero hlam hc))
    have hz0 : Z X.2.1 0 = 0 := by
      have h2' : (2 : E) * Z X.2.1 0 = 0 := by linear_combination hd + hl2
      exact (mul_eq_zero.mp h2').resolve_left (NeZero.ne 2)
    have hlast : X.2.1 (Fin.last 10) = 0 := by linear_combination hl2 - hz0
    have hZ : Z X.2.1 = 0 := by
      funext i; refine Fin.cases ?_ (fun j => ?_) i
      · exact hz0
      · exact congrFun hzs j
    have hinit : (fun j : Fin 10 => X.2.1 j.castSucc) = 0 := by
      have : T.symm (fun j : Fin 10 => X.2.1 j.castSucc) = 0 := hZ
      simpa using congrArg T this
    have hx2 : X.2.1 = 0 := by
      funext i; refine Fin.lastCases ?_ (fun j => ?_) i
      · exact hlast
      · exact congrFun hinit j
    exact Prod.ext hx1 (Prod.ext hx2 hx3)
  have hdim : Module.finrank E ((Fin 9 → E) × (Fin 11 → E) × (Fin r → E × E)) =
      Module.finrank E ((Fin n → (Fin 4 → Bool) → E) × (Fin (s + 1) → E × E)) := by
    have h := e.finrank_eq
    simp only [Module.finrank_prod, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Module.finrank_self,
      Fintype.card_fun, Fintype.card_bool] at h ⊢
    omega
  refine ⟨LinearMap.linearEquivOfInjective Φ hinj hdim, fun X => ?_⟩
  rw [LinearMap.linearEquivOfInjective_apply, hΦ1, hΦ2]
  have hs1 : ∀ j : Fin s, (Fin.snoc (α := fun _ => E × E) (e (core X)).2 (last X)) j.castSucc =
      (e (core X)).2 j := fun j => Fin.snoc_castSucc (α := fun _ => E × E) _ _ _
  have hs2 : (Fin.snoc (α := fun _ => E × E) (e (core X)).2 (last X)) (Fin.last s) = last X :=
    Fin.snoc_last (α := fun _ => E × E) _ _
  rw [Fin.sum_univ_castSucc (n := s)]
  simp only [hs1, hs2]
  have hcoreX := he (core X)
  have hTZ : (∑ j : Fin 10, β j * (X.2.1 j.castSucc) ^ 2) =
      c * (Z X.2.1 0) ^ 2 + ∑ i : Fin 9, w i * (Z X.2.1 i.succ) ^ 2 := by
    rw [← hT]
    have : T (Z X.2.1) = fun j : Fin 10 => X.2.1 j.castSucc := by simp [Z]; rfl
    rw [this]
  rw [hTZ]
  have hc1 : (core X).1 = X.1 := rfl
  have hc2 : (core X).2.1 = fun i => Z X.2.1 i.succ := rfl
  have hc3 : (core X).2.2 = X.2.2 := rfl
  rw [hc1, hc2, hc3] at hcoreX
  have hl : last X = (-(lam * c) * (Z X.2.1 0 - X.2.1 (Fin.last 10)),
      Z X.2.1 0 + X.2.1 (Fin.last 10)) := by simp [last]
  rw [hl]
  dsimp only
  linear_combination hcoreX


end Glue



/-- A nonconstant polynomial `b₉ + ∑ bᵢ Xᵢ²` is transcendental over the coefficients. -/
theorem transcendental_quadric_value {K : Type*} [Field K] (b : Fin 10 → K) (hb0 : b 0 ≠ 0) :
    Transcendental K (MvPolynomial.C (b 9) + ∑ i : Fin 9, MvPolynomial.C (b i.castSucc) *
      (MvPolynomial.X i : MvPolynomial (Fin 9) K) ^ 2) := by
  classical
  let φ : MvPolynomial (Fin 9) K →ₐ[K] Polynomial K :=
    MvPolynomial.aeval (fun i => if i = 0 then Polynomial.X else 0)
  have hφ : φ (MvPolynomial.C (b 9) + ∑ i : Fin 9, MvPolynomial.C (b i.castSucc) *
      (MvPolynomial.X i : MvPolynomial (Fin 9) K) ^ 2) =
      Polynomial.aeval (Polynomial.X : Polynomial K)
        (Polynomial.C (b 0) * Polynomial.X ^ 2 + Polynomial.C (b 9)) := by
    simp [φ, Fin.sum_univ_succ, add_comm]
  have hdeg : (Polynomial.C (b 0) * Polynomial.X ^ 2 + Polynomial.C (b 9)).natDegree ≠ 0 := by
    rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X_pow 2 _ hb0]
    norm_num
  have hne : (Polynomial.C (b 0) * Polynomial.X ^ 2 + Polynomial.C (b 9)) ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hdeg; exact hdeg rfl
  have ht := (Polynomial.transcendental_X K).aeval _ hdeg
    (mem_nonZeroDivisors_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hne))
  intro halg
  apply ht
  rw [← hφ]
  exact halg.algHom φ

theorem main : H1 → H2 →
    OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro hH1 hH2
  intro K _ _ a ha haniso hcl b hb
  classical
  let R := MvPolynomial (Fin 9) K
  let E := FractionRing R
  have hInf : Infinite K :=
    OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R1_H1_R1_H2_R1.infinite_of_anisotropic
      (by simp) b hb
  have hbne : ∀ j, b j ≠ 0 := fun j h0 => by
    have h := hb (Pi.single j 1) (by
      rw [Finset.sum_eq_single j]
      · simp [h0]
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro hj; exact absurd (Finset.mem_univ j) hj)
    have h1 := congrFun h j; simp at h1
  let x : Fin 9 → E := fun i => algebraMap R E (MvPolynomial.X i)
  let v : Fin 10 → E := Fin.snoc (α := fun _ => E) x 1
  let β : Fin 10 → E := fun j => algebraMap K E (b j)
  have hx : ∀ i, x i ≠ 0 := fun i => by
    intro h
    have := IsFractionRing.injective R E (h.trans (map_zero _).symm)
    exact MvPolynomial.X_ne_zero i this
  have hv_cs : ∀ i : Fin 9, v i.castSucc = x i := fun i => Fin.snoc_castSucc (α := fun _ => E) _ _ _
  have hv_last : v (Fin.last 9) = 1 := Fin.snoc_last (α := fun _ => E) _ _
  have hv : ∀ i, v i ≠ 0 := by
    intro i; refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [hv_last]; exact one_ne_zero
    · rw [hv_cs]; exact hx j
  have hβ0 : ∀ j, β j ≠ 0 := fun j =>
    (map_ne_zero_iff _ (algebraMap K E).injective).mpr (hbne j)
  have hCE : ∀ k : K, algebraMap R E (MvPolynomial.C k) = algebraMap K E k := fun k => by
    rw [IsScalarTower.algebraMap_apply K R E, MvPolynomial.algebraMap_eq]
  have hβ : ∀ y : Fin 10 → E, (∑ j, β j * y j ^ 2) = 0 → y = 0 := by
    intro y hy
    have hy' : (∑ j, algebraMap R E (MvPolynomial.C (b j)) * y j ^ 2) = 0 := by
      rw [← hy]
      exact Finset.sum_congr rfl (fun j _ => by rw [hCE])
    exact OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R1_H1_R1_H2_R1.anisotropic_fractionRing_mvPolynomial
      (J := Fin 9) (E := E) b hb y hy'
  obtain ⟨w, T, hw, hwan, hT⟩ := hyperplane_split β v hv hβ0 hβ
  let c2 : E := algebraMap K E (b 9) + ∑ i : Fin 9, algebraMap K E (b i.castSucc) *
      (algebraMap R E (MvPolynomial.X i)) ^ 2
  have hcv : (∑ j, β j * v j ^ 2) = c2 := by
    rw [Fin.sum_univ_castSucc]
    simp only [hv_cs, hv_last, one_pow, mul_one]
    rw [add_comm]
    rfl
  refine ⟨c2, w, T, hw, hwan, fun y => by rw [hT y, hcv], ?_⟩
  intro lam hlam n r s cp u hcp hu e he
  have hc0 : c2 ≠ 0 := by
    rw [← hcv]
    intro h0
    have := congrFun (hβ v h0) (Fin.last 9)
    exact hv _ this
  have : NeZero (2 : E) := ⟨by
    have h2 : (2 : E) = algebraMap K E 2 := (map_ofNat (algebraMap K E) 2).symm
    rw [h2]
    exact (map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).mpr (NeZero.ne (2 : K))⟩
  have hT' : ∀ y, (∑ j, β j * (T y j) ^ 2) = c2 * (y 0) ^ 2 + ∑ i : Fin 9, w i * (y i.succ) ^ 2 :=
    fun y => by rw [hT y, hcv]
  obtain ⟨e', he'⟩ := add_hyperbolic (fun i => algebraMap K E (a i)) β c2 lam hc0 hlam w T hT'
    cp u e he
  have hdesc := hH2 K a b hb ⟨lam, hlam, n, r, s + 1, cp, u, hcp, hu, e', he'⟩
  obtain ⟨lam', hlam', n', r', s', cp', u', hcp', hu', e'', he''⟩ := hdesc
  let F := IntermediateField.adjoin K ({c2} : Set E)
  let t : F := ⟨c2, IntermediateField.mem_adjoin_simple_self K c2⟩
  have htr : Transcendental K t := by
    rw [← transcendental_algebraMap_iff (algebraMap F E).injective]
    change Transcendental K c2
    have hpoly : c2 = algebraMap R E (MvPolynomial.C (b 9) + ∑ i : Fin 9,
        MvPolynomial.C (b i.castSucc) * (MvPolynomial.X i : R) ^ 2) := by
      simp [c2, hCE]
    rw [hpoly, transcendental_algebraMap_iff (IsFractionRing.injective R E)]
    exact transcendental_quadric_value b (hbne 0)
  have hgen : IntermediateField.adjoin K {t} = ⊤ := by
    apply IntermediateField.map_injective F.val
    rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val,
      Set.image_singleton]
    rfl
  exact hH1 K a ha b hb F t htr hgen lam' hlam' n' r' s' cp' u' hcp' hu' e'' he''


end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R1_H1_R1_H2_R1_H2_R1
