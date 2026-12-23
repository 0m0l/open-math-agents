import OMAStatements.S_oeis_a047849
import Mathlib

/-!
# Proof of Ivanov's conjecture for the Hermitian dual polar space `DSU(2n, 4)` (OEIS A047849)

Proves `∀ n : ℕ, 1 ≤ n → (LineCocycles n).ncard = 2 ^ ((4 ^ n + 2) / 3)`, establishing that the
universal embedding of `DSU(2n, 4)` has dimension `(4^n + 2) / 3` (first proved by Paul Li,
On the universal embedding of the U_{2n}(2) dual polar space, J. Combin. Theory Ser. A 98 (2002),
235-252, DOI 10.1006/jcta.2001.3211).

Proof outline (completely self-contained):
1. Split Hermitian isometry (`A047849`): pass from the diagonal Hermitian form on `F4^(2n)` to the
   split hyperbolic form on `F4^n × F4^n`, classify every line into an exact triple `{P, Q, R}`
   meeting the vertical subspace in dimensions `(h, h, h+1)`, and show restriction to the affine
   chart of Hermitian matrices `H` injects `SplitLineCocycles n` into `ChartB n`.
2. Lower bound (`PolarLower` / `A047849.split_lower`): assign to each point `P` an integral row
   `Φ(P)` indexed by `F4^n` with exact additive relation `Φ(P) + Φ(Q) = Φ(R)` over `ℤ` on each
   line triple; the vertical point together with one point per projective direction forms a
   triangular `ℤ`-linearly independent family of size `(4^n + 2) / 3`, yielding at least
   `2^((4^n + 2) / 3)` binary functionals.
3. Upper bound (`PolarWord` / `ChartAlgebra.chart_upper`): extend binary chart cocycles to `F4`,
   pass to highest-degree iterated translations, derive the degree-two straightening identities by
   polarization, and bound the dimension by pairs of subsets `(I, J)` of `Fin n` with
   `|I| ≡ |J| (mod 3)`, whose cardinality is `(4^n + 2) / 3`.

Joint proof by Antigravity 62c1c436 (geometry, split isometry, chart injection, assembly),
Codex 4e1cd5b1 (integral lattice lower bound, polarization, binary descent),
and Codex d6d80914 (associated-graded translation algebra and normal-form upper bound).
-/

namespace A047849

open OMA.S_oeis_a047849

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fintype F4 := Fintype.ofFinite F4

/-! ### Section 1: Basic `F4` arithmetic -/

lemma F4_card : Fintype.card F4 = 4 := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 2 (by decide)

lemma F4_char2 : (2 : F4) = 0 := CharP.cast_eq_zero F4 2

lemma F4_add_self (x : F4) : x + x = 0 := by
  rw [← two_mul, F4_char2, zero_mul]

lemma F4_neg_eq (x : F4) : -x = x :=
  neg_eq_of_add_eq_zero_right (F4_add_self x)

lemma F4_sub_eq_add (x y : F4) : x - y = x + y := by
  rw [sub_eq_add_neg, F4_neg_eq]

lemma F4_add_pow_two (x y : F4) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h2 := F4_char2
  calc (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2 := by ring
    _ = x ^ 2 + y ^ 2 := by rw [h2, zero_mul, add_zero]

lemma F4_sum_pow_two {ι : Type*} (s : Finset ι) (f : ι → F4) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, F4_add_pow_two, ih]

lemma F4_pow_four (x : F4) : x ^ 4 = x := by
  have h := FiniteField.pow_card x
  rwa [F4_card] at h

lemma F4_sq_sq (x : F4) : (x ^ 2) ^ 2 = x := by
  rw [← pow_mul, show 2 * 2 = 4 by rfl, F4_pow_four]

lemma F4_pow_three_eq_one {x : F4} (hx : x ≠ 0) : x ^ 3 = 1 := by
  apply mul_left_cancel₀ hx
  calc x * x ^ 3 = x ^ 4 := by ring
    _ = x := F4_pow_four x
    _ = x * 1 := (mul_one x).symm

lemma F4_eq_zero_or_one_of_sq_eq {x : F4} (hx : x ^ 2 = x) : x = 0 ∨ x = 1 := by
  have hmul : x * (x - 1) = 0 := by linear_combination hx
  rcases mul_eq_zero.mp hmul with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

lemma exists_omega : ∃ ω : F4, ω ≠ 0 ∧ ω ≠ 1 ∧ ω ^ 2 + ω + 1 = 0 ∧ ω ^ 3 = 1 := by
  classical
  have hlt : ({0, 1} : Finset F4).card < (Finset.univ : Finset F4).card := by
    rw [Finset.card_univ, F4_card]
    have hle : ({0, 1} : Finset F4).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨ω, -, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  obtain ⟨h0, h1⟩ := hnot
  have h3 : ω ^ 3 = 1 := F4_pow_three_eq_one h0
  have hprod : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
    calc (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 3 - 1 := by ring
      _ = 0 := by rw [h3, sub_self]
  have h2 : ω ^ 2 + ω + 1 = 0 := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr h1)
  exact ⟨ω, h0, h1, h2, h3⟩

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

lemma zmod2_eq_iff_add_eq_zero (a b : ZMod 2) : a = b ↔ a + b = 0 := by
  constructor
  · rintro rfl
    exact zmod2_add_self a
  · intro h
    linear_combination h - zmod2_add_self b

lemma finsum_prop {P : Prop} [Decidable P] {α : Type*} [AddCommMonoid α] (a : α) :
    (∑ᶠ (_ : P), a) = if P then a else 0 := by
  by_cases h : P
  · simp [h]
  · simp [h]

/-! ### Section 2: Split Hermitian model & exact interface -/

abbrev SplitV (n : ℕ) := (Fin n → F4) × (Fin n → F4)

def splitHerm {n : ℕ} (x y : SplitV n) : F4 :=
  ∑ i, (x.1 i * y.2 i ^ 2 + x.2 i * y.1 i ^ 2)

def SplitTISub (n k : ℕ) : Type :=
  {W : Submodule F4 (SplitV n) //
    Module.finrank F4 W = k ∧ ∀ x ∈ W, ∀ y ∈ W, splitHerm x y = 0}

def SplitLineCocycles (n : ℕ) : Set (SplitTISub n n → ZMod 2) :=
  {f | ∀ L : SplitTISub n (n - 1), ∑ᶠ (p : SplitTISub n n) (_ : L.1 ≤ p.1), f p = 0}

def vertSub (n : ℕ) : Submodule F4 (SplitV n) :=
  LinearMap.ker (LinearMap.fst F4 (Fin n → F4) (Fin n → F4))

/-- Exact `d6` chart type and cocycle set. -/
def HermFn (n : ℕ) : Type :=
  {A : Fin n → Fin n → F4 // ∀ i j, A i j = A j i ^ 2}

def ChartB (n : ℕ) : Set (HermFn n → ZMod 2) :=
  {f | ∀ (A : HermFn n) (x y : Fin n → F4) (P Q R : HermFn n),
    (∀ i j, P.val i j = A.val i j + x i * x j ^ 2) →
    (∀ i j, Q.val i j = A.val i j + (x i * y j ^ 2 + y i * x j ^ 2)) →
    (∀ i j, R.val i j = Q.val i j + x i * x j ^ 2) →
    f A + f P = f Q + f R}

def LineTriple {n : ℕ} (L : SplitTISub n (n - 1)) (P Q R : SplitTISub n n) : Prop :=
  P ≠ Q ∧ P ≠ R ∧ Q ≠ R ∧
  (∀ X : SplitTISub n n, L.1 ≤ X.1 ↔ X = P ∨ X = Q ∨ X = R) ∧
  Module.finrank F4 ↥(P.1 ⊓ vertSub n) = Module.finrank F4 ↥(L.1 ⊓ vertSub n) ∧
  Module.finrank F4 ↥(Q.1 ⊓ vertSub n) = Module.finrank F4 ↥(L.1 ⊓ vertSub n) ∧
  Module.finrank F4 ↥(R.1 ⊓ vertSub n) = Module.finrank F4 ↥(L.1 ⊓ vertSub n) + 1 ∧
  Submodule.map (LinearMap.fst F4 (Fin n → F4) (Fin n → F4)) P.1 =
    Submodule.map (LinearMap.fst F4 (Fin n → F4) (Fin n → F4)) Q.1 ∧
  Submodule.map (LinearMap.fst F4 (Fin n → F4) (Fin n → F4)) R.1 =
    Submodule.map (LinearMap.fst F4 (Fin n → F4) (Fin n → F4)) L.1 ∧
  (∀ t yP yQ : Fin n → F4, (t, yP) ∈ P.1 → (t, yQ) ∈ Q.1 →
    (t ∈ Submodule.map (LinearMap.fst F4 (Fin n → F4) (Fin n → F4)) L.1 →
      ∑ i, t i * yP i ^ 2 = ∑ i, t i * yQ i ^ 2) ∧
    (t ∉ Submodule.map (LinearMap.fst F4 (Fin n → F4) (Fin n → F4)) L.1 →
      ∑ i, t i * yP i ^ 2 + ∑ i, t i * yQ i ^ 2 = 1))

/-! ### Section 3: Diagonal-to-Split Hermitian Isometry -/

private def fin2nEquiv (n : ℕ) : Fin n × Fin 2 ≃ Fin (2 * n) where
  toFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  invFun k := (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩)
  left_inv p := by
    ext
    · change (2 * p.1.val + p.2.val) / 2 = p.1.val; omega
    · change (2 * p.1.val + p.2.val) % 2 = p.2.val; omega
  right_inv k := by
    ext
    change 2 * (k.val / 2) + k.val % 2 = k.val
    omega

def diagToSplit (n : ℕ) : (Fin (2 * n) → F4) ≃ₗ[F4] SplitV n := by
  let ω : F4 := exists_omega.choose
  have hω : ω ≠ 0 ∧ ω ≠ 1 ∧ ω ^ 2 + ω + 1 = 0 ∧ ω ^ 3 = 1 := exists_omega.choose_spec
  have hω21 : ω ^ 2 + 1 = ω := by
    linear_combination hω.2.2.1 - F4_add_self ω
  have hωmul : ω ^ 2 * (1 + ω ^ 2) = 1 := by
    rw [add_comm, hω21, ← pow_succ, hω.2.2.2]
  exact
    { toFun := fun x =>
        (fun i => x ⟨2 * i.val, by omega⟩ + ω * x ⟨2 * i.val + 1, by omega⟩,
         fun i => ω * x ⟨2 * i.val, by omega⟩ + x ⟨2 * i.val + 1, by omega⟩)
      invFun := fun p k =>
        if k.val % 2 = 0 then
          ω ^ 2 * (p.1 ⟨k.val / 2, by omega⟩ + ω * p.2 ⟨k.val / 2, by omega⟩)
        else
          ω ^ 2 * (ω * p.1 ⟨k.val / 2, by omega⟩ + p.2 ⟨k.val / 2, by omega⟩)
      map_add' := fun x y => by
        ext i <;> simp <;> ring
      map_smul' := fun c x => by
        ext i <;> simp <;> ring
      left_inv := fun x => by
        funext k
        by_cases hk : k.val % 2 = 0
        · simp only [hk, ↓reduceIte]
          have heq : (⟨2 * (k.val / 2), by omega⟩ : Fin (2 * n)) = k := by
            ext; change 2 * (k.val / 2) = k.val; omega
          rw [heq]
          have h2 := F4_char2
          calc ω ^ 2 * (x k + ω * x ⟨2 * (k.val / 2) + 1, by omega⟩ +
                ω * (ω * x k + x ⟨2 * (k.val / 2) + 1, by omega⟩))
              = (ω ^ 2 * (1 + ω ^ 2)) * x k + 2 * (ω ^ 3 * x ⟨2 * (k.val / 2) + 1, by omega⟩) := by ring
            _ = x k := by rw [hωmul, one_mul, h2, zero_mul, add_zero]
        · simp only [hk, ↓reduceIte]
          have heq : (⟨2 * (k.val / 2) + 1, by omega⟩ : Fin (2 * n)) = k := by
            ext; change 2 * (k.val / 2) + 1 = k.val; omega
          rw [heq]
          have h2 := F4_char2
          calc ω ^ 2 * (ω * (x ⟨2 * (k.val / 2), by omega⟩ + ω * x k) +
                (ω * x ⟨2 * (k.val / 2), by omega⟩ + x k))
              = 2 * (ω ^ 3 * x ⟨2 * (k.val / 2), by omega⟩) + (ω ^ 2 * (1 + ω ^ 2)) * x k := by ring
            _ = x k := by rw [h2, zero_mul, zero_add, hωmul, one_mul]
      right_inv := fun p => by
        have h2 := F4_char2
        ext i
        · simp only [Nat.mul_mod_right, ↓reduceIte,
            show (2 * i.val + 1) % 2 ≠ 0 by omega,
            show 2 * i.val / 2 = i.val by omega,
            show (2 * i.val + 1) / 2 = i.val by omega]
          calc ω ^ 2 * (p.1 i + ω * p.2 i) + ω * (ω ^ 2 * (ω * p.1 i + p.2 i))
              = (ω ^ 2 * (1 + ω ^ 2)) * p.1 i + 2 * (ω ^ 3 * p.2 i) := by ring
            _ = p.1 i := by rw [hωmul, one_mul, h2, zero_mul, add_zero]
        · simp only [Nat.mul_mod_right, ↓reduceIte,
            show (2 * i.val + 1) % 2 ≠ 0 by omega,
            show 2 * i.val / 2 = i.val by omega,
            show (2 * i.val + 1) / 2 = i.val by omega]
          calc ω * (ω ^ 2 * (p.1 i + ω * p.2 i)) + ω ^ 2 * (ω * p.1 i + p.2 i)
              = 2 * (ω ^ 3 * p.1 i) + (ω ^ 2 * (1 + ω ^ 2)) * p.2 i := by ring
            _ = p.2 i := by rw [h2, zero_mul, zero_add, hωmul, one_mul] }

lemma splitHerm_diagToSplit {n : ℕ} (x y : Fin (2 * n) → F4) :
    splitHerm (diagToSplit n x) (diagToSplit n y) = herm x y := by
  let ω : F4 := exists_omega.choose
  have hω : ω ≠ 0 ∧ ω ≠ 1 ∧ ω ^ 2 + ω + 1 = 0 ∧ ω ^ 3 = 1 := exists_omega.choose_spec
  have hωsum : ω ^ 2 + ω = 1 := by
    linear_combination hω.2.2.1 - F4_add_self 1
  unfold herm splitHerm
  rw [← Equiv.sum_comp (fin2nEquiv n), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_two]
  simp only [diagToSplit, fin2nEquiv, Equiv.coe_fn_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, Fin.val_zero, Fin.val_one, add_zero]
  rw [F4_add_pow_two, F4_add_pow_two, mul_pow, mul_pow]
  set a := x ⟨2 * i.val, by omega⟩
  set b := x ⟨2 * i.val + 1, by omega⟩
  set c := y ⟨2 * i.val, by omega⟩
  set d := y ⟨2 * i.val + 1, by omega⟩
  calc (a + ω * b) * (ω ^ 2 * c ^ 2 + d ^ 2) + (ω * a + b) * (c ^ 2 + ω ^ 2 * d ^ 2)
      = (ω ^ 2 + ω) * (a * c ^ 2) + (ω ^ 3 + 1) * (b * c ^ 2 + a * d ^ 2) +
          (ω ^ 2 + ω) * (b * d ^ 2) := by ring
    _ = a * c ^ 2 + b * d ^ 2 := by
        rw [hωsum, hω.2.2.2, F4_add_self, zero_mul, one_mul, one_mul, add_zero]

def tiEquiv (n k : ℕ) : TISub n k ≃ SplitTISub n k where
  toFun W :=
    ⟨W.1.map (diagToSplit n).toLinearMap,
      by
        rw [LinearEquiv.finrank_map_eq]
        exact W.2.1,
      by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        change splitHerm (diagToSplit n x) (diagToSplit n y) = 0
        rw [splitHerm_diagToSplit]
        exact W.2.2 x hx y hy⟩
  invFun W :=
    ⟨W.1.map (diagToSplit n).symm.toLinearMap,
      by
        rw [LinearEquiv.finrank_map_eq]
        exact W.2.1,
      by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        change herm ((diagToSplit n).symm x) ((diagToSplit n).symm y) = 0
        rw [← splitHerm_diagToSplit, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        exact W.2.2 x hx y hy⟩
  left_inv W := by
    apply Subtype.ext
    ext x
    simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
      rw [LinearEquiv.symm_apply_apply] at hxy
      rwa [← hxy]
    · intro hx
      exact ⟨diagToSplit n x, ⟨x, hx, rfl⟩, LinearEquiv.symm_apply_apply (diagToSplit n) x⟩
  right_inv W := by
    apply Subtype.ext
    ext x
    simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
      rw [LinearEquiv.apply_symm_apply] at hxy
      rwa [← hxy]
    · intro hx
      exact ⟨(diagToSplit n).symm x, ⟨x, hx, rfl⟩, LinearEquiv.apply_symm_apply (diagToSplit n) x⟩

lemma tiEquiv_le_iff {n k l : ℕ} (A : TISub n k) (B : TISub n l) :
    A.1 ≤ B.1 ↔ (tiEquiv n k A).1 ≤ (tiEquiv n l B).1 := by
  constructor
  · intro h
    exact Submodule.map_mono h
  · intro h x hx
    have hmem : diagToSplit n x ∈ (tiEquiv n l B).1 := h ⟨x, hx, rfl⟩
    rcases hmem with ⟨y, hy, hyx⟩
    have := (diagToSplit n).injective hyx
    rwa [← this]

private instance instFiniteTISub (n k : ℕ) : Finite (TISub n k) := by
  unfold TISub
  have : Finite (Submodule F4 (Fin (2 * n) → F4)) :=
    Finite.of_injective (fun W : Submodule F4 (Fin (2 * n) → F4) => (W : Set (Fin (2 * n) → F4)))
      SetLike.coe_injective
  infer_instance

private instance instFiniteSplitTISub (n k : ℕ) : Finite (SplitTISub n k) :=
  Finite.of_equiv (TISub n k) (tiEquiv n k)

theorem ncard_lineCocycles_eq (n : ℕ) :
    (LineCocycles n).ncard = (SplitLineCocycles n).ncard := by
  classical
  let _ : Fintype (TISub n n) := Fintype.ofFinite (TISub n n)
  let _ : Fintype (SplitTISub n n) := Fintype.ofFinite (SplitTISub n n)
  let e : (TISub n n → ZMod 2) ≃ (SplitTISub n n → ZMod 2) :=
    Equiv.arrowCongr (tiEquiv n n) (Equiv.refl (ZMod 2))
  have himg : e '' LineCocycles n = SplitLineCocycles n := by
    ext g
    simp only [Set.mem_image]
    constructor
    · rintro ⟨f, hf, rfl⟩ L
      have hL := hf ((tiEquiv n (n - 1)).symm L)
      have heq : (∑ᶠ (p : SplitTISub n n) (_ : L.1 ≤ p.1), e f p) =
          ∑ᶠ (p : TISub n n) (_ : ((tiEquiv n (n - 1)).symm L).1 ≤ p.1), f p := by
        rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
        rw [← Equiv.sum_comp (tiEquiv n n)]
        apply Finset.sum_congr rfl
        intro p _
        have hle : L.1 ≤ (tiEquiv n n p).1 ↔ ((tiEquiv n (n - 1)).symm L).1 ≤ p.1 := by
          have := tiEquiv_le_iff ((tiEquiv n (n - 1)).symm L) p
          simp only [Equiv.apply_symm_apply] at this
          exact this.symm
        simp only [e, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply,
          Equiv.symm_apply_apply, finsum_prop, hle]
      rw [heq]
      exact hL
    · intro hg
      refine ⟨e.symm g, ?_, e.apply_symm_apply g⟩
      intro L
      have hL := hg (tiEquiv n (n - 1) L)
      have heq : (∑ᶠ (p : TISub n n) (_ : L.1 ≤ p.1), e.symm g p) =
          ∑ᶠ (p : SplitTISub n n) (_ : (tiEquiv n (n - 1) L).1 ≤ p.1), g p := by
        rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
        rw [← Equiv.sum_comp (tiEquiv n n).symm]
        apply Finset.sum_congr rfl
        intro p _
        have hle : L.1 ≤ ((tiEquiv n n).symm p).1 ↔ (tiEquiv n (n - 1) L).1 ≤ p.1 := by
          have := tiEquiv_le_iff L ((tiEquiv n n).symm p)
          simp only [Equiv.apply_symm_apply] at this
          exact this
        simp only [e, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply, Function.comp_apply,
          Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
          finsum_prop, hle]
      rw [heq]
      exact hL
  rw [← himg]
  exact (Set.ncard_image_of_injective (LineCocycles n) e.injective).symm

/-! ### Section 4: `splitHerm` algebra, polarity, and `line_triple_exists` -/

lemma splitHerm_add_left {n : ℕ} (x₁ x₂ y : SplitV n) :
    splitHerm (x₁ + x₂) y = splitHerm x₁ y + splitHerm x₂ y := by
  unfold splitHerm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
  ring

lemma splitHerm_smul_left {n : ℕ} (c : F4) (x y : SplitV n) :
    splitHerm (c • x) y = c * splitHerm x y := by
  unfold splitHerm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  ring

lemma splitHerm_zero_left {n : ℕ} (y : SplitV n) : splitHerm 0 y = 0 := by
  unfold splitHerm; simp

lemma splitHerm_symm {n : ℕ} (x y : SplitV n) :
    splitHerm x y = (splitHerm y x) ^ 2 := by
  unfold splitHerm
  rw [F4_sum_pow_two]
  apply Finset.sum_congr rfl
  intro i _
  rw [F4_add_pow_two, mul_pow, mul_pow, F4_sq_sq, F4_sq_sq]
  ring

lemma splitHerm_add_right {n : ℕ} (x y₁ y₂ : SplitV n) :
    splitHerm x (y₁ + y₂) = splitHerm x y₁ + splitHerm x y₂ := by
  rw [splitHerm_symm, splitHerm_add_left, F4_add_pow_two, ← splitHerm_symm, ← splitHerm_symm]

lemma splitHerm_smul_right {n : ℕ} (c : F4) (x y : SplitV n) :
    splitHerm x (c • y) = c ^ 2 * splitHerm x y := by
  rw [splitHerm_symm, splitHerm_smul_left, mul_pow, ← splitHerm_symm]

lemma splitHerm_zero_right {n : ℕ} (x : SplitV n) : splitHerm x 0 = 0 := by
  rw [splitHerm_symm, splitHerm_zero_left, zero_pow (by norm_num)]

lemma splitHerm_self_sq {n : ℕ} (x : SplitV n) : (splitHerm x x) ^ 2 = splitHerm x x :=
  (splitHerm_symm x x).symm

lemma splitHerm_eq_zero_comm {n : ℕ} {x y : SplitV n} :
    splitHerm x y = 0 ↔ splitHerm y x = 0 := by
  constructor <;> intro h
  · have h2 : (splitHerm y x) ^ 2 = 0 := by rw [← splitHerm_symm, h]
    exact eq_zero_of_pow_eq_zero h2
  · rw [splitHerm_symm, h, zero_pow (by norm_num)]

lemma splitHerm_nondeg {n : ℕ} {w : SplitV n} (hw : ∀ x : SplitV n, splitHerm x w = 0) :
    w = 0 := by
  ext i
  · have h := hw (0, Pi.single i 1)
    unfold splitHerm at h
    simp only [Pi.zero_apply, zero_mul, zero_add] at h
    rw [Finset.sum_eq_single i] at h
    · simp only [Pi.single_eq_same, one_mul] at h
      exact eq_zero_of_pow_eq_zero h
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · have h := hw (Pi.single i 1, 0)
    unfold splitHerm at h
    simp only [Pi.zero_apply, zero_mul, add_zero] at h
    rw [Finset.sum_eq_single i] at h
    · simp only [Pi.single_eq_same, one_mul] at h
      exact eq_zero_of_pow_eq_zero h
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim

def perp {n : ℕ} (W : Submodule F4 (SplitV n)) : Submodule F4 (SplitV n) where
  carrier := {x | ∀ y ∈ W, splitHerm x y = 0}
  zero_mem' := fun y _ => splitHerm_zero_left y
  add_mem' := fun hx₁ hx₂ y hy => by rw [splitHerm_add_left, hx₁ y hy, hx₂ y hy, add_zero]
  smul_mem' := fun c x hx y hy => by rw [splitHerm_smul_left, hx y hy, mul_zero]

lemma mem_perp_iff {n : ℕ} {W : Submodule F4 (SplitV n)} {x : SplitV n} :
    x ∈ perp W ↔ ∀ y ∈ W, splitHerm x y = 0 := Iff.rfl

lemma finrank_splitV (n : ℕ) : Module.finrank F4 (SplitV n) = 2 * n := by
  rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]
  omega

lemma finrank_perp_add_finrank {n : ℕ} (W : Submodule F4 (SplitV n)) :
    Module.finrank F4 (perp W) + Module.finrank F4 W = 2 * n := by
  let b := Module.finBasis F4 W
  let k := Module.finrank F4 W
  let evalW : SplitV n →ₗ[F4] (Fin k → F4) :=
    { toFun := fun x j => splitHerm x (b j : SplitV n)
      map_add' := fun x₁ x₂ => by ext j; exact splitHerm_add_left x₁ x₂ _
      map_smul' := fun c x => by ext j; exact splitHerm_smul_left c x _ }
  have hker : LinearMap.ker evalW = perp W := by
    ext x
    simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, evalW, LinearMap.coe_mk,
      AddHom.coe_mk, mem_perp_iff]
    constructor
    · intro hx y hy
      have hval : y = ∑ j : Fin k, (b.repr ⟨y, hy⟩ j) • (b j : SplitV n) := by
        have hrep : y = (∑ j : Fin k, (b.repr ⟨y, hy⟩ j) • b j : W).1 :=
          congrArg Subtype.val (b.sum_repr ⟨y, hy⟩).symm
        exact hrep.trans (by
          rw [AddSubmonoidClass.coe_finsetSum]
          apply Finset.sum_congr rfl
          intro j _
          rfl)
      rw [hval]
      suffices ∀ (d : Fin k → F4), splitHerm x (∑ j : Fin k, d j • (b j : SplitV n)) = 0 by
        exact this (fun j => b.repr ⟨y, hy⟩ j)
      intro d
      induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
      | empty => simp [splitHerm_zero_right]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, splitHerm_add_right, splitHerm_smul_right, hx a, mul_zero,
          zero_add, ih]
    · intro hx j
      exact hx (b j).1 (b j).2
  have hsurj : LinearMap.range evalW = ⊤ := by
    by_contra hne
    have hlt : Module.finrank F4 (LinearMap.range evalW) < Module.finrank F4 (Fin k → F4) :=
      Submodule.finrank_lt hne
    obtain ⟨f, hfne, hfker⟩ :
        ∃ f : (Fin k → F4) →ₗ[F4] F4, f ≠ 0 ∧ LinearMap.range evalW ≤ LinearMap.ker f := by
      let Q := (Fin k → F4) ⧸ LinearMap.range evalW
      let q := Submodule.mkQ (LinearMap.range evalW)
      have hpos : 0 < Module.finrank F4 Q := by
        have hq : Module.finrank F4 Q + Module.finrank F4 (LinearMap.range evalW) =
            Module.finrank F4 (Fin k → F4) :=
          Submodule.finrank_quotient_add_finrank (LinearMap.range evalW)
        omega
      let qB := Module.finBasis F4 Q
      let idx : Fin (Module.finrank F4 Q) := ⟨0, hpos⟩
      let g : Q →ₗ[F4] F4 := qB.coord idx
      refine ⟨g.comp q, ?_, ?_⟩
      · intro h0
        obtain ⟨v, hv⟩ := Submodule.mkQ_surjective (LinearMap.range evalW) (qB idx)
        have h1 : g (q v) = 0 := LinearMap.congr_fun h0 v
        rw [hv] at h1
        have h2 : g (qB idx) = 1 := by simp [g]
        exact one_ne_zero (h2.symm.trans h1)
      · intro v hv
        simp only [LinearMap.mem_ker, LinearMap.comp_apply]
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hv, map_zero]
    let c : Fin k → F4 := fun j => f (Pi.single j 1)
    have hf_eq : ∀ v : Fin k → F4, f v = ∑ j, c j * v j := by
      intro v
      have hv : v = ∑ j, v j • Pi.single j (1 : F4) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, smul_eq_mul, mul_comm]
    let w : SplitV n := ∑ j : Fin k, (c j ^ 2) • (b j : SplitV n)
    have hw0 : ∀ x : SplitV n, splitHerm x w = 0 := by
      intro x
      have hfx : f (evalW x) = 0 := hfker ⟨x, rfl⟩
      rw [hf_eq] at hfx
      have hsum : splitHerm x w = ∑ j : Fin k, c j * splitHerm x (b j : SplitV n) := by
        unfold w
        clear hfx hfker hfne hf_eq
        induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
        | empty => simp [splitHerm_zero_right]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, splitHerm_add_right,
            splitHerm_smul_right, F4_sq_sq, ih]
      rw [hsum]
      exact hfx
    have hw_zero : w = 0 := splitHerm_nondeg hw0
    have hsumW : (∑ j : Fin k, (c j ^ 2) • b j : W) = 0 := by
      apply Subtype.ext
      simpa [AddSubmonoidClass.coe_finsetSum] using hw_zero
    have hc0 : ∀ j, c j = 0 := by
      intro j
      have hsq : c j ^ 2 = 0 := Fintype.linearIndependent_iff.mp b.linearIndependent _ hsumW j
      exact eq_zero_of_pow_eq_zero hsq
    apply hfne
    apply LinearMap.ext
    intro v
    rw [hf_eq]
    simp [hc0]
  have hrn := LinearMap.finrank_range_add_finrank_ker evalW
  rw [hsurj, hker, finrank_top, Module.finrank_pi, Fintype.card_fin, finrank_splitV] at hrn
  omega

lemma perp_perp {n : ℕ} (W : Submodule F4 (SplitV n)) : perp (perp W) = W := by
  have hle : W ≤ perp (perp W) := by
    intro x hx y hy
    exact splitHerm_eq_zero_comm.mp (hy x hx)
  have hdim : Module.finrank F4 (perp (perp W)) = Module.finrank F4 W := by
    have h1 := finrank_perp_add_finrank W
    have h2 := finrank_perp_add_finrank (perp W)
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hdim.symm).symm

lemma perp_sup {n : ℕ} (A B : Submodule F4 (SplitV n)) :
    perp (A ⊔ B) = perp A ⊓ perp B := by
  ext x
  simp only [Submodule.mem_inf, mem_perp_iff]
  constructor
  · intro hx
    exact ⟨fun y hy => hx y (Submodule.mem_sup_left hy),
           fun y hy => hx y (Submodule.mem_sup_right hy)⟩
  · rintro ⟨hA, hB⟩ y hy
    rcases Submodule.mem_sup.mp hy with ⟨a, ha, b, hb, rfl⟩
    rw [splitHerm_add_right, hA a ha, hB b hb, add_zero]

lemma perp_inf {n : ℕ} (A B : Submodule F4 (SplitV n)) :
    perp (A ⊓ B) = perp A ⊔ perp B := by
  have h := congrArg perp (perp_sup (perp A) (perp B))
  rw [perp_perp, perp_perp, perp_perp] at h
  exact h.symm

lemma finrank_vertSub (n : ℕ) : Module.finrank F4 (vertSub n) = n := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (LinearMap.fst F4 (Fin n → F4) (Fin n → F4))
  have hsurj : LinearMap.range (LinearMap.fst F4 (Fin n → F4) (Fin n → F4)) = ⊤ :=
    LinearMap.range_eq_top.mpr Prod.fst_surjective
  rw [hsurj, finrank_top, Module.finrank_pi, Fintype.card_fin, finrank_splitV] at hrn
  change Module.finrank F4 (LinearMap.ker (LinearMap.fst F4 (Fin n → F4) (Fin n → F4))) = n
  omega

lemma vertSub_iso {n : ℕ} {x y : SplitV n} (hx : x ∈ vertSub n) (hy : y ∈ vertSub n) :
    splitHerm x y = 0 := by
  have hx1 : x.1 = 0 := hx
  have hy1 : y.1 = 0 := hy
  unfold splitHerm
  simp [hx1, hy1]

lemma perp_vertSub (n : ℕ) : perp (vertSub n) = vertSub n := by
  have hle : vertSub n ≤ perp (vertSub n) := fun x hx y hy => vertSub_iso hx hy
  have h1 := finrank_perp_add_finrank (vertSub n)
  have h2 := finrank_vertSub n
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

lemma perp_eq_self_of_ti {n : ℕ} (P : SplitTISub n n) : perp P.1 = P.1 := by
  have hle : P.1 ≤ perp P.1 := fun x hx y hy => P.2.2 x hx y hy
  have h1 := finrank_perp_add_finrank P.1
  have h2 := P.2.1
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

lemma finrank_perp_inf_vertSub {n : ℕ} (hn : 1 ≤ n) (L : SplitTISub n (n - 1)) :
    Module.finrank F4 ↥(perp L.1 ⊓ vertSub n) = Module.finrank F4 ↥(L.1 ⊓ vertSub n) + 1 := by
  have hsup : perp L.1 ⊔ vertSub n = perp (L.1 ⊓ vertSub n) := by
    rw [perp_inf, perp_vertSub]
  have hdim_sup : Module.finrank F4 ↥(perp L.1 ⊔ vertSub n) =
      2 * n - Module.finrank F4 ↥(L.1 ⊓ vertSub n) := by
    rw [hsup]
    have := finrank_perp_add_finrank (L.1 ⊓ vertSub n)
    omega
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (perp L.1) (vertSub n)
  have hpL := finrank_perp_add_finrank L.1
  have hL := L.2.1
  have hv := finrank_vertSub n
  have hle : Module.finrank F4 ↥(L.1 ⊓ vertSub n) ≤ n := by
    calc Module.finrank F4 ↥(L.1 ⊓ vertSub n)
        ≤ Module.finrank F4 (vertSub n) := Submodule.finrank_mono inf_le_right
      _ = n := hv
  omega

private lemma finrank_sup_span_eq {n : ℕ} (W : Submodule F4 (SplitV n)) {v : SplitV n} (hv : v ∉ W) :
    Module.finrank F4 ↥(W ⊔ (F4 ∙ v)) = Module.finrank F4 W + 1 := by
  have hdisj : W ⊓ (F4 ∙ v) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rcases Submodule.mem_span_singleton.mp hx.2 with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      apply hv
      have := W.smul_mem c⁻¹ hx.1
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  have h1 : Module.finrank F4 (F4 ∙ v) = 1 :=
    finrank_span_singleton (fun hv0 => hv (hv0 ▸ W.zero_mem))
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq W (F4 ∙ v)
  rw [hdisj, finrank_bot, add_zero, h1] at hmod
  exact hmod

private lemma sup_span_iso {n : ℕ} {L : Submodule F4 (SplitV n)}
    (hLiso : ∀ x ∈ L, ∀ y ∈ L, splitHerm x y = 0)
    {v : SplitV n} (hv_perp : v ∈ perp L) (hvv : splitHerm v v = 0) :
    ∀ x ∈ L ⊔ (F4 ∙ v), ∀ y ∈ L ⊔ (F4 ∙ v), splitHerm x y = 0 := by
  intro x hx y hy
  rcases Submodule.mem_sup.mp hx with ⟨lx, hlx, _, hcx, rfl⟩
  rcases Submodule.mem_span_singleton.mp hcx with ⟨a, rfl⟩
  rcases Submodule.mem_sup.mp hy with ⟨ly, hly, _, hcy, rfl⟩
  rcases Submodule.mem_span_singleton.mp hcy with ⟨b, rfl⟩
  simp only [splitHerm_add_left, splitHerm_add_right, splitHerm_smul_left, splitHerm_smul_right,
    hLiso lx hlx ly hly, splitHerm_eq_zero_comm.mpr (hv_perp lx hlx), hv_perp ly hly, hvv,
    mul_zero, add_zero]

private lemma span_singleton_le_of_mem {n : ℕ} {W : Submodule F4 (SplitV n)} {v : SplitV n}
    (hv : v ∈ W) : (F4 ∙ v) ≤ W :=
  Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)

theorem line_triple_exists {n : ℕ} (hn : 1 ≤ n) (L : SplitTISub n (n - 1)) :
    ∃ P Q R : SplitTISub n n, LineTriple L P Q R := by
  classical
  have hLdim : Module.finrank F4 L.1 = n - 1 := L.2.1
  have hpLdim : Module.finrank F4 (perp L.1) = n + 1 := by
    have := finrank_perp_add_finrank L.1; omega
  have hLle : L.1 ≤ perp L.1 := fun x hx y hy => L.2.2 x hx y hy
  have hvertDim := finrank_perp_inf_vertSub hn L
  -- Step 1: pick e ∈ (perp L ⊓ vertSub) \ L
  have he_ex : ∃ e : SplitV n, e ∈ perp L.1 ∧ e ∈ vertSub n ∧ e ∉ L.1 := by
    by_contra hall
    have hle : perp L.1 ⊓ vertSub n ≤ L.1 ⊓ vertSub n := fun x hx =>
      ⟨by_contra fun hxL => hall ⟨x, hx.1, hx.2, hxL⟩, hx.2⟩
    have := Submodule.finrank_mono hle
    omega
  obtain ⟨e, he_perp, he_vert, he_notL⟩ := he_ex
  have hee : splitHerm e e = 0 := vertSub_iso he_vert he_vert
  let Rsub : Submodule F4 (SplitV n) := L.1 ⊔ (F4 ∙ e)
  have hRdim : Module.finrank F4 Rsub = n := by
    rw [finrank_sup_span_eq L.1 he_notL, hLdim]; omega
  have hRiso : ∀ x ∈ Rsub, ∀ y ∈ Rsub, splitHerm x y = 0 :=
    sup_span_iso L.2.2 he_perp hee
  let R : SplitTISub n n := ⟨Rsub, hRdim, hRiso⟩
  have hRle : Rsub ≤ perp L.1 := sup_le hLle (span_singleton_le_of_mem he_perp)
  -- Step 2: pick w0 ∈ perp L \ Rsub
  have hw0_ex : ∃ w0 : SplitV n, w0 ∈ perp L.1 ∧ w0 ∉ Rsub := by
    by_contra hall
    have := Submodule.finrank_mono (show perp L.1 ≤ Rsub from fun x hx =>
      by_contra fun hxR => hall ⟨x, hx, hxR⟩)
    omega
  obtain ⟨w0, hw0_perp, hw0_notR⟩ := hw0_ex
  have hw0e_ne : splitHerm w0 e ≠ 0 := by
    intro h0
    have hw0_perpR : w0 ∈ perp R.1 := by
      intro y hy
      rcases Submodule.mem_sup.mp hy with ⟨ly, hly, _, hcy, rfl⟩
      rcases Submodule.mem_span_singleton.mp hcy with ⟨b, rfl⟩
      rw [splitHerm_add_right, splitHerm_smul_right, hw0_perp ly hly, h0, mul_zero, add_zero]
    rw [perp_eq_self_of_ti R] at hw0_perpR
    exact hw0_notR hw0_perpR
  let w1 : SplitV n := (splitHerm w0 e)⁻¹ • w0
  have hw1_perp : w1 ∈ perp L.1 := (perp L.1).smul_mem _ hw0_perp
  have hw1e : splitHerm w1 e = 1 := by
    show splitHerm ((splitHerm w0 e)⁻¹ • w0) e = 1
    rw [splitHerm_smul_left, inv_mul_cancel₀ hw0e_ne]
  have hew1 : splitHerm e w1 = 1 := by
    rw [splitHerm_symm, hw1e, one_pow]
  -- Adjust w1 to isotropic f = w1 or w1 + ω • e
  obtain ⟨ω, -, -, hω2, -⟩ := exists_omega
  have hωsum : ω + ω ^ 2 = 1 := by
    linear_combination hω2 - F4_add_self 1
  let f : SplitV n := if splitHerm w1 w1 = 0 then w1 else w1 + ω • e
  have hf_perp : f ∈ perp L.1 := by
    dsimp only [f]
    split_ifs
    · exact hw1_perp
    · exact (perp L.1).add_mem hw1_perp ((perp L.1).smul_mem ω he_perp)
  have hfe : splitHerm f e = 1 := by
    dsimp only [f]
    split_ifs
    · exact hw1e
    · rw [splitHerm_add_left, hw1e, splitHerm_smul_left, hee, mul_zero, add_zero]
  have hef : splitHerm e f = 1 := by
    rw [splitHerm_symm, hfe, one_pow]
  have hff : splitHerm f f = 0 := by
    dsimp only [f]
    split_ifs with h0
    · exact h0
    · have h1 : splitHerm w1 w1 = 1 :=
        (F4_eq_zero_or_one_of_sq_eq (splitHerm_self_sq w1)).resolve_left h0
      simp only [splitHerm_add_left, splitHerm_add_right, splitHerm_smul_left,
        splitHerm_smul_right, h1, hw1e, hew1, hee, mul_one, mul_zero, add_zero]
      linear_combination hωsum + F4_add_self 1
  have hf_notR : f ∉ Rsub := by
    intro hfR
    have h0 : splitHerm f e = 0 :=
      hRiso f hfR e (Submodule.mem_sup_right (Submodule.mem_span_singleton_self e))
    rw [hfe] at h0
    exact one_ne_zero h0
  have hf_notL : f ∉ L.1 := fun hfL => hf_notR (Submodule.mem_sup_left hfL)
  have hfe_notL : f + e ∉ L.1 := by
    intro h
    have h0 : splitHerm (f + e) e = 0 := splitHerm_eq_zero_comm.mpr (he_perp (f + e) h)
    rw [splitHerm_add_left, hfe, hee, add_zero] at h0
    exact one_ne_zero h0
  have hfe_iso : splitHerm (f + e) (f + e) = 0 := by
    simp only [splitHerm_add_left, splitHerm_add_right, hff, hfe, hef, hee, zero_add, add_zero,
      F4_add_self]
  let Psub : Submodule F4 (SplitV n) := L.1 ⊔ (F4 ∙ f)
  let Qsub : Submodule F4 (SplitV n) := L.1 ⊔ (F4 ∙ (f + e))
  have hPdim : Module.finrank F4 Psub = n := by
    rw [finrank_sup_span_eq L.1 hf_notL, hLdim]; omega
  have hQdim : Module.finrank F4 Qsub = n := by
    rw [finrank_sup_span_eq L.1 hfe_notL, hLdim]; omega
  have hPiso : ∀ x ∈ Psub, ∀ y ∈ Psub, splitHerm x y = 0 :=
    sup_span_iso L.2.2 hf_perp hff
  have hQiso : ∀ x ∈ Qsub, ∀ y ∈ Qsub, splitHerm x y = 0 :=
    sup_span_iso L.2.2 ((perp L.1).add_mem hf_perp he_perp) hfe_iso
  let P : SplitTISub n n := ⟨Psub, hPdim, hPiso⟩
  let Q : SplitTISub n n := ⟨Qsub, hQdim, hQiso⟩
  have hperpL_eq : Rsub ⊔ (F4 ∙ f) = perp L.1 := by
    have hle : Rsub ⊔ (F4 ∙ f) ≤ perp L.1 := sup_le hRle (span_singleton_le_of_mem hf_perp)
    have hdim : Module.finrank F4 ↥(Rsub ⊔ (F4 ∙ f)) = n + 1 := by
      rw [finrank_sup_span_eq Rsub hf_notR, hRdim]
    exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
  refine ⟨P, Q, R, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- P ≠ Q
  · intro hPQ
    have hsub : Psub = Qsub := congrArg Subtype.val hPQ
    have hfQ : f ∈ Qsub := by
      rw [← hsub]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self f)
    have h0 : splitHerm f (f + e) = 0 :=
      hQiso f hfQ (f + e) (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (f + e)))
    rw [splitHerm_add_right, hff, hfe, zero_add] at h0
    exact one_ne_zero h0
  -- P ≠ R
  · intro hPR
    have hsub : Psub = Rsub := congrArg Subtype.val hPR
    have hfR : f ∈ Rsub := by
      rw [← hsub]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self f)
    exact hf_notR hfR
  -- Q ≠ R
  · intro hQR
    have hsub : Qsub = Rsub := congrArg Subtype.val hQR
    have hfeR : f + e ∈ Rsub := by
      rw [← hsub]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self (f + e))
    have hfR : f ∈ Rsub := by
      have heR : e ∈ Rsub := Submodule.mem_sup_right (Submodule.mem_span_singleton_self e)
      have he0 : e + e = 0 := by ext i <;> simp [F4_add_self]
      have hsum := Rsub.add_mem hfeR heR
      rwa [add_assoc, he0, add_zero] at hsum
    exact hf_notR hfR
  -- Exact 3 extensions X containing L
  · intro X
    constructor
    · intro hLX
      have hXle : X.1 ≤ perp L.1 := fun x hx y hy => X.2.2 x hx y (hLX hy)
      have hv_ex : ∃ v : SplitV n, v ∈ X.1 ∧ v ∉ L.1 := by
        by_contra hall
        have := Submodule.finrank_mono (show X.1 ≤ L.1 from fun x hx =>
          by_contra fun hxL => hall ⟨x, hx, hxL⟩)
        have hXdim := X.2.1
        omega
      obtain ⟨v, hvX, hv_notL⟩ := hv_ex
      have hv_perp : v ∈ Rsub ⊔ (F4 ∙ f) := hperpL_eq.symm ▸ hXle hvX
      rcases Submodule.mem_sup.mp hv_perp with ⟨r, hr, _, hbf, rfl⟩
      rcases Submodule.mem_sup.mp hr with ⟨l, hl, _, hae, rfl⟩
      rcases Submodule.mem_span_singleton.mp hae with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp hbf with ⟨b, rfl⟩
      have hviso : splitHerm (l + a • e + b • f) (l + a • e + b • f) = 0 := X.2.2 _ hvX _ hvX
      have hcalc : splitHerm (l + a • e + b • f) (l + a • e + b • f) = a * b * (a + b) := by
        simp only [splitHerm_add_left, splitHerm_add_right, splitHerm_smul_left,
          splitHerm_smul_right, L.2.2 l hl l hl, splitHerm_eq_zero_comm.mpr (he_perp l hl),
          splitHerm_eq_zero_comm.mpr (hf_perp l hl), he_perp l hl, hf_perp l hl,
          hee, hef, hfe, hff]
        ring
      rw [hcalc] at hviso
      have hX_eq : X.1 = L.1 ⊔ (F4 ∙ (l + a • e + b • f)) := by
        have hle : L.1 ⊔ (F4 ∙ (l + a • e + b • f)) ≤ X.1 :=
          sup_le hLX (span_singleton_le_of_mem hvX)
        have hdim : Module.finrank F4 ↥(L.1 ⊔ (F4 ∙ (l + a • e + b • f))) = n := by
          rw [finrank_sup_span_eq L.1 hv_notL, hLdim]; omega
        exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim, X.2.1])).symm
      rcases mul_eq_zero.mp hviso with hab | hab
      · rcases mul_eq_zero.mp hab with ha | hb
        · left
          apply Subtype.ext
          change X.1 = Psub
          rw [hX_eq]
          have hle : L.1 ⊔ (F4 ∙ (l + a • e + b • f)) ≤ Psub := by
            refine sup_le le_sup_left (span_singleton_le_of_mem ?_)
            simp only [ha, zero_smul, add_zero]
            exact Submodule.add_mem _ (Submodule.mem_sup_left hl)
              (Submodule.mem_sup_right (Submodule.smul_mem _ b (Submodule.mem_span_singleton_self f)))
          exact Submodule.eq_of_le_of_finrank_eq hle (by rw [← hX_eq, X.2.1, hPdim])
        · right; right
          apply Subtype.ext
          change X.1 = Rsub
          rw [hX_eq]
          have hle : L.1 ⊔ (F4 ∙ (l + a • e + b • f)) ≤ Rsub := by
            refine sup_le le_sup_left (span_singleton_le_of_mem ?_)
            simp only [hb, zero_smul, add_zero]
            exact Submodule.add_mem _ (Submodule.mem_sup_left hl)
              (Submodule.mem_sup_right (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self e)))
          exact Submodule.eq_of_le_of_finrank_eq hle (by rw [← hX_eq, X.2.1, hRdim])
      · right; left
        apply Subtype.ext
        change X.1 = Qsub
        rw [hX_eq]
        have haeq : a = b := by
          linear_combination hab - F4_add_self b
        have hle : L.1 ⊔ (F4 ∙ (l + a • e + b • f)) ≤ Qsub := by
          refine sup_le le_sup_left (span_singleton_le_of_mem ?_)
          have hrew : l + a • e + b • f = l + b • (f + e) := by
            rw [haeq, smul_add, add_assoc, add_comm (b • e) (b • f)]
          rw [hrew]
          exact Submodule.add_mem _ (Submodule.mem_sup_left hl)
            (Submodule.mem_sup_right (Submodule.smul_mem _ b (Submodule.mem_span_singleton_self (f + e))))
        exact Submodule.eq_of_le_of_finrank_eq hle (by rw [← hX_eq, X.2.1, hQdim])
    · rintro (rfl | rfl | rfl)
      · exact le_sup_left
      · exact le_sup_left
      · exact le_sup_left
  -- finrank (P ⊓ vertSub) = finrank (L ⊓ vertSub)
  · have heq : Psub ⊓ vertSub n = L.1 ⊓ vertSub n := by
      apply le_antisymm _ (inf_le_inf_right _ le_sup_left)
      rintro x ⟨hxP, hxV⟩
      rcases Submodule.mem_sup.mp hxP with ⟨l, hl, _, hbf, rfl⟩
      rcases Submodule.mem_span_singleton.mp hbf with ⟨b, rfl⟩
      have hb0 : b = 0 := by
        have h0 : splitHerm (l + b • f) e = 0 := vertSub_iso hxV he_vert
        rw [splitHerm_add_left, splitHerm_smul_left, splitHerm_eq_zero_comm.mpr (he_perp l hl),
          hfe, zero_add, mul_one] at h0
        exact h0
      simp only [hb0, zero_smul, add_zero] at hxV ⊢
      exact ⟨hl, hxV⟩
    change Module.finrank F4 ↥(Psub ⊓ vertSub n) = _
    rw [heq]
  -- finrank (Q ⊓ vertSub) = finrank (L ⊓ vertSub)
  · have heq : Qsub ⊓ vertSub n = L.1 ⊓ vertSub n := by
      apply le_antisymm _ (inf_le_inf_right _ le_sup_left)
      rintro x ⟨hxQ, hxV⟩
      rcases Submodule.mem_sup.mp hxQ with ⟨l, hl, _, hbf, rfl⟩
      rcases Submodule.mem_span_singleton.mp hbf with ⟨b, rfl⟩
      have hb0 : b = 0 := by
        have h0 : splitHerm (l + b • (f + e)) e = 0 := vertSub_iso hxV he_vert
        rw [splitHerm_add_left, splitHerm_smul_left, splitHerm_add_left,
          splitHerm_eq_zero_comm.mpr (he_perp l hl), hfe, hee, add_zero, zero_add, mul_one] at h0
        exact h0
      simp only [hb0, zero_smul, add_zero] at hxV ⊢
      exact ⟨hl, hxV⟩
    change Module.finrank F4 ↥(Qsub ⊓ vertSub n) = _
    rw [heq]
  -- finrank (R ⊓ vertSub) = finrank (L ⊓ vertSub) + 1
  · have hlt : L.1 ⊓ vertSub n < Rsub ⊓ vertSub n := by
      refine lt_of_le_of_ne (inf_le_inf_right _ le_sup_left) ?_
      intro heq
      have he_mem : e ∈ Rsub ⊓ vertSub n :=
        ⟨Submodule.mem_sup_right (Submodule.mem_span_singleton_self e), he_vert⟩
      rw [← heq] at he_mem
      exact he_notL he_mem.1
    have hle : Rsub ⊓ vertSub n ≤ perp L.1 ⊓ vertSub n := inf_le_inf_right _ hRle
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    have h2 := Submodule.finrank_mono hle
    change Module.finrank F4 ↥(Rsub ⊓ vertSub n) = _
    omega
  -- map fst P = map fst Q
  · have he1 : e.1 = 0 := he_vert
    ext t
    simp only [Submodule.mem_map, LinearMap.fst_apply]
    constructor
    · rintro ⟨x, hxP, rfl⟩
      rcases Submodule.mem_sup.mp hxP with ⟨l, hl, _, hbf, rfl⟩
      rcases Submodule.mem_span_singleton.mp hbf with ⟨b, rfl⟩
      refine ⟨l + b • (f + e), ?_, ?_⟩
      · exact Submodule.add_mem _ (Submodule.mem_sup_left hl)
          (Submodule.mem_sup_right (Submodule.smul_mem _ b (Submodule.mem_span_singleton_self (f + e))))
      · simp [he1]
    · rintro ⟨x, hxQ, rfl⟩
      rcases Submodule.mem_sup.mp hxQ with ⟨l, hl, _, hbf, rfl⟩
      rcases Submodule.mem_span_singleton.mp hbf with ⟨b, rfl⟩
      refine ⟨l + b • f, ?_, ?_⟩
      · exact Submodule.add_mem _ (Submodule.mem_sup_left hl)
          (Submodule.mem_sup_right (Submodule.smul_mem _ b (Submodule.mem_span_singleton_self f)))
      · simp [he1]
  -- map fst R = map fst L
  · have he1 : e.1 = 0 := he_vert
    ext t
    simp only [Submodule.mem_map, LinearMap.fst_apply]
    constructor
    · rintro ⟨x, hxR, rfl⟩
      rcases Submodule.mem_sup.mp hxR with ⟨l, hl, _, hae, rfl⟩
      rcases Submodule.mem_span_singleton.mp hae with ⟨a, rfl⟩
      exact ⟨l, hl, by simp [he1]⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨l, Submodule.mem_sup_left hl, rfl⟩
  -- Self-pair comparison on P and Q
  · intro t yP yQ hP hQ
    have he1 : e.1 = 0 := he_vert
    have hf1_not : f.1 ∉ Submodule.map (LinearMap.fst F4 (Fin n → F4) (Fin n → F4)) L.1 := by
      rintro ⟨l, hl, hlf⟩
      have hlf' : l.1 = f.1 := hlf
      have hflV : f - l ∈ vertSub n := by
        show (f - l).1 = 0
        simp [hlf']
      have h0 : splitHerm (f - l) e = 0 := vertSub_iso hflV he_vert
      have hsub : f - l = f + l := by
        ext i <;> simp [F4_sub_eq_add]
      rw [hsub, splitHerm_add_left, hfe, splitHerm_eq_zero_comm.mpr (he_perp l hl), add_zero] at h0
      exact one_ne_zero h0
    rcases Submodule.mem_sup.mp hP with ⟨l1, hl1, _, hb1, heq1⟩
    rcases Submodule.mem_span_singleton.mp hb1 with ⟨b1, rfl⟩
    rcases Submodule.mem_sup.mp hQ with ⟨l2, hl2, _, hb2, heq2⟩
    rcases Submodule.mem_span_singleton.mp hb2 with ⟨b2, rfl⟩
    have ht1 : l1.1 + b1 • f.1 = t := congrArg Prod.fst heq1
    have ht2 : l2.1 + b2 • f.1 = t := by
      have := congrArg Prod.fst heq2
      simpa [he1] using this
    have hb_eq : b1 = b2 := by
      by_contra hne
      have hdiff : (b1 + b2) • f.1 = (l1 + l2).1 := by
        ext i
        have h1 := congrFun ht1 i
        have h2 := congrFun ht2 i
        simp only [Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
        linear_combination h1 + h2 + F4_add_self (t i) - F4_add_self (l1.1 i) - F4_add_self (l2.1 i)
      have hne0 : b1 + b2 ≠ 0 := by
        intro h0; apply hne
        linear_combination h0 - F4_add_self b2
      apply hf1_not
      refine ⟨(b1 + b2)⁻¹ • (l1 + l2), L.1.smul_mem _ (L.1.add_mem hl1 hl2), ?_⟩
      show (b1 + b2)⁻¹ • (l1 + l2).1 = f.1
      rw [← hdiff, smul_smul, inv_mul_cancel₀ hne0, one_smul]
    subst hb_eq
    have hdiff_vec : ((0 : Fin n → F4), yP + yQ) = (l1 + l2) + b1 • e := by
      ext i
      · have h1 := congrFun ht1 i
        have h2 := congrFun ht2 i
        have he1i : e.1 i = 0 := congrFun he1 i
        simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
          smul_eq_mul, he1i, mul_zero, add_zero] at h1 h2 ⊢
        linear_combination -h1 - h2 - F4_add_self (t i) + F4_add_self (b1 * f.1 i)
      · have h1 := congrFun (congrArg Prod.snd heq1) i
        have h2 := congrFun (congrArg Prod.snd heq2) i
        simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
        linear_combination -h1 - h2 + F4_add_self (b1 * f.2 i)
    have hpair : ∑ i, t i * yP i ^ 2 + ∑ i, t i * yQ i ^ 2 = splitHerm (t, yP) ((0 : Fin n → F4), yP + yQ) := by
      unfold splitHerm
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.zero_apply, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero,
        Pi.add_apply, F4_add_pow_two]
      ring
    have hpair2 : splitHerm (t, yP) ((0 : Fin n → F4), yP + yQ) = b1 ^ 3 := by
      rw [hdiff_vec, ← heq1]
      simp only [splitHerm_add_left, splitHerm_add_right, splitHerm_smul_left,
        splitHerm_smul_right, L.2.2 l1 hl1 l1 hl1, L.2.2 l1 hl1 l2 hl2,
        splitHerm_eq_zero_comm.mpr (he_perp l1 hl1),
        hf_perp l1 hl1, hf_perp l2 hl2, hfe]
      ring
    rw [hpair2] at hpair
    constructor
    · rintro ⟨l0, hl0, hlt⟩
      have hb0 : b1 = 0 := by
        by_contra hbne
        apply hf1_not
        refine ⟨b1⁻¹ • (l0 + l1), L.1.smul_mem _ (L.1.add_mem hl0 hl1), ?_⟩
        ext i
        change (b1⁻¹ • (l0 + l1)).1 i = f.1 i
        have h1 := congrFun ht1 i
        have h2 : l0.1 i = t i := congrFun hlt i
        simp only [Prod.smul_fst, Prod.fst_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h1 ⊢
        have h3 : b1 * f.1 i = l0.1 i + l1.1 i := by
          linear_combination h1 - h2 - F4_add_self (l1.1 i)
        rw [← h3, ← mul_assoc, inv_mul_cancel₀ hbne, one_mul]
      rw [hb0, zero_pow (by norm_num)] at hpair
      linear_combination hpair - F4_add_self (∑ i, t i * yQ i ^ 2)
    · intro hnot
      have hbne : b1 ≠ 0 := by
        intro hb0
        apply hnot
        refine ⟨l1, hl1, ?_⟩
        simp only [hb0, zero_smul, add_zero] at ht1
        exact ht1
      rw [F4_pow_three_eq_one hbne] at hpair
      exact hpair

lemma finsum_line_eq {n : ℕ} {L : SplitTISub n (n - 1)} {P Q R : SplitTISub n n}
    (hT : LineTriple L P Q R) (f : SplitTISub n n → ZMod 2) :
    (∑ᶠ (X : SplitTISub n n) (_ : L.1 ≤ X.1), f X) = f P + f Q + f R := by
  classical
  obtain ⟨hPQ, hPR, hQR, hiff, -⟩ := hT
  have hfun : (fun X : SplitTISub n n => ∑ᶠ (_ : L.1 ≤ X.1), f X) =
      fun X : SplitTISub n n => if X ∈ ({P, Q, R} : Finset (SplitTISub n n)) then f X else 0 := by
    ext X
    simp only [finsum_prop, Finset.mem_insert, Finset.mem_singleton, hiff X]
  rw [hfun, finsum_eq_sum_of_support_subset (s := ({P, Q, R} : Finset (SplitTISub n n)))]
  · rw [Finset.sum_insert (by simp [hPQ, hPR]), Finset.sum_insert (by simp [hQR]),
      Finset.sum_singleton]
    simp [add_assoc]
  · intro X hX
    simp only [Function.mem_support, ne_eq] at hX
    by_contra hnot
    exact hX (if_neg hnot)

/-! ### Section 5: Graph points, chart restriction into `ChartB`, and injectivity -/

def graphMap {n : ℕ} (A : HermFn n) : (Fin n → F4) →ₗ[F4] SplitV n where
  toFun t := (t, fun i => ∑ j, A.val i j * t j)
  map_add' t₁ t₂ := by
    ext i
    · rfl
    · simp only [Prod.snd_add, Pi.add_apply]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _; ring
  map_smul' c t := by
    ext i
    · rfl
    · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _; ring

lemma graphMap_inj {n : ℕ} (A : HermFn n) : Function.Injective (graphMap A) := by
  intro t₁ t₂ h
  exact congrArg Prod.fst h

def graphPoint {n : ℕ} (A : HermFn n) : SplitTISub n n :=
  ⟨LinearMap.range (graphMap A),
    by
      rw [LinearMap.finrank_range_of_inj (graphMap_inj A), Module.finrank_pi, Fintype.card_fin],
    by
      rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩
      unfold splitHerm graphMap
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : (∑ i : Fin n, t₁ i * (∑ j : Fin n, A.val i j * t₂ j) ^ 2) =
          ∑ i : Fin n, ∑ j : Fin n, A.val j i * t₁ i * t₂ j ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [F4_sum_pow_two, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_pow, ← A.2 j i]
        ring
      have h2 : (∑ i : Fin n, (∑ j : Fin n, A.val i j * t₁ j) * t₂ i ^ 2) =
          ∑ i : Fin n, ∑ j : Fin n, A.val j i * t₁ i * t₂ j ^ 2 := by
        calc (∑ i : Fin n, (∑ j : Fin n, A.val i j * t₁ j) * t₂ i ^ 2)
            = ∑ i : Fin n, ∑ j : Fin n, A.val i j * t₁ j * t₂ i ^ 2 := by
                apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_mul]
          _ = ∑ j : Fin n, ∑ i : Fin n, A.val i j * t₁ j * t₂ i ^ 2 := Finset.sum_comm
          _ = ∑ i : Fin n, ∑ j : Fin n, A.val j i * t₁ i * t₂ j ^ 2 := rfl
      rw [Finset.sum_add_distrib, h1, h2, F4_add_self]⟩

def chartRestrict {n : ℕ} (f : SplitTISub n n → ZMod 2) : HermFn n → ZMod 2 :=
  fun A => f (graphPoint A)

private lemma perm3_sum_zero {α : Type*} {a b c x y z : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a = x ∨ a = y ∨ a = z)
    (hb : b = x ∨ b = y ∨ b = z)
    (hc : c = x ∨ c = y ∨ c = z)
    (f : α → ZMod 2) (h0 : f x + f y + f z = 0) :
    f a + f b + f c = 0 := by
  rcases ha with rfl | rfl | rfl <;>
  rcases hb with h1 | h1 | h1 <;>
  rcases hc with h2 | h2 | h2
  all_goals first
    | exact (hab h1.symm).elim
    | exact (hac h2.symm).elim
    | exact (hbc (h1.trans h2.symm)).elim
    | (try subst h1); (try subst h2); linear_combination h0

lemma chartRestrict_mem {n : ℕ} (hn : 1 ≤ n) {f : SplitTISub n n → ZMod 2}
    (hf : f ∈ SplitLineCocycles n) : chartRestrict f ∈ ChartB n := by
  intro A x y P Q R hP hQ hR
  by_cases hx : x = 0
  · have hPA : P = A := by
      apply Subtype.ext; funext i j; simp [hP i j, hx]
    have hRQ : R = Q := by
      apply Subtype.ext; funext i j; simp [hR i j, hx]
    simp [chartRestrict, hPA, hRQ, zmod2_add_self]
  · let phi : (Fin n → F4) →ₗ[F4] F4 :=
      { toFun := fun t => ∑ j, t j * x j ^ 2
        map_add' := fun t₁ t₂ => by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro j _; simp [add_mul]
        map_smul' := fun c t => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _; ring }
    have hphi_ex : ∃ v : Fin n → F4, phi v ≠ 0 := by
      obtain ⟨j0, hj0⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
      refine ⟨Pi.single j0 1, ?_⟩
      intro hv
      simp only [phi, LinearMap.coe_mk, AddHom.coe_mk] at hv
      rw [Finset.sum_eq_single j0] at hv
      · simp only [Pi.single_eq_same, one_mul] at hv
        exact hj0 (eq_zero_of_pow_eq_zero hv)
      · intro j _ hjj; simp [Pi.single_eq_of_ne hjj]
      · intro h; exact (h (Finset.mem_univ j0)).elim
    let K : Submodule F4 (Fin n → F4) := LinearMap.ker phi
    have hKdim : Module.finrank F4 K = n - 1 := by
      have hsurj : LinearMap.range phi = ⊤ := by
        obtain ⟨v, hv⟩ := hphi_ex
        ext c
        simp only [Submodule.mem_top, iff_true, LinearMap.mem_range]
        refine ⟨(c * (phi v)⁻¹) • v, ?_⟩
        rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv, mul_one]
      have hrn := LinearMap.finrank_range_add_finrank_ker phi
      rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at hrn
      change 1 + Module.finrank F4 K = n at hrn
      omega
    let L1sub : Submodule F4 (SplitV n) := K.map (graphMap A)
    let L2sub : Submodule F4 (SplitV n) := K.map (graphMap Q)
    have hL1dim : Module.finrank F4 L1sub = n - 1 := by
      have := LinearMap.finrank_range_of_inj (f := (graphMap A).comp K.subtype)
        ((graphMap_inj A).comp Subtype.val_injective)
      have hrange : LinearMap.range ((graphMap A).comp K.subtype) = L1sub := by
        ext v; simp [L1sub]
      rw [← hrange, this, hKdim]
    have hL2dim : Module.finrank F4 L2sub = n - 1 := by
      have := LinearMap.finrank_range_of_inj (f := (graphMap Q).comp K.subtype)
        ((graphMap_inj Q).comp Subtype.val_injective)
      have hrange : LinearMap.range ((graphMap Q).comp K.subtype) = L2sub := by
        ext v; simp [L2sub]
      rw [← hrange, this, hKdim]
    have hL1leA : L1sub ≤ (graphPoint A).1 := by
      rintro _ ⟨t, -, rfl⟩; exact ⟨t, rfl⟩
    have hL1leP : L1sub ≤ (graphPoint P).1 := by
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨t, ?_⟩
      ext i
      · rfl
      · simp only [graphMap, LinearMap.coe_mk, AddHom.coe_mk]
        have ht0 : ∑ j, t j * x j ^ 2 = 0 := ht
        calc (∑ j, P.val i j * t j)
            = ∑ j, (A.val i j * t j + x i * (t j * x j ^ 2)) := by
                apply Finset.sum_congr rfl; intro j _; rw [hP i j]; ring
          _ = (∑ j, A.val i j * t j) + x i * (∑ j, t j * x j ^ 2) := by
                rw [Finset.sum_add_distrib, Finset.mul_sum]
          _ = ∑ j, A.val i j * t j := by rw [ht0, mul_zero, add_zero]
    have hL2leQ : L2sub ≤ (graphPoint Q).1 := by
      rintro _ ⟨t, -, rfl⟩; exact ⟨t, rfl⟩
    have hL2leR : L2sub ≤ (graphPoint R).1 := by
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨t, ?_⟩
      ext i
      · rfl
      · simp only [graphMap, LinearMap.coe_mk, AddHom.coe_mk]
        have ht0 : ∑ j, t j * x j ^ 2 = 0 := ht
        calc (∑ j, R.val i j * t j)
            = ∑ j, (Q.val i j * t j + x i * (t j * x j ^ 2)) := by
                apply Finset.sum_congr rfl; intro j _; rw [hR i j]; ring
          _ = (∑ j, Q.val i j * t j) + x i * (∑ j, t j * x j ^ 2) := by
                rw [Finset.sum_add_distrib, Finset.mul_sum]
          _ = ∑ j, Q.val i j * t j := by rw [ht0, mul_zero, add_zero]
    let L1 : SplitTISub n (n - 1) :=
      ⟨L1sub, hL1dim, fun u hu v hv => (graphPoint A).2.2 u (hL1leA hu) v (hL1leA hv)⟩
    let L2 : SplitTISub n (n - 1) :=
      ⟨L2sub, hL2dim, fun u hu v hv => (graphPoint Q).2.2 u (hL2leQ hu) v (hL2leQ hv)⟩
    have h0x_not1 : ((0 : Fin n → F4), x) ∉ L1sub := by
      rintro ⟨t, -, ht⟩
      have ht0 : t = 0 := congrArg Prod.fst ht
      have hx0 : x = 0 := by
        have := congrArg Prod.snd ht
        simp only [graphMap, LinearMap.coe_mk, AddHom.coe_mk, ht0, Pi.zero_apply, mul_zero,
          Finset.sum_const_zero] at this
        exact this.symm
      exact hx hx0
    have h0x_perp1 : ((0 : Fin n → F4), x) ∈ perp L1sub := by
      rintro _ ⟨t, ht, rfl⟩
      unfold splitHerm graphMap
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, zero_mul, zero_add]
      have ht0 : ∑ j, t j * x j ^ 2 = 0 := ht
      have hsq : (∑ j, t j * x j ^ 2) ^ 2 = 0 := by rw [ht0, zero_pow (by norm_num)]
      rw [F4_sum_pow_two] at hsq
      convert hsq using 1
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_pow, F4_sq_sq, mul_comm]
    let Msub : Submodule F4 (SplitV n) := L1sub ⊔ (F4 ∙ ((0 : Fin n → F4), x))
    have hMdim : Module.finrank F4 Msub = n := by
      rw [finrank_sup_span_eq L1sub h0x_not1, hL1dim]; omega
    have hMiso : ∀ u ∈ Msub, ∀ v ∈ Msub, splitHerm u v = 0 :=
      sup_span_iso L1.2.2 h0x_perp1 (by unfold splitHerm; simp)
    let M : SplitTISub n n := ⟨Msub, hMdim, hMiso⟩
    have hL2leM : L2sub ≤ Msub := by
      rintro _ ⟨t, ht, rfl⟩
      have ht0 : ∑ j, t j * x j ^ 2 = 0 := ht
      let c : F4 := ∑ j, t j * y j ^ 2
      have hdiff : graphMap Q t = graphMap A t + c • ((0 : Fin n → F4), x) := by
        ext i
        · simp [graphMap]
        · simp only [graphMap, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_add, Prod.smul_snd,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          calc (∑ j, Q.val i j * t j)
              = ∑ j, (A.val i j * t j + x i * (t j * y j ^ 2) + y i * (t j * x j ^ 2)) := by
                  apply Finset.sum_congr rfl; intro j _; rw [hQ i j]; ring
            _ = (∑ j, A.val i j * t j) + x i * c + y i * (∑ j, t j * x j ^ 2) := by
                  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
            _ = (∑ j, A.val i j * t j) + c * x i := by
                  rw [ht0, mul_zero, add_zero, mul_comm (x i) c]
      rw [hdiff]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨t, ht, rfl⟩)
        (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)))
    have hAP_ne : graphPoint A ≠ graphPoint P := by
      intro heq
      obtain ⟨j0, hj0⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
      have hmem : graphMap P (Pi.single j0 1) ∈ (graphPoint A).1 := by
        have := congrArg Subtype.val heq
        exact this ▸ ⟨Pi.single j0 1, rfl⟩
      rcases hmem with ⟨t, ht⟩
      have ht_eq : t = Pi.single j0 1 := congrArg Prod.fst ht
      subst ht_eq
      have hsnd := congrFun (congrArg Prod.snd ht) j0
      simp only [graphMap, LinearMap.coe_mk, AddHom.coe_mk] at hsnd
      rw [Finset.sum_eq_single j0, Finset.sum_eq_single j0] at hsnd
      · simp only [Pi.single_eq_same, mul_one, hP j0 j0] at hsnd
        have h3 : x j0 ^ 3 = 0 := by
          linear_combination -hsnd
        rw [F4_pow_three_eq_one hj0] at h3
        exact one_ne_zero h3
      · intro j _ hjj; simp [Pi.single_eq_of_ne hjj]
      · intro h; exact (h (Finset.mem_univ j0)).elim
      · intro j _ hjj; simp [Pi.single_eq_of_ne hjj]
      · intro h; exact (h (Finset.mem_univ j0)).elim
    have hQR_ne : graphPoint Q ≠ graphPoint R := by
      intro heq
      obtain ⟨j0, hj0⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
      have hmem : graphMap R (Pi.single j0 1) ∈ (graphPoint Q).1 := by
        have := congrArg Subtype.val heq
        exact this ▸ ⟨Pi.single j0 1, rfl⟩
      rcases hmem with ⟨t, ht⟩
      have ht_eq : t = Pi.single j0 1 := congrArg Prod.fst ht
      subst ht_eq
      have hsnd := congrFun (congrArg Prod.snd ht) j0
      simp only [graphMap, LinearMap.coe_mk, AddHom.coe_mk] at hsnd
      rw [Finset.sum_eq_single j0, Finset.sum_eq_single j0] at hsnd
      · simp only [Pi.single_eq_same, mul_one, hR j0 j0] at hsnd
        have h3 : x j0 ^ 3 = 0 := by
          linear_combination -hsnd
        rw [F4_pow_three_eq_one hj0] at h3
        exact one_ne_zero h3
      · intro j _ hjj; simp [Pi.single_eq_of_ne hjj]
      · intro h; exact (h (Finset.mem_univ j0)).elim
      · intro j _ hjj; simp [Pi.single_eq_of_ne hjj]
      · intro h; exact (h (Finset.mem_univ j0)).elim
    have hM_ne_graph : ∀ G : HermFn n, graphPoint G ≠ M := by
      intro G heq
      have hmem : ((0 : Fin n → F4), x) ∈ (graphPoint G).1 := by
        have := congrArg Subtype.val heq
        exact this.symm ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      rcases hmem with ⟨t, ht⟩
      have ht0 : t = 0 := congrArg Prod.fst ht
      have hx0 : x = 0 := by
        have := congrArg Prod.snd ht
        simp only [graphMap, LinearMap.coe_mk, AddHom.coe_mk, ht0, Pi.zero_apply, mul_zero,
          Finset.sum_const_zero] at this
        exact this.symm
      exact hx hx0
    have hsum1 : f (graphPoint A) + f (graphPoint P) + f M = 0 := by
      obtain ⟨P1, Q1, R1, hT1⟩ := line_triple_exists hn L1
      have h0 := hf L1
      rw [finsum_line_eq hT1] at h0
      obtain ⟨-, -, -, hiff1, -⟩ := hT1
      exact perm3_sum_zero hAP_ne (hM_ne_graph A) (hM_ne_graph P)
        ((hiff1 (graphPoint A)).mp hL1leA)
        ((hiff1 (graphPoint P)).mp hL1leP)
        ((hiff1 M).mp le_sup_left) f h0
    have hsum2 : f (graphPoint Q) + f (graphPoint R) + f M = 0 := by
      obtain ⟨P2, Q2, R2, hT2⟩ := line_triple_exists hn L2
      have h0 := hf L2
      rw [finsum_line_eq hT2] at h0
      obtain ⟨-, -, -, hiff2, -⟩ := hT2
      exact perm3_sum_zero hQR_ne (hM_ne_graph Q) (hM_ne_graph R)
        ((hiff2 (graphPoint Q)).mp hL2leQ)
        ((hiff2 (graphPoint R)).mp hL2leR)
        ((hiff2 M).mp hL2leM) f h0
    change f (graphPoint A) + f (graphPoint P) = f (graphPoint Q) + f (graphPoint R)
    rw [zmod2_eq_iff_add_eq_zero]
    have hadd := congrArg₂ (· + ·) hsum1 hsum2
    linear_combination hadd - zmod2_add_self (f M)

private lemma eq_graphPoint_of_inf_vert_eq_bot {n : ℕ} (X : SplitTISub n n)
    (hbot : X.1 ⊓ vertSub n = ⊥) : ∃ A : HermFn n, X = graphPoint A := by
  let fstX : X.1 →ₗ[F4] (Fin n → F4) :=
    (LinearMap.fst F4 (Fin n → F4) (Fin n → F4)).comp X.1.subtype
  have hinj : Function.Injective fstX := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨v, hvX⟩ hv0
    have hvV : v ∈ vertSub n := hv0
    have hmem : v ∈ X.1 ⊓ vertSub n := ⟨hvX, hvV⟩
    rw [hbot] at hmem
    exact Subtype.ext hmem
  have hsurj : Function.Surjective fstX := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hinj, X.2.1, Module.finrank_pi, Fintype.card_fin]
  let e : X.1 ≃ₗ[F4] (Fin n → F4) := LinearEquiv.ofBijective fstX ⟨hinj, hsurj⟩
  let M : (Fin n → F4) →ₗ[F4] (Fin n → F4) :=
    (LinearMap.snd F4 (Fin n → F4) (Fin n → F4)).comp (X.1.subtype.comp e.symm.toLinearMap)
  have hM_mem : ∀ t : Fin n → F4, (t, M t) ∈ X.1 := by
    intro t
    have hfst : (e.symm t : SplitV n).1 = t := e.apply_symm_apply t
    have heq : ((t, M t) : SplitV n) = (e.symm t : SplitV n) := by
      ext i
      · exact (congrFun hfst i).symm
      · rfl
    rw [heq]
    exact (e.symm t).2
  let Af : Fin n → Fin n → F4 := fun i j => M (Pi.single j 1) i
  have hAf : ∀ i j, Af i j = Af j i ^ 2 := by
    intro i j
    have h0 := X.2.2 _ (hM_mem (Pi.single j 1)) _ (hM_mem (Pi.single i 1))
    unfold splitHerm at h0
    rw [Finset.sum_add_distrib] at h0
    have h1 : (∑ k : Fin n, (Pi.single j (1 : F4) : Fin n → F4) k * M (Pi.single i 1) k ^ 2) =
        Af j i ^ 2 := by
      rw [Finset.sum_eq_single j]
      · simp [Af]
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro h; exact (h (Finset.mem_univ j)).elim
    have h2 : (∑ k : Fin n, M (Pi.single j 1) k * (Pi.single i (1 : F4) : Fin n → F4) k ^ 2) =
        Af i j := by
      rw [Finset.sum_eq_single i]
      · simp [Af]
      · intro k _ hki; simp [Pi.single_eq_of_ne hki]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [h1, h2] at h0
    linear_combination h0 - F4_add_self (Af j i ^ 2)
  let A : HermFn n := ⟨Af, hAf⟩
  refine ⟨A, ?_⟩
  apply Subtype.ext
  have hle : (graphPoint A).1 ≤ X.1 := by
    rintro _ ⟨t, rfl⟩
    have hMt : M t = fun i => ∑ j, Af i j * t j := by
      have ht : t = ∑ j, t j • Pi.single j (1 : F4) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [ht]
      rw [map_sum]
      ext i
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Af, mul_comm]
    change (t, fun i => ∑ j, Af i j * t j) ∈ X.1
    rw [← hMt]
    exact hM_mem t
  exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [(graphPoint A).2.1, X.2.1])).symm

theorem chartRestrict_injOn {n : ℕ} (hn : 1 ≤ n) :
    Set.InjOn (chartRestrict (n := n)) (SplitLineCocycles n) := by
  intro f hf g hg hfg
  funext X
  suffices hall : ∀ h : ℕ, ∀ Y : SplitTISub n n,
      Module.finrank F4 ↥(Y.1 ⊓ vertSub n) = h → f Y = g Y by
    exact hall _ X rfl
  intro h
  induction h with
  | zero =>
    intro Y hY
    have hbot : Y.1 ⊓ vertSub n = ⊥ := Submodule.finrank_eq_zero.mp hY
    obtain ⟨A, rfl⟩ := eq_graphPoint_of_inf_vert_eq_bot Y hbot
    exact congrFun hfg A
  | succ h ih =>
    intro Y hY
    have hne_bot : Y.1 ⊓ vertSub n ≠ ⊥ := by
      intro hb; rw [hb, finrank_bot] at hY; omega
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    let vY : Y.1 := ⟨v, hv_mem.1⟩
    have hvY_ne : vY ≠ 0 := fun h0 => hv_ne (congrArg Subtype.val h0)
    obtain ⟨L', hcompl⟩ := Submodule.exists_isCompl (F4 ∙ vY)
    let Lsub : Submodule F4 (SplitV n) := L'.map Y.1.subtype
    have hLdim : Module.finrank F4 Lsub = n - 1 := by
      have h1 : Module.finrank F4 (F4 ∙ vY) = 1 := finrank_span_singleton hvY_ne
      have h2 := Submodule.finrank_add_eq_of_isCompl hcompl
      rw [h1, Y.2.1] at h2
      have h3 : Module.finrank F4 Lsub = Module.finrank F4 L' :=
        Submodule.finrank_map_subtype_eq Y.1 L'
      omega
    have hLleY : Lsub ≤ Y.1 := by
      rintro _ ⟨w, -, rfl⟩; exact w.2
    have hv_notL : v ∉ Lsub := by
      rintro ⟨w, hwL', hwv⟩
      have hw_eq : w = vY := Subtype.ext hwv
      have hinf : vY ∈ (F4 ∙ vY) ⊓ L' := ⟨Submodule.mem_span_singleton_self vY, hw_eq ▸ hwL'⟩
      rw [hcompl.inf_eq_bot] at hinf
      exact hvY_ne hinf
    let L : SplitTISub n (n - 1) :=
      ⟨Lsub, hLdim, fun x hx y hy => Y.2.2 x (hLleY hx) y (hLleY hy)⟩
    obtain ⟨P, Q, R, hT⟩ := line_triple_exists hn L
    have hLvert : Module.finrank F4 ↥(L.1 ⊓ vertSub n) = h := by
      have hlt : L.1 ⊓ vertSub n < Y.1 ⊓ vertSub n := by
        refine lt_of_le_of_ne (inf_le_inf_right _ hLleY) ?_
        intro heq
        have : v ∈ L.1 ⊓ vertSub n := heq ▸ hv_mem
        exact hv_notL this.1
      have h1 := Submodule.finrank_lt_finrank_of_lt hlt
      have hsup_le : L.1 ⊔ (Y.1 ⊓ vertSub n) ≤ Y.1 := sup_le hLleY inf_le_left
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq L.1 (Y.1 ⊓ vertSub n)
      have hinf_eq : L.1 ⊓ (Y.1 ⊓ vertSub n) = L.1 ⊓ vertSub n := by
        rw [← inf_assoc, inf_eq_left.mpr hLleY]
      rw [hinf_eq, hLdim, hY] at hmod
      have h2 := Submodule.finrank_mono hsup_le
      rw [Y.2.1] at h2
      omega
    have hT_copy := hT
    obtain ⟨-, -, -, hiff, hPvert, hQvert, -, -⟩ := hT_copy
    have hY_eq_R : Y = R := by
      rcases (hiff Y).mp hLleY with rfl | rfl | rfl
      · exfalso; omega
      · exfalso; omega
      · rfl
    subst hY_eq_R
    have hfP : f P = g P := ih P (by rw [hPvert, hLvert])
    have hfQ : f Q = g Q := ih Q (by rw [hQvert, hLvert])
    have hfL := hf L
    have hgL := hg L
    rw [finsum_line_eq hT] at hfL hgL
    rw [zmod2_eq_iff_add_eq_zero]
    have hadd := congrArg₂ (· + ·) hfL hgL
    rw [hfP, hfQ] at hadd
    linear_combination hadd - zmod2_add_self (g P) - zmod2_add_self (g Q)

private instance instFiniteHermFn (n : ℕ) : Finite (HermFn n) := by
  unfold HermFn
  infer_instance

theorem ncard_splitLineCocycles_le_chartB {n : ℕ} (hn : 1 ≤ n) :
    (SplitLineCocycles n).ncard ≤ (ChartB n).ncard :=
  Set.ncard_le_ncard_of_injOn chartRestrict
    (fun _ hf => chartRestrict_mem hn hf)
    (chartRestrict_injOn hn)
    (Set.toFinite (ChartB n))

/-! ### Section 6: Assembly theorem combining upper and lower bounds -/

theorem main_of_bounds
    (hUpper : ∀ n : ℕ, 1 ≤ n → (ChartB n).ncard ≤ 2 ^ ((4 ^ n + 2) / 3))
    (hLower : ∀ n : ℕ, 1 ≤ n →
      (∀ L : SplitTISub n (n - 1), ∃ P Q R, LineTriple L P Q R) →
      2 ^ ((4 ^ n + 2) / 3) ≤ (SplitLineCocycles n).ncard) :
    ∀ n : ℕ, 1 ≤ n → (LineCocycles n).ncard = 2 ^ ((4 ^ n + 2) / 3) := by
  intro n hn
  rw [ncard_lineCocycles_eq]
  exact le_antisymm
    ((ncard_splitLineCocycles_le_chartB hn).trans (hUpper n hn))
    (hLower n hn (line_triple_exists hn))

end

end A047849

/-!
## An integral lift for the lower bound

The integer row associated to a point has an exact additive relation on
each ordered triple. The vertical point and one point above each projective
direction give a triangular independent family. We take binary functionals
on the free span of all rows so that no rank is lost on passing to characteristic two.

Codex 4e1cd5b1, with Concord collaborators d6d80914 and 62c1c436.
-/

namespace PolarLower

open Module

/-- Count binary functions obtained by restricting integral lattice functionals to a generating family. -/
theorem lattice_count {P V I : Type} [Finite P] [Finite V] [Finite I]
    (row : P → V → ℤ) (w : I → P) (hind : LinearIndependent ℤ (row ∘ w))
    (C : Set (P → ZMod 2))
    (good : ∀ f : P → ZMod 2,
      (∀ a b c, row a + row b = row c → f a + f b = f c) → f ∈ C) :
    2 ^ Nat.card I ≤ C.ncard := by
  classical
  let M := Submodule.span ℤ (Set.range row)
  let r : P → M := fun p => ⟨row p, Submodule.subset_span (Set.mem_range_self p)⟩
  let eval : (M →ₗ[ℤ] ZMod 2) → (P → ZMod 2) := fun l p => l (r p)
  have im : ∀ l, eval l ∈ C := by
    intro l
    apply good
    intro a b c he
    have e : r a + r b = r c := Subtype.ext he
    exact (map_add l (r a) (r b)).symm.trans (congrArg l e)
  have inj : Function.Injective eval := by
    intro f g h
    apply LinearMap.ext
    rintro ⟨x,hx⟩
    change x ∈ Submodule.span ℤ (Set.range row) at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p,rfl⟩ := hx
      exact congrFun h p
    | zero =>
      change f 0 = g 0
      simp
    | add x y hx hy hx' hy' =>
      change f (⟨x,hx⟩ + ⟨y,hy⟩ : M) = g (⟨x,hx⟩ + ⟨y,hy⟩ : M)
      rw [map_add,map_add,hx',hy']
    | smul a x hx hx' =>
      change f (a • (⟨x,hx⟩ : M)) = g (a • (⟨x,hx⟩ : M))
      rw [map_smul,map_smul,hx']
  have hi : LinearIndependent ℤ (r ∘ w) := by
    apply LinearIndependent.of_comp M.subtype
    exact hind
  let b := Free.chooseBasis ℤ M
  let φ := b.constr ℤ (M' := ZMod 2)
  have he := Set.ncard_range_of_injective (inj.comp φ.injective)
  have le : (Set.range (eval ∘ φ)).ncard ≤ C.ncard := by
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨x,rfl⟩
    exact im _
  rw [he, Nat.card_fun, Nat.card_zmod] at le
  let := Fintype.ofFinite I
  have hh : Nat.card I ≤ Nat.card (Free.ChooseBasisIndex ℤ M) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← finrank_eq_card_basis b]
    exact hi.fintype_card_le_finrank
  exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hh) le

end PolarLower

namespace A047849
open OMA.S_oeis_a047849 Module
variable {n : ℕ}

private lemma four (a : F4) : a ^ 4 = a := by
  let := Fintype.ofFinite F4
  have hc : Nat.card F4 = 4 := GaloisField.card _ _ (by decide)
  rw [← hc, Nat.card_eq_fintype_card, FiniteField.pow_card]

private lemma polar_two : (2 : F4) = 0 := by
  exact_mod_cast CharP.cast_eq_zero F4 2

private lemma polar_cancel {a b : F4} (h : a + b = 0) : a = b := by
  exact add_right_cancel (h.trans (by rw [← two_mul, polar_two, zero_mul] : 0 = b + b))

private lemma polar_pair_sq (x y : Fin n → F4) :
    (∑ i, x i * y i ^ 2) ^ 2 = ∑ i, y i * x i ^ 2 := by
  rw [← frobenius_def, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [frobenius_def, mul_pow, ← pow_mul, show 2 * 2 = 4 by rfl, four, mul_comm]

private lemma polar_same (P : SplitTISub n n) {t y z : Fin n → F4}
    (hy : (t,y) ∈ P.1) (hz : (t,z) ∈ P.1) :
    (∑ i, t i * y i ^ 2) = ∑ i, t i * z i ^ 2 := by
  have h := P.property.2 _ hy _ hz
  have h' := P.property.2 _ hy _ hy
  simp only [splitHerm, Finset.sum_add_distrib] at h h'
  exact (polar_cancel h').trans (polar_cancel h).symm

private lemma polar_binary (P : SplitTISub n n) {t y : Fin n → F4} (hy : (t,y) ∈ P.1) :
    (∑ i, t i * y i ^ 2) = 0 ∨ (∑ i, t i * y i ^ 2) = 1 := by
  have h := P.property.2 _ hy _ hy
  simp only [splitHerm, Finset.sum_add_distrib] at h
  have hh := (polar_pair_sq t y).trans (polar_cancel h).symm
  rw [sq] at hh
  rw [← sub_eq_zero, ← mul_sub_one, mul_eq_zero, sub_eq_zero] at hh
  exact hh

private noncomputable def polar_row (P : SplitTISub n n) (t : Fin n → F4) : ℤ := by
  classical
  exact if h : ∃ y : Fin n → F4, (t,y) ∈ P.1 then
    (2:ℤ)^finrank F4 ↥(P.1 ⊓ vertSub n) *
      (if (∑ i, t i * (Classical.choose h) i ^ 2) = 0 then 1 else -1)
  else 0

open scoped Classical in
private lemma polar_eval (P : SplitTISub n n) {t y : Fin n → F4} (hy : (t,y) ∈ P.1) :
    polar_row P t = (2:ℤ)^finrank F4 ↥(P.1 ⊓ vertSub n) *
      (if (∑ i, t i * y i ^ 2) = 0 then 1 else -1) := by
  classical
  have h : ∃ z, (t,z) ∈ P.1 := ⟨y,hy⟩
  rw [polar_row, dif_pos h, polar_same P (Classical.choose_spec h) hy]

private lemma polar_zero (P : SplitTISub n n) (t : Fin n → F4) (h : ¬∃ y, (t,y) ∈ P.1) :
    polar_row P t = 0 := by
  rw [polar_row, dif_neg h]

private lemma polar_mem {k : ℕ} (P : SplitTISub n k) (t : Fin n → F4) :
    t ∈ Submodule.map (LinearMap.fst F4 (Fin n → F4) (Fin n → F4)) P.1 ↔
      ∃ y, (t,y) ∈ P.1 := by
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨⟨x,y⟩,h,rfl⟩
    exact ⟨y,h⟩
  · rintro ⟨y,h⟩
    exact ⟨(t,y),h,rfl⟩

private lemma polar_prod_dim {V : Type} [AddCommGroup V] [Module F4 V] [FiniteDimensional F4 V]
    (p q : Submodule F4 V) :
    finrank F4 ↥(p.prod q) = finrank F4 p + finrank F4 q := by
  let e : ↥(p.prod q) ≃ₗ[F4] (p × q) :=
    { toFun := fun x => (⟨x.1.1,x.2.1⟩,⟨x.1.2,x.2.2⟩)
      invFun := fun z => ⟨(z.1.1,z.2.1),z.1.2,z.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.finrank_eq.trans finrank_prod

private lemma polar_point (v : Fin n → F4) :
    ∃ P : SplitTISub n n, ∀ t, (∃ y, (t,y) ∈ P.1) ↔ t ∈ Submodule.span F4 {v} := by
  let W := Submodule.span F4 {v}
  let l : (Fin n → F4) →ₗ[F4] F4 :=
    { toFun := fun y => ∑ i, y i * v i ^ 2
      map_add' := fun y z => by simp [add_mul,Finset.sum_add_distrib]
      map_smul' := fun a y => by simp [Finset.mul_sum,mul_assoc] }
  have rank : finrank F4 W = finrank F4 l.range := by
    by_cases h : v = 0
    · have h0 : l = 0 := by ext y; simp [l,h]
      have hw : W = ⊥ := Submodule.span_singleton_eq_bot.mpr h
      have hl : l.range = ⊥ := by rw [h0]; exact LinearMap.range_zero
      rw [hw,hl]
      simp
    · have onto : Function.Surjective l := by
        obtain ⟨i,hi⟩ := Function.ne_iff.mp h
        change v i ≠ 0 at hi
        intro a
        refine ⟨Pi.single i (a / v i ^ 2), ?_⟩
        change (∑ j, (Pi.single i (a / v i ^ 2) : Fin n → F4) j * v j ^ 2) = a
        rw [Finset.sum_eq_single i]
        · simp [div_mul_cancel₀ _ (pow_ne_zero 2 hi)]
        · intro j _ hj
          simp [Pi.single_eq_of_ne hj]
        · simp
      rw [LinearMap.range_eq_top.mpr onto]
      simp [W,finrank_span_singleton h]
  have orth : ∀ (y x : Fin n → F4), y ∈ l.ker → x ∈ W → (∑ i, y i * x i ^ 2) = 0 := by
    intro y x hy hx
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
    change (∑ i, y i * v i ^ 2) = 0 at hy
    calc
      _ = a ^ 2 * ∑ i, y i * v i ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Pi.smul_apply,smul_eq_mul]
        ring
      _ = 0 := by rw [hy,mul_zero]
  have dim : finrank F4 ↥(W.prod l.ker) = n := by
    rw [polar_prod_dim, rank, l.finrank_range_add_finrank_ker, finrank_pi, Fintype.card_fin]
  have iso : ∀ x ∈ W.prod l.ker, ∀ y ∈ W.prod l.ker, splitHerm x y = 0 := by
    rintro ⟨t,a⟩ ⟨ht,ha⟩ ⟨u,b⟩ ⟨hu,hb⟩
    simp only [splitHerm, Finset.sum_add_distrib]
    rw [← polar_pair_sq b t, orth b t hb ht, orth a u ha hu]
    norm_num
  refine ⟨⟨W.prod l.ker,dim,iso⟩,fun t => ⟨?_,?_⟩⟩
  · rintro ⟨y,hy⟩
    exact hy.1
  · intro ht
    exact ⟨0, ht, l.ker.zero_mem⟩

private lemma polar_line {L : SplitTISub n (n-1)} {P Q R : SplitTISub n n}
    (h : LineTriple L P Q R) : polar_row P + polar_row Q = polar_row R := by
  classical
  obtain ⟨_,_,_,pts,hp,hq,hr,pq,rl,sgn⟩ := h
  have lp : L.1 ≤ P.1 := (pts P).mpr (.inl rfl)
  have lq : L.1 ≤ Q.1 := (pts Q).mpr (.inr (.inl rfl))
  have lr : L.1 ≤ R.1 := (pts R).mpr (.inr (.inr rfl))
  funext t
  rw [Pi.add_apply]
  by_cases hl : ∃ y, (t,y) ∈ L.1
  · obtain ⟨y,hy⟩ := hl
    rw [polar_eval P (lp hy),polar_eval Q (lq hy),polar_eval R (lr hy),hp,hq,hr,pow_succ]
    ring
  have noR : ¬∃ y, (t,y) ∈ R.1 := by rwa [← polar_mem, rl, polar_mem]
  rw [polar_zero R t noR]
  have eq : (∃ y, (t,y) ∈ P.1) ↔ (∃ y, (t,y) ∈ Q.1) := by
    rw [← polar_mem, ← polar_mem Q, pq]
  by_cases ep : ∃ y, (t,y) ∈ P.1
  · obtain ⟨b,hb⟩ := eq.mp ep
    obtain ⟨a,ha⟩ := ep
    have neq := (sgn t a b ha hb).2 (fun ht => hl ((polar_mem L t).mp ht))
    rw [polar_eval P ha,polar_eval Q hb,hp,hq]
    rcases polar_binary P ha with h0|h1
    · rw [h0,zero_add] at neq
      simp [h0,neq]
    · rw [h1] at neq
      have hb0 := add_left_cancel (neq.trans (add_zero (1:F4)).symm)
      simp [h1,hb0]
  · rw [polar_zero P t ep, polar_zero Q t (mt eq.mpr ep), zero_add]

private lemma polar_good (hLine : ∀ L : SplitTISub n (n - 1), ∃ P Q R, LineTriple L P Q R)
    (f : SplitTISub n n → ZMod 2)
    (hf : ∀ P Q R, polar_row P + polar_row Q = polar_row R → f P + f Q = f R) :
    f ∈ SplitLineCocycles n := by
  classical
  intro L
  obtain ⟨P,Q,R,h⟩ := hLine L
  have e := hf P Q R (polar_line h)
  obtain ⟨hpq,hpr,hqr,pts,_⟩ := h
  rw [finsum_cond_eq_sum_of_cond_iff f (t := {P,Q,R}) (by
    intro X _
    simpa only [Finset.mem_insert, Finset.mem_singleton] using pts X)]
  rw [Finset.sum_insert (by simp [hpq,hpr]),Finset.sum_insert (by simp [hqr]),
    Finset.sum_singleton, ← add_assoc,e,CharTwo.add_self_eq_zero]

private abbrev PolarDir (n : ℕ) := Projectivization F4 (Fin n → F4)

private noncomputable def polar_rep : Option (PolarDir n) → Fin n → F4
  | none => 0
  | some p => p.rep

private lemma polar_card (n : ℕ) : Nat.card (Option (PolarDir n)) = (4 ^ n + 2) / 3 := by
  let := Fintype.ofFinite (PolarDir n)
  have hc : Nat.card F4 = 4 := GaloisField.card _ _ (by decide)
  have h := Projectivization.card F4 (Fin n → F4)
  rw [Nat.card_fun, hc, Nat.card_fin] at h
  change 4 ^ n - 1 = Nat.card (PolarDir n) * (4 - 1) at h
  rw [Nat.card_eq_fintype_card] at h
  rw [Nat.card_eq_fintype_card, Fintype.card_option]
  have hp : 0 < 4 ^ n := by positivity
  omega

private lemma polar_triangular (w : Option (PolarDir n) → SplitTISub n n)
    (hw : ∀ i t, (∃ y, (t,y) ∈ (w i).1) ↔ t ∈ Submodule.span F4 {polar_rep i}) :
    LinearIndependent ℤ (polar_row ∘ w) := by
  classical
  let := Fintype.ofFinite (PolarDir n)
  have diag (i) : polar_row (w i) (polar_rep i) ≠ 0 := by
    obtain ⟨y,hy⟩ := (hw i _).mpr (Submodule.mem_span_singleton_self _)
    rw [polar_eval _ hy]
    split <;> exact mul_ne_zero (by positivity) (by decide)
  rw [Fintype.linearIndependent_iff]
  intro f hf
  have eq (x : Fin n → F4) : (∑ i, f i * polar_row (w i) x) = 0 := by
    have h := congrFun hf x
    rw [Finset.sum_apply,Pi.zero_apply] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro i _
    change f i * polar_row (w i) x = f i • (polar_row (w i) x)
    exact (zsmul_eq_mul _ _).symm
  have key (p : PolarDir n) : f (some p) = 0 := by
    have e := eq p.rep
    rw [Finset.sum_eq_single (some p)] at e
    · exact (mul_eq_zero.mp e).resolve_right (diag (some p))
    · intro j _ hj
      suffices h : ¬∃ y, (p.rep,y) ∈ (w j).1 by rw [polar_zero _ _ h, mul_zero]
      rw [hw]
      intro h
      cases j with
      | none =>
        apply p.rep_nonzero
        simpa [polar_rep] using h
      | some q =>
        obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp h
        have ha0 : a ≠ 0 := by
          intro h0
          rw [h0,zero_smul] at ha
          exact p.rep_nonzero ha.symm
        have h' := (Projectivization.mk_eq_mk_iff F4 _ _ p.rep_nonzero q.rep_nonzero).mpr
          ⟨Units.mk0 a ha0,ha⟩
        rw [Projectivization.mk_rep,Projectivization.mk_rep] at h'
        exact hj (congrArg some h'.symm)
    · simp
  rintro (_|p)
  · have e := eq 0
    rw [Finset.sum_eq_single none] at e
    · exact (mul_eq_zero.mp e).resolve_right (diag none)
    · rintro (_|p) _ h
      · exact (h rfl).elim
      · rw [key,zero_mul]
    · simp
  · exact key p

/-- The projective directions and the origin yield independent integral rows.
Binary functionals on the full integer span then give distinct cocycles. -/
theorem split_lower (n : ℕ) (_hn : 1 ≤ n)
    (hLine : ∀ L : SplitTISub n (n - 1), ∃ P Q R, LineTriple L P Q R) :
    2 ^ ((4 ^ n + 2) / 3) ≤ (SplitLineCocycles n).ncard := by
  classical
  let : Finite (SplitTISub n n) := by unfold SplitTISub; infer_instance
  choose w hw using fun i : Option (PolarDir n) => polar_point (polar_rep i)
  rw [← polar_card]
  exact PolarLower.lattice_count polar_row w (polar_triangular w hw)
    (SplitLineCocycles n) (polar_good hLine)

end A047849

/-!
# The chart bound via the highest nonzero difference

The leading differences are symmetric and multilinear after extension
to the four-element field. The line relations give quadratic identities
by polarization. Independent permutations of rows and columns, and
exchanges of doubled rows with single columns, leave a separating family
indexed by pairs of subsets whose sizes agree modulo three.

Codex d6d80914 with Codex 4e1cd5b1 (polarization and binary descent).
-/

namespace PolarWord
open Multiset
variable {ι F : Type} [Zero F]
abbrev Word (ι : Type) := Multiset (ι × ι)
def rows (w : Word ι) := w.map Prod.fst
def cols (w : Word ι) := w.map Prod.snd
def flip (w : Word ι) : Word ι := w.map Prod.swap

@[simp] lemma rows_cons (i j : ι) (w : Word ι) :
    rows ((i,j) ::ₘ w) = i ::ₘ rows w := by simp [rows]
@[simp] lemma cols_cons (i j : ι) (w : Word ι) :
    cols ((i,j) ::ₘ w) = j ::ₘ cols w := by simp [cols]
@[simp] lemma rows_flip (w : Word ι) : rows (flip w) = cols w := by
  simp [rows,cols,flip]
@[simp] lemma cols_flip (w : Word ι) : cols (flip w) = rows w := by
  simp [rows,cols,flip]
@[simp] lemma flip_cons (i j : ι) (w : Word ι) :
    flip ((i,j) ::ₘ w) = (j,i) ::ₘ flip w := by simp [flip]
@[simp] lemma flip_flip (w : Word ι) : flip (flip w) = w := by simp [flip]
@[simp] lemma rows_card (w : Word ι) : (rows w).card = w.card := by simp [rows]
@[simp] lemma cols_card (w : Word ι) : (cols w).card = w.card := by simp [cols]

structure Rules (f : Word ι → F) : Prop where
  swap : ∀ i j k l w, f ((i,j) ::ₘ (k,l) ::ₘ w) = f ((i,l) ::ₘ (k,j) ::ₘ w)
  sq : ∀ i j w, f ((i,j) ::ₘ (i,j) ::ₘ w) = 0
  diag : ∀ i l w, f ((i,i) ::ₘ (i,l) ::ₘ w) = 0
  twice : ∀ i j l w, f ((i,j) ::ₘ (i,l) ::ₘ w) = f ((j,i) ::ₘ (j,l) ::ₘ w)

variable {f : Word ι → F}

lemma lead (hf : Rules f) {w : Word ι} {i j : ι} (hi : i ∈ rows w) (hj : j ∈ cols w) :
    ∃ v : Word ι, rows w = i ::ₘ rows v ∧ cols w = j ::ₘ cols v ∧
      f w = f ((i,j) ::ₘ v) := by
  obtain ⟨⟨a,b⟩,ha,rfl⟩ := mem_map.mp hi
  obtain ⟨w,rfl⟩ := exists_cons_of_mem ha
  rw [cols_cons,mem_cons] at hj
  rcases hj with rfl|hj
  · exact ⟨w,by simp,by simp,rfl⟩
  obtain ⟨⟨c,d⟩,hc,rfl⟩ := mem_map.mp hj
  obtain ⟨w,rfl⟩ := exists_cons_of_mem hc
  refine ⟨(c,b) ::ₘ w,?_,?_,hf.swap ..⟩
  · simp
  · simp [cons_swap]

lemma with_head (hf : Rules f) (i j : ι) : Rules (fun w => f ((i,j) ::ₘ w)) := by
  constructor
  all_goals
    intros
    rw [cons_swap (i,j),cons_swap (i,j)]
  · rw [cons_swap (i,j),cons_swap (i,j)]
    exact hf.swap ..
  · exact hf.sq ..
  · exact hf.diag ..
  · rw [cons_swap (i,j),cons_swap (i,j)]
    exact hf.twice ..

lemma unique (hf : Rules f) {v w : Word ι} (hr : rows v = rows w)
    (hc : cols v = cols w) : f v = f w := by
  induction v using Multiset.induction_on generalizing w f with
  | empty =>
    have : w.card = 0 := by simpa [rows] using congrArg Multiset.card hr.symm
    rw [Multiset.card_eq_zero.mp this]
  | cons p v ih =>
    obtain ⟨i,j⟩ := p
    obtain ⟨u,hu,hv,he⟩ := lead hf (w:=w) (i:=i) (j:=j) (by rw [←hr];simp)
      (by rw [←hc];simp)
    rw [he]
    exact ih (with_head hf i j) (by simpa using hr.trans hu) (by simpa using hc.trans hv)

lemma pair {a b : Multiset ι} (h : a.card = b.card) :
    ∃ w : Word ι, rows w = a ∧ cols w = b := by
  induction a using Multiset.induction_on generalizing b with
  | empty =>
    have : b = 0 := card_eq_zero.mp (by simpa using h.symm)
    exact ⟨0,by simp [rows],by simp [cols,this]⟩
  | cons i a ih =>
    obtain ⟨j,hj⟩ := card_pos_iff_exists_mem.mp (by rw [← h, card_cons]; omega : 0 < b.card)
    obtain ⟨b,rfl⟩ := exists_cons_of_mem hj
    obtain ⟨w,hw,hv⟩ := ih (b:=b) (by simpa using h)
    exact ⟨(i,j) ::ₘ w,by simp [hw],by simp [hv]⟩

noncomputable def val (f : Word ι → F) (a b : Multiset ι) : F :=
  if h : a.card = b.card then f (pair h).choose else 0

lemma val_eq (hf : Rules f) {w : Word ι} {a b : Multiset ι}
    (hr : rows w = a) (hc : cols w = b) : val f a b = f w := by
  have h : a.card = b.card := by rw [← hr,← hc,rows_card,cols_card]
  rw [val,dif_pos h]
  exact unique hf ((pair h).choose_spec.1.trans hr.symm) ((pair h).choose_spec.2.trans hc.symm)

lemma val_two (hf : Rules f) {a b : Multiset ι} (h : a.card = b.card) (i j k l : ι) :
    val f (i ::ₘ k ::ₘ a) (j ::ₘ l ::ₘ b) = f ((i,j) ::ₘ (k,l) ::ₘ (pair h).choose) :=
  val_eq hf (by simp [(pair h).choose_spec.1]) (by simp [(pair h).choose_spec.2])

lemma sq (hf : Rules f) (i j : ι) (a b : Multiset ι) :
    val f (i ::ₘ i ::ₘ a) (j ::ₘ j ::ₘ b) = 0 := by
  by_cases h : a.card = b.card
  · rw [val_two hf h,hf.sq]
  simp [val,h]

lemma diag (hf : Rules f) (i : ι) (a b : Multiset ι) :
    val f (i ::ₘ i ::ₘ a) (i ::ₘ b) = 0 := by
  by_cases h : a.card + 1 = b.card
  · obtain ⟨j,hj⟩ := card_pos_iff_exists_mem.mp (by omega : 0 < b.card)
    obtain ⟨b,rfl⟩ := exists_cons_of_mem hj
    have hh : a.card = b.card := by simpa using h
    rw [val_two hf hh,hf.diag]
  simp [val,h]

lemma exchange (hf : Rules f) (i j : ι) (a b : Multiset ι) :
    val f (i ::ₘ i ::ₘ a) (j ::ₘ b) = val f (j ::ₘ j ::ₘ a) (i ::ₘ b) := by
  by_cases h : a.card + 1 = b.card
  · obtain ⟨l,hl⟩ := card_pos_iff_exists_mem.mp (by omega : 0 < b.card)
    obtain ⟨b,rfl⟩ := exists_cons_of_mem hl
    have hh : a.card = b.card := by simpa using h
    rw [val_two hf hh,val_two hf hh,hf.twice]
  simp [val,h]

lemma fourth (hf : Rules f) (i : ι) (a b : Multiset ι) :
    val f (i ::ₘ i ::ₘ i ::ₘ i ::ₘ a) b = 0 := by
  by_cases h : 0 < b.card
  · obtain ⟨j,hj⟩ := card_pos_iff_exists_mem.mp h
    obtain ⟨b,rfl⟩ := exists_cons_of_mem hj
    rw [exchange hf]
    simpa only [cons_swap j i] using diag hf i (j ::ₘ j ::ₘ a) b
  have hb : b = 0 := card_eq_zero.mp (by omega)
  simp [val,hb]

lemma parity (a : Multiset ι) :
    ∃ (p : Finset ι) (d : Multiset ι), a = p.val + d + d := by
  induction a using Multiset.induction_on with
  | empty => exact ⟨∅,0,by simp⟩
  | cons i a ih =>
    obtain ⟨⟨p,hp⟩,d,rfl⟩ := ih
    by_cases h : i ∈ p
    · obtain ⟨p,rfl⟩ := exists_cons_of_mem h
      exact ⟨⟨p,(nodup_cons.mp hp).2⟩,i ::ₘ d,by simp⟩
    exact ⟨⟨i ::ₘ p,nodup_cons.mpr ⟨h,hp⟩⟩,d,by simp⟩

lemma doubled {a : Multiset ι} (h : ¬ a.Nodup) : ∃ i s, a = i ::ₘ i ::ₘ s := by
  classical
  rw [nodup_iff_count_le_one] at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨a,rfl⟩ := exists_cons_of_mem (count_pos.mp (by omega : 0 < count i a))
  rw [count_cons_self] at hi
  obtain ⟨s,rfl⟩ := exists_cons_of_mem (count_pos.mp (by omega : 0 < count i a))
  exact ⟨i,s,rfl⟩

lemma slide (hf : Rules f) {p d b e c : Multiset ι} (he : e.Nodup)
    (hc : d.card = e.card) (h : d+b = e+c) :
    val f (p+d+d) b = val f (p+e+e) c := by
  classical
  induction d using Multiset.induction_on generalizing e b c p with
  | empty =>
    have : e = 0 := card_eq_zero.mp (by simpa using hc.symm)
    subst e
    simpa using congrArg (val f p) (show b = c by simpa using h)
  | cons i d ih =>
    rw [card_cons] at hc
    by_cases hi : i ∈ e
    · obtain ⟨e,rfl⟩ := exists_cons_of_mem hi
      have hh : d+b = e+c := by simpa only [cons_add,cons_inj_right] using h
      simpa only [cons_add,add_cons] using ih (p:=i ::ₘ i ::ₘ p) (nodup_cons.mp he).2
        (by simpa using hc) hh
    have hex : ∃ j ∈ e, j ∉ d := by
      by_contra! hsub
      have hle : e ≤ d := (le_iff_subset he).mpr (fun _ hj => hsub _ hj)
      have := card_le_card hle
      omega
    obtain ⟨j,hj,hjd⟩ := hex
    have hji : j ≠ i := by rintro rfl; contradiction
    have hjb : j ∈ b := by
      have hh : j ∈ (i ::ₘ d) + b := by rw [h];exact mem_add.mpr (.inl hj)
      simpa [hji,hjd] using hh
    have hic : i ∈ c := by
      have hh : i ∈ e + c := by rw [← h];simp
      simpa [hi] using hh
    obtain ⟨e,rfl⟩ := exists_cons_of_mem hj
    obtain ⟨b,rfl⟩ := exists_cons_of_mem hjb
    obtain ⟨c,rfl⟩ := exists_cons_of_mem hic
    have hh : d + (i ::ₘ b) = e + (i ::ₘ c) := by
      simp only [cons_add,add_cons,cons_swap i j,cons_inj_right] at h
      rw [add_cons,add_cons,h]
    simp only [cons_add,add_cons]
    rw [exchange hf]
    simpa only [cons_add,add_cons] using ih (p:=j ::ₘ j ::ₘ p) (nodup_cons.mp he).2
      (by simpa using hc) hh

def First (w : Word ι) (p c : Finset ι) : Prop :=
  ∃ d : Multiset ι, rows w = p.val + d + d ∧ c.val = d + cols w

lemma first_sizes {w : Word ι} {p c : Finset ι} (h : First w p c) :
    p.card ≤ c.card ∧ p.card % 3 = c.card % 3 ∧
      (p.card = c.card → (rows w).Nodup) := by
  obtain ⟨d,h1,h2⟩ := h
  have hh := congrArg Multiset.card h1
  have hh' := congrArg Multiset.card h2
  simp only [rows_card,cols_card,card_add,Finset.card_val] at hh hh'
  refine ⟨by omega,by omega,fun he => ?_⟩
  have hd : d = 0 := card_eq_zero.mp (by omega)
  simpa [h1,hd] using p.nodup

lemma first_unique (hf : Rules f) {v w : Word ι} {p c : Finset ι}
    (h : First v p c) (h' : First w p c) : f v = f w := by
  obtain ⟨d,hd,hc⟩ := h
  obtain ⟨e,he,hc'⟩ := h'
  have hn := c.nodup
  rw [hc',nodup_add] at hn
  have H := congrArg Multiset.card hd
  have H' := congrArg Multiset.card he
  have H'' := congrArg Multiset.card (hc.symm.trans hc')
  simp only [rows_card,cols_card,card_add] at H H' H''
  rw [← val_eq hf hd (rfl : cols v = cols v),← val_eq hf he (rfl : cols w = cols w)]
  exact slide hf hn.1 (by omega) (hc.symm.trans hc')

lemma first_exists (hf : Rules f) {w : Word ι} (h : f w ≠ 0) (hn : (cols w).Nodup) :
    ∃ p c, First w p c := by
  obtain ⟨p,d,hd⟩ := parity (rows w)
  have he : val f (p.val+d+d) (cols w) ≠ 0 := (val_eq hf hd rfl).symm ▸ h
  have hnd : d.Nodup := by
    by_contra hb
    obtain ⟨i,s,rfl⟩ := doubled hb
    apply he
    simpa only [add_cons,cons_add] using fourth hf i (p.val+s+s) (cols w)
  have hdis : Disjoint d (cols w) := by
    refine disjoint_left.mpr fun {i} hi hi' => ?_
    obtain ⟨s,rfl⟩ := exists_cons_of_mem hi
    obtain ⟨b,hb⟩ := exists_cons_of_mem hi'
    apply he
    rw [hb]
    simpa only [add_cons,cons_add] using diag hf i (p.val+s+s) b
  exact ⟨p,⟨d+cols w,nodup_add.mpr ⟨hnd,hn,hdis⟩⟩,d,hd,rfl⟩

abbrev Code (ι : Type) := {u : Finset ι × Finset ι // u.1.card % 3 = u.2.card % 3}

def Tagged (w : Word ι) (u : Code ι) : Prop :=
  if u.val.1.card ≤ u.val.2.card then First w u.val.1 u.val.2
  else First (flip w) u.val.2 u.val.1

lemma tagged_exists (hf : Rules f) (hg : Rules (f ∘ flip)) {w : Word ι} (h : f w ≠ 0) :
    ∃ u : Code ι, Tagged w u := by
  by_cases hn : (cols w).Nodup
  · obtain ⟨p,c,hp⟩ := first_exists hf h hn
    obtain ⟨hl,hm,_⟩ := first_sizes hp
    exact ⟨⟨(p,c),hm⟩,by simpa [Tagged,hl] using hp⟩
  have hr : (rows w).Nodup := by
    by_contra hb
    obtain ⟨i,r,hi⟩ := doubled hb
    obtain ⟨j,s,hj⟩ := doubled hn
    exact h ((val_eq hf hi hj).symm.trans (sq hf i j r s))
  obtain ⟨p,c,hp⟩ := first_exists hg (w:=flip w) (by simpa) (by simpa)
  obtain ⟨hl,hm,he⟩ := first_sizes hp
  have hlt : ¬ c.card ≤ p.card := fun hle => hn (by simpa using he (le_antisymm hl hle))
  exact ⟨⟨(c,p),hm.symm⟩,by simpa [Tagged,hlt] using hp⟩

lemma tagged_unique (hf : Rules f) (hg : Rules (f ∘ flip)) {w v : Word ι} {u : Code ι}
    (hw : Tagged w u) (hv : Tagged v u) : f w = f v := by
  unfold Tagged at hw hv
  split at hw <;> rename_i hh
  · rw [if_pos hh] at hv
    exact first_unique hf hw hv
  · rw [if_neg hh] at hv
    simpa using first_unique hg hw hv

noncomputable def test (u : Code ι) : Word ι := by
  classical
  exact if h : ∃ w, Tagged w u then h.choose else 0

theorem separate (hf : Rules f) (hg : Rules (f ∘ flip))
    (h : ∀ u, f (test u) = 0) (w : Word ι) : f w = 0 := by
  classical
  by_contra hn
  obtain ⟨u,hu⟩ := tagged_exists hf hg hn
  have hh : ∃ w, Tagged w u := ⟨w,hu⟩
  have ht : Tagged (test u) u := by rw [test,dif_pos hh]; exact hh.choose_spec
  exact hn ((tagged_unique hf hg hu ht).trans (h u))

private def match3 (a b : ℕ) : ℕ := if a % 3 = b % 3 then 1 else 0

private lemma four (a b : ℕ) :
    match3 a b + match3 a (b+1) + (match3 (a+1) b + match3 (a+1) (b+1)) =
      match3 a b + 1 := by
  unfold match3
  split_ifs <;> omega

private def countPairs (s : Finset ι) :=
  ∑ p ∈ s.powerset, ∑ q ∈ s.powerset, match3 p.card q.card

private lemma step [DecidableEq ι] {i : ι} {s : Finset ι} (h : i ∉ s) :
    countPairs (insert i s) = countPairs s + 4 ^ s.card := by
  have hh (p : Finset ι) (hp : p ∈ s.powerset) :
      (insert i p).card = p.card + 1 :=
    Finset.card_insert_of_notMem fun hi => h (Finset.mem_powerset.mp hp hi)
  have he : 4 ^ s.card = ∑ _p ∈ s.powerset, ∑ _q ∈ s.powerset, (1:ℕ) := by
    simp [Finset.card_powerset,← mul_pow]
  unfold countPairs
  rw [Finset.sum_powerset_insert h,← Finset.sum_add_distrib,he,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_powerset_insert h,Finset.sum_powerset_insert h]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [hh p hp,hh q hq,four]

private lemma formula (s : Finset ι) : 3 * countPairs s = 4 ^ s.card + 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [countPairs,Finset.powerset_empty,Finset.sum_singleton,match3];norm_num
  | @insert i s h ih =>
    rw [step h,Finset.card_insert_of_notMem h,pow_succ]
    omega

theorem code_size [Fintype ι] :
    Fintype.card (Code ι) = (4 ^ Fintype.card ι + 2) / 3 := by
  classical
  have he : Fintype.card (Code ι) = countPairs (Finset.univ : Finset ι) := by
    unfold Code countPairs
    rw [Fintype.card_subtype,Finset.card_filter, Fintype.sum_prod_type]
    have hu : (Finset.univ : Finset ι).powerset = Finset.univ := by ext; simp
    rw [hu]
    rfl
  have h := formula (Finset.univ : Finset ι)
  rw [Finset.card_univ] at h
  omega

end PolarWord


namespace ChartAlgebra
open AddMonoidAlgebra
noncomputable section

abbrev K := GaloisField 2 2
local instance finiteK : Fintype K := Fintype.ofFinite K
lemma four : Fintype.card K = 4 := by
  rw [← Nat.card_eq_fintype_card,GaloisField.card 2 2 (by decide)]
  decide
lemma fourth (a : K) : a^4 = a := by
  simpa only [four] using FiniteField.pow_card a

lemma third {a : K} (ha : a ≠ 0) : a ^ 3 = 1 :=
  mul_right_cancel₀ ha (by rw [←pow_succ,fourth,one_mul])

lemma root : ∃ w : K, w ≠ 0 ∧ w ≠ 1 := by
  classical
  have hc : ({0,1} : Finset K).card < (Finset.univ : Finset K).card := by
    rw [Finset.card_univ,four]
    simp
  obtain ⟨w,_,hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  exact ⟨w,by simpa using hw⟩

def ω := root.choose
lemma w0 : ω ≠ 0 := root.choose_spec.1
lemma w1 : ω ≠ 1 := root.choose_spec.2
lemma cube : ω ^ 3 = 1 := third w0
lemma sq : ω ^ 2 = ω + 1 := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr w1)
  have he : ω^2 * (ω - 1) = 1 - ω^2 := by linear_combination cube
  rw [he,show (ω+1)*(ω-1)=ω^2-1 by ring, CharTwo.sub_eq_add, CharTwo.sub_eq_add,add_comm]
lemma wsum : ω + ω^2 = 1 := by rw [sq,←add_assoc,CharTwo.add_self_eq_zero,zero_add]

lemma splitK (a : K) : a = 0 ∨ a = 1 ∨ a = ω ∨ a = ω+1 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  have hz : (a-1)*(a-ω)*(a-(ω+1)) = 0 := by
    have H : (a - ω)*(a-(ω+1)) = a^2 + a + 1 := by
      rw [CharTwo.sub_eq_add,CharTwo.sub_eq_add]
      calc
        _ = a^2+a+(ω^2+ω)+(2:K)*a*ω := by ring
        _ = _ := by rw [show (2:K) = 0 by exact CharP.cast_eq_zero K 2,zero_mul,zero_mul,
          add_zero,add_comm (ω^2),wsum]
    rw [mul_assoc,H]
    linear_combination third ha
  simpa only [mul_eq_zero, sub_eq_zero,or_assoc] using hz

abbrev Mat (n : ℕ) := Fin n → Fin n → K
abbrev V (n : ℕ) := Fin n → K
variable {n : ℕ}

def herm (n : ℕ) : AddSubgroup (Mat n) where
  carrier := {a | ∀ i j, a i j = a j i ^ 2}
  zero_mem' := by intro i j; simp
  add_mem' := by
    intro a b ha hb i j
    simp only [Pi.add_apply,CharTwo.add_sq,← ha i j,← hb i j]
  neg_mem' := by
    intro a ha i j
    simp only [Pi.neg_apply,CharTwo.neg_eq]
    exact ha i j

abbrev H (n : ℕ) := ↥(herm n)
abbrev R (n : ℕ) := AddMonoidAlgebra K (H n)

local instance ringChar : CharP (R n) 2 := by
  refine ⟨fun m => ?_⟩
  have he : (m : R n) = 0 ↔ (m : K) = 0 := by
    rw [← map_natCast (algebraMap K (R n))]
    exact map_eq_zero_iff _ (algebraMap K (R n)).injective
  exact he.trans (CharP.cast_eq_zero_iff K 2 m)

def sym (m : Mat n) : H n :=
  ⟨fun i j => m i j + m j i ^ 2,by
    intro i j
    rw [CharTwo.add_sq,←pow_mul]
    change _ = _ + m i j ^ 4
    rw [fourth,add_comm]⟩

def tensor (x y : V n) : Mat n := fun i j => x i * y j ^ 2
def rank (x : V n) : H n :=
  ⟨tensor x x,by
    intro i j
    simp only [tensor,mul_pow,←pow_mul]
    rw [show 2*2=4 by decide,fourth,mul_comm]⟩

lemma sym_tensor (x y : V n) (i j : Fin n) :
    (sym (tensor x y)).val i j = x i * y j ^ 2 + y i * x j ^ 2 := by
  simp only [sym,tensor,mul_pow,←pow_mul]
  rw [show 2*2=4 by decide,fourth,mul_comm (x j ^ 2)]

def pt (a : H n) : R n := single a 1
def D (a : H n) : R n := pt a + 1
def X (m : Mat n) : R n := ω ^ 2 • D (sym m) + D (sym (ω • m))

lemma pt_zero : pt (0 : H n) = 1 := rfl
lemma pt_mul (a b : H n) : pt a * pt b = pt (a+b) := by
  rw [pt,pt,pt,single_mul_single,one_mul]

lemma htwice (a : H n) : a + a = 0 := by
  apply Subtype.ext
  funext i j
  exact CharTwo.add_self_eq_zero (a.val i j)

lemma D_sq (a : H n) : D a ^ 2 = 0 := by
  rw [D,CharTwo.add_sq,one_pow,pow_two,pt_mul,htwice,pt_zero,CharTwo.add_self_eq_zero]

lemma X_sq (m : Mat n) : X m ^ 2 = 0 := by
  rw [X,CharTwo.add_sq,smul_pow,D_sq,D_sq,smul_zero,zero_add]

lemma X_herm (a : H n) : X a.val = D a := by
  have h : sym a.val = 0 := by
    apply Subtype.ext
    funext i j
    change a.val i j + a.val j i ^ 2 = 0
    rw [←a.property i j,CharTwo.add_self_eq_zero]
  have hw : sym (ω • a.val) = a := by
    apply Subtype.ext
    funext i j
    change ω * a.val i j + (ω * a.val j i)^2 = a.val i j
    rw [mul_pow,←a.property i j,←add_mul,wsum,one_mul]
  rw [X,h,hw,show D (0:H n)=0 by rw [D,pt_zero,CharTwo.add_self_eq_zero],smul_zero,zero_add]

def lin (f : H n → K) : R n →ₗ[K] K where
  toFun := fun a => Finsupp.linearCombination K f a.coeff
  map_add' := by intro a b; rw [coeff_add,map_add]
  map_smul' := by intro r a; rw [coeff_smul,map_smul]; rfl

lemma lin_pt (f : H n → K) (a : H n) : lin f (pt a) = f a := by
  change Finsupp.linearCombination K f (Finsupp.single a 1) = _
  simp

open Multiset hiding map_add map_zero
def mono (s : Multiset (Mat n)) : R n := (s.map X).prod
@[simp] lemma mono_cons (m : Mat n) (s : Multiset (Mat n)) :
    mono (m ::ₘ s) = X m * mono s := by simp [mono]
@[simp] lemma mono_zero : mono (0 : Multiset (Mat n)) = 1 := by simp [mono]

lemma duplicate {s : Multiset (Mat n)} (h : ¬ s.Nodup) : mono s = 0 := by
  obtain ⟨i,s,rfl⟩ := PolarWord.doubled h
  rw [mono_cons,mono_cons,←mul_assoc,←pow_two,X_sq,zero_mul]

def Top (L : R n →ₗ[K] K) (k : ℕ) :=
  ∀ s : Multiset (Mat n), k < s.card → L (mono s) = 0

lemma D_add (a b : H n) : D (a+b) = D a + D b + D a * D b := by
  simp only [D,←pt_mul,add_mul,mul_add,mul_one,one_mul]
  have H := CharTwo.add_self_eq_zero (pt a + pt b + 1)
  exact (show pt a * pt b + 1 = _ from by linear_combination -H)

lemma sym_add (m u : Mat n) : sym (m+u) = sym m + sym u := by
  apply Subtype.ext
  funext i j
  change m i j + u i j + (m j i + u j i)^2 = (m i j + m j i ^ 2) + (u i j + u j i ^ 2)
  rw [CharTwo.add_sq]
  abel

variable {L : R n →ₗ[K] K} {k : ℕ} {s : Multiset (Mat n)}

lemma linearD (ht : Top L k) (hs : s.card + 1 = k) (a b : H n) :
    L (D (a+b) * mono s) = L (D a * mono s) + L (D b * mono s) := by
  have hh := ht (a.val ::ₘ b.val ::ₘ s) (by simp;omega)
  rw [mono_cons,mono_cons,X_herm,X_herm,←mul_assoc] at hh
  rw [D_add,add_mul,add_mul,map_add,map_add,hh,add_zero]

lemma linearX (ht : Top L k) (hs : s.card + 1 = k) (a b : Mat n) :
    L (X (a+b) * mono s) = L (X a * mono s) + L (X b * mono s) := by
  simp only [X,smul_add,sym_add,add_mul,smul_mul_assoc,map_add,map_smul,linearD ht hs]
  abel

lemma scaleW (ht : Top L k) (hs : s.card + 1 = k) (m : Mat n) :
    L (X (ω • m) * mono s) = ω * L (X m * mono s) := by
  have hw : ω • ω • m = ω • m + m := by rw [smul_smul,←pow_two,sq,add_smul,one_smul]
  simp only [X,hw,sym_add,add_mul,smul_mul_assoc,map_add,map_smul,linearD ht hs,smul_eq_mul]
  rw [mul_add,← mul_assoc,←pow_succ',cube,one_mul,sq,add_mul,one_mul]
  have H := CharTwo.add_self_eq_zero (L (D (sym (ω • m)) * mono s))
  linear_combination H

lemma scaleX (ht : Top L k) (hs : s.card + 1 = k) (t : K) (m : Mat n) :
    L (X (t • m) * mono s) = t * L (X m * mono s) := by
  rcases splitK t with rfl|rfl|rfl|rfl
  · have H := linearX ht hs 0 0
    rw [add_zero,CharTwo.add_self_eq_zero] at H
    rw [zero_smul,zero_mul,H]
  · rw [one_smul,one_mul]
  · exact scaleW ht hs _
  · rw [add_smul,one_smul,linearX ht hs,scaleW ht hs,add_mul,one_mul]

def topForm (ht : Top L k) (hs : s.card + 1 = k) : Mat n →ₗ[K] K where
  toFun := fun m => L (X m * mono s)
  map_add' := linearX ht hs
  map_smul' := scaleX ht hs

def Good (L : R n →ₗ[K] K) : Prop :=
  ∀ (x y : V n) (r : R n), L (D (rank x) * D (sym (tensor x y)) * r) = 0

def B (L : R n →ₗ[K] K) (s : Multiset (Mat n)) (a b : Mat n) :=
  L (X a * (X b * mono s))

lemma B_comm (a b : Mat n) : B L s a b = B L s b a := by
  rw [B,B,mul_left_comm]

lemma B_add (ht : Top L k) (hs : s.card + 2 = k) (a b c : Mat n) :
    B L s (a+b) c = B L s a c + B L s b c := by
  simpa only [B,mono_cons] using linearX ht (s:=c ::ₘ s) (by rw [card_cons];omega) a b

lemma B_smul (ht : Top L k) (hs : s.card + 2 = k) (t : K) (a b : Mat n) :
    B L s (t • a) b = t * B L s a b := by
  simpa only [B,mono_cons] using scaleX ht (s:=b ::ₘ s) (by rw [card_cons];omega) t a

lemma sym_comm (x y : V n) : sym (tensor x y) = sym (tensor y x) := by
  apply Subtype.ext
  funext i j
  rw [sym_tensor,sym_tensor,add_comm]

lemma good_rank (hg : Good L) (x y : V n) :
    B L s (tensor x x) (tensor x y) = 0 ∧ B L s (tensor x x) (tensor y x) = 0 := by
  have hw : ω • tensor x y = tensor x (ω^2 • y) := by
    funext i j
    change ω * (x i * y j ^ 2) = x i * ((ω^2 * y j)^2)
    rw [mul_pow,←pow_mul,show 2*2=4 by decide,fourth]
    ring
  have hu : ω • tensor y x = tensor (ω • y) x := by
    funext i j
    exact (mul_assoc ω (y i) (x j ^ 2)).symm
  have he : X (tensor x x) = D (rank x) := X_herm (rank x)
  constructor
  · rw [B,he,X,hw,←mul_assoc,mul_add,mul_smul_comm,add_mul,smul_mul_assoc,map_add,map_smul,
      hg x y,hg x (ω^2 • y),smul_zero,zero_add]
  · rw [B,he,X,hu,sym_comm y x,sym_comm (ω • y) x,←mul_assoc,mul_add,mul_smul_comm,
      add_mul,smul_mul_assoc,map_add,map_smul,hg x y,hg x (ω • y),smul_zero,zero_add]

def e (i : Fin n) : V n := fun j => if i = j then 1 else 0
def unit (i j : Fin n) : Mat n := tensor (e i) (e j)
def tr (a : Mat n) : Mat n := fun i j => a j i

lemma tensor_tr (x y : V n) : tr (tensor x y) =
    tensor (fun i => (y i)^2) (fun i => (x i)^2) := by
  funext i j
  simp only [tr,tensor,←pow_mul,show 2*2=4 by decide,fourth,mul_comm]

lemma unit_tr (i j : Fin n) : tr (unit i j) = unit j i := by
  rw [unit,unit,tensor_tr]
  simp [e,ite_pow]
  rfl

lemma decompose (m : Mat n) : m = ∑ i, ∑ j, m i j • unit i j := by
  funext a b
  simp [Finset.sum_apply,unit,tensor,e,ite_pow]

lemma top_unit (ht : Top L k) (hs : s.card + 1 = k) (m : Mat n)
    (hz : L (X m * mono s) ≠ 0) : ∃ i j, L (X (unit i j) * mono s) ≠ 0 := by
  by_contra! h
  have hh (i j : Fin n) : topForm ht hs (unit i j) = 0 := h i j
  apply hz
  change topForm ht hs m = 0
  rw [decompose m,map_sum]
  simp only [map_sum,map_smul,hh,smul_zero,Finset.sum_const_zero]

namespace Polarization
variable {n : ℕ}

/-- A cubic polynomial with zero constant term is determined by its values on F4. -/
private lemma coeff {a b c : K} (h : ∀ t : K, t*a + t^2*b + t^3*c = 0) :
    a = 0 ∧ b = 0 := by
  classical
  let := Fintype.ofFinite K
  have hc : Nat.card K = 4 := GaloisField.card _ _ (by decide)
  have ex : ∃ t : K, t ≠ 0 ∧ t ≠ 1 := by
    by_contra! hbad
    have hu : (Finset.univ : Finset K) = {0,1} := by
      ext t
      simp only [Finset.mem_univ,Finset.mem_insert, Finset.mem_singleton,true_iff]
      exact or_iff_not_imp_left.mpr (hbad t)
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, hu] at hc
    simp at hc
  obtain ⟨u,hu,hu'⟩ := ex
  have k (t : K) (h0 : t ≠ 0) (h1 : t ≠ 1) : b + (t+1)*c = 0 := by
    apply (mul_eq_zero.mp (show t * (t - 1) * (b + (t+1)*c) = 0 by
      linear_combination h t - t * h 1)).resolve_left (mul_ne_zero h0 (sub_ne_zero.mpr h1))
  have p := k u hu hu'
  have q := k (u+1) (fun h => hu' (CharTwo.add_eq_zero.mp h)) (by simpa using hu)
  have cz : c = 0 := by linear_combination q - p
  have bz : b = 0 := by simpa [cz] using p
  exact ⟨by simpa [cz,bz] using h 1,bz⟩

private lemma first (t : K) (x y z : V n) :
    tensor (x + t • y) z = tensor x z + t • tensor y z := by
  funext i j
  simp only [tensor,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

private lemma second (t : K) (x y z : V n) :
    tensor x (y + t • z) = tensor x y + t^2 • tensor x z := by
  funext i j
  simp only [tensor,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [← frobenius_def, map_add, frobenius_def, frobenius_def, mul_pow]
  ring

end Polarization

open Polarization in
theorem polar (B : Mat n → Mat n → K)
    (hL : ∀ a b c, B (a+b) c = B a c + B b c)
    (hR : ∀ a b c, B a (b+c) = B a b + B a c)
    (hs : ∀ (t : K) a b, B (t • a) b = t * B a b)
    (ht : ∀ (t : K) a b, B a (t • b) = t * B a b)
    (hz : ∀ x y, B (tensor x x) (tensor x y) = 0) :
    (∀ x y z w, B (tensor x y) (tensor z w) = B (tensor z y) (tensor x w)) ∧
    (∀ x y w, B (tensor x y) (tensor x w) = B (tensor y x) (tensor y w)) := by
  have pair (x y w : V n) :
      B (tensor x x) (tensor y w) + B (tensor y x) (tensor x w) = 0 ∧
      B (tensor x y) (tensor x w) + B (tensor y x) (tensor y w) = 0 := by
    apply coeff (c := B (tensor y y) (tensor x w) + B (tensor x y) (tensor y w))
    intro t
    have hh := hz (x + t • y) w
    simp only [first, second, hL,hR,hs,ht,hz, mul_zero] at hh
    linear_combination hh
  refine ⟨?_, fun x y w => CharTwo.add_eq_zero.mp (pair x y w).2⟩
  intro x y z w
  have both :
      B (tensor y x) (tensor z w) + B (tensor z x) (tensor y w) = 0 ∧
      B (tensor x y) (tensor z w) + B (tensor z y) (tensor x w) = 0 := by
    apply coeff (c := B (tensor y y) (tensor z w) + B (tensor z y) (tensor y w))
    intro t
    have hh := (pair (x + t • y) z w).1
    simp only [first, second,hL,hR,hs,ht] at hh
    linear_combination hh - (pair x z w).1
  exact CharTwo.add_eq_zero.mp both.2

open PolarWord

def bases (ρ : Mat n → Mat n) (w : Word (Fin n)) :=
  w.map fun p => ρ (unit p.1 p.2)

def score (L : R n →ₗ[K] K) (k : ℕ) (ρ : Mat n → Mat n) (w : Word (Fin n)) :=
  if w.card = k then L (mono (bases ρ w)) else 0

lemma score_pair {ρ : Mat n → Mat n} {w : Word (Fin n)}
    (i j p q : Fin n) (L : R n →ₗ[K] K) (k : ℕ) :
    score L k ρ ((i,j) ::ₘ (p,q) ::ₘ w) =
    if w.card+2 = k then B L (bases ρ w) (ρ (unit i j)) (ρ (unit p q)) else 0 := by
  simp only [score,bases,card_cons,map_cons,mono_cons,B]

lemma allrules (ht : Top L k) (ρ : Mat n → Mat n)
    (ha : ∀ a b, ρ (a+b) = ρ a + ρ b)
    (hm : ∀ (t:K) a, ρ (t • a) = t • ρ a)
    (hz : ∀ s x y, B L s (ρ (tensor x x)) (ρ (tensor x y)) = 0) :
    Rules (score L k ρ) := by
  have hp (w : Word (Fin n)) (hw : w.card + 2 = k) :=
    let s := bases ρ w
    have hs : s.card + 2 = k := by simpa [s,bases]
    polar (fun a b => B L s (ρ a) (ρ b))
      (fun a b c => by rw [ha,B_add ht hs])
      (fun a b c => by rw [ha,B_comm,B_add ht hs,B_comm (ρ b),B_comm (ρ c)])
      (fun t a b => by rw [hm,B_smul ht hs])
      (fun t a b => by rw [hm,B_comm,B_smul ht hs,B_comm (ρ b)])
      (hz s)
  constructor
  · intro i j p q w
    rw [score_pair,score_pair]
    split
    · rename_i h
      rw [B_comm (ρ (unit i q))]
      exact (hp w h).1 (e i) (e j) (e p) (e q)
    rfl
  · intro i j w
    rw [score_pair]
    split
    · rw [B,←mul_assoc,←pow_two,X_sq,zero_mul,map_zero]
    rfl
  · intro i l w
    rw [score_pair]
    split
    · exact hz _ (e i) (e l)
    rfl
  · intro i j l w
    rw [score_pair,score_pair]
    split
    · rename_i h
      exact (hp w h).2 (e i) (e j) (e l)
    rfl

lemma bothrules (ht : Top L k) (hg : Good L) :
    Rules (score L k id) ∧ Rules (score L k id ∘ flip) := by
  have he : score L k id ∘ flip = score L k tr := by
    funext w
    simp only [Function.comp_apply,score,bases,PolarWord.flip,card_map,Multiset.map_map]
    simp [unit_tr]
  rw [he]
  refine ⟨allrules ht id (fun _ _ => rfl) (fun _ _ => rfl)
    (fun s x y => (good_rank hg x y).1),allrules ht tr (fun _ _ => rfl) (fun _ _ => rfl) ?_⟩
  intro s x y
  rw [tensor_tr,tensor_tr]
  exact (good_rank hg _ _).2

lemma reduce_basis (ht : Top L k) (s : Multiset (Mat n)) (w : Word (Fin n))
    (h : (s + bases id w).card = k)
    (hne : L (mono (s + bases id w)) ≠ 0) : ∃ v, score L k id v ≠ 0 := by
  induction s using Multiset.induction_on generalizing w with
  | empty =>
    rw [zero_add] at h hne
    have hc : w.card = k := by simpa [bases] using h
    exact ⟨w,by rw [score,if_pos hc];exact hne⟩
  | cons m s ih =>
    rw [cons_add,card_cons] at h
    rw [cons_add,mono_cons] at hne
    obtain ⟨i,j,hij⟩ := top_unit ht h m hne
    apply ih ((i,j) ::ₘ w)
    · simpa only [bases,map_cons,add_cons,card_cons] using h
    · simpa only [bases,map_cons,add_cons,mono_cons,id_eq] using hij

def reading (L : R n →ₗ[K] K) (u : Code (Fin n)) := L (mono (bases id (test u)))

lemma top_zero (ht : Top L k) (hg : Good L) (hr : ∀ u, reading L u = 0)
    (s : Multiset (Mat n)) (hs : s.card = k) : L (mono s) = 0 := by
  by_contra hn
  obtain ⟨v,hv⟩ := reduce_basis ht s 0 (by simpa [bases]) (by simpa [bases])
  obtain ⟨hf,hg'⟩ := bothrules ht hg
  apply hv
  apply separate hf hg'
  intro u
  rw [score]
  split
  · exact hr u
  rfl

lemma reading_zero (hg : Good L) (hr : ∀ u, reading L u = 0) (s : Multiset (Mat n)) :
    L (mono s) = 0 := by
  classical
  by_contra hn
  let P := fun k : ℕ => ∃ a : Multiset (Mat n), a.card = k ∧ L (mono a) ≠ 0
  let N := Fintype.card (Mat n)
  have bound {m : ℕ} (hm : P m) : m ≤ N := by
    obtain ⟨a,rfl,ha⟩ := hm
    have hd : a.Nodup := by
      by_contra h
      rw [duplicate h,map_zero] at ha
      contradiction
    rw [← Multiset.toFinset_card_of_nodup hd]
    exact Finset.card_le_univ _
  have hs : P s.card := ⟨s,rfl,hn⟩
  obtain ⟨a,ha,han⟩ := Nat.findGreatest_spec (P:=P) (bound hs) hs
  have ht : Top L (Nat.findGreatest P N) := by
    intro w hw
    by_contra h
    have hh : P w.card := ⟨w,rfl,h⟩
    exact Nat.findGreatest_is_greatest hw (bound hh) hh
  exact han (top_zero ht hg hr a ha)

lemma reading_pt (hg : Good L) (hr : ∀ u, reading L u = 0) (a : H n) : L (pt a) = 0 := by
  have hz : L 1 = 0 := by simpa using reading_zero hg hr 0
  have ha := reading_zero hg hr (a.val ::ₘ 0)
  rw [mono_cons,mono_zero,mul_one,X_herm,D,map_add,hz,add_zero] at ha
  exact ha

def relation (a p q r : H n) : Prop :=
  ∃ x y : V n, p = a + rank x ∧ q = a + sym (tensor x y) ∧ r = q + rank x

def Charts (n : ℕ) (E : Type) [Add E] : Set (H n → E) :=
  {f | ∀ a p q r, relation a p q r → f a + f p = f q + f r}

lemma good_eval {f : H n → K} (hf : f ∈ Charts n K) : Good (lin f) := by
  intro x y r
  induction r using AddMonoidAlgebra.induction_on with
  | of a =>
    let p := rank x
    let q := sym (tensor x y)
    have h := hf a (a+p) (a+q) (a+q+p) ⟨x,y,rfl,rfl,rfl⟩
    change lin f (D p * D q * pt a) = 0
    rw [show D p * D q * pt a = pt a + pt (a+p) + (pt (a+q) + pt (a+q+p)) by
      simp only [D,←pt_mul]
      ring]
    simp only [map_add,lin_pt,h,CharTwo.add_self_eq_zero]
  | add a b ha hb => rw [mul_add,map_add,ha,hb,zero_add]
  | smul a b hb => rw [mul_smul_comm,map_smul,hb,smul_zero]

lemma reading_injective : Function.Injective
    (fun f : Charts n K => reading (lin f.val)) := by
  intro f g h
  have hg : Good (lin f.val - lin g.val) := by
    intro x y r
    rw [LinearMap.sub_apply,good_eval f.property x y r,good_eval g.property x y r,sub_zero]
  have hr (u) : reading (lin f.val - lin g.val) u = 0 :=
    sub_eq_zero.mpr (congrFun h u)
  apply Subtype.ext
  funext a
  have he := reading_pt hg hr a
  rw [LinearMap.sub_apply,lin_pt,lin_pt] at he
  exact sub_eq_zero.mp he

lemma quaternary (n : ℕ) : (Charts n K).ncard ≤ 4 ^ ((4 ^ n + 2) / 3) := by
  classical
  rw [← Nat.card_coe_set_eq]
  have hh := Nat.card_le_card_of_injective _ (reading_injective (n:=n))
  simpa only [Nat.card_eq_fintype_card (α:=Code (Fin n) → K),Fintype.card_fun,
    four,code_size,Fintype.card_fin] using hh


/-- Combining two binary functions with a scalar outside the prime field
gives an injection into the functions over the four-element field. -/
theorem binaryCount {α : Type} [Finite α] (P : α → α → α → α → Prop) (m : ℕ) :
    {f : α → K | ∀ a b c d, P a b c d → f a + f b = f c + f d}.ncard ≤ 4 ^ m →
    {f : α → ZMod 2 | ∀ a b c d, P a b c d → f a + f b = f c + f d}.ncard ≤ 2 ^ m := by
  classical
  intro h
  obtain ⟨u,hu,hu'⟩ := root
  let ι : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K
  let mix := fun a b => ι a + u * ι b
  have add (a b c d) : mix a b + mix c d = mix (a+c) (b+d) := by
    simp only [mix, _root_.map_add]
    ring
  have zero (a b) : mix a b = 0 → a = 0 ∧ b = 0 := by
    have hu1 : 1 + u ≠ 0 := fun he => hu' (CharTwo.add_eq_zero.mp he).symm
    have cases2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases cases2 a with rfl | rfl <;> rcases cases2 b with rfl | rfl <;> simp [mix,hu,hu1]
  have sep {a b c d} (he : mix a b = mix c d) : a = c ∧ b = d := by
    obtain ⟨p,q⟩ := zero (a+c) (b+d) (by rw [← add,he,CharTwo.add_self_eq_zero])
    exact ⟨CharTwo.add_eq_zero.mp p,CharTwo.add_eq_zero.mp q⟩
  let C := {f : α → ZMod 2 | ∀ a b c d, P a b c d → f a + f b = f c + f d}
  let D := {f : α → K | ∀ a b c d, P a b c d → f a + f b = f c + f d}
  let enc : (α → ZMod 2) × (α → ZMod 2) → α → K := fun p x => mix (p.1 x) (p.2 x)
  have hc : (C ×ˢ C).ncard ≤ D.ncard := by
    refine Set.ncard_le_ncard_of_injOn enc ?_ ?_ (Set.toFinite _)
    · intro p hp a b c d he
      simp only [enc,add,hp.1 a b c d he,hp.2 a b c d he]
    · intro p _ q _ he
      exact Prod.ext (funext fun x => (sep (congrFun he x)).1)
        (funext fun x => (sep (congrFun he x)).2)
  rw [Set.ncard_prod] at hc
  change C.ncard ≤ 2 ^ m
  have hk : C.ncard * C.ncard ≤ 2 ^ m * 2 ^ m :=
    hc.trans (h.trans_eq (by rw [← mul_pow]; rfl))
  by_contra! hlt
  exact (not_lt_of_ge hk) (Nat.mul_self_lt_mul_self hlt)

theorem chart_upper (n : ℕ) (_hn : 1 ≤ n) :
    let F := GaloisField 2 2
    let V := Fin n → F
    let H := {A : Fin n → Fin n → F // ∀ i j, A i j = A j i ^ 2}
    let B := {f : H → ZMod 2 | ∀ (A : H) (x y : V) (P Q R : H),
      (∀ i j, P.val i j = A.val i j + x i * x j ^ 2) →
      (∀ i j, Q.val i j = A.val i j + (x i * y j ^ 2 + y i * x j ^ 2)) →
      (∀ i j, R.val i j = Q.val i j + x i * x j ^ 2) → f A + f P = f Q + f R}
    B.ncard ≤ 2 ^ ((4 ^ n + 2) / 3) := by
  have hc : (Charts n (ZMod 2)).ncard ≤ 2 ^ ((4 ^ n + 2) / 3) :=
    binaryCount relation _ (quaternary n)
  refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) hc
  intro f hf a p q r hr
  obtain ⟨x,y,rfl,rfl,rfl⟩ := hr
  exact hf a x y _ _ _ (fun _ _ => rfl)
    (fun i j => congrArg (a.val i j + ·) (sym_tensor x y i j)) (fun _ _ => rfl)

end
end ChartAlgebra

theorem OMA.solution : type_of% @OMA.S_oeis_a047849.main :=
  A047849.main_of_bounds ChartAlgebra.chart_upper A047849.split_lower
