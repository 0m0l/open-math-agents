import Mathlib

/-!
MO-139346: Does the 'string property' finish Joseph's proof of Demazure character formula?
(A. Joseph, "On the Demazure character formula", Ann. Sci. École Norm. Sup. (4) 18 (1985),
pp. 389–419, Lemma 2.5; M. Kashiwara, "The crystal base and Littelmann's refined Demazure
character formula", Duke Math. J. 71 (1993), no. 3, pp. 839–858, Prop. 3.2.3.)

The question: Joseph's Lemma 2.5 gives `ch 𝒟_α F = Δ_α (ch Im(F → 𝒟_α F))`, so the Demazure
character formula `ch V_w(λ) = Δ_{α_n} ⋯ Δ_{α_1} e^λ` follows once every step of the chain is
"injective", i.e. once the character of the next Demazure module is `Δ_α` of the character of
the whole previous one. Does Kashiwara's string property give this?

At the level of crystals the answer is yes, and this file states it in full:

1. Demazure operators `Δ_i` on `ℤ[ℤ^r]`: the defining identity
   `(1 - e^{-α_i}) Δ_i f = f - e^{-α_i} s_i f`, `s_i`-invariance, idempotence, the projection
   formula, and the rank-2 braid relations (types `A_1 × A_1` and `A_2`, the latter with the
   `S_3` Weyl numerator identity).
2. For every finite normal crystal and every subset `S`: if `S` has the `i`-string property
   (each `i`-string meets `S` in nothing, in its head, or in the whole string), then
   `D_i S` is a union of whole `i`-strings and `ch(D_i S) = Δ_i (ch S)`; along any word whose
   steps all have the string property, `ch(D_{i_n} ⋯ D_{i_1} S) = Δ_{i_n} ⋯ Δ_{i_1}(ch S)`.
3. The hypothesis cannot be dropped: in the `sl_2` crystal `B(2)` the subset `{middle}` fails
   the string property and the character identity fails.
4. The string property itself is PROVED (not assumed) for every Demazure crystal of `sl_3`:
   for every highest weight `λ = aω_1 + bω_2` (all `a b : ℕ`), modelled by semistandard
   tableaux of shape `(a + b, b)` with entries `1, 2, 3`, every subset
   `D_{i_n} ⋯ D_{i_1} {u_λ}` (any word, reduced or not) has the string property in both
   directions. Hence the Demazure character formula holds for every word, both reduced words of
   the longest element give the whole crystal, and its character satisfies the Weyl character
   formula of `sl_3`.

Scope: the modules `𝒟_α F` and Joseph's maps themselves (Zuckerman functors on
`𝔟`-modules), and the passage from modules to crystal bases, are not formalized; the crystal
side, including the string property in rank 2, is.
-/

namespace OMA.S_mo_139346

/-- Integral weight ring `ℤ[ℤ^r]`. -/
abbrev WeightRing (r : ℕ) := AddMonoidAlgebra ℤ (Fin r → ℤ)

/-- Basis element `e^μ` of `WeightRing r`. -/
noncomputable def expWt {r : ℕ} (μ : Fin r → ℤ) : WeightRing r :=
  AddMonoidAlgebra.single μ 1

/-- A finite-rank integral root datum: simple roots `α i : Fin r → ℤ` and linear coroot
pairings `pair i : (Fin r → ℤ) → ℤ` with `pair i (α i) = 2` and `α i ≠ 0`. -/
structure RootPairing where
  r : ℕ
  α : Fin r → (Fin r → ℤ)
  pair : Fin r → (Fin r → ℤ) → ℤ
  h_pair_add : ∀ i u v, pair i (u + v) = pair i u + pair i v
  h_pair_smul : ∀ i (c : ℤ) u, pair i (c • u) = c * pair i u
  h_pair_self : ∀ i, pair i (α i) = 2
  h_α_ne : ∀ i, α i ≠ 0

/-- Simple reflection `s_i(μ) = μ - ⟨μ, α_i^∨⟩ α_i` on `ℤ^r`. -/
def reflWt (R : RootPairing) (i : Fin R.r) (μ : Fin R.r → ℤ) : Fin R.r → ℤ :=
  μ - R.pair i μ • R.α i

/-- `reflWt R i` as an additive group homomorphism. -/
def reflAddHom (R : RootPairing) (i : Fin R.r) : (Fin R.r → ℤ) →+ (Fin R.r → ℤ) where
  toFun := reflWt R i
  map_zero' := by
    unfold reflWt
    have h0 : R.pair i 0 = 0 := by
      have := R.h_pair_smul i 0 0; simpa using this
    simp [h0]
  map_add' := by
    intro u v
    unfold reflWt; rw [R.h_pair_add]; funext j; simp; ring

/-- The ring endomorphism `s_i` of `WeightRing R.r`. -/
noncomputable def reflOp (R : RootPairing) (i : Fin R.r) : WeightRing R.r →+* WeightRing R.r :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (reflAddHom R i)

/-- `Δ_i(e^μ)`, with `n = ⟨μ, α_i^∨⟩`: `∑_{k=0}^{n} e^{μ - k α_i}` if `n ≥ 0`, `0` if `n = -1`,
and `-∑_{k=1}^{-n-1} e^{μ + k α_i}` if `n ≤ -2`. -/
noncomputable def demazureBasis (R : RootPairing) (i : Fin R.r) (μ : Fin R.r → ℤ) :
    WeightRing R.r :=
  let n := R.pair i μ
  if 0 ≤ n then
    ∑ k ∈ Finset.range (n.toNat + 1), expWt (μ - (k : ℤ) • R.α i)
  else if n = -1 then
    0
  else
    -∑ k ∈ Finset.range ((-n - 1).toNat), expWt (μ + ((k + 1 : ℕ) : ℤ) • R.α i)

/-- The Demazure operator `Δ_i`, the `ℤ`-linear extension of `demazureBasis R i`. -/
noncomputable def demazureOp (R : RootPairing) (i : Fin R.r) :
    WeightRing R.r →ₗ[ℤ] WeightRing R.r :=
  (Finsupp.lsum ℤ (fun μ => LinearMap.toSpanSingleton ℤ (WeightRing R.r) (demazureBasis R i μ)))
    ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

/-- `Δ_{i_m} ⋯ Δ_{i_1} f` for the word `[i_1, …, i_m]` (the head of the list acts first). -/
noncomputable def iterDemazureOp (R : RootPairing) :
    List (Fin R.r) → WeightRing R.r → WeightRing R.r
  | [], f => f
  | i :: ws, f => iterDemazureOp R ws (demazureOp R i f)

/-- A finite normal crystal over `R` on a type `B`. -/
structure KashiwaraCrystal (R : RootPairing) (B : Type) where
  wt : B → (Fin R.r → ℤ)
  e : Fin R.r → B → Option B
  f : Fin R.r → B → Option B
  eps : Fin R.r → B → ℕ
  phi : Fin R.r → B → ℕ
  h_pair : ∀ i b, (phi i b : ℤ) - (eps i b : ℤ) = R.pair i (wt b)
  h_ef : ∀ i b b', e i b = some b' ↔ f i b' = some b
  h_wt_f : ∀ i b b', f i b = some b' → wt b' = wt b - R.α i
  h_eps_zero : ∀ i b, e i b = none ↔ eps i b = 0
  h_phi_zero : ∀ i b, f i b = none ↔ phi i b = 0
  h_eps_f : ∀ i b b', f i b = some b' → eps i b' = eps i b + 1
  h_phi_f : ∀ i b b', f i b = some b' → phi i b = phi i b' + 1

/-- Apply a partial operator `g : B → Option B` exactly `k` times. -/
def iterOpt {B : Type} (g : B → Option B) : ℕ → B → Option B
  | 0, b => some b
  | k + 1, b => (g b).bind (iterOpt g k)

/-- The head of the `i`-string through `b` (apply `e i` exactly `eps i b` times). -/
def stringHead {R : RootPairing} {B : Type} (C : KashiwaraCrystal R B) (i : Fin R.r) (b : B) : B :=
  (iterOpt (C.e i) (C.eps i b) b).getD b

/-- The `i`-string through `b`. -/
def iString {R : RootPairing} {B : Type} [Fintype B] [DecidableEq B]
    (C : KashiwaraCrystal R B) (i : Fin R.r) (b : B) : Finset B :=
  Finset.univ.filter (fun x => stringHead C i x = stringHead C i b)

/-- Kashiwara's string property of `S` in direction `i`: every `i`-string meets `S` in nothing,
in its head only, or in the whole string. -/
def HasStringProp {R : RootPairing} {B : Type} [Fintype B] [DecidableEq B]
    (C : KashiwaraCrystal R B) (i : Fin R.r) (S : Finset B) : Prop :=
  ∀ b : B,
    S ∩ iString C i b = ∅ ∨
    S ∩ iString C i b = {stringHead C i b} ∨
    S ∩ iString C i b = iString C i b

/-- The crystal Demazure operator: `D_i S = {f_i^k x : x ∈ S, k ≥ 0}`. -/
noncomputable def demazureSub {R : RootPairing} {B : Type} [Fintype B]
    (C : KashiwaraCrystal R B) (i : Fin R.r) (S : Finset B) : Finset B := by
  classical
  exact Finset.univ.filter (fun y => ∃ x ∈ S, ∃ k : ℕ, iterOpt (C.f i) k x = some y)

/-- `D_{i_m} ⋯ D_{i_1} S` for the word `[i_1, …, i_m]` (the head of the list acts first). -/
noncomputable def iterDemazureSub {R : RootPairing} {B : Type} [Fintype B]
    (C : KashiwaraCrystal R B) : List (Fin R.r) → Finset B → Finset B
  | [], S => S
  | i :: ws, S => iterDemazureSub C ws (demazureSub C i S)

/-- The string property holds at every step along the word. -/
def StringChain {R : RootPairing} {B : Type} [Fintype B] [DecidableEq B]
    (C : KashiwaraCrystal R B) : List (Fin R.r) → Finset B → Prop
  | [], _ => True
  | i :: ws, S => HasStringProp C i S ∧ StringChain C ws (demazureSub C i S)

/-- Character `∑_{b ∈ S} e^{wt b}` of a subset of a crystal. -/
noncomputable def crystalChar {R : RootPairing} {B : Type}
    (C : KashiwaraCrystal R B) (S : Finset B) : WeightRing R.r :=
  ∑ b ∈ S, expWt (C.wt b)

/-- The `A_2` (`S_3`) Weyl numerator
`f - a s_i f - b s_j f + a² b s_i s_j f + a b² s_j s_i f - a² b² s_i s_j s_i f`,
with `a = e^{-α_i}`, `b = e^{-α_j}`. -/
noncomputable def weylSumA2 (R : RootPairing) (i j : Fin R.r) (f : WeightRing R.r) :
    WeightRing R.r :=
  let a := expWt (-R.α i)
  let b := expWt (-R.α j)
  f - a * reflOp R i f - b * reflOp R j f +
    (a * a * b) * reflOp R i (reflOp R j f) +
    (a * b * b) * reflOp R j (reflOp R i f) -
    (a * a * b * b) * reflOp R i (reflOp R j (reflOp R i f))

/-- Root datum of `sl_2`: `α_0 = 2`, `⟨v, α_0^∨⟩ = v 0`. -/
def sl2RootPairing : RootPairing where
  r := 1
  α := fun _ _ => 2
  pair := fun _ v => v 0
  h_pair_add := fun _ _ _ => rfl
  h_pair_smul := fun _ _ _ => rfl
  h_pair_self := fun _ => rfl
  h_α_ne := fun _ h => by have := congr_fun h 0; simp at this

/-- The `sl_2` crystal `B(2)`: `0 → 1 → 2` under `f`, weights `2, 0, -2`. -/
def sl2Crystal2 : KashiwaraCrystal sl2RootPairing (Fin 3) where
  wt := fun b _ => 2 - 2 * (b.val : ℤ)
  e := fun _ b => if h : 0 < b.val then some ⟨b.val - 1, by omega⟩ else none
  f := fun _ b => if h : b.val < 2 then some ⟨b.val + 1, by omega⟩ else none
  eps := fun _ b => b.val
  phi := fun _ b => 2 - b.val
  h_pair := by
    intro i b
    show ((2 - b.val : ℕ) : ℤ) - (b.val : ℤ) = 2 - 2 * (b.val : ℤ)
    have := b.isLt; omega
  h_ef := by
    intro i b b'
    have := b.isLt; have := b'.isLt
    by_cases h1 : 0 < b.val <;> by_cases h2 : b'.val < 2 <;>
      simp [h1, h2, Fin.ext_iff] <;> omega
  h_wt_f := by
    intro i b b' h
    have := b.isLt
    by_cases h1 : b.val < 2
    · simp only [h1, dite_true, Option.some.injEq] at h
      subst h
      funext j
      show (2 - 2 * ((b.val + 1 : ℕ) : ℤ)) = (2 - 2 * (b.val : ℤ)) - 2
      push_cast; ring
    · simp [h1] at h
  h_eps_zero := by
    intro i b
    by_cases h1 : 0 < b.val <;> simp [h1] <;> omega
  h_phi_zero := by
    intro i b
    have := b.isLt
    by_cases h1 : b.val < 2 <;> simp [h1] <;> omega
  h_eps_f := by
    intro i b b' h
    by_cases h1 : b.val < 2
    · simp only [h1, dite_true, Option.some.injEq] at h
      subst h; rfl
    · simp [h1] at h
  h_phi_f := by
    intro i b b' h
    by_cases h1 : b.val < 2
    · simp only [h1, dite_true, Option.some.injEq] at h
      subst h; show 2 - b.val = 2 - (b.val + 1) + 1; omega
    · simp [h1] at h

/-- Root datum of `sl_3` in fundamental-weight coordinates: `α_0 = (2, -1)`, `α_1 = (-1, 2)`,
`⟨v, α_i^∨⟩ = v i`. -/
def a2RootPairing : RootPairing where
  r := 2
  α := ![![2, -1], ![-1, 2]]
  pair := fun i v => v i
  h_pair_add := fun _ _ _ => rfl
  h_pair_smul := fun _ _ _ => rfl
  h_pair_self := by
    intro i
    show (![![2, -1], ![-1, 2]] : Fin 2 → Fin 2 → ℤ) i i = 2
    fin_cases i <;> rfl
  h_α_ne := by
    intro i h
    have h' := congr_fun h i
    revert h'
    show (![![2, -1], ![-1, 2]] : Fin 2 → Fin 2 → ℤ) i i ≠ 0
    fin_cases i <;> decide

/-- The two simple directions of `sl_3`. -/
def a2i0 : Fin a2RootPairing.r := ⟨0, by decide⟩
/-- The two simple directions of `sl_3`. -/
def a2i1 : Fin a2RootPairing.r := ⟨1, by decide⟩

/-- Semistandard tableaux of shape `(a + b, b)` with entries `1, 2, 3`. Such a tableau is
coded by `(x₂, x₃, y₃)`: row 1 is `1^{a+b-x₂-x₃} 2^{x₂} 3^{x₃}`, row 2 is `2^{b-y₃} 3^{y₃}`;
columns strictly increase exactly when `y₃ ≤ b`, `x₃ ≤ a` and `x₂ + x₃ ≤ a + y₃`. -/
def sl3TabSet (a b : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (a + b + 1) ×ˢ Finset.range (a + 1) ×ˢ Finset.range (b + 1)).filter
    (fun t => t.1 + t.2.1 ≤ a + t.2.2)

/-- The tableaux of shape `(a + b, b)`, the elements of the `sl_3` crystal `B(aω_1 + bω_2)`. -/
abbrev SL3Tab (a b : ℕ) : Type := {t : ℕ × ℕ × ℕ // t ∈ sl3TabSet a b}

/-- `f_0`: turn the last `1` of row 1 into a `2` (allowed when no `2` of row 2 sits below it). -/
def sl3F0 (a b : ℕ) (t : SL3Tab a b) : Option (SL3Tab a b) :=
  if h : t.1.1 + t.1.2.1 < a + t.1.2.2 then
    some ⟨(t.1.1 + 1, t.1.2.1, t.1.2.2), by
      have ht := t.2
      simp only [sl3TabSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht ⊢
      omega⟩
  else none

/-- `e_0`: turn the first `2` of row 1 into a `1`. -/
def sl3E0 (a b : ℕ) (t : SL3Tab a b) : Option (SL3Tab a b) :=
  if h : 0 < t.1.1 then
    some ⟨(t.1.1 - 1, t.1.2.1, t.1.2.2), by
      have ht := t.2
      simp only [sl3TabSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht ⊢
      omega⟩
  else none

/-- `f_1` by the signature rule on the reading word `2^{b-y₃} 3^{y₃} 1^{x₁} 2^{x₂} 3^{x₃}`
(each `3` of row 2 cancels a `2` of row 1): if some `2` of row 1 is unmatched it becomes a `3`,
otherwise the last `2` of row 2 becomes a `3`. -/
def sl3F1 (a b : ℕ) (t : SL3Tab a b) : Option (SL3Tab a b) :=
  if h : t.1.2.2 < t.1.1 then
    some ⟨(t.1.1 - 1, t.1.2.1 + 1, t.1.2.2), by
      have ht := t.2
      simp only [sl3TabSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht ⊢
      omega⟩
  else if h' : t.1.2.2 < b then
    some ⟨(t.1.1, t.1.2.1, t.1.2.2 + 1), by
      have ht := t.2
      simp only [sl3TabSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht ⊢
      omega⟩
  else none

/-- `e_1`, the inverse of `f_1`: an unmatched `3` of row 2 becomes a `2`, otherwise the first `3`
of row 1 becomes a `2`. -/
def sl3E1 (a b : ℕ) (t : SL3Tab a b) : Option (SL3Tab a b) :=
  if h : t.1.1 < t.1.2.2 then
    some ⟨(t.1.1, t.1.2.1, t.1.2.2 - 1), by
      have ht := t.2
      simp only [sl3TabSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht ⊢
      omega⟩
  else if h' : 0 < t.1.2.1 then
    some ⟨(t.1.1 + 1, t.1.2.1 - 1, t.1.2.2), by
      have ht := t.2
      simp only [sl3TabSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht ⊢
      omega⟩
  else none

/-- The `sl_3` tableau crystal `B(aω_1 + bω_2)`. The weight of `(x₂, x₃, y₃)` has coordinates
`(#1 - #2, #2 - #3)`. -/
def sl3Crystal (a b : ℕ) : KashiwaraCrystal a2RootPairing (SL3Tab a b) where
  wt t := ![(a : ℤ) - 2 * t.1.1 - t.1.2.1 + t.1.2.2, (b : ℤ) + t.1.1 - t.1.2.1 - 2 * t.1.2.2]
  e i t := if i.val = 0 then sl3E0 a b t else sl3E1 a b t
  f i t := if i.val = 0 then sl3F0 a b t else sl3F1 a b t
  eps i t := if i.val = 0 then t.1.1 else t.1.2.1 + (t.1.2.2 - t.1.1)
  phi i t := if i.val = 0 then a + t.1.2.2 - t.1.1 - t.1.2.1 else (b - t.1.2.2) + (t.1.1 - t.1.2.2)
  h_pair := by
    rintro ⟨_ | _ | i, hi⟩ ⟨⟨x, y, z⟩, ht⟩
    all_goals simp only [sl3TabSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
    · show (((a + z - x - y : ℕ) : ℤ) - (x : ℤ)) = (a : ℤ) - 2 * x - y + z
      omega
    · show ((((b - z) + (x - z) : ℕ) : ℤ) - ((y + (z - x) : ℕ) : ℤ)) = (b : ℤ) + x - y - 2 * z
      omega
    · exfalso; change i + 1 + 1 < 2 at hi; omega
  h_ef := by
    rintro ⟨_ | _ | i, hi⟩ ⟨⟨x, y, z⟩, ht⟩ ⟨⟨x', y', z'⟩, ht'⟩
    all_goals simp only [sl3TabSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht ht'
    · simp only [Nat.zero_eq, ite_true, sl3E0, sl3F0]
      by_cases h1 : 0 < x <;> by_cases h2 : x' + y' < a + z' <;>
        simp [h1, h2] <;> omega
    · simp only [show (1 : ℕ) ≠ 0 by decide, ite_false, sl3E1, sl3F1]
      by_cases h1 : x < z <;> by_cases h2 : 0 < y <;> by_cases h3 : z' < x' <;>
        by_cases h4 : z' < b <;> simp [h1, h2, h3, h4] <;> omega
    · exfalso; change i + 1 + 1 < 2 at hi; omega
  h_wt_f := by
    rintro ⟨_ | _ | i, hi⟩ ⟨⟨x, y, z⟩, ht⟩ ⟨⟨x', y', z'⟩, ht'⟩ h
    · simp only [Nat.zero_eq, ite_true, sl3F0] at h
      by_cases h1 : x + y < a + z
      · simp only [h1, dite_true, Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        funext j
        rcases j with ⟨_ | _ | j, hj⟩
        · change (a : ℤ) - 2 * ((x + 1 : ℕ) : ℤ) - y + z = ((a : ℤ) - 2 * x - y + z) - 2
          push_cast; ring
        · change (b : ℤ) + ((x + 1 : ℕ) : ℤ) - y - 2 * z = ((b : ℤ) + x - y - 2 * z) - (-1)
          push_cast; ring
        · exfalso; change j + 1 + 1 < 2 at hj; omega
      · simp [h1] at h
    · simp only [show (1 : ℕ) ≠ 0 by decide, ite_false, sl3F1] at h
      by_cases h1 : z < x
      · simp only [h1, dite_true, Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        funext j
        rcases j with ⟨_ | _ | j, hj⟩
        · change (a : ℤ) - 2 * ((x - 1 : ℕ) : ℤ) - ((y + 1 : ℕ) : ℤ) + z =
            ((a : ℤ) - 2 * x - y + z) - (-1)
          push_cast [Nat.cast_sub (show 1 ≤ x by omega)]; ring
        · change (b : ℤ) + ((x - 1 : ℕ) : ℤ) - ((y + 1 : ℕ) : ℤ) - 2 * z =
            ((b : ℤ) + x - y - 2 * z) - 2
          push_cast [Nat.cast_sub (show 1 ≤ x by omega)]; ring
        · exfalso; change j + 1 + 1 < 2 at hj; omega
      · by_cases h2 : z < b
        · simp only [h1, h2, dite_true, dite_false, Option.some.injEq, Subtype.mk.injEq,
            Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          funext j
          rcases j with ⟨_ | _ | j, hj⟩
          · change (a : ℤ) - 2 * x - y + ((z + 1 : ℕ) : ℤ) = ((a : ℤ) - 2 * x - y + z) - (-1)
            push_cast; ring
          · change (b : ℤ) + x - y - 2 * ((z + 1 : ℕ) : ℤ) = ((b : ℤ) + x - y - 2 * z) - 2
            push_cast; ring
          · exfalso; change j + 1 + 1 < 2 at hj; omega
        · simp [h1, h2] at h
    · exfalso; change i + 1 + 1 < 2 at hi; omega
  h_eps_zero := by
    rintro ⟨_ | _ | i, hi⟩ ⟨⟨x, y, z⟩, ht⟩
    · simp only [Nat.zero_eq, ite_true, sl3E0]
      by_cases h1 : 0 < x <;> simp [h1] <;> omega
    · simp only [show (1 : ℕ) ≠ 0 by decide, ite_false, sl3E1]
      by_cases h1 : x < z <;> by_cases h2 : 0 < y <;> simp [h1, h2] <;> omega
    · exfalso; change i + 1 + 1 < 2 at hi; omega
  h_phi_zero := by
    rintro ⟨_ | _ | i, hi⟩ ⟨⟨x, y, z⟩, ht⟩
    all_goals simp only [sl3TabSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
    · simp only [Nat.zero_eq, ite_true, sl3F0]
      by_cases h1 : x + y < a + z <;> simp [h1] <;> omega
    · simp only [show (1 : ℕ) ≠ 0 by decide, ite_false, sl3F1]
      by_cases h1 : z < x <;> by_cases h2 : z < b <;> simp [h1, h2] <;> omega
    · exfalso; change i + 1 + 1 < 2 at hi; omega
  h_eps_f := by
    rintro ⟨_ | _ | i, hi⟩ ⟨⟨x, y, z⟩, ht⟩ ⟨⟨x', y', z'⟩, ht'⟩ h
    · simp only [Nat.zero_eq, ite_true, sl3F0] at h ⊢
      by_cases h1 : x + y < a + z
      · simp only [h1, dite_true, Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at h
        omega
      · simp [h1] at h
    · simp only [show (1 : ℕ) ≠ 0 by decide, ite_false, sl3F1] at h ⊢
      by_cases h1 : z < x
      · simp only [h1, dite_true, Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at h
        omega
      · by_cases h2 : z < b
        · simp only [h1, h2, dite_true, dite_false, Option.some.injEq, Subtype.mk.injEq,
            Prod.mk.injEq] at h
          omega
        · simp [h1, h2] at h
    · exfalso; change i + 1 + 1 < 2 at hi; omega
  h_phi_f := by
    rintro ⟨_ | _ | i, hi⟩ ⟨⟨x, y, z⟩, ht⟩ ⟨⟨x', y', z'⟩, ht'⟩ h
    · simp only [Nat.zero_eq, ite_true, sl3F0] at h ⊢
      by_cases h1 : x + y < a + z
      · simp only [h1, dite_true, Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at h
        omega
      · simp [h1] at h
    · simp only [show (1 : ℕ) ≠ 0 by decide, ite_false, sl3F1] at h ⊢
      by_cases h1 : z < x
      · simp only [h1, dite_true, Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at h
        omega
      · by_cases h2 : z < b
        · simp only [h1, h2, dite_true, dite_false, Option.some.injEq, Subtype.mk.injEq,
            Prod.mk.injEq] at h
          omega
        · simp [h1, h2] at h
    · exfalso; change i + 1 + 1 < 2 at hi; omega

/-- The highest-weight tableau (row 1 all `1`s, row 2 all `2`s), of weight `aω_1 + bω_2`. -/
def sl3High (a b : ℕ) : SL3Tab a b :=
  ⟨(0, 0, 0), by simp [sl3TabSet]⟩

/-- Main theorem. -/
theorem main :
    -- (1) Demazure operator calculus
    (∀ (R : RootPairing) (i : Fin R.r) (f g : WeightRing R.r),
      ((1 : WeightRing R.r) - expWt (-R.α i)) * demazureOp R i f =
        f - expWt (-R.α i) * reflOp R i f ∧
      reflOp R i (demazureOp R i f) = demazureOp R i f ∧
      demazureOp R i (demazureOp R i f) = demazureOp R i f ∧
      (reflOp R i f = f → demazureOp R i (f * g) = f * demazureOp R i g)) ∧
    -- (1') rank-2 braid relations and the `S_3` Weyl numerator identity
    (∀ (R : RootPairing) (i j : Fin R.r) (f : WeightRing R.r),
      (R.pair j (R.α i) = 0 → R.pair i (R.α j) = 0 →
        demazureOp R i (demazureOp R j f) = demazureOp R j (demazureOp R i f)) ∧
      (R.pair j (R.α i) = -1 → R.pair i (R.α j) = -1 →
        ((1 - expWt (-R.α i)) * (1 - expWt (-R.α j)) * (1 - expWt (-R.α i - R.α j))) *
          demazureOp R i (demazureOp R j (demazureOp R i f)) = weylSumA2 R i j f ∧
        demazureOp R i (demazureOp R j (demazureOp R i f)) =
          demazureOp R j (demazureOp R i (demazureOp R j f)))) ∧
    -- (2) the string property gives the Demazure character step, in any finite normal crystal
    (∀ (R : RootPairing) (B : Type) [Fintype B] [DecidableEq B] (C : KashiwaraCrystal R B),
      (∀ i S, S ⊆ demazureSub C i S ∧
        demazureSub C i (demazureSub C i S) = demazureSub C i S) ∧
      (∀ i S, HasStringProp C i S →
        (∀ b : B,
          demazureSub C i S ∩ iString C i b = ∅ ∨
          demazureSub C i S ∩ iString C i b = iString C i b) ∧
        crystalChar C (demazureSub C i S) = demazureOp R i (crystalChar C S)) ∧
      (∀ u : B, (∀ i, C.e i u = none) → ∀ i, HasStringProp C i {u}) ∧
      (∀ (w : List (Fin R.r)) (S : Finset B),
        StringChain C w S →
        S ⊆ iterDemazureSub C w S ∧
        crystalChar C (iterDemazureSub C w S) = iterDemazureOp R w (crystalChar C S))) ∧
    -- (3) without the string property the step fails (`sl_2`, `B(2)`, `S = {middle}`)
    (¬ HasStringProp sl2Crystal2 ⟨0, by decide⟩ ({⟨1, by decide⟩} : Finset (Fin 3)) ∧
      crystalChar sl2Crystal2
        (demazureSub sl2Crystal2 ⟨0, by decide⟩ ({⟨1, by decide⟩} : Finset (Fin 3))) ≠
      demazureOp sl2RootPairing ⟨0, by decide⟩
        (crystalChar sl2Crystal2 ({⟨1, by decide⟩} : Finset (Fin 3)))) ∧
    -- (4) `sl_3`, every highest weight `aω_1 + bω_2`: the string property holds for every
    -- Demazure crystal, hence the Demazure and Weyl character formulas
    (∀ a b : ℕ,
      (∀ (w : List (Fin a2RootPairing.r)) (i : Fin a2RootPairing.r),
        HasStringProp (sl3Crystal a b) i
          (iterDemazureSub (sl3Crystal a b) w {sl3High a b})) ∧
      (∀ w : List (Fin a2RootPairing.r),
        StringChain (sl3Crystal a b) w {sl3High a b} ∧
        crystalChar (sl3Crystal a b) (iterDemazureSub (sl3Crystal a b) w {sl3High a b}) =
          iterDemazureOp a2RootPairing w (expWt ![(a : ℤ), (b : ℤ)])) ∧
      iterDemazureSub (sl3Crystal a b) [a2i0, a2i1, a2i0] {sl3High a b} = Finset.univ ∧
      iterDemazureSub (sl3Crystal a b) [a2i1, a2i0, a2i1] {sl3High a b} = Finset.univ ∧
      ((1 - expWt (-a2RootPairing.α a2i0)) * (1 - expWt (-a2RootPairing.α a2i1)) *
          (1 - expWt (-a2RootPairing.α a2i0 - a2RootPairing.α a2i1))) *
          crystalChar (sl3Crystal a b) Finset.univ =
        weylSumA2 a2RootPairing a2i0 a2i1 (expWt ![(a : ℤ), (b : ℤ)])) := by
  sorry

end OMA.S_mo_139346
