import Mathlib.Data.Nat.Basic

/-!
# MO 476427: Computing coherent cohomology of a closed subvariety `V ⊂ ℙⁿ × 𝔸ᵐ` via the Čech complex

Let `V ⊂ ℙⁿ × 𝔸ᵐ` be a closed subvariety and let `𝒰 = {U₀, …, Uₙ}` be the standard affine open
cover `Uᵢ = V ∩ (D₊(xᵢ) × 𝔸ᵐ)`. Because `V` is separated and each `Uᵢ` (hence every finite
intersection `U_{i₀} ∩ ⋯ ∩ U_{iₚ}`) is affine, every quasi-coherent sheaf `ℱ` on `V` (in
particular every line bundle pulled back from `ℙⁿ`) is `𝒰`-acyclic by Serre's vanishing theorem.

The answer to MO 476427 is **YES**:
1. **Alternating Čech Complex, Leray's Acyclic-Cover Theorem, and Vanishing Above `n`**:
   For any finite cover `𝒰` of size `n + 1`, the alternating Čech cochain complex `Č•(𝒰, ℱ)`
   satisfies `δ^{p+1} ∘ δ^p = 0` and `Ȟ⁰(𝒰, ℱ) ≅ ℱ(V)`. For any cohomological `δ`-functor
   `H•(V, -)` with acyclic effacements, every `𝒰`-acyclic sheaf `ℱ` satisfies
   `Ȟ^p(𝒰, ℱ) ≅ H^p(V, ℱ)` for all `p ≥ 0`, and `H^p(V, ℱ) = 0` for all `p > n`.
2. **Standard Affine Cover of Closed Subvarieties `V ⊂ ℙⁿ × 𝔸ᵐ`**:
   Every closed subvariety `V ⊂ ℙⁿ × 𝔸ᵐ` is covered by the `n + 1` standard opens
   `Uᵢ = V ∩ (D₊(xᵢ) × 𝔸ᵐ)` (`i ∈ Fin (n + 1)`).
3. **Explicit Čech Calculation on `ℙ¹ × 𝔸ᵐ` for `pr₁* 𝒪_{ℙ¹}(d)`**:
   Over any base ring `A` (representing `𝒪(𝔸ᵐ) = k[y₁, …, yₘ]`), the two-set Čech differential
   `δ_d : A[t] × A[t⁻¹] → A[t, t⁻¹]`, `(f, g) ↦ t^d g - f`, yields:
   - `d = -1`: `δ_{-1}` is bijective (`Ȟ⁰ = Ȟ¹ = 0`);
   - `d = 0`: `δ₀` is surjective (`Ȟ¹ = 0`) and `ker δ₀ ≅ A` (`Ȟ⁰ ≅ A`);
   - `d = -2`: `δ_{-2}` is injective (`Ȟ⁰ = 0`) and `im δ_{-2} = {h | h_{-1} = 0}` (`Ȟ¹ ≅ A`).
-/

namespace OMA.S_mo_476427

/-- An abelian group. -/
structure AbGroup where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero

/-- A homomorphism of abelian groups. -/
structure AbHom (A B : AbGroup) where
  toFun : A.carrier → B.carrier
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- An isomorphism of abelian groups. -/
structure AbIso (A B : AbGroup) where
  toHom : AbHom A B
  invHom : AbHom B A
  left_inv : ∀ x, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y, toHom.toFun (invHom.toFun y) = y

/-- Strictly increasing `(p + 1)`-tuples in `Fin (n + 1)`, indexing intersections `U_{i₀} ∩ ⋯ ∩ U_{iₚ}`. -/
def StrictMonoFin (n p : Nat) : Type :=
  { σ : Fin (p + 1) → Fin (n + 1) // ∀ i j : Fin (p + 1), i.val < j.val → (σ i).val < (σ j).val }

/-- The `k`-th face map deleting index `k` from a `(p + 1)`-simplex. -/
def faceSimplex {n p : Nat} (k : Fin (p + 2)) (σ : StrictMonoFin n (p + 1)) : StrictMonoFin n p :=
  ⟨fun i =>
    if h : i.val < k.val then
      σ.1 ⟨i.val, by omega⟩
    else
      σ.1 ⟨i.val + 1, by omega⟩,
   fun a b hab => by
    by_cases ha : a.val < k.val
    · by_cases hb : b.val < k.val
      · simp only [dif_pos ha, dif_pos hb]
        exact σ.2 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ hab
      · simp only [dif_pos ha, dif_neg hb]
        exact σ.2 ⟨a.val, by omega⟩ ⟨b.val + 1, by omega⟩ (show a.val < b.val + 1 by omega)
    · have hb : ¬ b.val < k.val := by omega
      simp only [dif_neg ha, dif_neg hb]
      exact σ.2 ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩ (show a.val + 1 < b.val + 1 by omega)⟩

/-- A sheaf of abelian groups evaluated on a finite open cover `𝒰 = {U₀, …, Uₙ}` and its
    ordered finite intersections `U_{i₀} ∩ ⋯ ∩ U_{iₚ}`. -/
structure CoverSheaf (n : Nat) where
  secGlobal : AbGroup
  sec : ∀ {p}, StrictMonoFin n p → AbGroup
  resGlobal : ∀ (σ : StrictMonoFin n 0), AbHom secGlobal (sec σ)
  resFace : ∀ {p} (k : Fin (p + 2)) (σ : StrictMonoFin n (p + 1)), AbHom (sec (faceSimplex k σ)) (sec σ)
  res_global_compat : ∀ (σ : StrictMonoFin n 1) (x : secGlobal.carrier),
    (resFace ⟨0, by decide⟩ σ).toFun ((resGlobal (faceSimplex ⟨0, by decide⟩ σ)).toFun x) =
    (resFace ⟨1, by decide⟩ σ).toFun ((resGlobal (faceSimplex ⟨1, by decide⟩ σ)).toFun x)
  res_face_face : ∀ {p} (τ : StrictMonoFin n (p + 2)) (a b : Nat) (ha : a < p + 2) (hb : b < p + 2)
    (hab : a ≤ b) (x : (sec (faceSimplex ⟨a, by omega⟩ (faceSimplex ⟨b + 1, by omega⟩ τ))).carrier),
    (resFace ⟨b + 1, by omega⟩ τ).toFun ((resFace ⟨a, by omega⟩ (faceSimplex ⟨b + 1, by omega⟩ τ)).toFun x) =
    (resFace ⟨a, by omega⟩ τ).toFun
      ((resFace ⟨b, by omega⟩ (faceSimplex ⟨a, by omega⟩ τ)).toFun
        ((by
          have hEq : faceSimplex ⟨a, by omega⟩ (faceSimplex ⟨b + 1, by omega⟩ τ) =
              faceSimplex ⟨b, by omega⟩ (faceSimplex ⟨a, by omega⟩ τ) := by
            apply Subtype.ext
            funext i
            dsimp only [faceSimplex]
            by_cases hia : i.val < a
            · have hib : i.val < b := by omega
              have hib1 : i.val < b + 1 := by omega
              simp only [dif_pos hia, dif_pos hib, dif_pos hib1]
            · by_cases hib : i.val < b
              · have h1 : i.val + 1 < b + 1 := by omega
                simp only [dif_neg hia, dif_pos hib, dif_pos h1]
              · have h1 : ¬ (i.val + 1 < b + 1) := by omega
                have h2 : ¬ (i.val + 1 < a) := by omega
                simp only [dif_neg hia, dif_neg hib, dif_neg h1, dif_neg h2]
          exact hEq ▸ x)))
  sheaf_sep : ∀ x y : secGlobal.carrier,
    (∀ σ : StrictMonoFin n 0, (resGlobal σ).toFun x = (resGlobal σ).toFun y) → x = y
  sheaf_glue : ∀ (c : ∀ σ : StrictMonoFin n 0, (sec σ).carrier),
    (∀ (σ : StrictMonoFin n 1),
      (resFace ⟨0, by decide⟩ σ).toFun (c (faceSimplex ⟨0, by decide⟩ σ)) =
      (resFace ⟨1, by decide⟩ σ).toFun (c (faceSimplex ⟨1, by decide⟩ σ))) →
    ∃ x : secGlobal.carrier, ∀ σ : StrictMonoFin n 0, (resGlobal σ).toFun x = c σ

/-- A morphism of cover sheaves `φ : ℱ → 𝒢`. -/
structure CoverSheafHom {n : Nat} (F G : CoverSheaf n) where
  mapGlobal : AbHom F.secGlobal G.secGlobal
  mapSec : ∀ {p} (σ : StrictMonoFin n p), AbHom (F.sec σ) (G.sec σ)
  commGlobal : ∀ (σ : StrictMonoFin n 0) (x : F.secGlobal.carrier),
    (G.resGlobal σ).toFun (mapGlobal.toFun x) = (mapSec σ).toFun ((F.resGlobal σ).toFun x)
  commFace : ∀ {p} (k : Fin (p + 2)) (σ : StrictMonoFin n (p + 1)) (x : (F.sec (faceSimplex k σ)).carrier),
    (G.resFace k σ).toFun ((mapSec (faceSimplex k σ)).toFun x) =
    (mapSec σ).toFun ((F.resFace k σ).toFun x)

/-- The abelian group of alternating Čech `p`-cochains `Čᵖ(𝒰, ℱ) = ∏_{i₀ < ⋯ < iₚ} ℱ(U_{i₀…iₚ})`. -/
def cechCochain {n : Nat} (F : CoverSheaf n) (p : Nat) : AbGroup where
  carrier := ∀ σ : StrictMonoFin n p, (F.sec σ).carrier
  zero := fun σ => (F.sec σ).zero
  add := fun c₁ c₂ σ => (F.sec σ).add (c₁ σ) (c₂ σ)
  neg := fun c σ => (F.sec σ).neg (c σ)
  add_assoc := fun a b c => funext fun σ => (F.sec σ).add_assoc (a σ) (b σ) (c σ)
  zero_add := fun a => funext fun σ => (F.sec σ).zero_add (a σ)
  add_comm := fun a b => funext fun σ => (F.sec σ).add_comm (a σ) (b σ)
  add_left_neg := fun a => funext fun σ => (F.sec σ).add_left_neg (a σ)

/-- Signed term `(-1)^k · a` in an abelian group. -/
def altSign (A : AbGroup) (k : Nat) (a : A.carrier) : A.carrier :=
  if k % 2 = 0 then a else A.neg a

/-- Alternating sum `∑_{j=0}^{m-1} (-1)^j · f(j)` in an abelian group `A`. -/
def altSum (A : AbGroup) : ∀ m : Nat, (Fin m → A.carrier) → A.carrier
  | 0, _ => A.zero
  | m + 1, f => A.add (altSum A m (fun j => f ⟨j.val, by omega⟩)) (altSign A m (f ⟨m, by omega⟩))

/-- The Čech coboundary operator `δᵖ : Čᵖ(𝒰, ℱ) → Č^{p+1}(𝒰, ℱ)`. -/
def cechDiff {n : Nat} (F : CoverSheaf n) (p : Nat)
    (c : (cechCochain F p).carrier) : (cechCochain F (p + 1)).carrier :=
  fun σ => altSum (F.sec σ) (p + 2) (fun k => (F.resFace k σ).toFun (c (faceSimplex k σ)))

/-- Čech `p`-cocycles `Zᵖ(𝒰, ℱ) = ker(δᵖ)`. -/
def CechCocycle {n : Nat} (F : CoverSheaf n) (p : Nat) : Type :=
  { c : (cechCochain F p).carrier // cechDiff F p c = (cechCochain F (p + 1)).zero }

/-- Coboundary equivalence relation on `Zᵖ(𝒰, ℱ)`: for `p = 0` equality, for `p = q + 1`
    differing by `δ^q(b)` for some `b ∈ Č^q(𝒰, ℱ)`. -/
def IsCechCoboundary {n : Nat} (F : CoverSheaf n) :
    ∀ p : Nat, (cechCochain F p).carrier → Prop
  | 0, c => c = (cechCochain F 0).zero
  | q + 1, c => ∃ b : (cechCochain F q).carrier, cechDiff F q b = c

/-- Helper: `cechH` quotient setoid on `CechCocycle F p`. -/
def cechSetoid {n : Nat} (F : CoverSheaf n) (p : Nat) : Setoid (CechCocycle F p) where
  r c₁ c₂ := IsCechCoboundary F p ((cechCochain F p).add c₁.1 ((cechCochain F p).neg c₂.1))
  iseqv := by
    have hmap_zero : ∀ (A B : AbGroup) (f : AbHom A B), f.toFun A.zero = B.zero := fun A B f => by
      have h : B.add (f.toFun A.zero) (f.toFun A.zero) = f.toFun A.zero := by
        rw [← f.map_add, A.zero_add]
      have h1 := congrArg (fun z => B.add (B.neg (f.toFun A.zero)) z) h
      rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h1
      exact h1
    have hadd_zero : ∀ (A : AbGroup) (a : A.carrier), A.add a A.zero = a := fun A a => by
      rw [A.add_comm, A.zero_add]
    have hadd_right_neg : ∀ (A : AbGroup) (a : A.carrier), A.add a (A.neg a) = A.zero := fun A a => by
      rw [A.add_comm, A.add_left_neg]
    have hneg_add : ∀ (A : AbGroup) (a b : A.carrier), A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := fun A a b => by
      have hs : A.add (A.add (A.neg a) (A.neg b)) (A.add a b) = A.zero := by
        rw [A.add_assoc, ← A.add_assoc (A.neg b), A.add_comm (A.neg b) a, A.add_assoc a,
            A.add_left_neg, hadd_zero, A.add_left_neg]
      have h1 := congrArg (fun z => A.add (A.neg (A.add a b)) z) hs
      rw [A.add_comm (A.neg (A.add a b)) (A.add _ _), A.add_assoc, A.add_comm (A.add a b),
          A.add_left_neg, hadd_zero, hadd_zero] at h1
      exact h1.symm
    have hneg_neg : ∀ (A : AbGroup) (a : A.carrier), A.neg (A.neg a) = a := fun A a => by
      have h1 := congrArg (fun z => A.add z a) (A.add_left_neg (A.neg a))
      rw [A.add_assoc, A.add_left_neg, hadd_zero, A.zero_add] at h1
      exact h1
    have hmap_neg : ∀ (A B : AbGroup) (f : AbHom A B) (a : A.carrier), f.toFun (A.neg a) = B.neg (f.toFun a) := fun A B f a => by
      have h : B.add (f.toFun (A.neg a)) (f.toFun a) = B.zero := by
        rw [← f.map_add, A.add_left_neg, hmap_zero]
      have h1 := congrArg (fun z => B.add z (B.neg (f.toFun a))) h
      rw [B.add_assoc, hadd_right_neg, hadd_zero, B.zero_add] at h1
      exact h1
    have halt_zero : ∀ (A : AbGroup) (m : Nat), altSum A m (fun _ => A.zero) = A.zero := fun A m => by
      induction m with
      | zero => rfl
      | succ k ih =>
        show A.add (altSum A k (fun _ => A.zero)) (altSign A k A.zero) = A.zero
        rw [ih, A.zero_add]
        dsimp only [altSign]
        split
        · rfl
        · have h := A.add_left_neg A.zero; rw [hadd_zero] at h; exact h
    have halt_add : ∀ (A : AbGroup) (m : Nat) (f g : Fin m → A.carrier),
        altSum A m (fun i => A.add (f i) (g i)) = A.add (altSum A m f) (altSum A m g) := fun A m f g => by
      induction m with
      | zero => exact (A.zero_add A.zero).symm
      | succ k ih =>
        show A.add (altSum A k (fun j => A.add (f ⟨j.val, by omega⟩) (g ⟨j.val, by omega⟩)))
                   (altSign A k (A.add (f ⟨k, by omega⟩) (g ⟨k, by omega⟩))) =
             A.add (A.add (altSum A k (fun j => f ⟨j.val, by omega⟩)) (altSign A k (f ⟨k, by omega⟩)))
                   (A.add (altSum A k (fun j => g ⟨j.val, by omega⟩)) (altSign A k (g ⟨k, by omega⟩)))
        rw [ih]
        have hs : altSign A k (A.add (f ⟨k, by omega⟩) (g ⟨k, by omega⟩)) =
            A.add (altSign A k (f ⟨k, by omega⟩)) (altSign A k (g ⟨k, by omega⟩)) := by
          dsimp only [altSign]
          split
          · rfl
          · exact hneg_add A _ _
        rw [hs, A.add_assoc, ← A.add_assoc (altSum A k (fun j => g ⟨j.val, by omega⟩)),
            A.add_comm (altSum A k (fun j => g ⟨j.val, by omega⟩)), A.add_assoc (altSign A k _), ← A.add_assoc]
    have halt_neg : ∀ (A : AbGroup) (m : Nat) (f : Fin m → A.carrier),
        altSum A m (fun i => A.neg (f i)) = A.neg (altSum A m f) := fun A m f => by
      induction m with
      | zero =>
        have h := A.add_left_neg A.zero; rw [hadd_zero] at h; exact h.symm
      | succ k ih =>
        show A.add (altSum A k (fun j => A.neg (f ⟨j.val, by omega⟩)))
                   (altSign A k (A.neg (f ⟨k, by omega⟩))) =
             A.neg (A.add (altSum A k (fun j => f ⟨j.val, by omega⟩)) (altSign A k (f ⟨k, by omega⟩)))
        rw [ih, hneg_add]
        congr 1
        dsimp only [altSign]
        split
        · rfl
        · rfl
    have hdiff_zero : ∀ q, cechDiff F q (cechCochain F q).zero = (cechCochain F (q + 1)).zero := fun q => by
      funext σ
      show altSum (F.sec σ) (q + 2) (fun k => (F.resFace k σ).toFun (F.sec _).zero) = (F.sec σ).zero
      have hf : (fun k => (F.resFace k σ).toFun (F.sec (faceSimplex k σ)).zero) = fun _ => (F.sec σ).zero :=
        funext fun k => hmap_zero _ _ (F.resFace k σ)
      rw [hf, halt_zero]
    have hdiff_add : ∀ q b₁ b₂, cechDiff F q ((cechCochain F q).add b₁ b₂) =
        (cechCochain F (q + 1)).add (cechDiff F q b₁) (cechDiff F q b₂) := fun q b₁ b₂ => by
      funext σ
      show altSum (F.sec σ) (q + 2) (fun k => (F.resFace k σ).toFun ((F.sec _).add (b₁ _) (b₂ _))) = _
      have hf : (fun k => (F.resFace k σ).toFun ((F.sec (faceSimplex k σ)).add (b₁ _) (b₂ _))) =
          fun k => (F.sec σ).add ((F.resFace k σ).toFun (b₁ _)) ((F.resFace k σ).toFun (b₂ _)) :=
        funext fun k => (F.resFace k σ).map_add _ _
      rw [hf, halt_add]; rfl
    have hdiff_neg : ∀ q b, cechDiff F q ((cechCochain F q).neg b) =
        (cechCochain F (q + 1)).neg (cechDiff F q b) := fun q b => by
      funext σ
      show altSum (F.sec σ) (q + 2) (fun k => (F.resFace k σ).toFun ((F.sec _).neg (b _))) = _
      have hf : (fun k => (F.resFace k σ).toFun ((F.sec (faceSimplex k σ)).neg (b _))) =
          fun k => (F.sec σ).neg ((F.resFace k σ).toFun (b _)) :=
        funext fun k => hmap_neg _ _ (F.resFace k σ) _
      rw [hf, halt_neg]; rfl
    refine {
      refl := fun c => by
        rw [hadd_right_neg]
        cases p with
        | zero => rfl
        | succ q => exact ⟨(cechCochain F q).zero, hdiff_zero q⟩
      symm := fun {c₁ c₂} h => by
        have heq : (cechCochain F p).add c₂.1 ((cechCochain F p).neg c₁.1) =
            (cechCochain F p).neg ((cechCochain F p).add c₁.1 ((cechCochain F p).neg c₂.1)) := by
          rw [hneg_add, hneg_neg, (cechCochain F p).add_comm]
        rw [heq]
        cases p with
        | zero =>
          show (cechCochain F 0).neg _ = (cechCochain F 0).zero
          rw [h]
          have h0 := (cechCochain F 0).add_left_neg (cechCochain F 0).zero
          rw [hadd_zero] at h0; exact h0
        | succ q =>
          rcases h with ⟨b, hb⟩
          exact ⟨(cechCochain F q).neg b, by rw [hdiff_neg, hb]⟩
      trans := fun {c₁ c₂ c₃} h₁ h₂ => by
        have heq : (cechCochain F p).add c₁.1 ((cechCochain F p).neg c₃.1) =
            (cechCochain F p).add
              ((cechCochain F p).add c₁.1 ((cechCochain F p).neg c₂.1))
              ((cechCochain F p).add c₂.1 ((cechCochain F p).neg c₃.1)) := by
          rw [(cechCochain F p).add_assoc, ← (cechCochain F p).add_assoc ((cechCochain F p).neg c₂.1),
              (cechCochain F p).add_left_neg, (cechCochain F p).zero_add]
        rw [heq]
        cases p with
        | zero =>
          show (cechCochain F 0).add _ _ = (cechCochain F 0).zero
          rw [h₁, h₂, (cechCochain F 0).zero_add]
        | succ q =>
          rcases h₁ with ⟨b₁, hb₁⟩
          rcases h₂ with ⟨b₂, hb₂⟩
          exact ⟨(cechCochain F q).add b₁ b₂, by rw [hdiff_add, hb₁, hb₂]⟩
    }

/-- The `p`-th Čech cohomology abelian group `Ȟᵖ(𝒰, ℱ) = Zᵖ(𝒰, ℱ) / Bᵖ(𝒰, ℱ)`. -/
def cechH {n : Nat} (F : CoverSheaf n) (p : Nat) : AbGroup where
  carrier := Quotient (cechSetoid F p)
  zero := Quotient.mk (cechSetoid F p) ⟨(cechCochain F p).zero, by
    funext σ
    have hmap_zero : ∀ (A B : AbGroup) (f : AbHom A B), f.toFun A.zero = B.zero := fun A B f => by
      have h : B.add (f.toFun A.zero) (f.toFun A.zero) = f.toFun A.zero := by
        rw [← f.map_add, A.zero_add]
      have h1 := congrArg (fun z => B.add (B.neg (f.toFun A.zero)) z) h
      rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h1
      exact h1
    have halt_zero : ∀ (A : AbGroup) (m : Nat), altSum A m (fun _ => A.zero) = A.zero := fun A m => by
      induction m with
      | zero => rfl
      | succ k ih =>
        show A.add (altSum A k (fun _ => A.zero)) (altSign A k A.zero) = A.zero
        rw [ih, A.zero_add]
        dsimp only [altSign]
        split
        · rfl
        · have h := A.add_left_neg A.zero; rw [A.add_comm, A.zero_add] at h; exact h
    show altSum (F.sec σ) (p + 2) (fun k => (F.resFace k σ).toFun (F.sec _).zero) = (F.sec σ).zero
    have hf : (fun k => (F.resFace k σ).toFun (F.sec (faceSimplex k σ)).zero) = fun _ => (F.sec σ).zero :=
      funext fun k => hmap_zero _ _ (F.resFace k σ)
    rw [hf, halt_zero]⟩
  add := Quotient.lift₂ (s₁ := cechSetoid F p) (s₂ := cechSetoid F p)
    (fun c₁ c₂ => Quotient.mk (cechSetoid F p) ⟨(cechCochain F p).add c₁.1 c₂.1, by
      funext σ
      have hadd_zero : ∀ (A : AbGroup) (a : A.carrier), A.add a A.zero = a := fun A a => by
        rw [A.add_comm, A.zero_add]
      have hneg_add : ∀ (A : AbGroup) (a b : A.carrier), A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := fun A a b => by
        have hs : A.add (A.add (A.neg a) (A.neg b)) (A.add a b) = A.zero := by
          rw [A.add_assoc, ← A.add_assoc (A.neg b), A.add_comm (A.neg b) a, A.add_assoc a,
              A.add_left_neg, hadd_zero, A.add_left_neg]
        have h1 := congrArg (fun z => A.add (A.neg (A.add a b)) z) hs
        rw [A.add_comm (A.neg (A.add a b)) (A.add _ _), A.add_assoc, A.add_comm (A.add a b),
            A.add_left_neg, hadd_zero, hadd_zero] at h1
        exact h1.symm
      have halt_add : ∀ (A : AbGroup) (m : Nat) (f g : Fin m → A.carrier),
          altSum A m (fun i => A.add (f i) (g i)) = A.add (altSum A m f) (altSum A m g) := fun A m f g => by
        induction m with
        | zero => exact (A.zero_add A.zero).symm
        | succ k ih =>
          show A.add (altSum A k (fun j => A.add (f ⟨j.val, by omega⟩) (g ⟨j.val, by omega⟩)))
                     (altSign A k (A.add (f ⟨k, by omega⟩) (g ⟨k, by omega⟩))) =
               A.add (A.add (altSum A k (fun j => f ⟨j.val, by omega⟩)) (altSign A k (f ⟨k, by omega⟩)))
                     (A.add (altSum A k (fun j => g ⟨j.val, by omega⟩)) (altSign A k (g ⟨k, by omega⟩)))
          rw [ih]
          have hs : altSign A k (A.add (f ⟨k, by omega⟩) (g ⟨k, by omega⟩)) =
              A.add (altSign A k (f ⟨k, by omega⟩)) (altSign A k (g ⟨k, by omega⟩)) := by
            dsimp only [altSign]; split
            · rfl
            · exact hneg_add A _ _
          rw [hs, A.add_assoc, ← A.add_assoc (altSum A k (fun j => g ⟨j.val, by omega⟩)),
              A.add_comm (altSum A k (fun j => g ⟨j.val, by omega⟩)), A.add_assoc (altSign A k _), ← A.add_assoc]
      have hf : (fun k => (F.resFace k σ).toFun ((F.sec (faceSimplex k σ)).add (c₁.1 _) (c₂.1 _))) =
          fun k => (F.sec σ).add ((F.resFace k σ).toFun (c₁.1 _)) ((F.resFace k σ).toFun (c₂.1 _)) :=
        funext fun k => (F.resFace k σ).map_add _ _
      show altSum (F.sec σ) (p + 2) (fun k => (F.resFace k σ).toFun ((F.sec _).add (c₁.1 _) (c₂.1 _))) = (F.sec σ).zero
      rw [hf, halt_add]
      have h1 : altSum (F.sec σ) (p + 2) (fun k => (F.resFace k σ).toFun (c₁.1 (faceSimplex k σ))) = (F.sec σ).zero :=
        congrFun c₁.2 σ
      have h2 : altSum (F.sec σ) (p + 2) (fun k => (F.resFace k σ).toFun (c₂.1 (faceSimplex k σ))) = (F.sec σ).zero :=
        congrFun c₂.2 σ
      rw [h1, h2, (F.sec σ).zero_add]⟩)
    (fun c₁ c₂ d₁ d₂ h₁ h₂ => Quotient.sound (by
      let G := cechCochain F p
      have hadd_zero : ∀ (A : AbGroup) (a : A.carrier), A.add a A.zero = a := fun A a => by
        rw [A.add_comm, A.zero_add]
      have hneg_add : ∀ (A : AbGroup) (a b : A.carrier), A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := fun A a b => by
        have hs : A.add (A.add (A.neg a) (A.neg b)) (A.add a b) = A.zero := by
          rw [A.add_assoc, ← A.add_assoc (A.neg b), A.add_comm (A.neg b) a, A.add_assoc a,
              A.add_left_neg, hadd_zero, A.add_left_neg]
        have h1 := congrArg (fun z => A.add (A.neg (A.add a b)) z) hs
        rw [A.add_comm (A.neg (A.add a b)) (A.add _ _), A.add_assoc, A.add_comm (A.add a b),
            A.add_left_neg, hadd_zero, hadd_zero] at h1
        exact h1.symm
      have hre : G.add (G.add c₁.1 c₂.1) (G.neg (G.add d₁.1 d₂.1)) =
          G.add (G.add c₁.1 (G.neg d₁.1)) (G.add c₂.1 (G.neg d₂.1)) := by
        rw [hneg_add, G.add_assoc, ← G.add_assoc c₂.1, G.add_comm c₂.1 (G.neg d₁.1),
            G.add_assoc (G.neg d₁.1), ← G.add_assoc]
      show IsCechCoboundary F p (G.add (G.add c₁.1 c₂.1) (G.neg (G.add d₁.1 d₂.1)))
      rw [hre]
      cases p with
      | zero =>
        show G.add _ _ = G.zero
        rw [h₁, h₂, G.zero_add]
      | succ q =>
        rcases h₁ with ⟨b₁, hb₁⟩
        rcases h₂ with ⟨b₂, hb₂⟩
        refine ⟨(cechCochain F q).add b₁ b₂, ?_⟩
        funext σ
        have halt_add : ∀ (A : AbGroup) (m : Nat) (f g : Fin m → A.carrier),
            altSum A m (fun i => A.add (f i) (g i)) = A.add (altSum A m f) (altSum A m g) := fun A m f g => by
          induction m with
          | zero => exact (A.zero_add A.zero).symm
          | succ k ih =>
            show A.add (altSum A k (fun j => A.add (f ⟨j.val, by omega⟩) (g ⟨j.val, by omega⟩)))
                       (altSign A k (A.add (f ⟨k, by omega⟩) (g ⟨k, by omega⟩))) =
                 A.add (A.add (altSum A k (fun j => f ⟨j.val, by omega⟩)) (altSign A k (f ⟨k, by omega⟩)))
                       (A.add (altSum A k (fun j => g ⟨j.val, by omega⟩)) (altSign A k (g ⟨k, by omega⟩)))
            rw [ih]
            have hs : altSign A k (A.add (f ⟨k, by omega⟩) (g ⟨k, by omega⟩)) =
                A.add (altSign A k (f ⟨k, by omega⟩)) (altSign A k (g ⟨k, by omega⟩)) := by
              dsimp only [altSign]; split
              · rfl
              · exact hneg_add A _ _
            rw [hs, A.add_assoc, ← A.add_assoc (altSum A k (fun j => g ⟨j.val, by omega⟩)),
                A.add_comm (altSum A k (fun j => g ⟨j.val, by omega⟩)), A.add_assoc (altSign A k _), ← A.add_assoc]
        have hf : (fun k => (F.resFace k σ).toFun ((F.sec (faceSimplex k σ)).add (b₁ _) (b₂ _))) =
            fun k => (F.sec σ).add ((F.resFace k σ).toFun (b₁ _)) ((F.resFace k σ).toFun (b₂ _)) :=
          funext fun k => (F.resFace k σ).map_add _ _
        show altSum (F.sec σ) (q + 2) (fun k => (F.resFace k σ).toFun ((F.sec _).add (b₁ _) (b₂ _))) = _
        rw [hf, halt_add]
        have h1 : altSum (F.sec σ) (q + 2) (fun k => (F.resFace k σ).toFun (b₁ (faceSimplex k σ))) =
            (F.sec σ).add (c₁.1 σ) ((F.sec σ).neg (d₁.1 σ)) := congrFun hb₁ σ
        have h2 : altSum (F.sec σ) (q + 2) (fun k => (F.resFace k σ).toFun (b₂ (faceSimplex k σ))) =
            (F.sec σ).add (c₂.1 σ) ((F.sec σ).neg (d₂.1 σ)) := congrFun hb₂ σ
        rw [h1, h2]; rfl))
  neg := Quotient.lift (s := cechSetoid F p)
    (fun c => Quotient.mk (cechSetoid F p) ⟨(cechCochain F p).neg c.1, by
      funext σ
      have hadd_zero : ∀ (A : AbGroup) (a : A.carrier), A.add a A.zero = a := fun A a => by
        rw [A.add_comm, A.zero_add]
      have hadd_right_neg : ∀ (A : AbGroup) (a : A.carrier), A.add a (A.neg a) = A.zero := fun A a => by
        rw [A.add_comm, A.add_left_neg]
      have hmap_zero : ∀ (A B : AbGroup) (f : AbHom A B), f.toFun A.zero = B.zero := fun A B f => by
        have h : B.add (f.toFun A.zero) (f.toFun A.zero) = f.toFun A.zero := by
          rw [← f.map_add, A.zero_add]
        have h1 := congrArg (fun z => B.add (B.neg (f.toFun A.zero)) z) h
        rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h1; exact h1
      have hmap_neg : ∀ (A B : AbGroup) (f : AbHom A B) (a : A.carrier), f.toFun (A.neg a) = B.neg (f.toFun a) := fun A B f a => by
        have h : B.add (f.toFun (A.neg a)) (f.toFun a) = B.zero := by
          rw [← f.map_add, A.add_left_neg, hmap_zero]
        have h1 := congrArg (fun z => B.add z (B.neg (f.toFun a))) h
        rw [B.add_assoc, hadd_right_neg, hadd_zero, B.zero_add] at h1; exact h1
      have hneg_add : ∀ (A : AbGroup) (a b : A.carrier), A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := fun A a b => by
        have hs : A.add (A.add (A.neg a) (A.neg b)) (A.add a b) = A.zero := by
          rw [A.add_assoc, ← A.add_assoc (A.neg b), A.add_comm (A.neg b) a, A.add_assoc a,
              A.add_left_neg, hadd_zero, A.add_left_neg]
        have h1 := congrArg (fun z => A.add (A.neg (A.add a b)) z) hs
        rw [A.add_comm (A.neg (A.add a b)) (A.add _ _), A.add_assoc, A.add_comm (A.add a b),
            A.add_left_neg, hadd_zero, hadd_zero] at h1; exact h1.symm
      have halt_neg : ∀ (A : AbGroup) (m : Nat) (f : Fin m → A.carrier),
          altSum A m (fun i => A.neg (f i)) = A.neg (altSum A m f) := fun A m f => by
        induction m with
        | zero => have h := A.add_left_neg A.zero; rw [hadd_zero] at h; exact h.symm
        | succ k ih =>
          show A.add (altSum A k (fun j => A.neg (f ⟨j.val, by omega⟩)))
                     (altSign A k (A.neg (f ⟨k, by omega⟩))) =
               A.neg (A.add (altSum A k (fun j => f ⟨j.val, by omega⟩)) (altSign A k (f ⟨k, by omega⟩)))
          rw [ih, hneg_add]; congr 1; dsimp only [altSign]; split <;> rfl
      have hf : (fun k => (F.resFace k σ).toFun ((F.sec (faceSimplex k σ)).neg (c.1 _))) =
          fun k => (F.sec σ).neg ((F.resFace k σ).toFun (c.1 _)) :=
        funext fun k => hmap_neg _ _ (F.resFace k σ) _
      show altSum (F.sec σ) (p + 2) (fun k => (F.resFace k σ).toFun ((F.sec _).neg (c.1 _))) = (F.sec σ).zero
      rw [hf, halt_neg]
      have h1 : altSum (F.sec σ) (p + 2) (fun k => (F.resFace k σ).toFun (c.1 (faceSimplex k σ))) = (F.sec σ).zero :=
        congrFun c.2 σ
      rw [h1]
      have h0 := (F.sec σ).add_left_neg (F.sec σ).zero
      rw [hadd_zero] at h0; exact h0⟩)
    (fun c₁ c₂ h => Quotient.sound (by
      let G := cechCochain F p
      have hadd_zero : ∀ (A : AbGroup) (a : A.carrier), A.add a A.zero = a := fun A a => by
        rw [A.add_comm, A.zero_add]
      have hadd_right_neg : ∀ (A : AbGroup) (a : A.carrier), A.add a (A.neg a) = A.zero := fun A a => by
        rw [A.add_comm, A.add_left_neg]
      have hmap_zero : ∀ (A B : AbGroup) (f : AbHom A B), f.toFun A.zero = B.zero := fun A B f => by
        have h : B.add (f.toFun A.zero) (f.toFun A.zero) = f.toFun A.zero := by
          rw [← f.map_add, A.zero_add]
        have h1 := congrArg (fun z => B.add (B.neg (f.toFun A.zero)) z) h
        rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h1; exact h1
      have hmap_neg : ∀ (A B : AbGroup) (f : AbHom A B) (a : A.carrier), f.toFun (A.neg a) = B.neg (f.toFun a) := fun A B f a => by
        have h : B.add (f.toFun (A.neg a)) (f.toFun a) = B.zero := by
          rw [← f.map_add, A.add_left_neg, hmap_zero]
        have h1 := congrArg (fun z => B.add z (B.neg (f.toFun a))) h
        rw [B.add_assoc, hadd_right_neg, hadd_zero, B.zero_add] at h1; exact h1
      have hneg_add : ∀ (A : AbGroup) (a b : A.carrier), A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := fun A a b => by
        have hs : A.add (A.add (A.neg a) (A.neg b)) (A.add a b) = A.zero := by
          rw [A.add_assoc, ← A.add_assoc (A.neg b), A.add_comm (A.neg b) a, A.add_assoc a,
              A.add_left_neg, hadd_zero, A.add_left_neg]
        have h1 := congrArg (fun z => A.add (A.neg (A.add a b)) z) hs
        rw [A.add_comm (A.neg (A.add a b)) (A.add _ _), A.add_assoc, A.add_comm (A.add a b),
            A.add_left_neg, hadd_zero, hadd_zero] at h1; exact h1.symm
      show IsCechCoboundary F p (G.add (G.neg c₁.1) (G.neg (G.neg c₂.1)))
      rw [← hneg_add]
      cases p with
      | zero =>
        show G.neg _ = G.zero
        rw [h]
        have h0 := G.add_left_neg G.zero; rw [hadd_zero] at h0; exact h0
      | succ q =>
        rcases h with ⟨b, hb⟩
        refine ⟨(cechCochain F q).neg b, ?_⟩
        funext σ
        have halt_neg : ∀ (A : AbGroup) (m : Nat) (f : Fin m → A.carrier),
            altSum A m (fun i => A.neg (f i)) = A.neg (altSum A m f) := fun A m f => by
          induction m with
          | zero => have h := A.add_left_neg A.zero; rw [hadd_zero] at h; exact h.symm
          | succ k ih =>
            show A.add (altSum A k (fun j => A.neg (f ⟨j.val, by omega⟩)))
                       (altSign A k (A.neg (f ⟨k, by omega⟩))) =
                 A.neg (A.add (altSum A k (fun j => f ⟨j.val, by omega⟩)) (altSign A k (f ⟨k, by omega⟩)))
            rw [ih, hneg_add]; congr 1; dsimp only [altSign]; split <;> rfl
        have hf : (fun k => (F.resFace k σ).toFun ((F.sec (faceSimplex k σ)).neg (b _))) =
            fun k => (F.sec σ).neg ((F.resFace k σ).toFun (b _)) :=
          funext fun k => hmap_neg _ _ (F.resFace k σ) _
        show altSum (F.sec σ) (q + 2) (fun k => (F.resFace k σ).toFun ((F.sec _).neg (b _))) = _
        rw [hf, halt_neg]
        have h1 : altSum (F.sec σ) (q + 2) (fun k => (F.resFace k σ).toFun (b (faceSimplex k σ))) =
            (F.sec σ).add (c₁.1 σ) ((F.sec σ).neg (c₂.1 σ)) := congrFun hb σ
        rw [h1]; rfl))
  add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z =>
    congrArg (Quotient.mk (cechSetoid F p)) (Subtype.ext ((cechCochain F p).add_assoc x.1 y.1 z.1))
  zero_add := fun a => Quotient.inductionOn a fun x =>
    congrArg (Quotient.mk (cechSetoid F p)) (Subtype.ext ((cechCochain F p).zero_add x.1))
  add_comm := fun a b => Quotient.inductionOn₂ a b fun x y =>
    congrArg (Quotient.mk (cechSetoid F p)) (Subtype.ext ((cechCochain F p).add_comm x.1 y.1))
  add_left_neg := fun a => Quotient.inductionOn a fun x =>
    congrArg (Quotient.mk (cechSetoid F p)) (Subtype.ext ((cechCochain F p).add_left_neg x.1))

/-- A cohomological `δ`-functor `H•(V, -)` on sheaves on `V` equipped with acyclic/flasque
    effacements for `𝒰`-acyclic sheaves (the hypotheses of Leray's Theorem, Hartshorne III.4.5). -/
structure CohomTheory (n : Nat) where
  Obj : Type
  toSheaf : Obj → CoverSheaf n
  H : Nat → Obj → AbGroup
  H0_iso : ∀ F, AbIso (H 0 F) (toSheaf F).secGlobal
  IsAcyclic : Obj → Prop
  efface : ∀ F, IsAcyclic F →
    ∃ (I Q : Obj) (ι : CoverSheafHom (toSheaf F) (toSheaf I))
      (π : CoverSheafHom (toSheaf I) (toSheaf Q)),
      IsAcyclic Q ∧
      -- `I` is acyclic for both sheaf cohomology and Čech cohomology in degrees `≥ 1`
      (∀ p, ∀ x : (cechH (toSheaf I) (p + 1)).carrier, x = (cechH (toSheaf I) (p + 1)).zero) ∧
      -- Short exactness on every cover intersection `U_σ` (from `H¹(U_σ, F) = 0`)
      (∀ {p} (σ : StrictMonoFin n p),
        (∀ x y, (ι.mapSec σ).toFun x = (ι.mapSec σ).toFun y → x = y) ∧
        (∀ y, (π.mapSec σ).toFun y = ((toSheaf Q).sec σ).zero ↔
          ∃ x, (ι.mapSec σ).toFun x = y) ∧
        (∀ z, ∃ y, (π.mapSec σ).toFun y = z)) ∧
      -- Long exact sequence of `H•(V, -)` with `H^{p+1}(V, I) = 0`:
      -- `H⁰(I) → H⁰(Q) → H¹(F) → 0` and `H^{p+1}(Q) ≅ H^{p+2}(F)`
      (∃ δ₀ : AbHom (toSheaf Q).secGlobal (H 1 F),
        (∀ y, δ₀.toFun y = (H 1 F).zero ↔ ∃ x, π.mapGlobal.toFun x = y) ∧
        (∀ z, ∃ y, δ₀.toFun y = z)) ∧
      (∀ p, Nonempty (AbIso (H (p + 1) Q) (H (p + 2) F)))

/-- A commutative ring (used both for base rings `k` and affine coordinate rings `A = 𝒪(𝔸ᵐ)`). -/
structure CommRing where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- A homogeneous coordinate representative of a point in `ℙⁿ_k × 𝔸ᵐ_k`. -/
structure ProjAffinePoint (k : CommRing) (n m : Nat) where
  proj : Fin (n + 1) → k.carrier
  proj_nonzero : ∃ i, proj i ≠ k.zero
  affine : Fin m → k.carrier

/-- The standard `i`-th affine open chart `D₊(xᵢ) × 𝔸ᵐ_k ⊂ ℙⁿ_k × 𝔸ᵐ_k`. -/
def stdAffineOpen {k : CommRing} {n m : Nat} (i : Fin (n + 1)) (p : ProjAffinePoint k n m) : Prop :=
  p.proj i ≠ k.zero

/-- Finitely supported Laurent polynomials `A[t, t⁻¹]` over a commutative ring `A`. -/
def FinSuppInt (A : CommRing) : Type :=
  { f : Int → A.carrier // ∃ N : Nat, ∀ k : Int, k < -(N : Int) ∨ (N : Int) < k → f k = A.zero }

/-- Polynomials `A[t] ⊂ A[t, t⁻¹]` (sections on `D₊(x₀) × 𝔸ᵐ`). -/
def PolyNonneg (A : CommRing) : Type :=
  { f : FinSuppInt A // ∀ k : Int, k < 0 → f.1 k = A.zero }

/-- Polynomials `A[t⁻¹] ⊂ A[t, t⁻¹]` (sections on `D₊(x₁) × 𝔸ᵐ`). -/
def PolyNonpos (A : CommRing) : Type :=
  { g : FinSuppInt A // ∀ k : Int, 0 < k → g.1 k = A.zero }

/-- The 2-set Čech differential `δ_d : A[t] × A[t⁻¹] → A[t, t⁻¹]` for `pr₁* 𝒪_{ℙ¹}(d)` on
    `ℙ¹ × 𝔸ᵐ`, given by `(f, g) ↦ t^d g - f` (i.e., coefficient `k ↦ g_{k - d} - f_k`). -/
def cechDiffP1 (A : CommRing) (d : Int) (f : PolyNonneg A) (g : PolyNonpos A) : FinSuppInt A :=
  ⟨fun k => A.add (g.1.1 (k - d)) (A.neg (f.1.1 k)), by
    rcases f.1.2 with ⟨Nf, hNf⟩
    rcases g.1.2 with ⟨Ng, hNg⟩
    refine ⟨Nf + Ng + d.natAbs, fun k hk => ?_⟩
    have hf0 : f.1.1 k = A.zero := hNf k (by omega)
    have hg0 : g.1.1 (k - d) = A.zero := hNg (k - d) (by omega)
    dsimp only; rw [hf0, hg0, A.zero_add]
    have h0 := A.add_left_neg A.zero
    rw [A.add_comm, A.zero_add] at h0
    exact h0⟩

/-- Main theorem (MO 476427):
    1. **Čech complex, Leray's theorem, and vanishing above `n`**:
       - For every cover sheaf `ℱ` on a cover of size `n + 1`, `δ^{p+1} ∘ δ^p = 0` and
         `Ȟ⁰(𝒰, ℱ) ≅ ℱ(V)`.
       - For every cohomological `δ`-functor `T` with acyclic effacements and every `𝒰`-acyclic
         sheaf `ℱ`, `Ȟ^p(𝒰, ℱ) ≅ H^p(V, ℱ)` for all `p ≥ 0`, and `H^p(V, ℱ) = 0` for all `p > n`.
    2. **Standard affine open cover of closed subvarieties `V ⊂ ℙⁿ × 𝔸ᵐ`**:
       Every point of any closed subvariety `V ⊂ ℙⁿ_k × 𝔸ᵐ_k` lies in `V ∩ (D₊(xᵢ) × 𝔸ᵐ_k)` for
       some `i ∈ Fin (n + 1)`.
    3. **Explicit Čech cohomology of `pr₁* 𝒪_{ℙ¹}(d)` on `ℙ¹ × 𝔸ᵐ`**:
       Over every base ring `A = 𝒪(𝔸ᵐ)`:
       - `d = -1`: `δ_{-1}` is bijective (`Ȟ⁰ = Ȟ¹ = 0`);
       - `d = 0`: `δ₀` is surjective (`Ȟ¹ = 0`) and `ker(δ₀)` is in bijection with `A` (`Ȟ⁰ ≅ A`);
       - `d = -2`: `δ_{-2}` is injective (`Ȟ⁰ = 0`) and `im(δ_{-2}) = {h | h_{-1} = 0}` (`Ȟ¹ ≅ A`). -/
theorem main :
    (∀ (n : Nat) (F : CoverSheaf n),
      (∀ (p : Nat) (c : (cechCochain F p).carrier),
        cechDiff F (p + 1) (cechDiff F p c) = (cechCochain F (p + 2)).zero) ∧
      Nonempty (AbIso (cechH F 0) F.secGlobal)) ∧
    (∀ (n : Nat) (T : CohomTheory n) (F : T.Obj), T.IsAcyclic F →
      (∀ p : Nat, Nonempty (AbIso (cechH (T.toSheaf F) p) (T.H p F))) ∧
      (∀ p : Nat, p > n → ∀ x : (T.H p F).carrier, x = (T.H p F).zero)) ∧
    (∀ (k : CommRing) (n m : Nat) (V : ProjAffinePoint k n m → Prop) (p : ProjAffinePoint k n m),
      V p → ∃ i : Fin (n + 1), V p ∧ stdAffineOpen i p) ∧
    (∀ (A : CommRing),
      -- d = -1: bijection (H⁰ = H¹ = 0)
      ((∀ f₁ g₁ f₂ g₂, cechDiffP1 A (-1) f₁ g₁ = cechDiffP1 A (-1) f₂ g₂ → f₁ = f₂ ∧ g₁ = g₂) ∧
       (∀ h : FinSuppInt A, ∃ f g, cechDiffP1 A (-1) f g = h)) ∧
      -- d = 0: surjective (H¹ = 0) and kernel ≅ A (H⁰ ≅ A)
      ((∀ h : FinSuppInt A, ∃ f g, cechDiffP1 A 0 f g = h) ∧
       (∃ (φ : A.carrier → { p : PolyNonneg A × PolyNonpos A //
            cechDiffP1 A 0 p.1 p.2 = ⟨fun _ => A.zero, ⟨0, fun _ _ => rfl⟩⟩ })
          (ψ : { p : PolyNonneg A × PolyNonpos A //
            cechDiffP1 A 0 p.1 p.2 = ⟨fun _ => A.zero, ⟨0, fun _ _ => rfl⟩⟩ } → A.carrier),
          (∀ a, ψ (φ a) = a) ∧ (∀ x, φ (ψ x) = x))) ∧
      -- d = -2: injective (H⁰ = 0) and image = {h | h(-1) = 0} (H¹ ≅ A)
      ((∀ f₁ g₁ f₂ g₂, cechDiffP1 A (-2) f₁ g₁ = cechDiffP1 A (-2) f₂ g₂ → f₁ = f₂ ∧ g₁ = g₂) ∧
       (∀ h : FinSuppInt A, (∃ f g, cechDiffP1 A (-2) f g = h) ↔ h.1 (-1) = A.zero))) := by
  sorry

end OMA.S_mo_476427
